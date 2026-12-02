-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityCech_acyclic
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:10:23.326562+00:00
-- url     : https://prove2.me/submissions/914eba70-1767-4c35-90ae-8a3e899c65fe

import Definitions.hex_bf.hex_f3.Def_HodgeComputerFormal_CechDeRham_PurityCech_AugCech
import Theorems.hex_9d.hex_36.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_purityCech_augExact

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace HodgeComputer.CechDeRham

universe u v

section AlgPurityBicomplexProof

variable {K : Type u} [Field K]
variable {A : Type u} [CommRing A] [Algebra K A]

private lemma locSubMap_id_apply {c : ℕ} (t : Fin c → A) (S : Finset (Fin c)) (x : LocSub A t S) :
    locSubMap t (Finset.Subset.refl S) x = x :=
  AlgHom.congr_fun (locSubMap_id t S) x

private lemma deRhamMap_ordFace_congr {c p q : ℕ} (t : Fin c → A) (f : algCechDeRhamObj K t p q)
    {α β : Fin q ↪o Fin c} (h : α = β) {T : Finset (Fin c)}
    (h1 : ordFinset α ⊆ T) (h2 : ordFinset β ⊆ T) :
    deRhamMap (locSubMapK (K := K) t h1) p (f α) = deRhamMap (locSubMapK (K := K) t h2) p (f β) := by
  subst h; rfl

private lemma deRhamMap_locSubMapK_self {c p : ℕ} (t : Fin c → A) {S : Finset (Fin c)}
    (hSS : S ⊆ S) (x : deRhamModule K (LocSub A t S) p) :
    deRhamMap (locSubMapK (K := K) t hSS) p x = x := by
  have h : locSubMapK (K := K) t hSS = AlgHom.id K (LocSub A t S) :=
    AlgHom.ext fun y => locSubMap_id_apply t S y
  rw [h, deRhamMap_id, LinearMap.id_apply]

private theorem algAugCech_exact (c : ℕ) {A' : Type u} [CommRing A'] {t : Fin c → A'}
    (hreg : IsPermRegular A' t) :
    (0 < c → ∀ f : algAugCechObj t 0, algAugCechD t 0 f = 0 → f = 0) ∧
    (∀ r : ℕ, r + 1 < c → ∀ f : algAugCechObj t (r + 1), algAugCechD t (r + 1) f = 0 →
      ∃ g : algAugCechObj t r, algAugCechD t r g = f) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityCech_augExact c hreg

private lemma finsupp_zsmul_apply {α M : Type*} [AddCommGroup M] (n : ℤ) (f : α →₀ M) (a : α) :
    (n • f) a = n • f a := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, Finsupp.add_apply, ih]
  | pred k ih =>
    rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, add_zsmul, neg_one_zsmul,
        Finsupp.add_apply, Finsupp.neg_apply, ih]

/-- Coordinatewise vertical exactness of `algCechDeRhamDV` in degree `0` (`0 < c`). -/
lemma algCechDeRhamDV_exact_zero {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {I : Type*} [LinearOrder I] (b : Module.Basis I A (KaehlerDifferential K A))
    (hc : 0 < c) (p : ℕ) (f : algCechDeRhamObj K t p 0)
    (hf : algCechDeRhamDV (K := K) t p 0 f = 0) : f = 0 := by
  funext α
  apply (locDeRhamBasis t b (ordFinset α) p).repr.injective
  rw [Pi.zero_apply, map_zero]
  ext s
  let coord : algAugCechObj t 0 := fun β => (locDeRhamBasis t b (ordFinset β) p).repr (f β) s
  have hcoord0 : algAugCechD t 0 coord = 0 := by
    funext γ
    have hpt := congrArg (fun ω => (locDeRhamBasis t b (ordFinset γ) p).repr ω s) (congrFun hf γ)
    rw [Pi.zero_apply, map_zero, Finsupp.zero_apply] at hpt
    rw [Pi.zero_apply, ← hpt]
    change ∑ k : Fin 1, (-1 : ℤ) ^ k.1 •
        locSubMap t (ordFinset_ordFace_subset k γ) ((locDeRhamBasis t b (ordFinset (ordFace k γ)) p).repr (f (ordFace k γ)) s) =
      (locDeRhamBasis t b (ordFinset γ) p).repr
        (∑ k : Fin 1, (-1 : ℤ) ^ k.1 •
          deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k γ)) p (f (ordFace k γ))) s
    rw [map_sum, finsupp_finset_sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, finsupp_zsmul_apply, locDeRhamBasis_repr_deRhamMap]
  exact congrFun ((algAugCech_exact c hreg).1 hc coord hcoord0) α

/-- Coordinatewise vertical exactness of `algCechDeRhamDV` in degrees `q + 1 < c`. -/
lemma algCechDeRhamDV_exact_succ {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {I : Type*} [LinearOrder I] (b : Module.Basis I A (KaehlerDifferential K A))
    (p q : ℕ) (hq : q + 1 < c) (f : algCechDeRhamObj K t p (q + 1))
    (hf : algCechDeRhamDV (K := K) t p (q + 1) f = 0) :
    ∃ g : algCechDeRhamObj K t p q, algCechDeRhamDV (K := K) t p q g = f := by
  classical
  let _ : Fintype (Fin (q + 1) ↪o Fin c) := Fintype.ofFinite _
  let S : Finset (Set.powersetCard I p) :=
    Finset.univ.biUnion fun α : Fin (q + 1) ↪o Fin c => ((locDeRhamBasis t b (ordFinset α) p).repr (f α)).support
  have hlift : ∀ s : Set.powersetCard I p,
      ∃ g_s : algAugCechObj t q,
        algAugCechD t q g_s = fun α => (locDeRhamBasis t b (ordFinset α) p).repr (f α) s := by
    intro s
    refine (algAugCech_exact c hreg).2 q hq (fun α => (locDeRhamBasis t b (ordFinset α) p).repr (f α) s) ?_
    funext γ
    have hpt := congrArg (fun ω => (locDeRhamBasis t b (ordFinset γ) p).repr ω s) (congrFun hf γ)
    rw [Pi.zero_apply, map_zero, Finsupp.zero_apply] at hpt
    rw [Pi.zero_apply, ← hpt]
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        locSubMap t (ordFinset_ordFace_subset k γ) ((locDeRhamBasis t b (ordFinset (ordFace k γ)) p).repr (f (ordFace k γ)) s) =
      (locDeRhamBasis t b (ordFinset γ) p).repr
        (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
          deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k γ)) p (f (ordFace k γ))) s
    rw [map_sum, finsupp_finset_sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, finsupp_zsmul_apply, locDeRhamBasis_repr_deRhamMap]
  choose gfun hgfun using hlift
  let g : algCechDeRhamObj K t p q := fun β =>
    ∑ s ∈ S, gfun s β • locDeRhamBasis t b (ordFinset β) p s
  refine ⟨g, ?_⟩
  funext α
  apply (locDeRhamBasis t b (ordFinset α) p).repr.injective
  ext s
  change (locDeRhamBasis t b (ordFinset α) p).repr (∑ k : Fin (q + 1), _) s = _
  rw [map_sum, finsupp_finset_sum_apply]
  have hterm : ∀ k : Fin (q + 1),
      (locDeRhamBasis t b (ordFinset α) p).repr
          ((-1 : ℤ) ^ k.1 • deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p (g (ordFace k α))) s =
        if s ∈ S then (-1 : ℤ) ^ k.1 • locSubMap t (ordFinset_ordFace_subset k α) (gfun s (ordFace k α)) else 0 := by
    intro k
    rw [map_zsmul, finsupp_zsmul_apply, locDeRhamBasis_repr_deRhamMap]
    dsimp only [g]
    rw [map_sum, finsupp_finset_sum_apply]
    by_cases hs : s ∈ S
    · rw [if_pos hs, Finset.sum_eq_single s]
      · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
            smul_eq_mul, mul_one]
      · intro s' _ hne
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
      · intro h; exact absurd hs h
    · rw [if_neg hs]
      have h0 : ∑ x ∈ S, ((locDeRhamBasis t b (ordFinset (ordFace k α)) p).repr
          (gfun x (ordFace k α) • locDeRhamBasis t b (ordFinset (ordFace k α)) p x)) s = 0 := by
        refine Finset.sum_eq_zero fun s' hs' => ?_
        have hne : s' ≠ s := fun h => hs (h ▸ hs')
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
      rw [h0, map_zero, zsmul_zero]
  simp_rw [hterm]
  by_cases hs : s ∈ S
  · simp_rw [if_pos hs]
    exact congrFun (hgfun s) α
  · simp_rw [if_neg hs, Finset.sum_const_zero]
    symm
    by_contra hne
    exact hs (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α, Finsupp.mem_support_iff.mpr hne⟩)

private lemma locSubMapK_comp {c : ℕ} (t : Fin c → A) {S T U : Finset (Fin c)}
    (hST : S ⊆ T) (hTU : T ⊆ U) :
    (locSubMapK (K := K) t hTU).comp (locSubMapK (K := K) t hST) =
      locSubMapK (K := K) t (hST.trans hTU) :=
  AlgHom.ext fun x => AlgHom.congr_fun (locSubMap_comp t hST hTU) x

private lemma deRhamMap_locSubMapK_comp {c : ℕ} (t : Fin c → A) {S T U : Finset (Fin c)}
    (hST : S ⊆ T) (hTU : T ⊆ U) (p : ℕ) (ω : deRhamModule K (LocSub A t S) p) :
    deRhamMap (locSubMapK (K := K) t hTU) p (deRhamMap (locSubMapK (K := K) t hST) p ω) =
      deRhamMap (locSubMapK (K := K) t (hST.trans hTU)) p ω := by
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, locSubMapK_comp]

private lemma locSubMapK_id {c : ℕ} (t : Fin c → A) (S : Finset (Fin c)) :
    locSubMapK (K := K) t (Finset.Subset.refl S) = AlgHom.id K (LocSub A t S) :=
  AlgHom.ext fun x => locSubMap_id_apply t S x

/-- Top-row evaluation `algCechDeRhamObj K t p c →ₗ[K] deRhamModule K (LocFull A t) p`. -/
def algCechDeRhamTopEval {c : ℕ} (t : Fin c → A) (p : ℕ) :
    algCechDeRhamObj K t p c →ₗ[K] deRhamModule K (LocFull A t) p :=
  (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (ordFinset (ordRefl c)))) p).comp
    (LinearMap.proj (ordRefl c))

lemma algCechDeRhamTopEval_dH {c : ℕ} (t : Fin c → A) (p : ℕ) (f : algCechDeRhamObj K t p c) :
    algCechDeRhamTopEval (K := K) t (p + 1) (algCechDeRhamDH (K := K) t p c f) =
      deRhamDiff K (LocFull A t) p (algCechDeRhamTopEval (K := K) t p f) :=
  deRhamMap_diff (locSubMapK (K := K) t (Finset.subset_univ (ordFinset (ordRefl c)))) p (f (ordRefl c))

/-- Exact identification of `Im(algCechDeRhamDV p c)` with `localDeRhamSub K A t p`! -/
private lemma localDeRhamSub_mem_sum {c : ℕ} (t : Fin (c + 1) → A) (p : ℕ)
    (F : Finset (Fin (c + 1))) (z : deRhamModule K (LocFull A t) p)
    (hz : z ∈ F.sup (fun i =>
      LinearMap.range (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p))) :
    ∃ y : (i : Fin (c + 1)) → deRhamModule K (LocSub A t (Finset.univ.erase i)) p,
      z = ∑ i ∈ F, deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p (y i) := by
  induction F using Finset.induction_on generalizing z with
  | empty =>
    simp only [Finset.sup_empty, Submodule.mem_bot] at hz
    exact ⟨fun _ => 0, by simp [hz]⟩
  | insert i₀ F' hi₀ ih =>
    rw [Finset.sup_insert, Submodule.mem_sup] at hz
    obtain ⟨u, ⟨y₀, hy₀⟩, v, hv, rfl⟩ := hz
    obtain ⟨y', hy'⟩ := ih v hv
    classical
    refine ⟨fun i => if h : i = i₀ then h ▸ y₀ else y' i, ?_⟩
    rw [Finset.sum_insert hi₀]
    dsimp only
    rw [dif_pos rfl, hy', hy₀]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ i₀ := fun h => hi₀ (h ▸ hj)
    rw [dif_neg hne]

private def liftLocalDeRham {c : ℕ} (t : Fin (c + 1) → A) (p : ℕ)
    (y : (i : Fin (c + 1)) → deRhamModule K (LocSub A t (Finset.univ.erase i)) p) :
    algCechDeRhamObj K t p c := fun α =>
  let hk := exists_finSuccAboveEmb_eq α
  let k := hk.choose
  have hsub : Finset.univ.erase k ⊆ ordFinset α := by
    rw [hk.choose_spec, ordFinset_finSuccAboveEmb]
  deRhamMap (locSubMapK (K := K) t hsub) p ((-1 : ℤ) ^ k.1 • y k)

private lemma algCechDeRhamTopEval_dV_liftLocalDeRham {c : ℕ} (t : Fin (c + 1) → A) (p : ℕ)
    (y : (i : Fin (c + 1)) → deRhamModule K (LocSub A t (Finset.univ.erase i)) p) :
    algCechDeRhamTopEval (K := K) t p (algCechDeRhamDV (K := K) t p c (liftLocalDeRham (K := K) t p y)) =
      ∑ k : Fin (c + 1),
        deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase k))) p (y k) := by
  let g := liftLocalDeRham (K := K) t p y
  change deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
      (∑ k : Fin (c + 1), (-1 : ℤ) ^ k.1 •
        deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k (ordRefl (c + 1)))) p
          (g (ordFace k (ordRefl (c + 1))))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hface_k : ordFace k (ordRefl (c + 1)) = finSuccAboveEmb k := by ext j; rfl
  rw [map_zsmul]
  have hrew_k : deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
        (deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k (ordRefl (c + 1)))) p
          (g (ordFace k (ordRefl (c + 1))))) =
      deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (ordFinset (finSuccAboveEmb k)))) p
        (g (finSuccAboveEmb k)) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, locSubMapK_comp]
    exact deRhamMap_ordFace_congr (K := K) t g hface_k _ _
  rw [hrew_k]
  dsimp only [g, liftLocalDeRham]
  have hk_eq : (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose = k := by
    have hspec := (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose_spec
    have hfin := congrArg ordFinset hspec
    rw [ordFinset_finSuccAboveEmb, ordFinset_finSuccAboveEmb] at hfin
    by_contra hne
    have hmem_l : k ∈ Finset.univ.erase (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ k⟩
    rw [← hfin] at hmem_l
    exact (Finset.mem_erase.mp hmem_l).1 rfl
  have hmap_k :
      deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (ordFinset (finSuccAboveEmb k)))) p
        (deRhamMap (locSubMapK (K := K) t
            (show Finset.univ.erase (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose ⊆
                ordFinset (finSuccAboveEmb k) by
                  intro x hx
                  rw [(exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose_spec, ordFinset_finSuccAboveEmb]
                  exact Finset.mem_erase.mpr (Finset.mem_erase.mp hx))) p
          ((-1 : ℤ) ^ (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose.1 •
            y (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose)) =
      deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase k))) p
        ((-1 : ℤ) ^ k.1 • y k) := by
    rw [deRhamMap_locSubMapK_comp]
    have haux : ∀ (k' : Fin (c + 1)) (hk' : k' = k) (hsub : Finset.univ.erase k' ⊆ Finset.univ),
        deRhamMap (locSubMapK (K := K) t hsub) p ((-1 : ℤ) ^ k'.1 • y k') =
        deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase k))) p
          ((-1 : ℤ) ^ k.1 • y k) := by
      intro k' hk' hsub; subst hk'; rfl
    exact haux _ hk_eq _
  rw [hmap_k, map_zsmul]
  rcases neg_one_pow_eq_or ℤ k.1 with h1 | h1
  · rw [h1, one_zsmul, one_zsmul]
  · rw [h1, neg_one_zsmul, neg_one_zsmul, neg_neg]

lemma algCechDeRhamTopEval_mem_localDeRhamSub_iff {c : ℕ} (t : Fin (c + 1) → A) (p : ℕ)
    (f : algCechDeRhamObj K t p (c + 1)) :
    algCechDeRhamTopEval (K := K) t p f ∈ localDeRhamSub K A t p ↔
      ∃ g : algCechDeRhamObj K t p c, algCechDeRhamDV (K := K) t p c g = f := by
  constructor
  · intro hmem
    have hsup : localDeRhamSub K A t p =
        (Finset.univ : Finset (Fin (c + 1))).sup (fun i =>
          LinearMap.range (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p)) := by
      simp [localDeRhamSub, Finset.sup_eq_iSup]
    rw [hsup] at hmem
    obtain ⟨y, hy⟩ := localDeRhamSub_mem_sum (K := K) t p Finset.univ _ hmem
    refine ⟨liftLocalDeRham (K := K) t p y, ?_⟩
    funext α
    have hα := ordEmb_fin_self_eq_refl α
    subst hα
    have htop : algCechDeRhamTopEval (K := K) t p
          (algCechDeRhamDV (K := K) t p c (liftLocalDeRham (K := K) t p y)) =
        algCechDeRhamTopEval (K := K) t p f :=
      (algCechDeRhamTopEval_dV_liftLocalDeRham (K := K) t p y).trans hy.symm
    have hinv := congrArg (deRhamMap (locSubMapK (K := K) t (ordFinset_refl (c + 1)).ge) p) htop
    change deRhamMap (locSubMapK (K := K) t (ordFinset_refl (c + 1)).ge) p
        (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
          (algCechDeRhamDV (K := K) t p c (liftLocalDeRham (K := K) t p y) (ordRefl (c + 1)))) =
      deRhamMap (locSubMapK (K := K) t (ordFinset_refl (c + 1)).ge) p
        (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p (f (ordRefl (c + 1)))) at hinv
    rw [deRhamMap_locSubMapK_comp, deRhamMap_locSubMapK_self,
        deRhamMap_locSubMapK_comp, deRhamMap_locSubMapK_self] at hinv
    exact hinv
  · rintro ⟨g, rfl⟩
    change deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
        (∑ k : Fin (c + 1), (-1 : ℤ) ^ k.1 •
          deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k (ordRefl (c + 1)))) p
            (g (ordFace k (ordRefl (c + 1))))) ∈ localDeRhamSub K A t p
    rw [map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_zsmul]
    have hmem_term : deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
          (deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k (ordRefl (c + 1)))) p
            (g (ordFace k (ordRefl (c + 1))))) ∈ localDeRhamSub K A t p := by
      have hface_k : ordFace k (ordRefl (c + 1)) = finSuccAboveEmb k := by ext j; rfl
      have hfac : deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
            (deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k (ordRefl (c + 1)))) p
              (g (ordFace k (ordRefl (c + 1))))) =
          deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase k))) p
            (deRhamMap (locSubMapK (K := K) t (ordFinset_finSuccAboveEmb k).le) p (g (finSuccAboveEmb k))) := by
        rw [deRhamMap_locSubMapK_comp, deRhamMap_locSubMapK_comp]
        exact deRhamMap_ordFace_congr (K := K) t g hface_k _ _
      rw [hfac]
      exact le_iSup
        (fun j : Fin (c + 1) =>
          LinearMap.range (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase j))) p))
        k ⟨deRhamMap (locSubMapK (K := K) t (ordFinset_finSuccAboveEmb k).le) p (g (finSuccAboveEmb k)), rfl⟩
    rcases neg_one_pow_eq_or ℤ k.1 with h1 | h1
    · rw [h1, one_zsmul]; exact hmem_term
    · rw [h1, neg_one_zsmul]; exact Submodule.neg_mem _ hmem_term

/-- Construct a `totObj n` element supported at a single bidegree `(p₀, q₀)`. -/
private def singleTot {B : KBicomplex.{u, u} K} {n p₀ q₀ : ℕ} (_hpq : p₀ + q₀ = n)
    (u : B.obj p₀ q₀) : B.totObj n := fun p q _ =>
  if h1 : p = p₀ then
    if h2 : q = q₀ then h1 ▸ h2 ▸ u else 0
  else 0

private lemma singleTot_self {B : KBicomplex.{u, u} K} {n p₀ q₀ : ℕ} (hpq : p₀ + q₀ = n)
    (u : B.obj p₀ q₀) (h : PLift (p₀ + q₀ = n)) :
    singleTot hpq u p₀ q₀ h = u := by
  simp [singleTot]

private lemma singleTot_ne {B : KBicomplex.{u, u} K} {n p₀ q₀ p q : ℕ} (hpq : p₀ + q₀ = n)
    (u : B.obj p₀ q₀) (h : PLift (p + q = n)) (hne : p ≠ p₀ ∨ q ≠ q₀) :
    singleTot hpq u p q h = 0 := by
  dsimp only [singleTot]
  by_cases h1 : p = p₀
  · rw [dif_pos h1]
    have h2 : q ≠ q₀ := hne.resolve_left (not_not.mpr h1)
    rw [dif_neg h2]
  · rw [dif_neg h1]

/-- **Pure Algebraic Local de Rham Purity Theorem (`H^n(Tot(algCechDeRhamBicomplex K A t)) = 0` for `n < 2c`):**
Over a char-0 field `K`, if `t : Fin c → A` is permutably regular and `Ω¹_{A/K}` has an `A`-basis
extending `dt₀, …, dt_{c-1}`, then the total complex of `algCechDeRhamBicomplex K A t` is acyclic
in all degrees `n < 2 * c`! -/
theorem algCechDeRhamBicomplex_tot_H_subsingleton [CharZero K] {c : ℕ} {t : Fin c → A}
    (hreg : IsPermRegular A t) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    (n : ℕ) (hn : n < 2 * c) :
    Subsingleton ((algCechDeRhamBicomplex K A t).tot.H (Int.ofNat n)) := by
  let B := algCechDeRhamBicomplex K A t
  rw [KComplex.H_subsingleton_iff]
  intro x hx
  let x0 : B.totObj n := x
  have hx0_d : B.totD n x0 = 0 := hx
  cases c with
  | zero => omega
  | succ c' =>
    cases n with
    | zero =>
      have hx_zero : x0 = 0 := by
        funext p q h
        have hp : p = 0 := by have := h.down; omega
        have hq : q = 0 := by have := h.down; omega
        subst hp; subst hq
        have hd0 : B.dV 0 0 (x0 0 0 ⟨rfl⟩) = 0 := by
          have h1 : B.totD 0 x0 0 1 ⟨rfl⟩ = 0 := congrFun (congrFun (congrFun hx0_d 0) 1) ⟨rfl⟩
          rw [KBicomplex.totD_zero_succ B 0 0] at h1
          exact h1
        exact algCechDeRhamDV_exact_zero (K := K) hreg b (Nat.succ_pos c') 0 (x0 0 0 ⟨rfl⟩) hd0
      change x0 ∈ _
      rw [hx_zero]
      exact Submodule.zero_mem _
    | succ n' =>
      have hstair : ∀ (m : ℕ), m < c' + 1 →
          ∀ (z : B.totObj (n' + 1)), B.totD (n' + 1) z = 0 →
            (∀ p q (h : PLift (p + q = n' + 1)), m < q → z p q h = 0) →
            ∃ y : B.totObj n', B.totD n' y = z := by
        intro m
        induction m with
        | zero =>
          intro hm z hz hsupp
          refine ⟨0, ?_⟩
          rw [map_zero]
          symm
          funext p q h
          by_cases hq : q = 0
          · subst hq
            have hp : p = n' + 1 := by have := h.down; omega
            subst hp
            have htot : B.totD (n' + 1) z (n' + 1) 1 ⟨by omega⟩ = 0 :=
              congrFun (congrFun (congrFun hz (n' + 1)) 1) ⟨by omega⟩
            rw [KBicomplex.totD_succ_succ B (n' + 1) n' 0] at htot
            have hhigh : z n' 1 ⟨by omega⟩ = 0 := hsupp n' 1 ⟨by omega⟩ (by omega)
            rw [hhigh, map_zero, zero_add] at htot
            have hdv0 : B.dV (n' + 1) 0 (z (n' + 1) 0 ⟨by omega⟩) = 0 := by
              have h2 := congrArg (((-1 : ℤ) ^ (n' + 1)) • ·) htot
              rw [smul_zero, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
                  one_zsmul] at h2
              exact h2
            exact algCechDeRhamDV_exact_zero (K := K) hreg b (Nat.succ_pos c') (n' + 1) _ hdv0
          · exact hsupp p q h (by omega)
        | succ m' ih =>
          intro hm z hz hsupp
          by_cases hle : m' + 1 ≤ n' + 1
          · obtain ⟨p₀, hpq⟩ : ∃ p₀ : ℕ, p₀ + (m' + 1) = n' + 1 := ⟨(n' + 1) - (m' + 1), by omega⟩
            have hpq' : p₀ + m' = n' := by omega
            have hdv0 : B.dV p₀ (m' + 1) (z p₀ (m' + 1) ⟨hpq⟩) = 0 := by
              cases p₀ with
              | zero =>
                have htot : B.totD (n' + 1) z 0 (m' + 2) ⟨by omega⟩ = 0 :=
                  congrFun (congrFun (congrFun hz 0) (m' + 2)) ⟨by omega⟩
                rw [KBicomplex.totD_zero_succ B (n' + 1) (m' + 1)] at htot
                exact htot
              | succ p' =>
                have htot : B.totD (n' + 1) z (p' + 1) (m' + 2) ⟨by omega⟩ = 0 :=
                  congrFun (congrFun (congrFun hz (p' + 1)) (m' + 2)) ⟨by omega⟩
                rw [KBicomplex.totD_succ_succ B (n' + 1) p' (m' + 1)] at htot
                have hhigh : z p' (m' + 2) ⟨by omega⟩ = 0 := hsupp p' (m' + 2) ⟨by omega⟩ (by omega)
                rw [hhigh, map_zero, zero_add] at htot
                have h2 := congrArg (((-1 : ℤ) ^ (p' + 1)) • ·) htot
                rw [smul_zero, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
                    one_zsmul] at h2
                exact h2
            obtain ⟨u, hu⟩ := algCechDeRhamDV_exact_succ (K := K) hreg b p₀ m' hm
              (z p₀ (m' + 1) ⟨hpq⟩) hdv0
            let uB : B.obj p₀ m' := (-1 : ℤ) ^ p₀ • u
            let y₁ : B.totObj n' := singleTot hpq' uB
            let z' : B.totObj (n' + 1) := z - B.totD n' y₁
            have hz' : B.totD (n' + 1) z' = 0 := by
              dsimp only [z']; rw [map_sub, hz, ← LinearMap.comp_apply, B.totD_comp_totD,
                LinearMap.zero_apply, sub_zero]
            have hsupp' : ∀ p q (h : PLift (p + q = n' + 1)), m' < q → z' p q h = 0 := by
              intro p q h hq
              have hdown := h.down
              dsimp only [z']
              change z p q h - B.totD n' y₁ p q h = 0
              by_cases hqeq : q = m' + 1
              · subst hqeq
                have hpeq : p = p₀ := by omega
                subst hpeq
                cases p with
                | zero =>
                  dsimp only [y₁]
                  rw [KBicomplex.totD_zero_succ B n' m', singleTot_self]
                  have huB : B.dV 0 m' uB = z 0 (m' + 1) h := by
                    change algCechDeRhamDV (K := K) t 0 m' ((-1 : ℤ) ^ 0 • u) = z 0 (m' + 1) ⟨hpq⟩
                    rw [pow_zero, one_zsmul, hu]
                  rw [huB, sub_self]
                | succ p' =>
                  dsimp only [y₁]
                  rw [KBicomplex.totD_succ_succ B n' p' m',
                      singleTot_ne hpq' uB ⟨by omega⟩ (Or.inl (by omega)),
                      singleTot_self, map_zero, zero_add]
                  have huB : (-1 : ℤ) ^ (p' + 1) • B.dV (p' + 1) m' uB = z (p' + 1) (m' + 1) h := by
                    change (-1 : ℤ) ^ (p' + 1) • algCechDeRhamDV (K := K) t (p' + 1) m' ((-1 : ℤ) ^ (p' + 1) • u) =
                      z (p' + 1) (m' + 1) ⟨hpq⟩
                    rw [map_zsmul, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
                        one_zsmul, hu]
                  rw [huB, sub_self]
              · have hqgt : m' + 1 < q := by omega
                rw [hsupp p q h hqgt, zero_sub, neg_eq_zero]
                cases q with
                | zero => omega
                | succ q' =>
                  cases p with
                  | zero =>
                    dsimp only [y₁]
                    rw [KBicomplex.totD_zero_succ B n' q',
                        singleTot_ne hpq' uB ⟨by omega⟩ (Or.inr (by omega)), map_zero]
                  | succ p' =>
                    dsimp only [y₁]
                    rw [KBicomplex.totD_succ_succ B n' p' q',
                        singleTot_ne hpq' uB ⟨by omega⟩ (Or.inr (by omega)),
                        singleTot_ne hpq' uB ⟨by omega⟩ (Or.inr (by omega)),
                        map_zero, map_zero, smul_zero, add_zero]
            obtain ⟨y₂, hy₂⟩ := ih (by omega) z' hz' hsupp'
            exact ⟨y₁ + y₂, by rw [map_add, hy₂]; dsimp only [z']; abel⟩
          · refine ih (by omega) z hz (fun p q h hq => ?_)
            have : q ≤ n' + 1 := by have := h.down; omega
            omega
      have hex : ∃ y : B.totObj n', B.totD n' y = x0 := by
        by_cases hlt : n' + 1 < c' + 1
        · refine hstair c' (by omega) x0 hx0_d (fun p q h hq => ?_)
          have : q ≤ n' + 1 := by have := h.down; omega
          omega
        · obtain ⟨p₀, hpq⟩ : ∃ p₀ : ℕ, p₀ + (c' + 1) = n' + 1 := ⟨(n' + 1) - (c' + 1), by omega⟩
          have hp₀_lt : p₀ < c' + 1 := by omega
          let topX : algCechDeRhamObj K t p₀ (c' + 1) := x0 p₀ (c' + 1) ⟨hpq⟩
          have htop_closed : localDeRhamD (K := K) t p₀
              (Submodule.Quotient.mk (algCechDeRhamTopEval (K := K) t p₀ topX)) = 0 := by
            change Submodule.Quotient.mk (deRhamDiff K (LocFull A t) p₀
                (algCechDeRhamTopEval (K := K) t p₀ topX)) = 0
            rw [← algCechDeRhamTopEval_dH, Submodule.Quotient.mk_eq_zero,
                algCechDeRhamTopEval_mem_localDeRhamSub_iff]
            have htot : B.totD (n' + 1) x0 (p₀ + 1) (c' + 1) ⟨by omega⟩ = 0 :=
              congrFun (congrFun (congrFun hx0_d (p₀ + 1)) (c' + 1)) ⟨by omega⟩
            rw [KBicomplex.totD_succ_succ B (n' + 1) p₀ c'] at htot
            refine ⟨(-1 : ℤ) ^ p₀ • (x0 (p₀ + 1) c' ⟨by omega⟩ : algCechDeRhamObj K t (p₀ + 1) c'), ?_⟩
            change B.dV (p₀ + 1) c' ((-1 : ℤ) ^ p₀ • x0 (p₀ + 1) c' ⟨by omega⟩) =
              B.dH p₀ (c' + 1) (x0 p₀ (c' + 1) ⟨hpq⟩)
            rw [map_zsmul]
            have h1 := eq_neg_of_add_eq_zero_right htot
            rw [pow_succ, mul_neg_one, neg_smul] at h1
            exact neg_inj.mp h1
          have hsub := localDeRhamComplex_H_subsingleton (K := K) hreg b hb p₀ hp₀_lt
          rw [KComplex.H_subsingleton_iff] at hsub
          have hbd := hsub htop_closed
          cases p₀ with
          | zero =>
            obtain ⟨u0, hu0⟩ := hbd
            have hq0 : (Submodule.Quotient.mk (algCechDeRhamTopEval (K := K) t 0 topX) :
                localDeRhamObj K A t 0) = 0 := by
              have hd0 : (localDeRhamComplex K A t).dEq (sub_add_cancel (0 : ℤ) 1) u0 = 0 := rfl
              exact hu0.symm.trans hd0
            rw [Submodule.Quotient.mk_eq_zero, algCechDeRhamTopEval_mem_localDeRhamSub_iff] at hq0
            obtain ⟨u, hu⟩ := hq0
            let uB : B.obj 0 c' := u
            let y₀ : B.totObj n' := singleTot (by omega : 0 + c' = n') uB
            let x' : B.totObj (n' + 1) := x0 - B.totD n' y₀
            have hx' : B.totD (n' + 1) x' = 0 := by
              dsimp only [x']; rw [map_sub, hx0_d, ← LinearMap.comp_apply, B.totD_comp_totD,
                LinearMap.zero_apply, sub_zero]
            have hsupp' : ∀ p q (h : PLift (p + q = n' + 1)), c' < q → x' p q h = 0 := by
              intro p q h hq
              by_cases hgt : c' + 1 < q
              · funext α; exact (isEmpty_ordEmb_of_lt hgt).elim α
              · have hqeq : q = c' + 1 := by omega
                subst hqeq
                have hpeq : p = 0 := by have := h.down; omega
                subst hpeq
                dsimp only [x', y₀]
                change x0 0 (c' + 1) h - B.totD n' (singleTot (by omega : 0 + c' = n') uB) 0 (c' + 1) h = 0
                rw [KBicomplex.totD_zero_succ B n' c', singleTot_self]
                have huB : B.dV 0 c' uB = x0 0 (c' + 1) h := hu
                rw [huB, sub_self]
            obtain ⟨y₁, hy₁⟩ := hstair c' (by omega) x' hx' hsupp'
            exact ⟨y₀ + y₁, by rw [map_add, hy₁]; dsimp only [x']; abel⟩
          | succ p' =>
            have hbd' :=
              (KComplex.mem_boundaries_succ_iff (localDeRhamComplex K A t) (Int.ofNat p')
                (Submodule.Quotient.mk (algCechDeRhamTopEval (K := K) t (p' + 1) topX))).mp hbd
            obtain ⟨zbar, hzbar⟩ := hbd'
            induction zbar using Submodule.Quotient.induction_on with | H ω =>
            let z : algCechDeRhamObj K t p' (c' + 1) := fun α =>
              deRhamMap (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset α by
                rw [ordEmb_fin_self_eq_refl α, ordFinset_refl])) p' ω
            have hz_eval : algCechDeRhamTopEval (K := K) t p' z = ω := by
              change deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p'
                  (deRhamMap (locSubMapK (K := K) t _) p' ω) = ω
              rw [deRhamMap_locSubMapK_comp, deRhamMap_locSubMapK_self]
            have hrem_mem : algCechDeRhamTopEval (K := K) t (p' + 1)
                (topX - algCechDeRhamDH (K := K) t p' (c' + 1) z) ∈ localDeRhamSub K A t (p' + 1) := by
              rw [← Submodule.Quotient.mk_eq_zero, map_sub, algCechDeRhamTopEval_dH, hz_eval,
                  Submodule.Quotient.mk_sub]
              exact sub_eq_zero.mpr hzbar.symm
            obtain ⟨u, hu⟩ := (algCechDeRhamTopEval_mem_localDeRhamSub_iff t (p' + 1) _).mp hrem_mem
            let zB : B.obj p' (c' + 1) := z
            let uB : B.obj (p' + 1) c' := (-1 : ℤ) ^ (p' + 1) • u
            let y₀ : B.totObj n' :=
              singleTot (by omega : p' + (c' + 1) = n') zB +
              singleTot (by omega : (p' + 1) + c' = n') uB
            let x' : B.totObj (n' + 1) := x0 - B.totD n' y₀
            have hx' : B.totD (n' + 1) x' = 0 := by
              dsimp only [x']; rw [map_sub, hx0_d, ← LinearMap.comp_apply, B.totD_comp_totD,
                LinearMap.zero_apply, sub_zero]
            have hsupp' : ∀ p q (h : PLift (p + q = n' + 1)), c' < q → x' p q h = 0 := by
              intro p q h hq
              by_cases hgt : c' + 1 < q
              · funext α; exact (isEmpty_ordEmb_of_lt hgt).elim α
              · have hqeq : q = c' + 1 := by omega
                subst hqeq
                have hpeq : p = p' + 1 := by have := h.down; omega
                subst hpeq
                dsimp only [x', y₀]
                change x0 (p' + 1) (c' + 1) h - B.totD n' _ (p' + 1) (c' + 1) h = 0
                rw [KBicomplex.totD_succ_succ B n' p' c']
                change x0 (p' + 1) (c' + 1) h -
                  (B.dH p' (c' + 1) (singleTot _ zB p' (c' + 1) _ + singleTot _ uB p' (c' + 1) _) +
                   (-1 : ℤ) ^ (p' + 1) • B.dV (p' + 1) c' (singleTot _ zB (p' + 1) c' _ + singleTot _ uB (p' + 1) c' _)) = 0
                rw [singleTot_self, singleTot_ne _ uB _ (Or.inl (by omega)), add_zero,
                    singleTot_ne _ zB _ (Or.inr (by omega)), singleTot_self, zero_add]
                have huB : (-1 : ℤ) ^ (p' + 1) • B.dV (p' + 1) c' uB =
                    x0 (p' + 1) (c' + 1) h - B.dH p' (c' + 1) zB := by
                  rcases neg_one_pow_eq_or ℤ (p' + 1) with h1 | h1
                  · rw [h1, one_zsmul]
                    have hu' : uB = (u : B.obj (p' + 1) c') := by dsimp only [uB]; rw [h1, one_zsmul]
                    rw [hu']; exact hu
                  · rw [h1, neg_one_zsmul]
                    let u0 : B.obj (p' + 1) c' := u
                    have hu' : uB = -u0 := by dsimp only [uB, u0]; rw [h1, neg_one_zsmul]; rfl
                    rw [hu', map_neg, neg_neg]; exact hu
                rw [huB]
                abel
            obtain ⟨y₁, hy₁⟩ := hstair c' (by omega) x' hx' hsupp'
            exact ⟨y₀ + y₁, by rw [map_add, hy₁]; dsimp only [x']; abel⟩
      obtain ⟨y, hy⟩ := hex
      exact (KComplex.mem_boundaries_succ_iff B.tot (Int.ofNat n') x0).mpr ⟨y, hy⟩

end AlgPurityBicomplexProof

end HodgeComputer.CechDeRham

end

open HodgeComputer.CechDeRham

universe u v

theorem solution
    {K : Type u} [Field K] [CharZero K]
    {A : Type u} [CommRing A] [Algebra K A]
    {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    (n : ℕ) (hn : n < 2 * c) :
    Subsingleton ((algCechDeRhamBicomplex K A t).tot.H (Int.ofNat n)) :=
  HodgeComputer.CechDeRham.algCechDeRhamBicomplex_tot_H_subsingleton hreg b hb n hn
