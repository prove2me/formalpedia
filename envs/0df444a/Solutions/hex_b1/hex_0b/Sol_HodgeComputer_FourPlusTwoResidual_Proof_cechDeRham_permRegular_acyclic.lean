-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_acyclic
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:06:01.9502+00:00
-- url     : https://prove2.me/submissions/2e14aade-2a93-4660-be5d-95bca12bf2af

import Definitions.hex_ec.hex_22.Def_HodgeComputerFormal_CechDeRham_PermRegular_GrModel
import Theorems.hex_d5.hex_57.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_permRegular_grH

set_option autoImplicit false

noncomputable section

open scoped TensorProduct BigOperators

namespace HodgeComputer.CechDeRham

universe u v

section PermRegularAcyclicProof

variable {K : Type u} [Field K]
variable {A : Type u} [CommRing A] [Algebra K A]

private lemma grEig_comm_grD {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (M p : ℕ)
    (f : GrForm A t ι M p) :
    grEig (K := K) t (M + 1) (p + 1) (grD (K := K) t b M p f) =
      grD (K := K) t b M p (grEig (K := K) t M p f) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_grH.grEig_comm_grD t b M p f

private lemma grH_grD_zero_p {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (M : ℕ)
    (f : GrForm A t ι M 0) :
    grH (K := K) t b M 0 (grD (K := K) t b M 0 f) = grEig (K := K) t M 0 f :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_grH.grH_grD_zero_p t b M f

private lemma grH_grD_zero_M {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (p : ℕ)
    (f : GrForm A t ι 0 p) :
    grH (K := K) t b 0 p (grD (K := K) t b 0 p f) = grEig (K := K) t 0 p f :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_grH.grH_grD_zero_M t b p f

private lemma grH_grD_add_grD_grH {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (M p : ℕ)
    (f : GrForm A t ι (M + 1) (p + 1)) :
    grH (K := K) t b (M + 1) (p + 1) (grD (K := K) t b (M + 1) (p + 1) f) +
      grD (K := K) t b M p (grH (K := K) t b M p f) =
    grEig (K := K) t (M + 1) (p + 1) f :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_grH.grH_grD_add_grD_grH t b M p f

def filtProj {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    {N : ℤ} {p M : ℕ} (hM : N + p = Int.ofNat M) :
    filtK t b N p →ₗ[K] GrForm A t ι M p where
  toFun x α := by
    classical
    exact
      { toFun := fun s =>
          coordProj hreg M ⟨localDeRhamEquiv t b p x.1 s, hM ▸ x.2 s⟩ α
        support := (localDeRhamEquiv t b p x.1).support.filter fun s =>
          coordProj hreg M ⟨localDeRhamEquiv t b p x.1 s, hM ▸ x.2 s⟩ α ≠ 0
        mem_support_toFun := fun s => by
          simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq, and_iff_right_iff_imp]
          intro hne h0
          apply hne
          have heq : (⟨localDeRhamEquiv t b p x.1 s, hM ▸ x.2 s⟩ : poleFilt A t (Int.ofNat M)) = 0 :=
            Subtype.ext h0
          rw [heq, map_zero]; rfl }
  map_add' x y := by
    funext α; ext s
    change coordProj hreg M ⟨localDeRhamEquiv t b p (x + y).1 s, _⟩ α =
      coordProj hreg M ⟨localDeRhamEquiv t b p x.1 s, _⟩ α +
      coordProj hreg M ⟨localDeRhamEquiv t b p y.1 s, _⟩ α
    have heq : (⟨localDeRhamEquiv t b p (x + y).1 s, hM ▸ (x + y).2 s⟩ : poleFilt A t (Int.ofNat M)) =
        ⟨localDeRhamEquiv t b p x.1 s, hM ▸ x.2 s⟩ + ⟨localDeRhamEquiv t b p y.1 s, hM ▸ y.2 s⟩ :=
      Subtype.ext (by dsimp only; rw [Submodule.coe_add, map_add, Finsupp.add_apply]; rfl)
    rw [heq, map_add]; rfl
  map_smul' k x := by
    funext α; ext s
    change coordProj hreg M ⟨localDeRhamEquiv t b p (k • x).1 s, _⟩ α =
      k • coordProj hreg M ⟨localDeRhamEquiv t b p x.1 s, _⟩ α
    have heq : (⟨localDeRhamEquiv t b p (k • x).1 s, hM ▸ (k • x).2 s⟩ : poleFilt A t (Int.ofNat M)) =
        algebraMap K A k • ⟨localDeRhamEquiv t b p x.1 s, hM ▸ x.2 s⟩ :=
      Subtype.ext (by dsimp only; rw [SetLike.val_smul, map_smul, Finsupp.smul_apply, algebraMap_smul]; rfl)
    rw [heq, map_smul, Pi.smul_apply, algebraMap_smul]

lemma filtProj_apply {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    {N : ℤ} {p M : ℕ} (hM : N + p = Int.ofNat M) (x : filtK t b N p)
    (α : MultiIdx c M) (s : Set.powersetCard (Fin c ⊕ ι) p) :
    filtProj hreg b hM x α s = coordProj hreg M ⟨localDeRhamEquiv t b p x.1 s, hM ▸ x.2 s⟩ α := by
  classical
  rfl

lemma filtProj_eq_zero_iff {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    {N : ℤ} {p M : ℕ} (hM : N + p = Int.ofNat M) (x : filtK t b N p) :
    filtProj hreg b hM x = 0 ↔ x.1 ∈ filtK t b (N - 1) p := by
  have hM' : N - 1 + p = Int.ofNat M - 1 := by omega
  constructor
  · intro h0 s
    rw [hM']
    apply (coordProj_eq_zero_iff hreg M ⟨localDeRhamEquiv t b p x.1 s, hM ▸ x.2 s⟩).mp
    funext α
    exact Finsupp.ext_iff.mp (congrFun h0 α) s
  · intro hx
    funext α; ext s
    have h0 := (coordProj_eq_zero_iff hreg M ⟨localDeRhamEquiv t b p x.1 s, hM ▸ x.2 s⟩).mpr
      (hM' ▸ hx s)
    exact congrFun h0 α

lemma filtProj_surjective {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    {N : ℤ} {p M : ℕ} (hM : N + p = Int.ofNat M) :
    Function.Surjective (filtProj hreg b hM) := by
  classical
  let _ : Fintype (MultiIdx c M) := Fintype.ofFinite (MultiIdx c M)
  intro g
  let S : Finset (Set.powersetCard (Fin c ⊕ ι) p) :=
    Finset.univ.biUnion fun α : MultiIdx c M => (g α).support
  have hlift : ∀ s : Set.powersetCard (Fin c ⊕ ι) p,
      ∃ z : poleFilt A t (Int.ofNat M), coordProj hreg M z = fun α => g α s :=
    fun s => coordProj_surjective hreg M (fun α => g α s)
  choose zfun hzfun using hlift
  let f : Set.powersetCard (Fin c ⊕ ι) p →₀ localCohomMod A t :=
    Finsupp.onFinset S (fun s => if s ∈ S then (zfun s).1 else 0) (fun s hs => by
      by_contra hnot; exact hs (if_neg hnot))
  let x : localDeRhamObj K A t p := (localDeRhamEquiv t b p).symm f
  have hx : x ∈ filtK t b N p := fun s => by
    rw [hM, LinearEquiv.apply_symm_apply]
    change (if s ∈ S then (zfun s).1 else 0) ∈ poleFilt A t (Int.ofNat M)
    by_cases hs : s ∈ S
    · rw [if_pos hs]; exact (zfun s).2
    · rw [if_neg hs]; exact Submodule.zero_mem _
  refine ⟨⟨x, hx⟩, ?_⟩
  funext α; ext s
  change coordProj hreg M ⟨localDeRhamEquiv t b p x s, _⟩ α = g α s
  by_cases hs : s ∈ S
  · have heq : (⟨localDeRhamEquiv t b p x s, hM ▸ hx s⟩ : poleFilt A t (Int.ofNat M)) = zfun s :=
      Subtype.ext (by dsimp only; rw [LinearEquiv.apply_symm_apply]; change (if s ∈ S then (zfun s).1 else 0) = _; rw [if_pos hs])
    rw [heq, hzfun s]
  · have hg0 : g α s = 0 := by
      by_contra hne
      exact hs (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α, Finsupp.mem_support_iff.mpr hne⟩)
    have heq : (⟨localDeRhamEquiv t b p x s, hM ▸ hx s⟩ : poleFilt A t (Int.ofNat M)) = 0 :=
      Subtype.ext (by dsimp only; rw [LinearEquiv.apply_symm_apply]; change (if s ∈ S then (zfun s).1 else 0) = 0; rw [if_neg hs])
    rw [heq, map_zero, hg0]; rfl

/-- Helper: `mk (mkFrac t a α • locDeRhamBasis s) ∈ filtK t b N p` when `multiDeg α ≤ M` (`N + p = M`). -/
lemma mkFrac_smul_locBasis_mem_filtK {c : ℕ} (t : Fin c → A)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    {N : ℤ} {p M : ℕ} (hM : N + p = Int.ofNat M)
    (a : A) (α : Fin c → ℕ) (hα : multiDeg α ≤ M) (s : Set.powersetCard (Fin c ⊕ ι) p) :
    (Submodule.Quotient.mk (mkFrac t a α • locDeRhamBasis t b Finset.univ p s) :
        localDeRhamObj K A t p) ∈ filtK t b N p := by
  intro s'
  rw [hM, localDeRhamEquiv_mk_smul_basis]
  by_cases h : s = s'
  · subst h; simp only [Finsupp.single_eq_same]; exact mkMod_mem_poleFilt t a α hα
  · simp [h]

/-- Induction principle on `filtK t b N p`: generated under `0` and `+` by
`⟨mk (mkFrac t a α • locDeRhamBasis s), _⟩` with `multiDeg α ≤ M` (when `N + p = M`). -/
private lemma filtK_induction {c : ℕ} (t : Fin c → A)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    {N : ℤ} {p M : ℕ} (hM : N + p = Int.ofNat M)
    (P : filtK t b N p → Prop)
    (h0 : P 0)
    (hadd : ∀ x y : filtK t b N p, P x → P y → P (x + y))
    (hgen : ∀ (a : A) (α : Fin c → ℕ) (hα : multiDeg α ≤ M) (s : Set.powersetCard (Fin c ⊕ ι) p),
      P ⟨Submodule.Quotient.mk (mkFrac t a α • locDeRhamBasis t b Finset.univ p s),
        mkFrac_smul_locBasis_mem_filtK t b hM a α hα s⟩)
    (x : filtK t b N p) : P x := by
  have hsingle_mem : ∀ (s : Set.powersetCard (Fin c ⊕ ι) p) (z : localCohomMod A t),
      z ∈ poleFilt A t (Int.ofNat M) →
      (localDeRhamEquiv t b p).symm (Finsupp.single s z) ∈ filtK t b N p := by
    intro s z hz s'
    rw [hM, LinearEquiv.apply_symm_apply]
    by_cases h : s = s'
    · subst h; simpa using hz
    · simp [h]
  have hsingle : ∀ (s : Set.powersetCard (Fin c ⊕ ι) p) (z : localCohomMod A t)
      (hz : z ∈ poleFilt A t (Int.ofNat M)) (r : A),
      P ⟨(localDeRhamEquiv t b p).symm (Finsupp.single s (r • z)),
        hsingle_mem s (r • z) (Submodule.smul_mem _ r hz)⟩ := by
    intro s z hz
    refine Submodule.span_induction (p := fun z hz => ∀ r : A,
      P ⟨(localDeRhamEquiv t b p).symm (Finsupp.single s (r • z)),
        hsingle_mem s (r • z) (Submodule.smul_mem _ r hz)⟩) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, α, hα, rfl⟩ r
      have heq : (⟨(localDeRhamEquiv t b p).symm (Finsupp.single s (r • mkMod t a α)),
            hsingle_mem s _ (Submodule.smul_mem _ r (mkMod_mem_poleFilt t a α hα))⟩ : filtK t b N p) =
          ⟨Submodule.Quotient.mk (mkFrac t (r * a) α • locDeRhamBasis t b Finset.univ p s),
            mkFrac_smul_locBasis_mem_filtK t b hM (r * a) α hα s⟩ := by
        apply Subtype.ext
        apply (localDeRhamEquiv t b p).injective
        rw [LinearEquiv.apply_symm_apply, localDeRhamEquiv_mk_smul_basis, mkMod_smul]
        rfl
      rw [heq]
      exact hgen (r * a) α hα s
    · intro r
      have heq : (⟨(localDeRhamEquiv t b p).symm (Finsupp.single s (r • (0 : localCohomMod A t))),
            hsingle_mem s _ (Submodule.smul_mem _ r (Submodule.zero_mem _))⟩ : filtK t b N p) = 0 :=
        Subtype.ext (by dsimp only; rw [smul_zero, Finsupp.single_zero, map_zero]; rfl)
      rw [heq]; exact h0
    · intro u v hu hv hPu hPv r
      have heq : (⟨(localDeRhamEquiv t b p).symm (Finsupp.single s (r • (u + v))),
            hsingle_mem s _ (Submodule.smul_mem _ r (Submodule.add_mem _ hu hv))⟩ : filtK t b N p) =
          ⟨(localDeRhamEquiv t b p).symm (Finsupp.single s (r • u)),
            hsingle_mem s _ (Submodule.smul_mem _ r hu)⟩ +
          ⟨(localDeRhamEquiv t b p).symm (Finsupp.single s (r • v)),
            hsingle_mem s _ (Submodule.smul_mem _ r hv)⟩ :=
        Subtype.ext (by dsimp only; rw [smul_add, Finsupp.single_add, map_add]; rfl)
      rw [heq]
      exact hadd _ _ (hPu r) (hPv r)
    · intro a u hu hPu r
      have heq : (⟨(localDeRhamEquiv t b p).symm (Finsupp.single s (r • (a • u))),
            hsingle_mem s _ (Submodule.smul_mem _ r (Submodule.smul_mem _ a hu))⟩ : filtK t b N p) =
          ⟨(localDeRhamEquiv t b p).symm (Finsupp.single s ((r * a) • u)),
            hsingle_mem s _ (Submodule.smul_mem _ (r * a) hu)⟩ :=
        Subtype.ext (by dsimp only; rw [smul_smul])
      rw [heq]
      exact hPu (r * a)
  have hx_eq : x = ∑ s ∈ (localDeRhamEquiv t b p x.1).support,
      (⟨(localDeRhamEquiv t b p).symm (Finsupp.single s (localDeRhamEquiv t b p x.1 s)),
        hsingle_mem s _ (hM ▸ x.2 s)⟩ : filtK t b N p) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_lhs => rw [← (localDeRhamEquiv t b p).symm_apply_apply x.1,
        ← Finsupp.sum_single (localDeRhamEquiv t b p x.1), Finsupp.sum, map_sum]
  rw [hx_eq]
  have hfin : ∀ (S : Finset (Set.powersetCard (Fin c ⊕ ι) p)),
      P (∑ s ∈ S, (⟨(localDeRhamEquiv t b p).symm (Finsupp.single s (localDeRhamEquiv t b p x.1 s)),
        hsingle_mem s _ (hM ▸ x.2 s)⟩ : filtK t b N p)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using h0
    | insert s S' hs ih =>
      rw [Finset.sum_insert hs]
      refine hadd _ _ ?_ ih
      have h1 := hsingle s (localDeRhamEquiv t b p x.1 s) (hM ▸ x.2 s) 1
      have heq : (⟨(localDeRhamEquiv t b p).symm (Finsupp.single s ((1 : A) • localDeRhamEquiv t b p x.1 s)),
            hsingle_mem s _ (Submodule.smul_mem _ 1 (hM ▸ x.2 s))⟩ : filtK t b N p) =
          ⟨(localDeRhamEquiv t b p).symm (Finsupp.single s (localDeRhamEquiv t b p x.1 s)),
            hsingle_mem s _ (hM ▸ x.2 s)⟩ :=
        Subtype.ext (congrArg (fun u => (localDeRhamEquiv t b p).symm (Finsupp.single s u)) (one_smul A _))
      exact heq ▸ h1
  exact hfin _

/-- `localDeRhamD` preserves the pole filtration `filtK t b N`. -/
lemma localDeRhamD_mem_filtK {c : ℕ} (t : Fin c → A)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    (N : ℤ) (p : ℕ) (x : localDeRhamObj K A t p) (hx : x ∈ filtK t b N p) :
    localDeRhamD (K := K) t p x ∈ filtK t b N (p + 1) := by
  by_cases hneg : N + p < 0
  · have hx0 : x = 0 := by rw [filtK_bot_of_lt t b hneg] at hx; exact hx
    rw [hx0, map_zero]; exact Submodule.zero_mem _
  · push Not at hneg
    let M : ℕ := (N + p).toNat
    have hM : N + p = Int.ofNat M := by
      dsimp only [M]; change N + (p : ℤ) = ((N + p).toNat : ℤ); omega
    refine filtK_induction t b hM (fun y => localDeRhamD (K := K) t p y.1 ∈ filtK t b N (p + 1))
      (by change localDeRhamD (K := K) t p 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _)
      (fun u v hu hv => by change localDeRhamD (K := K) t p (u.1 + v.1) ∈ _; rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun a α hα s => ?_) ⟨x, hx⟩
    change localDeRhamD (K := K) t p
        (Submodule.Quotient.mk (mkFrac t a α • locDeRhamBasis t b Finset.univ p s)) ∈ filtK t b N (p + 1)
    have hmod := deRhamDiff_smul_locBasis_mod (K := K) t b hb p a α s
    have hmod' : localDeRhamD (K := K) t p
          (Submodule.Quotient.mk (mkFrac t a α • locDeRhamBasis t b Finset.univ p s)) -
        (- ∑ i : Fin c, ((α i + 1 : ℕ) : K) •
            Submodule.Quotient.mk
              (mkFrac t a (Function.update α i (α i + 1)) •
                deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (p + 1)
                  (extWedge (b (Sum.inl i)) p (b.exteriorPower p s)))) ∈
        filtK t b N (p + 1) :=
      filtK_mono t b (by change (multiDeg α : ℤ) - ((p : ℤ) + 1) ≤ N; change N + (p : ℤ) = (M : ℤ) at hM; omega)
        (p + 1) hmod
    have hmain : (- ∑ i : Fin c, ((α i + 1 : ℕ) : K) •
            Submodule.Quotient.mk
              (mkFrac t a (Function.update α i (α i + 1)) •
                deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (p + 1)
                  (extWedge (b (Sum.inl i)) p (b.exteriorPower p s))) : localDeRhamObj K A t (p + 1)) ∈
        filtK t b N (p + 1) := by
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ fun s' => ?_)
      rw [localDeRhamEquiv_mk, map_smul, Finsupp.smul_apply,
          locDeRhamBasis_repr_deRhamMap_base, smul_eq_mul, mul_comm, ← Algebra.smul_def, mkFrac_smul]
      have hM1 : N + ((p + 1 : ℕ) : ℤ) = Int.ofNat (M + 1) := by
        change N + (p : ℤ) = (M : ℤ) at hM
        change N + ((p + 1 : ℕ) : ℤ) = ((M + 1 : ℕ) : ℤ); omega
      rw [hM1]
      refine mkMod_mem_poleFilt t _ _ ?_
      have hdeg : multiDeg (Function.update α i (α i + 1)) = multiDeg α + 1 := by
        unfold multiDeg
        rw [← Finset.add_sum_erase Finset.univ (Function.update α i (α i + 1)) (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i), Function.update_self]
        have hs : ∑ j ∈ Finset.univ.erase i, Function.update α i (α i + 1) j =
            ∑ j ∈ Finset.univ.erase i, α j :=
          Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [hs]; omega
      omega
    have heq := Submodule.add_mem _ hmod' hmain
    simpa [sub_add_cancel] using heq

private lemma filtProj_mkFrac_smul_locBasis {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    {N : ℤ} {p M : ℕ} (hM : N + p = Int.ofNat M)
    (a : A) (α : Fin c → ℕ) (hαM : multiDeg α = M) (s : Set.powersetCard (Fin c ⊕ ι) p) :
    filtProj hreg b hM
        ⟨Submodule.Quotient.mk (mkFrac t a α • locDeRhamBasis t b Finset.univ p s),
          mkFrac_smul_locBasis_mem_filtK t b hM a α (le_of_eq hαM) s⟩ =
      fun γ => if γ = (⟨α, hαM⟩ : MultiIdx c M) then Finsupp.single s (Submodule.Quotient.mk a) else 0 := by
  let α₀ : MultiIdx c M := ⟨α, hαM⟩
  have hα : multiDeg α ≤ M := le_of_eq hαM
  funext γ; ext s'
  rw [filtProj_apply]
  by_cases hs' : s = s'
  · subst hs'
    have hcoord_eq : (⟨localDeRhamEquiv t b p
          (Submodule.Quotient.mk (mkFrac t a α • locDeRhamBasis t b Finset.univ p s)) s,
          hM ▸ mkFrac_smul_locBasis_mem_filtK t b hM a α hα s s⟩ : poleFilt A t (Int.ofNat M)) =
        ⟨mkMod t a α, mkMod_mem_poleFilt t a α hα⟩ :=
      Subtype.ext (by dsimp only; rw [localDeRhamEquiv_mk_smul_basis, Finsupp.single_eq_same]; rfl)
    rw [hcoord_eq]
    by_cases hγ : γ = α₀
    · subst hγ
      rw [if_pos rfl, Finsupp.single_eq_same]
      exact coordProj_mkMod_self hreg M a α₀
    · rw [if_neg hγ, Finsupp.zero_apply]
      exact coordProj_mkMod_ne hreg M a α hα γ (fun h => hγ (Subtype.ext h.symm))
  · have hcoord_eq : (⟨localDeRhamEquiv t b p
          (Submodule.Quotient.mk (mkFrac t a α • locDeRhamBasis t b Finset.univ p s)) s',
          hM ▸ mkFrac_smul_locBasis_mem_filtK t b hM a α hα s s'⟩ : poleFilt A t (Int.ofNat M)) = 0 :=
      Subtype.ext (by dsimp only; rw [localDeRhamEquiv_mk_smul_basis]; simp [hs'])
    rw [hcoord_eq, map_zero]
    by_cases hγ : γ = α₀
    · rw [if_pos hγ]; simp [hs']
    · rw [if_neg hγ]; rfl

private lemma filtProj_localDeRhamD_top_term {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    {N : ℤ} {p M : ℕ} (hM1 : N + (p + 1 : ℕ) = Int.ofNat (M + 1))
    (a : A) (α : Fin c → ℕ) (hαM : multiDeg α = M) (s : Set.powersetCard (Fin c ⊕ ι) p)
    (i : Fin c) (β : MultiIdx c (M + 1)) (s' : Set.powersetCard (Fin c ⊕ ι) (p + 1))
    (hterm : (Submodule.Quotient.mk (mkFrac t a (Function.update α i (α i + 1)) •
        deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (p + 1)
          (extWedge (b (Sum.inl i)) p (b.exteriorPower p s))) : localDeRhamObj K A t (p + 1)) ∈
        filtK t b N (p + 1)) :
    (filtProj hreg b hM1 (((α i + 1 : ℕ) : K) • ⟨_, hterm⟩) β) s' =
      (if h : 0 < β.1 i then
        ((β.1 i : ℕ) : K) •
          mapGr b (Q := A ⧸ seqIdeal t) (extWedge (b (Sum.inl i)) p)
            (if decIdx i β h = ⟨α, hαM⟩ then Finsupp.single s (Submodule.Quotient.mk a) else 0)
      else 0) s' := by
  let α₀ : MultiIdx c M := ⟨α, hαM⟩
  rw [LinearMap.map_smul, Pi.smul_apply, Finsupp.smul_apply, filtProj_apply]
  let η : deRhamModule K A (p + 1) := extWedge (b (Sum.inl i)) p (b.exteriorPower p s)
  let coeff : A := (b.exteriorPower (p + 1)).repr η s'
  have hval_coord : localDeRhamEquiv t b (p + 1)
        (Submodule.Quotient.mk (mkFrac t a (Function.update α i (α i + 1)) •
          deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (p + 1) η)) s' =
      mkMod t (coeff * a) (incIdx i α₀).1 := by
    rw [localDeRhamEquiv_mk, map_smul, Finsupp.smul_apply,
        locDeRhamBasis_repr_deRhamMap_base, smul_eq_mul, mul_comm, ← Algebra.smul_def, mkFrac_smul]
    rfl
  have heq_sub : (⟨localDeRhamEquiv t b (p + 1)
        (Submodule.Quotient.mk (mkFrac t a (Function.update α i (α i + 1)) •
          deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (p + 1) η)) s',
        hM1 ▸ hterm s'⟩ : poleFilt A t (Int.ofNat (M + 1))) =
    ⟨mkMod t (coeff * a) (incIdx i α₀).1,
      mkMod_mem_poleFilt t (coeff * a) (incIdx i α₀).1 (le_of_eq (incIdx i α₀).2)⟩ :=
    Subtype.ext hval_coord
  by_cases hβeq : β = incIdx i α₀
  · subst hβeq
    have hpos : 0 < (incIdx i α₀).1 i := by simp [incIdx]
    rw [dif_pos hpos, decIdx_incIdx_self, if_pos rfl, Finsupp.smul_apply, mapGr_single,
        Finsupp.mapRange_apply]
    have hval : (incIdx i α₀).1 i = α i + 1 := by simp [incIdx, α₀]
    rw [hval]
    congr 1
    rw [congrArg (fun z => coordProj hreg (M + 1) z (incIdx i α₀)) heq_sub, coordProj_mkMod_self]
    rfl
  · have hLHS0 : coordProj hreg (M + 1)
        ⟨localDeRhamEquiv t b (p + 1) _ s', hM1 ▸ hterm s'⟩ β = 0 := by
      rw [congrArg (fun z => coordProj hreg (M + 1) z β) heq_sub]
      exact coordProj_mkMod_ne hreg (M + 1) (coeff * a) (incIdx i α₀).1 (le_of_eq (incIdx i α₀).2) β
        (fun h => hβeq (Subtype.ext h.symm))
    rw [hLHS0, smul_zero]
    by_cases hpos : 0 < β.1 i
    · rw [dif_pos hpos]
      have hne_dec : decIdx i β hpos ≠ α₀ := fun h => hβeq (by rw [← h, incIdx_decIdx_self])
      rw [if_neg hne_dec, map_zero, smul_zero, Finsupp.zero_apply]
    · rw [dif_neg hpos, Finsupp.zero_apply]

/-- Top-degree generator case of `filtProj_localDeRhamD` (`multiDeg α = M`). -/
private lemma filtProj_localDeRhamD_top {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    {N : ℤ} {p M : ℕ} (hM : N + p = Int.ofNat M)
    (hM1 : N + (p + 1 : ℕ) = Int.ofNat (M + 1))
    (a : A) (α : Fin c → ℕ) (hαM : multiDeg α = M) (s : Set.powersetCard (Fin c ⊕ ι) p) :
    let y : filtK t b N p :=
      ⟨Submodule.Quotient.mk (mkFrac t a α • locDeRhamBasis t b Finset.univ p s),
        mkFrac_smul_locBasis_mem_filtK t b hM a α (le_of_eq hαM) s⟩
    filtProj hreg b hM1 ⟨localDeRhamD (K := K) t p y.1, localDeRhamD_mem_filtK t b hb N p y.1 y.2⟩ =
      - grD (K := K) t b M p (filtProj hreg b hM y) := by
  intro y
  let α₀ : MultiIdx c M := ⟨α, hαM⟩
  let termEl : Fin c → localDeRhamObj K A t (p + 1) := fun i =>
    Submodule.Quotient.mk (mkFrac t a (Function.update α i (α i + 1)) •
      deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (p + 1)
        (extWedge (b (Sum.inl i)) p (b.exteriorPower p s)))
  let mainEl : localDeRhamObj K A t (p + 1) :=
    - ∑ i : Fin c, ((α i + 1 : ℕ) : K) • termEl i
  have hdiff_low : localDeRhamD (K := K) t p y.1 - mainEl ∈ filtK t b (N - 1) (p + 1) := by
    have hmod := deRhamDiff_smul_locBasis_mod (K := K) t b hb p a α s
    have heq_idx : Int.ofNat (multiDeg α) - ((p : ℤ) + 1) = N - 1 := by
      change N + (p : ℤ) = (M : ℤ) at hM
      change (multiDeg α : ℤ) - ((p : ℤ) + 1) = N - 1; omega
    exact heq_idx ▸ hmod
  have hmain_mem : mainEl ∈ filtK t b N (p + 1) := by
    have h1 := Submodule.sub_mem _ (localDeRhamD_mem_filtK t b hb N p y.1 y.2)
      (filtK_mono t b (by omega : N - 1 ≤ N) (p + 1) hdiff_low)
    simpa [sub_sub_cancel] using h1
  have hproj_eq : filtProj hreg b hM1
      ⟨localDeRhamD (K := K) t p y.1, localDeRhamD_mem_filtK t b hb N p y.1 y.2⟩ =
      filtProj hreg b hM1 ⟨mainEl, hmain_mem⟩ := by
    apply eq_of_sub_eq_zero
    rw [← LinearMap.map_sub]
    exact (filtProj_eq_zero_iff hreg b hM1 _).mpr hdiff_low
  rw [hproj_eq, filtProj_mkFrac_smul_locBasis hreg b hM a α hαM s]
  funext β; ext s'
  have hterm_mem : ∀ i : Fin c, termEl i ∈ filtK t b N (p + 1) := by
    intro i s''
    rw [hM1]
    dsimp only [termEl]
    rw [localDeRhamEquiv_mk, map_smul, Finsupp.smul_apply,
        locDeRhamBasis_repr_deRhamMap_base, smul_eq_mul, mul_comm, ← Algebra.smul_def, mkFrac_smul]
    exact mkMod_mem_poleFilt t _ _ (le_of_eq (incIdx i α₀).2)
  have hmain_sub : (⟨mainEl, hmain_mem⟩ : filtK t b N (p + 1)) =
      - ∑ i : Fin c, ((α i + 1 : ℕ) : K) • ⟨termEl i, hterm_mem i⟩ := by
    apply Subtype.ext; simp [mainEl]
  rw [hmain_sub, LinearMap.map_neg, map_sum, Pi.neg_apply, Pi.neg_apply, Finsupp.neg_apply, Finsupp.neg_apply]
  congr 1
  rw [Finset.sum_apply, finsupp_finset_sum_apply]
  change (∑ i : Fin c, (filtProj hreg b hM1 (((α i + 1 : ℕ) : K) • ⟨termEl i, hterm_mem i⟩) β) s') =
    (∑ i : Fin c, if h : 0 < β.1 i then
      ((β.1 i : ℕ) : K) •
        mapGr b (Q := A ⧸ seqIdeal t) (extWedge (b (Sum.inl i)) p)
          (if decIdx i β h = α₀ then Finsupp.single s (Submodule.Quotient.mk a) else 0)
    else 0) s'
  rw [finsupp_finset_sum_apply]
  exact Finset.sum_congr rfl fun i _ =>
    filtProj_localDeRhamD_top_term hreg b hM1 a α hαM s i β s' (hterm_mem i)

private def filtLocalDeRhamD {c : ℕ} (t : Fin c → A)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    (N : ℤ) (p : ℕ) : filtK t b N p →ₗ[K] filtK t b N (p + 1) where
  toFun x := ⟨localDeRhamD (K := K) t p x.1, localDeRhamD_mem_filtK t b hb N p x.1 x.2⟩
  map_add' x y := Subtype.ext (LinearMap.map_add (localDeRhamD (K := K) t p) x.1 y.1)
  map_smul' k x := Subtype.ext (LinearMap.map_smul (localDeRhamD (K := K) t p) k x.1)

private lemma linearMap_eq_zero_add {K M N : Type*} [Semiring K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f g : M →ₗ[K] N) :
    f 0 = g 0 ∧ (∀ u v, f u = g u → f v = g v → f (u + v) = g (u + v)) :=
  ⟨by rw [map_zero, map_zero], fun u v hu hv => by rw [map_add, map_add, hu, hv]⟩

/-- `filtProj` intertwines `localDeRhamD` with `- grD`! -/
lemma filtProj_localDeRhamD {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    {N : ℤ} {p M : ℕ} (hM : N + p = Int.ofNat M)
    (hM1 : N + (p + 1 : ℕ) = Int.ofNat (M + 1))
    (x : filtK t b N p) :
    filtProj hreg b hM1 ⟨localDeRhamD (K := K) t p x.1, localDeRhamD_mem_filtK t b hb N p x.1 x.2⟩ =
      - grD (K := K) t b M p (filtProj hreg b hM x) := by
  let lhsMap : filtK t b N p →ₗ[K] GrForm A t ι (M + 1) (p + 1) :=
    (filtProj hreg b hM1).comp (filtLocalDeRhamD t b hb N p)
  let rhsMap : filtK t b N p →ₗ[K] GrForm A t ι (M + 1) (p + 1) :=
    -((grD (K := K) t b M p).comp (filtProj hreg b hM))
  change lhsMap x = rhsMap x
  have hlin := linearMap_eq_zero_add lhsMap rhsMap
  refine filtK_induction t b hM (fun y => lhsMap y = rhsMap y) hlin.1 hlin.2 (fun a α hα s => ?_) x
  dsimp only [lhsMap, rhsMap, LinearMap.comp_apply, LinearMap.neg_apply, filtLocalDeRhamD, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hlt : multiDeg α < M
  · let y : filtK t b N p :=
      ⟨Submodule.Quotient.mk (mkFrac t a α • locDeRhamBasis t b Finset.univ p s),
        mkFrac_smul_locBasis_mem_filtK t b hM a α hα s⟩
    have hy_low : y.1 ∈ filtK t b (N - 1) p := by
      have hM' : N - 1 + p = Int.ofNat (M - 1) := by
        change N + (p : ℤ) = (M : ℤ) at hM
        change N - 1 + (p : ℤ) = ((M - 1 : ℕ) : ℤ); omega
      exact mkFrac_smul_locBasis_mem_filtK t b hM' a α (by omega) s
    have hproj_y : filtProj hreg b hM y = 0 := (filtProj_eq_zero_iff hreg b hM y).mpr hy_low
    have hdy_low : localDeRhamD (K := K) t p y.1 ∈ filtK t b (N - 1) (p + 1) :=
      localDeRhamD_mem_filtK t b hb (N - 1) p y.1 hy_low
    have hproj_dy : filtProj hreg b hM1
        ⟨localDeRhamD (K := K) t p y.1, localDeRhamD_mem_filtK t b hb N p y.1 y.2⟩ = 0 :=
      (filtProj_eq_zero_iff hreg b hM1 _).mpr hdy_low
    rw [hproj_dy, hproj_y, LinearMap.map_zero, neg_zero]
  · exact filtProj_localDeRhamD_top hreg b hb hM hM1 a α (by omega) s

private lemma map_sub_comp_eq_zero {K M N P : Type*} [Semiring K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    (f : M →ₗ[K] N) (g : N →ₗ[K] P) (hfg : g.comp f = 0) {y : N} (hy : g y = 0) (z : M) :
    g (y - f z) = 0 := by
  rw [map_sub, hy, ← LinearMap.comp_apply, hfg, LinearMap.zero_apply, sub_zero]

private lemma localDeRhamComplex_H_zero_aux [CharZero K] {c : ℕ} {t : Fin c → A}
    (hreg : IsPermRegular A t) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    (hc : 0 < c) :
    ∀ (M : ℕ) (y : localDeRhamObj K A t 0),
      y ∈ filtK t b (Int.ofNat M) 0 → localDeRhamD (K := K) t 0 y = 0 → y = 0 := by
  intro M
  induction M with
  | zero =>
    intro y hy hdy
    have hM : Int.ofNat 0 + (0 : ℕ) = Int.ofNat 0 := rfl
    have hM1 : Int.ofNat 0 + (1 : ℕ) = Int.ofNat 1 := rfl
    have hcomm := filtProj_localDeRhamD hreg b hb hM hM1 ⟨y, hy⟩
    have hd0 : (⟨localDeRhamD (K := K) t 0 y, localDeRhamD_mem_filtK t b hb 0 0 y hy⟩ :
        filtK t b 0 1) = 0 := Subtype.ext hdy
    rw [hd0, LinearMap.map_zero] at hcomm
    have hgrD0 : grD (K := K) t b 0 0 (filtProj hreg b hM ⟨y, hy⟩) = 0 :=
      neg_eq_zero.mp hcomm.symm
    have heig0 : grEig (K := K) t 0 0 (filtProj hreg b hM ⟨y, hy⟩) = 0 := by
      rw [← grH_grD_zero_p t b 0, hgrD0, LinearMap.map_zero]
    have hproj0 : filtProj hreg b hM ⟨y, hy⟩ = 0 := by
      rw [← grEigInv_grEig (K := K) t 0 0 hc (filtProj hreg b hM ⟨y, hy⟩), heig0, LinearMap.map_zero]
    have hy_neg : y ∈ filtK t b (-1) 0 := (filtProj_eq_zero_iff hreg b hM ⟨y, hy⟩).mp hproj0
    rw [filtK_bot_of_lt t b (by omega : (-1 : ℤ) + (0 : ℕ) < 0)] at hy_neg
    exact hy_neg
  | succ M ih =>
    intro y hy hdy
    have hM : Int.ofNat (M + 1) + (0 : ℕ) = Int.ofNat (M + 1) := by
      change ((M + 1 : ℕ) : ℤ) + 0 = ((M + 1 : ℕ) : ℤ); omega
    have hM1 : Int.ofNat (M + 1) + (1 : ℕ) = Int.ofNat (M + 2) := by
      change ((M + 1 : ℕ) : ℤ) + 1 = ((M + 2 : ℕ) : ℤ); omega
    have hcomm := filtProj_localDeRhamD hreg b hb hM hM1 ⟨y, hy⟩
    have hd0 : (⟨localDeRhamD (K := K) t 0 y, localDeRhamD_mem_filtK t b hb _ 0 y hy⟩ :
        filtK t b (Int.ofNat (M + 1)) 1) = 0 := Subtype.ext hdy
    rw [hd0, LinearMap.map_zero] at hcomm
    have hgrD0 : grD (K := K) t b (M + 1) 0 (filtProj hreg b hM ⟨y, hy⟩) = 0 :=
      neg_eq_zero.mp hcomm.symm
    have heig0 : grEig (K := K) t (M + 1) 0 (filtProj hreg b hM ⟨y, hy⟩) = 0 := by
      rw [← grH_grD_zero_p t b (M + 1), hgrD0, LinearMap.map_zero]
    have hproj0 : filtProj hreg b hM ⟨y, hy⟩ = 0 := by
      rw [← grEigInv_grEig (K := K) t (M + 1) 0 hc (filtProj hreg b hM ⟨y, hy⟩), heig0, LinearMap.map_zero]
    have hy_low : y ∈ filtK t b (Int.ofNat (M + 1) - 1) 0 :=
      (filtProj_eq_zero_iff hreg b hM ⟨y, hy⟩).mp hproj0
    have hsub : Int.ofNat (M + 1) - 1 = Int.ofNat M := by
      change ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ); omega
    exact ih y (hsub ▸ hy_low) hdy

private lemma localDeRhamComplex_H_succ_reduce [CharZero K] {c : ℕ} {t : Fin c → A}
    (hreg : IsPermRegular A t) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    {k : ℕ} (hp : k + 1 < c) (M : ℕ) (y : localDeRhamObj K A t (k + 1))
    (hy : y ∈ filtK t b (((M + 1 : ℕ) : ℤ) - (k + 1 : ℤ)) (k + 1))
    (hdy : localDeRhamD (K := K) t (k + 1) y = 0) :
    ∃ z₀ : localDeRhamObj K A t k,
      y - localDeRhamD (K := K) t k z₀ ∈ filtK t b ((M : ℤ) - (k + 1 : ℤ)) (k + 1) := by
  let N : ℤ := ((M + 1 : ℕ) : ℤ) - (k + 1 : ℤ)
  have hMk : N + (k : ℤ) = Int.ofNat M := by
    dsimp only [N]; change ((M + 1 : ℕ) : ℤ) - ((k : ℤ) + 1) + (k : ℤ) = (M : ℤ); omega
  have hM1 : N + ((k + 1 : ℕ) : ℤ) = Int.ofNat (M + 1) := by
    dsimp only [N]; change ((M + 1 : ℕ) : ℤ) - ((k : ℤ) + 1) + ((k : ℤ) + 1) = ((M + 1 : ℕ) : ℤ); omega
  have hM2 : N + ((k + 2 : ℕ) : ℤ) = Int.ofNat (M + 2) := by
    dsimp only [N]; change ((M + 1 : ℕ) : ℤ) - ((k : ℤ) + 1) + ((k : ℤ) + 2) = ((M + 2 : ℕ) : ℤ); omega
  have hcomm := filtProj_localDeRhamD hreg b hb hM1 hM2 ⟨y, hy⟩
  have hd0 : (⟨localDeRhamD (K := K) t (k + 1) y, localDeRhamD_mem_filtK t b hb N (k + 1) y hy⟩ :
      filtK t b N (k + 2)) = 0 := Subtype.ext hdy
  rw [hd0, LinearMap.map_zero] at hcomm
  let g : GrForm A t ι (M + 1) (k + 1) := filtProj hreg b hM1 ⟨y, hy⟩
  have hgD0 : grD (K := K) t b (M + 1) (k + 1) g = 0 := neg_eq_zero.mp hcomm.symm
  let gInv : GrForm A t ι (M + 1) (k + 1) := grEigInv (K := K) t (M + 1) (k + 1) g
  have hDgInv : grD (K := K) t b (M + 1) (k + 1) gInv = 0 := by
    have he : grEig (K := K) t (M + 2) (k + 2) (grD (K := K) t b (M + 1) (k + 1) gInv) = 0 := by
      rw [grEig_comm_grD, grEig_grEigInv (K := K) t (M + 1) (k + 1) hp, hgD0]
    funext α; ext s
    have hpt := Finsupp.ext_iff.mp (congrFun he α) s
    simp only [grEig, LinearMap.coe_mk, AddHom.coe_mk, finsuppScale_apply,
      Pi.zero_apply, Finsupp.zero_apply] at hpt
    have hne : ((M + 2 + missingCount s : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    exact (smul_eq_zero.mp hpt).resolve_left hne
  let u : GrForm A t ι M k := - grH (K := K) t b M k gInv
  have hDu : - grD (K := K) t b M k u = g := by
    dsimp only [u]
    rw [LinearMap.map_neg, neg_neg]
    have hcart := grH_grD_add_grD_grH (K := K) t b M k gInv
    rw [hDgInv, LinearMap.map_zero, zero_add, grEig_grEigInv (K := K) t (M + 1) (k + 1) hp] at hcart
    exact hcart
  obtain ⟨z₀, hz₀⟩ := filtProj_surjective hreg b hMk u
  have hdiff_proj : filtProj hreg b hM1
      (⟨y, hy⟩ - ⟨localDeRhamD (K := K) t k z₀.1, localDeRhamD_mem_filtK t b hb N k z₀.1 z₀.2⟩) = 0 := by
    rw [LinearMap.map_sub, filtProj_localDeRhamD hreg b hb hMk hM1 z₀, hz₀, hDu, sub_self]
  have hdiff_low : y - localDeRhamD (K := K) t k z₀.1 ∈ filtK t b (N - 1) (k + 1) :=
    (filtProj_eq_zero_iff hreg b hM1 _).mp hdiff_proj
  have hN_eq : N - 1 = (M : ℤ) - (k + 1 : ℤ) := by
    dsimp only [N]; omega
  exact ⟨z₀.1, hN_eq ▸ hdiff_low⟩

private lemma localDeRhamComplex_H_succ_aux [CharZero K] {c : ℕ} {t : Fin c → A}
    (hreg : IsPermRegular A t) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    {k : ℕ} (hp : k + 1 < c) :
    ∀ (M : ℕ) (y : localDeRhamObj K A t (k + 1)),
      y ∈ filtK t b ((M : ℤ) - (k + 1 : ℤ)) (k + 1) →
      localDeRhamD (K := K) t (k + 1) y = 0 →
      ∃ z : localDeRhamObj K A t k, localDeRhamD (K := K) t k z = y := by
  intro M
  induction M with
  | zero =>
    intro y hy hdy
    have hM : ((0 : ℕ) : ℤ) - (k + 1 : ℤ) + ((k + 1 : ℕ) : ℤ) = Int.ofNat 0 := by
      change (0 : ℤ) - ((k : ℤ) + 1) + ((k : ℤ) + 1) = 0; omega
    have hM1 : ((0 : ℕ) : ℤ) - (k + 1 : ℤ) + ((k + 2 : ℕ) : ℤ) = Int.ofNat 1 := by
      change (0 : ℤ) - ((k : ℤ) + 1) + ((k : ℤ) + 2) = 1; omega
    have hcomm := filtProj_localDeRhamD hreg b hb hM hM1 ⟨y, hy⟩
    have hd0 : (⟨localDeRhamD (K := K) t (k + 1) y, localDeRhamD_mem_filtK t b hb _ (k + 1) y hy⟩ :
        filtK t b ((0 : ℕ) - (k + 1 : ℤ)) (k + 2)) = 0 := Subtype.ext hdy
    rw [hd0, LinearMap.map_zero] at hcomm
    have hgrD0 : grD (K := K) t b 0 (k + 1) (filtProj hreg b hM ⟨y, hy⟩) = 0 :=
      neg_eq_zero.mp hcomm.symm
    have heig0 : grEig (K := K) t 0 (k + 1) (filtProj hreg b hM ⟨y, hy⟩) = 0 := by
      rw [← grH_grD_zero_M t b (k + 1), hgrD0, LinearMap.map_zero]
    have hproj0 : filtProj hreg b hM ⟨y, hy⟩ = 0 := by
      rw [← grEigInv_grEig (K := K) t 0 (k + 1) hp (filtProj hreg b hM ⟨y, hy⟩), heig0, LinearMap.map_zero]
    have hy_low : y ∈ filtK t b (((0 : ℕ) : ℤ) - (k + 1 : ℤ) - 1) (k + 1) :=
      (filtProj_eq_zero_iff hreg b hM ⟨y, hy⟩).mp hproj0
    rw [filtK_bot_of_lt t b (by omega)] at hy_low
    exact ⟨0, by rw [LinearMap.map_zero, hy_low]⟩
  | succ M ih =>
    intro y hy hdy
    obtain ⟨z₀, hz₀⟩ := localDeRhamComplex_H_succ_reduce hreg b hb hp M y hy hdy
    have hdiff_d0 : localDeRhamD (K := K) t (k + 1) (y - localDeRhamD (K := K) t k z₀) = 0 :=
      map_sub_comp_eq_zero (localDeRhamD (K := K) t k) (localDeRhamD (K := K) t (k + 1))
        (localDeRhamD_comp t k) hdy z₀
    obtain ⟨z₁, hz₁⟩ := ih (y - localDeRhamD (K := K) t k z₀) hz₀ hdiff_d0
    refine ⟨z₀ + z₁, ?_⟩
    rw [LinearMap.map_add, hz₁, add_sub_cancel]

/-- **Local Algebraic de Rham Acyclicity (`H^p(localDeRhamComplex K A t) = 0` for `p < c`):**
Over a char-0 field `K`, if `t : Fin c → A` is permutably regular and `Ω¹_{A/K}` has an `A`-basis
extending `dt₀, …, dt_{c-1}`, then `localDeRhamComplex K A t` is acyclic in all degrees `< c`! -/
theorem localDeRhamComplex_H_subsingleton [CharZero K] {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    (p : ℕ) (hp : p < c) :
    Subsingleton ((localDeRhamComplex K A t).H (Int.ofNat p)) := by
  rw [KComplex.H_subsingleton_iff]
  intro x hx
  change localDeRhamD (K := K) t p x = 0 at hx
  obtain ⟨N₀, hN₀⟩ := filtK_exhaustive t b p x
  cases p with
  | zero =>
    rw [localDeRhamComplex_H_zero_aux hreg b hb hp N₀ x hN₀ hx]
    exact Submodule.zero_mem _
  | succ k =>
    have hN₀' : x ∈ filtK t b (((N₀ + (k + 1) : ℕ) : ℤ) - (k + 1 : ℤ)) (k + 1) := by
      have heq : (((N₀ + (k + 1) : ℕ) : ℤ) - (k + 1 : ℤ)) = Int.ofNat N₀ := by
        change ((N₀ + (k + 1) : ℕ) : ℤ) - ((k : ℤ) + 1) = (N₀ : ℤ); omega
      exact heq ▸ hN₀
    obtain ⟨z, hz⟩ := localDeRhamComplex_H_succ_aux hreg b hb hp (N₀ + (k + 1)) x hN₀' hx
    exact (KComplex.mem_boundaries_succ_iff (localDeRhamComplex K A t) (Int.ofNat k) x).mpr ⟨z, hz⟩

end PermRegularAcyclicProof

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
    (p : ℕ) (hp : p < c) :
    Subsingleton ((localDeRhamComplex K A t).H (Int.ofNat p)) :=
  HodgeComputer.CechDeRham.localDeRhamComplex_H_subsingleton hreg b hb p hp
