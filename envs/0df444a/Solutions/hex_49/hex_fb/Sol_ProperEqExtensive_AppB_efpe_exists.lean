-- Prove2me | solution 1 for ProperEqExtensive.AppB.efpe_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:20:27.334027+00:00
-- url     : https://prove2.me/submissions/d6c2e965-2641-45b9-9a56-17315eeea2de

import Mathlib
import Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE
import Theorems.hex_1b.hex_88.Thm_AGT_brouwer_fixed_point

section
open Classical

namespace ProperEqExtensive
namespace EX

variable (T : TFDP)

theorem ex_mem_acts {j : Fin T.k} {σ : Fin T.m} : σ ∈ T.acts j ↔ T.dec σ = some j := by
  simp [TFDP.acts]

theorem ex_anc_depth_le {a b : Fin T.m} (h : T.Anc a b) : T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (T.depth_lt _ j hj).le

theorem ex_anc_child {c σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    T.Anc c σ ↔ c = σ ∨ T.Anc c (T.parent j) := by
  constructor
  · intro hc
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hc with h1 | ⟨d, hd, j', hj', rfl⟩
    · exact Or.inl h1.symm
    · rw [h] at hj'
      cases hj'
      exact Or.inr hd
  · rintro (rfl | hc)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail hc ⟨j, h, rfl⟩

theorem ex_anc_root' {c : Fin T.m} (h : T.Anc c T.root) : c = T.root := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, _, j', hj', _⟩
  · exact h1.symm
  · have := (T.dec_eq_none_iff T.root).2 rfl
    rw [this] at hj'
    cases hj'

theorem ex_anc_lt {a b : Fin T.m} (h : T.Anc a b) (hne : a ≠ b) : T.depth a < T.depth b := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact (ex_anc_depth_le T hd).trans_lt (T.depth_lt _ j' hj')

theorem ex_anc_total {a b τ : Fin T.m} (h1 : T.Anc a τ) (h2 : T.Anc b τ) :
    T.Anc a b ∨ T.Anc b a := by
  revert h2
  induction h1 with
  | refl => intro h2; exact Or.inr h2
  | @tail c d hac hcd ih =>
    intro h2
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h2 with h3 | ⟨e, he, j', hj', rfl⟩
    · subst h3
      exact Or.inl (Relation.ReflTransGen.tail hac hcd)
    · obtain ⟨j, hj, rfl⟩ := hcd
      rw [hj] at hj'
      cases hj'
      exact ih he

theorem ex_not_anc_parent {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    ¬ T.Anc b (T.parent j) := by
  intro h
  have := ex_anc_depth_le T h
  have := T.depth_lt b j ((ex_mem_acts T).1 hb)
  omega

theorem ex_act_unique {j : Fin T.k} {a b τ : Fin T.m} (ha : a ∈ T.acts j) (hb : b ∈ T.acts j)
    (h1 : T.Anc a τ) (h2 : T.Anc b τ) : a = b := by
  have key : ∀ a b, a ∈ T.acts j → b ∈ T.acts j → T.Anc a b → a = b := by
    intro a b ha hb h
    rcases (ex_anc_child T ((ex_mem_acts T).1 hb)).1 h with h | h
    · exact h
    · exact absurd h (ex_not_anc_parent T ha)
  rcases ex_anc_total T h1 h2 with h | h
  · exact key a b ha hb h
  · exact (key b a hb ha h).symm

theorem ex_anc_root (τ : Fin T.m) : T.Anc T.root τ := by
  match h : T.dec τ with
  | none =>
    rw [(T.dec_eq_none_iff τ).1 h]
    exact Relation.ReflTransGen.refl
  | some j => exact Relation.ReflTransGen.tail (ex_anc_root (T.parent j)) ⟨j, h, rfl⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem ex_depth_root_lt {τ : Fin T.m} (h : τ ≠ T.root) : T.depth T.root < T.depth τ :=
  ex_anc_lt T (ex_anc_root T τ) (Ne.symm h)

theorem ex_le_parent {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : x τ ≤ x (T.parent j) := by
  rw [hx.2.1 j]
  exact Finset.single_le_sum (fun i _ => hx.2.2 i) ((ex_mem_acts T).2 h)

theorem ex_le_anc {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {b τ : Fin T.m} (h : T.Anc b τ) :
    x τ ≤ x b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact (ex_le_parent T hx hj).trans ih

theorem ex_le_one {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) (τ : Fin T.m) : x τ ≤ 1 := by
  have := ex_le_anc T hx (ex_anc_root T τ)
  rwa [hx.1] at this


noncomputable def pathSet (σ : Fin T.m) : Finset (Fin T.m) :=
  Finset.univ.filter (fun τ => τ ≠ T.root ∧ T.Anc τ σ)

theorem path_root : pathSet T T.root = ∅ := by
  ext τ
  simp only [pathSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_and]
  intro hne h
  exact hne (ex_anc_root' T h)

theorem path_child {σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    pathSet T σ = insert σ (pathSet T (T.parent j)) := by
  have hσ : σ ≠ T.root := fun e => by rw [(T.dec_eq_none_iff σ).2 e] at h; cases h
  ext τ
  simp only [pathSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ex_anc_child T h]
  constructor
  · rintro ⟨hne, rfl | h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, h2⟩
  · rintro (rfl | ⟨hne, h2⟩)
    · exact ⟨hσ, Or.inl rfl⟩
    · exact ⟨hne, Or.inr h2⟩

theorem path_not_mem {σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    σ ∉ pathSet T (T.parent j) := by
  simp only [pathSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
  intro _ h2
  exact ex_not_anc_parent T ((ex_mem_acts T).2 h) h2

noncomputable def bx (β : Fin T.m → ℝ) (σ : Fin T.m) : ℝ := ∏ τ ∈ pathSet T σ, β τ

theorem bx_root (β : Fin T.m → ℝ) : bx T β T.root = 1 := by
  simp [bx, path_root]

theorem bx_child (β : Fin T.m → ℝ) {σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    bx T β σ = β σ * bx T β (T.parent j) := by
  unfold bx
  rw [path_child T h, Finset.prod_insert (path_not_mem T h)]

theorem bx_pos {β : Fin T.m → ℝ} (hβ : ∀ σ, 0 < β σ) (σ : Fin T.m) : 0 < bx T β σ :=
  Finset.prod_pos (fun τ _ => hβ τ)

theorem bx_mem {β : Fin T.m → ℝ} (hβ : ∀ σ, 0 < β σ) (hsum : ∀ j, ∑ a ∈ T.acts j, β a = 1) :
    bx T β ∈ T.seqPoly := by
  refine ⟨bx_root T β, fun j => ?_, fun σ => (bx_pos T hβ σ).le⟩
  rw [Finset.sum_congr rfl (fun a ha => bx_child T β ((ex_mem_acts T).1 ha)), ← Finset.sum_mul,
    hsum j, one_mul]

/-- perturbed behavioral strategy -/
noncomputable def pert (η : ℝ) (g : Fin T.m → ℝ) (σ : Fin T.m) : ℝ :=
  match T.dec σ with
  | none => 1
  | some j => η + (1 - (T.acts j).card * η) * g σ

theorem pert_some (η : ℝ) (g : Fin T.m → ℝ) {σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    pert T η g σ = η + (1 - (T.acts j).card * η) * g σ := by
  unfold pert; rw [h]

theorem card_acts_le (j : Fin T.k) : ((T.acts j).card : ℝ) ≤ T.m := by
  have := Finset.card_le_univ (T.acts j)
  simp only [Fintype.card_fin] at this
  exact_mod_cast this

theorem pert_pos {η : ℝ} (hη : 0 < η) (hηm : η * T.m ≤ 1) {g : Fin T.m → ℝ}
    (hg : ∀ σ, 0 ≤ g σ) (σ : Fin T.m) : 0 < pert T η g σ := by
  match h : T.dec σ with
  | none => unfold pert; rw [h]; norm_num
  | some j =>
    rw [pert_some T η g h]
    have hc := card_acts_le T j
    have : 0 ≤ 1 - (T.acts j).card * η := by nlinarith
    have := mul_nonneg this (hg σ)
    linarith

theorem pert_sum (η : ℝ) {g : Fin T.m → ℝ} (j : Fin T.k) (hg : ∑ a ∈ T.acts j, g a = 1) :
    ∑ a ∈ T.acts j, pert T η g a = 1 := by
  rw [Finset.sum_congr rfl (fun a ha => pert_some T η g ((ex_mem_acts T).1 ha)),
    Finset.sum_add_distrib, ← Finset.mul_sum, hg, Finset.sum_const, nsmul_eq_mul]
  ring

/-- the fixed-point support lemma for Nash's map -/
theorem fp_support {ι : Type} (s : Finset ι) (γ W : ι → ℝ) (v : ℝ) (hγ : ∀ a ∈ s, 0 ≤ γ a)
    (hs : ∑ a ∈ s, γ a = 1) (hv : v = ∑ a ∈ s, γ a * W a)
    (hfix : ∀ a ∈ s, γ a = (γ a + max 0 (W a - v)) / (1 + ∑ b ∈ s, max 0 (W b - v))) :
    ∀ a ∈ s, ∀ a' ∈ s, W a < W a' → γ a = 0 := by
  set D := ∑ b ∈ s, max 0 (W b - v) with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun b _ => le_max_left _ _)
  have hmul : ∀ a ∈ s, γ a * D = max 0 (W a - v) := by
    intro a ha
    have h1 := hfix a ha
    have hpos : (0:ℝ) < 1 + D := by linarith
    rw [eq_div_iff hpos.ne'] at h1
    linarith
  have hzero : ∑ a ∈ s, γ a * (W a - v) = 0 := by
    rw [Finset.sum_congr rfl (fun a _ => mul_sub (γ a) (W a) v), Finset.sum_sub_distrib,
      ← Finset.sum_mul, hs, ← hv]
    ring
  have hD : D = 0 := by
    by_contra hne
    have hDp : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hne)
    have hterm : ∀ a ∈ s, γ a * (W a - v) = γ a ^ 2 * D := by
      intro a ha
      rcases eq_or_lt_of_le (hγ a ha) with h0 | h0
      · rw [← h0]; ring
      · have h2 := hmul a ha
        have h3 : 0 < γ a * D := mul_pos h0 hDp
        have h4 : max 0 (W a - v) = W a - v := by
          rcases le_total 0 (W a - v) with h5 | h5
          · exact max_eq_right h5
          · rw [max_eq_left h5] at h2; linarith
        rw [← h4, ← h2]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul] at hzero
    have hsq : 0 < ∑ a ∈ s, γ a ^ 2 := by
      have : ∃ a ∈ s, 0 < γ a := by
        by_contra hc
        simp only [not_exists, not_and, not_lt] at hc
        have : ∑ a ∈ s, γ a ≤ 0 := Finset.sum_nonpos hc
        linarith
      obtain ⟨a, ha, hpa⟩ := this
      exact lt_of_lt_of_le (pow_pos hpa 2)
        (Finset.single_le_sum (f := fun a => γ a ^ 2) (fun b _ => sq_nonneg _) ha)
    have := mul_pos hsq hDp
    linarith
  have hle : ∀ b ∈ s, W b ≤ v := by
    intro b hb
    have h1 : max 0 (W b - v) = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => le_max_left 0 (W b - v))).1 hD b hb
      exact this
    have := le_max_right 0 (W b - v)
    linarith
  intro a ha a' ha' hlt
  have hnp : ∀ b ∈ s, γ b * (W b - v) ≤ 0 := fun b hb =>
    mul_nonpos_of_nonneg_of_nonpos (hγ b hb) (by linarith [hle b hb])
  have h0 := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 hzero a ha
  have hneg : W a - v < 0 := by linarith [hle a' ha']
  rcases mul_eq_zero.1 h0 with h | h
  · exact h
  · linarith

end EX
end ProperEqExtensive

section
open Classical Filter Topology

namespace ProperEqExtensive
namespace EX2
open EX

variable (Γ : EFG)

theorem capp (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : Continuous (fun g : Γ.Profile => g i σ) := by
  fun_prop

def K : Set Γ.Profile :=
  {g | (∀ i σ, 0 ≤ g i σ) ∧ (∀ i j, ∑ a ∈ (Γ.T i).acts j, g i a = 1) ∧ ∀ i, g i (Γ.T i).root = 0}

noncomputable def prof (η : ℝ) (g : Γ.Profile) : Γ.Profile :=
  fun i => bx (Γ.T i) (pert (Γ.T i) η (g i))

noncomputable def Wf (η : ℝ) (g : Γ.Profile) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : ℝ :=
  (Γ.T i).subVal (Γ.uvec i (prof Γ η g)) (prof Γ η g i) σ

noncomputable def vbar (η : ℝ) (g : Γ.Profile) (i : Fin Γ.n) (j : Fin (Γ.T i).k) : ℝ :=
  ∑ a ∈ (Γ.T i).acts j, g i a * Wf Γ η g i a

noncomputable def nmap (η : ℝ) (g : Γ.Profile) : Γ.Profile := fun i σ =>
  match (Γ.T i).dec σ with
  | none => 0
  | some j => (g i σ + max 0 (Wf Γ η g i σ - vbar Γ η g i j)) /
      (1 + ∑ a ∈ (Γ.T i).acts j, max 0 (Wf Γ η g i a - vbar Γ η g i j))

theorem nmap_some (η : ℝ) (g : Γ.Profile) (i : Fin Γ.n) {σ : Fin (Γ.T i).m} {j : Fin (Γ.T i).k}
    (h : (Γ.T i).dec σ = some j) : nmap Γ η g i σ =
      (g i σ + max 0 (Wf Γ η g i σ - vbar Γ η g i j)) /
      (1 + ∑ a ∈ (Γ.T i).acts j, max 0 (Wf Γ η g i a - vbar Γ η g i j)) := by
  unfold nmap; rw [h]

theorem nmap_none (η : ℝ) (g : Γ.Profile) (i : Fin Γ.n) {σ : Fin (Γ.T i).m}
    (h : (Γ.T i).dec σ = none) : nmap Γ η g i σ = 0 := by
  unfold nmap; rw [h]

theorem uvec_continuous (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    Continuous (fun x : Γ.Profile => Γ.uvec i x σ) := by
  unfold EFG.uvec
  apply continuous_list_sum
  intro t _
  exact continuous_const.mul (continuous_finset_prod _ (fun j _ =>
    (continuous_apply (t.seq j)).comp (continuous_apply j)))

theorem pert_cont (η : ℝ) (i : Fin Γ.n) (τ : Fin (Γ.T i).m) :
    Continuous (fun g : Γ.Profile => pert (Γ.T i) η (g i) τ) := by
  rcases hd : (Γ.T i).dec τ with _ | j
  · have : (fun g : Γ.Profile => pert (Γ.T i) η (g i) τ) = fun _ => 1 := by
      funext g; unfold pert; rw [hd]
    rw [this]; exact continuous_const
  · have : (fun g : Γ.Profile => pert (Γ.T i) η (g i) τ) =
        fun g => η + (1 - ((Γ.T i).acts j).card * η) * g i τ := by
      funext g; exact pert_some _ η _ hd
    rw [this]
    exact continuous_const.add (continuous_const.mul
      (capp Γ i τ))

theorem prof_cont (η : ℝ) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    Continuous (fun g : Γ.Profile => prof Γ η g i σ) := by
  unfold prof bx
  exact continuous_finset_prod _ (fun τ _ => pert_cont Γ η i τ)

theorem prof_cont' (η : ℝ) : Continuous (fun g : Γ.Profile => prof Γ η g) :=
  continuous_pi fun i => continuous_pi fun σ => prof_cont Γ η i σ

theorem prof_pos {η : ℝ} (hη : 0 < η) (hηm : ∀ i, η * (Γ.T i).m ≤ 1) {g : Γ.Profile}
    (hg : g ∈ K Γ) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : 0 < prof Γ η g i σ :=
  bx_pos _ (fun τ => pert_pos _ hη (hηm i) (hg.1 i) τ) σ

theorem prof_mem {η : ℝ} (hη : 0 < η) (hηm : ∀ i, η * (Γ.T i).m ≤ 1) {g : Γ.Profile}
    (hg : g ∈ K Γ) (i : Fin Γ.n) : prof Γ η g i ∈ (Γ.T i).seqPoly :=
  bx_mem _ (fun τ => pert_pos _ hη (hηm i) (hg.1 i) τ) (fun j => pert_sum _ η j (hg.2.1 i j))

theorem Wf_cont {η : ℝ} (hη : 0 < η) (hηm : ∀ i, η * (Γ.T i).m ≤ 1) (i : Fin Γ.n)
    (σ : Fin (Γ.T i).m) : ContinuousOn (fun g => Wf Γ η g i σ) (K Γ) := by
  unfold Wf TFDP.subVal
  apply ContinuousOn.div
  · apply Continuous.continuousOn
    apply continuous_finset_sum
    intro τ _
    exact ((uvec_continuous Γ i τ).comp (prof_cont' Γ η)).mul (prof_cont Γ η i τ)
  · exact (prof_cont Γ η i σ).continuousOn
  · intro g hg
    exact (prof_pos Γ hη hηm hg i σ).ne'

theorem nmap_cont {η : ℝ} (hη : 0 < η) (hηm : ∀ i, η * (Γ.T i).m ≤ 1) :
    ContinuousOn (nmap Γ η) (K Γ) := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun σ => ?_
  rcases hd : (Γ.T i).dec σ with _ | j
  · have : (fun g : Γ.Profile => nmap Γ η g i σ) = fun _ => 0 := by
      funext g; exact nmap_none Γ η g i hd
    rw [this]; exact continuousOn_const
  · have : (fun g : Γ.Profile => nmap Γ η g i σ) = fun g =>
        (g i σ + max 0 (Wf Γ η g i σ - vbar Γ η g i j)) /
        (1 + ∑ a ∈ (Γ.T i).acts j, max 0 (Wf Γ η g i a - vbar Γ η g i j)) := by
      funext g; exact nmap_some Γ η g i hd
    rw [this]
    have hv : ContinuousOn (fun g => vbar Γ η g i j) (K Γ) := by
      unfold vbar
      apply continuousOn_finset_sum
      intro a _
      exact (capp Γ i a).continuousOn.mul
        (Wf_cont Γ hη hηm i a)
    apply ContinuousOn.div
    · exact (capp Γ i σ).continuousOn.add
        (ContinuousOn.sup continuousOn_const ((Wf_cont Γ hη hηm i σ).sub hv))
    · exact continuousOn_const.add (continuousOn_finset_sum _ (fun a _ =>
        ContinuousOn.sup continuousOn_const ((Wf_cont Γ hη hηm i a).sub hv)))
    · intro g _
      have : 0 ≤ ∑ a ∈ (Γ.T i).acts j, max 0 (Wf Γ η g i a - vbar Γ η g i j) :=
        Finset.sum_nonneg (fun a _ => le_max_left _ _)
      linarith

theorem nmap_maps (η : ℝ) : Set.MapsTo (nmap Γ η) (K Γ) (K Γ) := by
  intro g hg
  refine ⟨fun i σ => ?_, fun i j => ?_, fun i => nmap_none Γ η g i (((Γ.T i).dec_eq_none_iff _).2 rfl)⟩
  · rcases hd : (Γ.T i).dec σ with _ | j
    · rw [nmap_none Γ η g i hd]
    · rw [nmap_some Γ η g i hd]
      apply div_nonneg
      · exact add_nonneg (hg.1 i σ) (le_max_left _ _)
      · exact add_nonneg zero_le_one (Finset.sum_nonneg (fun a _ => le_max_left _ _))
  · rw [Finset.sum_congr rfl (fun a ha => nmap_some Γ η g i ((ex_mem_acts _).1 ha)),
      ← Finset.sum_div, Finset.sum_add_distrib, hg.2.1 i j]
    apply div_self
    have : 0 ≤ ∑ a ∈ (Γ.T i).acts j, max 0 (Wf Γ η g i a - vbar Γ η g i j) :=
      Finset.sum_nonneg (fun a _ => le_max_left _ _)
    linarith

theorem K_convex : Convex ℝ (K Γ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i σ => ?_, fun i j => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i σ)) (mul_nonneg hb (hy.1 i σ))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.1 i j, hy.2.1 i j]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hx.2.2 i, hy.2.2 i]; ring

theorem K_closed : IsClosed (K Γ) := by
  have e : K Γ = (⋂ i, ⋂ σ, {g : Γ.Profile | 0 ≤ g i σ}) ∩
      (⋂ i, ⋂ j, {g : Γ.Profile | ∑ a ∈ (Γ.T i).acts j, g i a = 1}) ∩
      ⋂ i, {g : Γ.Profile | g i (Γ.T i).root = 0} := by
    ext g; simp [K, and_assoc]
  rw [e]
  refine ((isClosed_iInter fun i => isClosed_iInter fun σ => ?_).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => ?_)).inter (isClosed_iInter fun i => ?_)
  · exact isClosed_le continuous_const (capp Γ i σ)
  · exact isClosed_eq (continuous_finset_sum _ (fun a _ =>
      capp Γ i a)) continuous_const
  · exact isClosed_eq (capp Γ i _) continuous_const

theorem K_compact : IsCompact (K Γ) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun i => isCompact_univ_pi fun σ => isCompact_Icc (a := (0:ℝ)) (b := 1))
    (K_closed Γ)
  intro g hg
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i σ
  refine ⟨hg.1 i σ, ?_⟩
  rcases hd : (Γ.T i).dec σ with _ | j
  · rw [((Γ.T i).dec_eq_none_iff σ).1 hd, hg.2.2 i]; norm_num
  · rw [← hg.2.1 i j]
    exact Finset.single_le_sum (fun a _ => hg.1 i a) ((ex_mem_acts _).2 hd)

noncomputable def g0 : Γ.Profile := fun i σ =>
  match (Γ.T i).dec σ with
  | none => 0
  | some j => if σ = Classical.choose ((Γ.T i).actions_nonempty j) then 1 else 0

theorem K_nonempty : (K Γ).Nonempty := by
  refine ⟨g0 Γ, fun i σ => ?_, fun i j => ?_, fun i => ?_⟩
  · unfold g0; split
    · exact le_refl _
    · split <;> norm_num
  · have hc := Classical.choose_spec ((Γ.T i).actions_nonempty j)
    have : ∀ a ∈ (Γ.T i).acts j, g0 Γ i a =
        if a = Classical.choose ((Γ.T i).actions_nonempty j) then 1 else 0 := by
      intro a ha
      unfold g0; rw [(ex_mem_acts _).1 ha]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    rw [if_pos ((ex_mem_acts _).2 hc)]
  · unfold g0; rw [((Γ.T i).dec_eq_none_iff _).2 rfl]

theorem eps_exists {ε : ℝ} (hε : 0 < ε) (hεm : ∀ i, ε * (Γ.T i).m ≤ 1) :
    ∃ x : Γ.Profile, Γ.IsEpsExtPerfectEq ε x ∧ ∀ i, x i ∈ (Γ.T i).seqPoly := by
  obtain ⟨g, hg, hfix⟩ := AGT.brouwer_fixed_point (K_convex Γ) (K_compact Γ) (K_nonempty Γ)
    (nmap Γ ε) (nmap_cont Γ hε hεm) (nmap_maps Γ ε)
  refine ⟨prof Γ ε g, fun i => ⟨prof_mem Γ hε hεm hg i, prof_pos Γ hε hεm hg i, ?_⟩,
    fun i => prof_mem Γ hε hεm hg i⟩
  intro j a ha a' ha' hlt
  have hsupp := fp_support ((Γ.T i).acts j) (g i) (fun a => Wf Γ ε g i a) (vbar Γ ε g i j)
    (fun a _ => hg.1 i a) (hg.2.1 i j) rfl
    (fun b hb => by
      have := congrFun (congrFun hfix i) b
      rw [nmap_some Γ ε g i ((ex_mem_acts _).1 hb)] at this
      exact this.symm)
  have h0 : g i a = 0 := hsupp a ha a' ha' hlt
  have hpa : pert (Γ.T i) ε (g i) a = ε := by
    rw [pert_some _ ε _ ((ex_mem_acts _).1 ha), h0]; ring
  show bx (Γ.T i) (pert (Γ.T i) ε (g i)) a ≤ ε * bx (Γ.T i) (pert (Γ.T i) ε (g i)) ((Γ.T i).parent j)
  rw [bx_child _ _ ((ex_mem_acts _).1 ha), hpa]

theorem profSet_compact : IsCompact {x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly} := by
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun i => isCompact_univ_pi fun σ => isCompact_Icc (a := (0:ℝ)) (b := 1))
  · have e : {x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly} =
        (⋂ i, {x : Γ.Profile | x i (Γ.T i).root = 1}) ∩
        (⋂ i, ⋂ j, {x : Γ.Profile | x i ((Γ.T i).parent j) = ∑ a ∈ (Γ.T i).acts j, x i a}) ∩
        ⋂ i, ⋂ σ, {x : Γ.Profile | 0 ≤ x i σ} := by
      ext x; simp [TFDP.seqPoly, forall_and, and_assoc]
    rw [e]
    refine ((isClosed_iInter fun i => ?_).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => ?_)).inter
      (isClosed_iInter fun i => isClosed_iInter fun σ => ?_)
    · exact isClosed_eq (capp Γ i _) continuous_const
    · exact isClosed_eq (capp Γ i _)
        (continuous_finset_sum _ (fun a _ => capp Γ i a))
    · exact isClosed_le continuous_const (capp Γ i σ)
  · intro x hx
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i σ
    exact ⟨(hx i).2.2 σ, ex_le_one _ (hx i) σ⟩

theorem efpe_exists' : ∃ x : Γ.Profile, Γ.IsExtPerfectEq x := by
  set M : ℝ := ∑ i, ((Γ.T i).m : ℝ) + 1 with hM
  have hM1 : ∀ i, ((Γ.T i).m : ℝ) ≤ M := by
    intro i
    have := Finset.single_le_sum (f := fun i => ((Γ.T i).m : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ i)
    linarith
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ i, ((Γ.T i).m : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    linarith
  set εt : ℕ → ℝ := fun t => 1 / (M * (t + 1)) with hεt
  have hεpos : ∀ t, 0 < εt t := fun t => by positivity
  have hεm : ∀ t i, εt t * (Γ.T i).m ≤ 1 := by
    intro t i
    simp only [hεt]
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    have : (1:ℝ) ≤ t + 1 := by have := (Nat.cast_nonneg t : (0:ℝ) ≤ t); linarith
    nlinarith [hM1 i]
  have hεlim : Tendsto εt atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ => M * ((t:ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop hMpos (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine h1.inv_tendsto_atTop.congr (fun t => ?_)
    simp only [hεt, Pi.inv_apply, one_div]
  choose xs hxs hmem using fun t => eps_exists Γ (hεpos t) (hεm t)
  obtain ⟨x, _, φ, hφ, hlim⟩ := (profSet_compact Γ).tendsto_subseq (x := xs) (fun t => hmem t)
  exact ⟨x, xs ∘ φ, εt ∘ φ, fun t => hεpos _, hεlim.comp hφ.tendsto_atTop, hlim, fun t => hxs _⟩

end EX2
end ProperEqExtensive
end

open ProperEqExtensive in
theorem solution (Γ : EFG) : ∃ x : Γ.Profile, Γ.IsExtPerfectEq x :=
  ProperEqExtensive.EX2.efpe_exists' Γ
