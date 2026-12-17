-- Prove2me | solution 1 for ChoiceCDLP.Efficient.cdlp_dual_zero_reduced_cost
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:06:07.748136+00:00
-- url     : https://prove2.me/submissions/60623f9b-1528-476a-ba08-2f02c5a1b6c8

import Mathlib
import Definitions.hex_a0.hex_e1.Def_ChoiceCDLP_Efficient_ChoiceNetwork
import Definitions.hex_35.hex_5a.Def_ChoiceCDLP_Efficient_cdlpOptimal
set_option autoImplicit false
namespace ChoiceCDLP.Efficient.CDZ

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]

def conev (v : ι → E) : Set E := {x | ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ x = ∑ i, a i • v i}

lemma ext_sum (v : ι → E) (J : Finset ι) (a : J → ℝ) :
    ∑ i, (fun i : ι => if h : i ∈ J then a ⟨i, h⟩ else 0) i • v i = ∑ i : J, a i • v i.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ J)]
  · rw [← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp
  · intro i _ hi
    simp [hi]

lemma cara (v : ι → E) : ∀ (k : ℕ) (a : ι → ℝ), (∀ i, 0 ≤ a i) →
    (Finset.univ.filter (fun i => a i ≠ 0)).card = k →
    ∃ b : ι → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i • v i = ∑ i, a i • v i ∧
      LinearIndependent ℝ (fun i : {i // b i ≠ 0} => v i.1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk
  by_cases hli : LinearIndependent ℝ (fun i : {i // a i ≠ 0} => v i.1)
  · exact ⟨a, ha, rfl, hli⟩
  · rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨g, hg, i1, hi1⟩ := hli
    set J : Finset ι := Finset.univ.filter (fun i => a i ≠ 0) with hJ
    let g' : ι → ℝ := fun i => if h : a i ≠ 0 then g ⟨i, h⟩ else 0
    have hg'sum : ∑ i, g' i • v i = 0 := by
      have := ext_sum v J (fun i => g ⟨i.1, (Finset.mem_filter.mp i.2).2⟩)
      have h2 : ∑ i : J, g ⟨i.1, (Finset.mem_filter.mp i.2).2⟩ • v i.1 = ∑ i : {i // a i ≠ 0}, g i • v i.1 := by
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp [hJ])) _ _ (fun i => rfl)
      rw [← hg, ← h2, ← this]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : a i ≠ 0
      · simp [g', h, hJ]
      · simp [g', h, hJ]
    have hg'0 : ∀ i, a i = 0 → g' i = 0 := by
      intro i hi; simp [g', hi]
    have hpos : ∃ h : ι → ℝ, ∑ i, h i • v i = 0 ∧ (∀ i, a i = 0 → h i = 0) ∧ ∃ j, 0 < h j := by
      have hne : g' i1.1 ≠ 0 := by simpa [g', i1.2] using hi1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨fun i => - g' i, ?_, ?_, i1.1, by simpa using hlt⟩
        · simp [neg_smul, hg'sum]
        · intro i hi; simp [hg'0 i hi]
      · exact ⟨g', hg'sum, hg'0, i1.1, hgt⟩
    obtain ⟨h, hsum, h0, j, hj⟩ := hpos
    have hP : (Finset.univ.filter (fun i => 0 < h i)).Nonempty := ⟨j, by simpa using hj⟩
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image _ (fun i => a i / h i) hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hmin
    set θ := a i0 / h i0 with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (ha i0) hi0.le
    have hb : ∀ i, 0 ≤ a i - θ * h i := by
      intro i
      by_cases hi : 0 < h i
      · have := hmin i hi
        rw [le_div_iff₀ hi] at this
        linarith
      · push Not at hi
        nlinarith [ha i, mul_nonneg hθ0 (neg_nonneg.mpr hi)]
    have hai0 : a i0 ≠ 0 := fun h' => by have := h0 i0 h'; linarith
    have hb0 : a i0 - θ * h i0 = 0 := by
      rw [hθ]; field_simp; ring
    have hcard : (Finset.univ.filter (fun i => a i - θ * h i ≠ 0)).card < k := by
      rw [← hk]
      apply Finset.card_lt_card
      have hsub : Finset.univ.filter (fun i => a i - θ * h i ≠ 0) ⊆ J := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hai; apply hi; rw [hai, h0 i hai]; ring
      exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai0⟩, by simp [hb0]⟩
    obtain ⟨b, hb1, hb2, hb3⟩ := ih _ hcard (fun i => a i - θ * h i) hb rfl
    refine ⟨b, hb1, ?_, hb3⟩
    rw [hb2]
    have : ∑ i, (a i - θ * h i) • v i = ∑ i, a i • v i - θ • ∑ i, h i • v i := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sub_smul, mul_smul]
    rw [this, hsum]; simp

end

section
variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma conev_closed (v : ι → E) : IsClosed (conev v) := by
  classical
  have key : conev v = ⋃ J : Finset ι, ⋃ (_ : LinearIndependent ℝ (fun i : J => v i.1)),
      (Fintype.linearCombination ℝ (fun i : J => v i.1)) '' {a | ∀ i, 0 ≤ a i} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hsum, hli⟩ := cara v _ a ha rfl
      set J : Finset ι := Finset.univ.filter (fun i => b i ≠ 0) with hJ
      refine ⟨J, ?_, fun i => b i.1, fun i => hb _, ?_⟩
      · have e : Function.Injective (fun i : J => (⟨i.1, (Finset.mem_filter.mp i.2).2⟩ : {i // b i ≠ 0})) := by
          intro x y hxy; exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
        exact hli.comp _ e
      · rw [Fintype.linearCombination_apply, ← hsum]
        have := ext_sum v J (fun i => b i.1)
        rw [← this]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases h : b i ≠ 0
        · simp [hJ, h]
        · push Not at h; simp [hJ, h]
    · rintro ⟨J, hJ, a, ha, rfl⟩
      refine ⟨fun i => if h : i ∈ J then a ⟨i, h⟩ else 0, ?_, ?_⟩
      · intro i; by_cases h : i ∈ J <;> simp [h, ha _]
      · rw [ext_sum v J a, Fintype.linearCombination_apply]
  rw [key]
  refine isClosed_iUnion_of_finite (fun J => isClosed_iUnion_of_finite (fun hJ => ?_))
  have hker : LinearMap.ker (Fintype.linearCombination ℝ (fun i : J => v i.1)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hJ.fintypeLinearCombination_injective
  have hemb := LinearMap.isClosedEmbedding_of_injective hker
  refine hemb.isClosedMap _ ?_
  have : {a : J → ℝ | ∀ i, 0 ≤ a i} = ⋂ i, {a | 0 ≤ a i} := by ext; simp
  rw [this]
  exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))

end
end ChoiceCDLP.Efficient.CDZ
namespace ChoiceCDLP.Efficient.CDZ

lemma conev_convex {ι : Type*} [Fintype ι] {E : Type*} [AddCommGroup E] [Module ℝ E] (v : ι → E) :
    Convex ℝ (conev v) := by
  rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ s t hs ht hst
  refine ⟨fun i => s * a i + t * b i, fun i => add_nonneg (mul_nonneg hs (ha i)) (mul_nonneg ht (hb i)), ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_smul, mul_smul, mul_smul]

lemma conev_smul {ι : Type*} [Fintype ι] {E : Type*} [AddCommGroup E] [Module ℝ E] (v : ι → E)
    {x : E} (hx : x ∈ conev v) {r : ℝ} (hr : 0 ≤ r) : r • x ∈ conev v := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun i => r * a i, fun i => mul_nonneg hr (ha i), ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [mul_smul])

lemma conev_gen {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : ι → E) (i : ι) : v i ∈ conev v := by
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp

lemma farkas_cone {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : ι → (κ → ℝ)) (p : κ → ℝ) (hp : p ∉ conev v) :
    ∃ f : κ → ℝ, (∀ i, 0 ≤ ∑ k, f k * v i k) ∧ ∑ k, f k * p k < 0 := by
  obtain ⟨f, u, hfp, hfb⟩ := geometric_hahn_banach_point_closed (conev_convex v) (conev_closed v) hp
  have hrep : ∀ x : κ → ℝ, f x = ∑ k, f (Pi.single k 1) * x k := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ x]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 2
    ext j; simp [Pi.single_apply, eq_comm]
  have h0 : (0 : κ → ℝ) ∈ conev v := ⟨fun _ => 0, fun _ => le_rfl, by simp⟩
  have hu : u < 0 := by simpa using hfb 0 h0
  have hnn : ∀ b ∈ conev v, 0 ≤ f b := by
    intro b hb
    by_contra hneg
    push Not at hneg
    have hr : 0 ≤ (u - 1) / f b := (div_pos_of_neg_of_neg (by linarith) hneg).le
    have := hfb _ (conev_smul v hb hr)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
    linarith
  refine ⟨fun k => f (Pi.single k 1), fun i => ?_, ?_⟩
  · rw [← hrep]; exact hnn _ (conev_gen v i)
  · rw [← hrep]; linarith
end ChoiceCDLP.Efficient.CDZ
namespace ChoiceCDLP.Efficient.CDZ
open ChoiceCDLP.Efficient

/-- index of coordinates: legs `inl i`, `inr 0` (time), `inr 1` (value). -/
abbrev K (m : ℕ) := Fin m ⊕ Fin 2

abbrev Idx (m n : ℕ) := (Finset (Fin n) ⊕ Fin m) ⊕ Bool

noncomputable def gen {m n : ℕ} (N : ChoiceNetwork m n) (lam : ℝ) (c : Fin m → ℝ) (τ z : ℝ) :
    Idx m n → K m → ℝ
  | Sum.inl (Sum.inl S) => Sum.elim (fun i => lam * consumption N S i)
      (fun j => if j = 0 then 1 else lam * revenue N S)
  | Sum.inl (Sum.inr i) => Pi.single (Sum.inl i) 1
  | Sum.inr false => Sum.elim (fun i => - c i) (fun j => if j = 0 then -τ else -z)
  | Sum.inr true => Pi.single (Sum.inr 0) 1

lemma not_mem_gen {m n : ℕ} (N : ChoiceNetwork m n)
    (lam : ℝ) (hlam_pos : 0 < lam) (c : Fin m → ℝ) (τ : ℝ)
    (t : Finset (Fin n) → ℝ) (ht : IsCDLPOptimal N lam c τ t) :
    (Pi.single (Sum.inr 1) 1 : K m → ℝ) ∉
      conev (gen N lam c τ (cdlpObjective N lam t)) := by
  rintro ⟨a, ha, hsum⟩
  set z := cdlpObjective N lam t with hz
  have hcoord : ∀ k : K m, (Pi.single (Sum.inr 1) 1 : K m → ℝ) k =
      ∑ i, a i * gen N lam c τ z i k := by
    intro k
    rw [hsum]
    simp [Finset.sum_apply]
  have hsumidx : ∀ g : Idx m n → ℝ, ∑ i, g i =
      (∑ S : Finset (Fin n), g (Sum.inl (Sum.inl S))) + (∑ i : Fin m, g (Sum.inl (Sum.inr i)))
        + (g (Sum.inr false) + g (Sum.inr true)) := by
    intro g
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
    ring
  set tS : Finset (Fin n) → ℝ := fun S => a (Sum.inl (Sum.inl S)) with htS
  set μ : ℝ := a (Sum.inr false) with hμ
  have htS0 : ∀ S, 0 ≤ tS S := fun S => ha _
  have hμ0 : 0 ≤ μ := ha _
  have hκ0 : 0 ≤ a (Sum.inr true) := ha _
  have hν0 : ∀ i, 0 ≤ a (Sum.inl (Sum.inr i)) := fun i => ha _
  have hx : ∀ i : Fin m, ∑ S, tS S * (lam * consumption N S i) - μ * c i
      + a (Sum.inl (Sum.inr i)) = 0 := by
    intro i
    have := hcoord (Sum.inl i)
    rw [hsumidx] at this
    simp [gen, Pi.single_apply, htS, hμ] at this
    linarith
  have hy : ∑ S, tS S - μ * τ + a (Sum.inr true) = 0 := by
    have := hcoord (Sum.inr 0)
    rw [hsumidx] at this
    simp [gen, Pi.single_apply, htS, hμ] at this
    linarith
  have hw : ∑ S, tS S * (lam * revenue N S) - μ * z = 1 := by
    have := hcoord (Sum.inr 1)
    rw [hsumidx] at this
    simp [gen, Pi.single_apply, htS, hμ] at this
    linarith
  rcases hμ0.eq_or_lt with h0 | hpos
  · -- μ = 0
    have hsum0 : ∑ S, tS S ≤ 0 := by rw [← h0] at hy; linarith
    have hall : ∀ S, tS S = 0 := by
      intro S
      have h1 : ∑ S, tS S = 0 :=
        le_antisymm hsum0 (Finset.sum_nonneg (fun S _ => htS0 S))
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => htS0 S)).mp h1 S (Finset.mem_univ _)
    rw [← h0] at hw
    simp [hall] at hw
  · -- μ > 0 : scaled solution beats t
    have hfeas : IsCDLPFeasible N lam c τ (fun S => tS S / μ) := by
      refine ⟨fun S => div_nonneg (htS0 S) hpos.le, ?_, ?_⟩
      · intro i
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        have := hx i
        have h2 : ∑ S, lam * (tS S / μ) * consumption N S i
            = (∑ S, tS S * (lam * consumption N S i)) / μ := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun S _ => by ring)
        rw [h2, div_le_iff₀ hpos]
        nlinarith [hν0 i]
      · rw [← Finset.sum_div, div_le_iff₀ hpos]
        nlinarith
    have := ht.2 _ hfeas
    unfold cdlpObjective at this hz
    have h3 : ∑ S, lam * revenue N S * (tS S / μ) = (∑ S, tS S * (lam * revenue N S)) / μ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun S _ => by ring)
    rw [h3, div_le_iff₀ hpos] at this
    nlinarith

end ChoiceCDLP.Efficient.CDZ

namespace ChoiceCDLP.Efficient.CDZ
open ChoiceCDLP.Efficient

theorem main {m n : ℕ} (N : ChoiceNetwork m n)
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (c : Fin m → ℝ) (hc : 0 ≤ c) (τ : ℝ) (hτ : 0 ≤ τ)
    (t : Finset (Fin n) → ℝ) (ht : IsCDLPOptimal N lam c τ t)
    (T : Finset (Fin n)) (hT : 0 < t T) :
    ∃ (π : Fin m → ℝ) (σ : ℝ), 0 ≤ π ∧ 0 ≤ σ ∧
      (∀ S : Finset (Fin n),
        lam * revenue N S - lam * dotProduct π (consumption N S) - σ ≤ 0) ∧
      dotProduct π c + τ * σ = cdlpObjective N lam t ∧
      lam * revenue N T - lam * dotProduct π (consumption N T) - σ = 0 := by
  classical
  set z := cdlpObjective N lam t with hz
  obtain ⟨f, hf1, hf2⟩ := farkas_cone (gen N lam c τ z) _ (not_mem_gen N lam hlam_pos c τ t ht)
  have hsumK : ∀ g : K m → ℝ, ∑ k, g k = ∑ i : Fin m, g (Sum.inl i) + (g (Sum.inr 0) + g (Sum.inr 1)) := by
    intro g
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  have hω : f (Sum.inr 1) < 0 := by
    rw [hsumK] at hf2
    simpa [Pi.single_apply] using hf2
  have hfS : ∀ S, 0 ≤ ∑ i : Fin m, f (Sum.inl i) * (lam * consumption N S i) + f (Sum.inr 0)
      + f (Sum.inr 1) * (lam * revenue N S) := by
    intro S
    have := hf1 (Sum.inl (Sum.inl S))
    rw [hsumK] at this
    simpa [gen, add_assoc] using this
  have hfi : ∀ i, 0 ≤ f (Sum.inl i) := by
    intro i
    have := hf1 (Sum.inl (Sum.inr i))
    rw [hsumK] at this
    simpa [gen, Pi.single_apply] using this
  have hfy : 0 ≤ f (Sum.inr 0) := by
    have := hf1 (Sum.inr true)
    rw [hsumK] at this
    simpa [gen, Pi.single_apply] using this
  have hfb : ∑ i : Fin m, f (Sum.inl i) * c i + f (Sum.inr 0) * τ ≤ - f (Sum.inr 1) * z := by
    have := hf1 (Sum.inr false)
    rw [hsumK] at this
    simp [gen] at this
    nlinarith [this]
  set d : ℝ := - f (Sum.inr 1) with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  set π : Fin m → ℝ := fun i => f (Sum.inl i) / d with hπ
  set σ : ℝ := f (Sum.inr 0) / d with hσ
  have hπ0 : 0 ≤ π := fun i => div_nonneg (hfi i) hdpos.le
  have hσ0 : 0 ≤ σ := div_nonneg hfy hdpos.le
  have hrc : ∀ S, lam * revenue N S - lam * dotProduct π (consumption N S) - σ ≤ 0 := by
    intro S
    have h1 := hfS S
    have h2 : dotProduct π (consumption N S) = (∑ i : Fin m, f (Sum.inl i) * consumption N S i) / d := by
      simp only [dotProduct, hπ, Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have h3 : ∑ i : Fin m, f (Sum.inl i) * (lam * consumption N S i)
        = lam * ∑ i : Fin m, f (Sum.inl i) * consumption N S i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h2, hσ]
    have h4 : lam * revenue N S * d ≤ lam * (∑ i : Fin m, f (Sum.inl i) * consumption N S i)
        + f (Sum.inr 0) := by
      rw [hd]; nlinarith [h1, h3]
    have : lam * revenue N S - lam * ((∑ i : Fin m, f (Sum.inl i) * consumption N S i) / d)
        - f (Sum.inr 0) / d = (lam * revenue N S * d - lam * (∑ i : Fin m, f (Sum.inl i) * consumption N S i)
          - f (Sum.inr 0)) / d := by field_simp
    rw [this]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hdpos.le
  have hdual_le : dotProduct π c + τ * σ ≤ z := by
    have : dotProduct π c = (∑ i : Fin m, f (Sum.inl i) * c i) / d := by
      simp only [dotProduct, hπ, Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this, hσ]
    have e : (∑ i : Fin m, f (Sum.inl i) * c i) / d + τ * (f (Sum.inr 0) / d)
        = (∑ i : Fin m, f (Sum.inl i) * c i + f (Sum.inr 0) * τ) / d := by field_simp
    rw [e, div_le_iff₀ hdpos]
    nlinarith [hfb]
  -- complementary slackness
  obtain ⟨⟨ht0, htc, htτ⟩, _⟩ := ht
  have hid : ∑ S, t S * (lam * revenue N S - lam * dotProduct π (consumption N S) - σ)
      = z - dotProduct π (∑ S, (lam * t S) • consumption N S) - σ * ∑ S, t S := by
    rw [dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul, hz, cdlpObjective, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun S _ => by ring)
  have hπc : dotProduct π (∑ S, (lam * t S) • consumption N S) ≤ dotProduct π c := by
    unfold dotProduct
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (htc i) (hπ0 i))
  have hστ : σ * ∑ S, t S ≤ σ * τ := mul_le_mul_of_nonneg_left htτ hσ0
  have hle0 : ∀ S ∈ Finset.univ, t S * (lam * revenue N S - lam * dotProduct π (consumption N S) - σ) ≤ 0 :=
    fun S _ => mul_nonpos_of_nonneg_of_nonpos (ht0 S) (hrc S)
  have hsum_le : ∑ S, t S * (lam * revenue N S - lam * dotProduct π (consumption N S) - σ) ≤ 0 :=
    Finset.sum_nonpos hle0
  have hdual_ge : z ≤ dotProduct π c + τ * σ := by
    rw [hid] at hsum_le; nlinarith
  have hsum_eq : ∑ S, t S * (lam * revenue N S - lam * dotProduct π (consumption N S) - σ) = 0 := by
    rw [hid]; nlinarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hle0).mp hsum_eq T (Finset.mem_univ _)
  refine ⟨π, σ, hπ0, hσ0, hrc, le_antisymm hdual_le hdual_ge, ?_⟩
  rcases mul_eq_zero.mp hzero with h | h
  · exact absurd h hT.ne'
  · exact h

end ChoiceCDLP.Efficient.CDZ

theorem solution {m n : ℕ} (N : ChoiceCDLP.Efficient.ChoiceNetwork m n)
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (c : Fin m → ℝ) (hc : 0 ≤ c) (τ : ℝ) (hτ : 0 ≤ τ)
    (t : Finset (Fin n) → ℝ) (ht : ChoiceCDLP.Efficient.IsCDLPOptimal N lam c τ t)
    (T : Finset (Fin n)) (hT : 0 < t T) :
    ∃ (π : Fin m → ℝ) (σ : ℝ), 0 ≤ π ∧ 0 ≤ σ ∧
      (∀ S : Finset (Fin n),
        lam * ChoiceCDLP.Efficient.revenue N S
          - lam * dotProduct π (ChoiceCDLP.Efficient.consumption N S) - σ ≤ 0) ∧
      dotProduct π c + τ * σ = ChoiceCDLP.Efficient.cdlpObjective N lam t ∧
      lam * ChoiceCDLP.Efficient.revenue N T
        - lam * dotProduct π (ChoiceCDLP.Efficient.consumption N T) - σ = 0 :=
  ChoiceCDLP.Efficient.CDZ.main N lam hlam_pos hlam_le c hc τ hτ t ht T hT
