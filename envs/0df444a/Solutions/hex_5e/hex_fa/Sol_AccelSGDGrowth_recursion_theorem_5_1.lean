-- Prove2me | solution 1 for AccelSGDGrowth.recursion_theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:41:11.579167+00:00
-- url     : https://prove2.me/submissions/516e4b90-abc1-453a-bb9b-c45a9c4c096c

import Mathlib
import Definitions.hex_5c.hex_73.Def_AccelSGDGrowth_ClassF
import Definitions.hex_b1.hex_da.Def_AccelSGDGrowth_GrowthCondition
import Definitions.hex_2f.hex_47.Def_AccelSGDGrowth_IsDAMPlusRun
import Definitions.hex_b3.hex_e1.Def_AccelSGDGrowth_gapV
import Theorems.hex_22.hex_9d.Thm_AccelSGDGrowth_lemma_4_1
import Theorems.hex_5f.hex_66.Thm_AccelSGDGrowth_theorem_4_1

namespace AccelSGDGrowthRec51

open MeasureTheory AccelSGDGrowth

theorem recursion_theorem_5_1_impl {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L δ sig2 : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hδ : 0 ≤ δ) (hsig : 0 ≤ sig2)
    (hf : ClassF m L f) (a η : ℕ → ℝ) (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hratio : ∀ k : ℕ, 2 ≤ k → a k / cumWeight a k = Real.sqrt (m * L) * η k)
    (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hrun : ∀ ω : Ω, IsDAMPlusRun m a η (fun k => x k ω) (fun k => y k ω) (fun k => z k ω)
      (fun k => g k ω))
    (hgrowth : GrowthCondition μ 𝒢 f x g δ sig2)
    (hx1 : StronglyMeasurable[𝒢 1] (x 1)) (hx1int : Integrable (fun ω => ‖x 1 ω‖ ^ 2) μ)
    {xstar : EuclideanSpace ℝ (Fin d)} (hxstar : IsMinOn f Set.univ xstar)
    (k : ℕ) (hk : 2 ≤ k) :
    ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) ∂μ ≤
      (1 - Real.sqrt (m * L) * η k) *
          ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ -
        (η k - (1 + δ) * L * η k ^ 2) * ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ +
        L * η k ^ 2 * sig2 ∧
    (η k ≤ 1 / (2 * (1 + δ) * L) →
      ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) ∂μ ≤
        (1 - Real.sqrt (m * L) * η k) *
            ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ -
          η k / 2 * ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ +
          L * η k ^ 2 * sig2) ∧
    0 ≤ ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ := by
  have hk1 : 1 ≤ k := by omega
  have hL : 0 < L := hm.trans_le hmL
  have hAk : 0 < cumWeight a k := by
    unfold cumWeight
    exact Finset.sum_pos (fun i hi => ha i (Finset.mem_Icc.mp hi).1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩⟩
  have hAk_eq : cumWeight a k = cumWeight a (k - 1) + a k := by
    unfold cumWeight
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  have hrat := hratio k hk
  have hrho : cumWeight a (k - 1) / cumWeight a k = 1 - Real.sqrt (m * L) * η k := by
    rw [← hrat, hAk_eq]
    have hne : cumWeight a (k - 1) + a k ≠ 0 := by linarith
    field_simp [hne]; ring
  have hsq : a k ^ 2 / (2 * cumWeight a k ^ 2 * m) = L * η k ^ 2 / 2 := by
    have h1 : (a k / cumWeight a k) ^ 2 = m * L * η k ^ 2 := by
      rw [hrat, mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : a k ^ 2 / (2 * cumWeight a k ^ 2 * m) = (a k / cumWeight a k) ^ 2 / (2 * m) := by
      field_simp [hAk.ne', hm.ne']
    rw [h2, h1]; field_simp [hm.ne']
  have h41 := theorem_4_1 hm hmL hδ hsig hf a η ha x y z g hrun hgrowth hx1 hx1int hxstar k hk1
  have h1 : ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) ∂μ ≤
      (1 - Real.sqrt (m * L) * η k) *
          ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ -
        (η k - (1 + δ) * L * η k ^ 2) * ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ +
        L * η k ^ 2 * sig2 := by
    rw [hrho] at h41
    have hc1 : η k - (1 + δ) * L * η k ^ 2 / 2 - (1 + δ) * a k ^ 2 / (2 * cumWeight a k ^ 2 * m) =
        η k - (1 + δ) * L * η k ^ 2 := by
      have hsub : (1 + δ) * a k ^ 2 / (2 * cumWeight a k ^ 2 * m) =
          (1 + δ) * (a k ^ 2 / (2 * cumWeight a k ^ 2 * m)) := by ring
      rw [hsub, hsq]; ring
    have hc2 : L * η k ^ 2 / 2 + a k ^ 2 / (2 * cumWeight a k ^ 2 * m) = L * η k ^ 2 := by
      rw [hsq]; ring
    rw [hc1, hc2] at h41
    exact h41
  have h2 : η k ≤ 1 / (2 * (1 + δ) * L) →
      ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) ∂μ ≤
        (1 - Real.sqrt (m * L) * η k) *
            ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ -
          η k / 2 * ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ +
          L * η k ^ 2 * sig2 := by
    intro hη
    have hη_pos : 0 < η k := by
      have hpos : 0 < a k / cumWeight a k := div_pos (ha k hk1) hAk
      rw [hrat] at hpos
      exact (mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr (mul_pos hm hL))).mp hpos
    have hcoef : η k / 2 ≤ η k - (1 + δ) * L * η k ^ 2 := by
      have hden : 0 < 2 * (1 + δ) * L := by positivity
      have hmul : (2 * (1 + δ) * L) * η k ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hη hden.le
        rwa [mul_one_div_cancel hden.ne'] at this
      nlinarith
    have hgnn : 0 ≤ ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ :=
      integral_nonneg fun ω => sq_nonneg _
    nlinarith [h1, hcoef, hgnn]
  have h3 : 0 ≤ ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ := by
    refine integral_nonneg fun ω => ?_
    show (0 : ℝ) ≤ gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k
    unfold gapV
    have hfx : f xstar ≤ f (y k ω) := hxstar (Set.mem_univ _)
    have hk_sub : 1 ≤ k - 1 := by omega
    have hlow := (lemma_4_1 hm a (fun j => x j ω) (fun j => g j ω) (k - 1) hk_sub
      (fun i hi => ha i (Finset.mem_Icc.mp hi).1)
      (-(∑ i ∈ Finset.Icc 1 (k - 1), a i • g i ω)) rfl
      (fun u => ∑ i ∈ Finset.Icc 1 (k - 1), a i * inner ℝ (g i ω) (u - x i ω) +
        phi m a (fun j => x j ω) (k - 1) u) (fun _ => rfl)).2.2 L f xstar hmL hf hxstar
    rw [Nat.sub_add_cancel hk1] at hlow
    dsimp only; linarith
  exact ⟨h1, h2, h3⟩

end AccelSGDGrowthRec51

open MeasureTheory AccelSGDGrowth

theorem solution {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L δ sig2 : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hδ : 0 ≤ δ) (hsig : 0 ≤ sig2)
    (hf : ClassF m L f) (a η : ℕ → ℝ) (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hratio : ∀ k : ℕ, 2 ≤ k → a k / cumWeight a k = Real.sqrt (m * L) * η k)
    (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hrun : ∀ ω : Ω, IsDAMPlusRun m a η (fun k => x k ω) (fun k => y k ω) (fun k => z k ω)
      (fun k => g k ω))
    (hgrowth : GrowthCondition μ 𝒢 f x g δ sig2)
    (hx1 : StronglyMeasurable[𝒢 1] (x 1)) (hx1int : Integrable (fun ω => ‖x 1 ω‖ ^ 2) μ)
    {xstar : EuclideanSpace ℝ (Fin d)} (hxstar : IsMinOn f Set.univ xstar)
    (k : ℕ) (hk : 2 ≤ k) :
    ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) ∂μ ≤
      (1 - Real.sqrt (m * L) * η k) *
          ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ -
        (η k - (1 + δ) * L * η k ^ 2) * ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ +
        L * η k ^ 2 * sig2 ∧
    (η k ≤ 1 / (2 * (1 + δ) * L) →
      ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) ∂μ ≤
        (1 - Real.sqrt (m * L) * η k) *
            ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ -
          η k / 2 * ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ +
          L * η k ^ 2 * sig2) ∧
    0 ≤ ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar k ∂μ :=
  AccelSGDGrowthRec51.recursion_theorem_5_1_impl hm hmL hδ hsig hf a η ha hratio x y z g
    hrun hgrowth hx1 hx1int hxstar k hk
