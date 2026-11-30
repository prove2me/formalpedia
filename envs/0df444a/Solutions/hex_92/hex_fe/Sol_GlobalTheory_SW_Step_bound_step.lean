-- Prove2me | solution 1 for GlobalTheory.SW.Step.bound_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:36.672391+00:00
-- url     : https://prove2.me/submissions/e797e859-f47b-4b3d-90d6-2459d74d712e

import Mathlib
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_b4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionSiegelParabolicExplicit
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionCommPositiveUnitaryGroupStatement
import Definitions.hex_25.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionLevelSupNormUniformInLatticeStatement
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilDifferenceAutomorphyLinearityStatement
import Definitions.hex_e7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsGoodSplitPrimeCmFieldStatement
import Definitions.hex_83.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NeBotOfNorm
import Definitions.hex_7e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ClassSumNbStatement
import Definitions.hex_4e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TwistAdmissible
import Definitions.hex_69.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TwistedSiegelWeilDifferenceBoundedStatement
import Definitions.hex_9b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeckeRelationAdmissibleFamilyPointwiseStatement
import Definitions.hex_e5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilFormulaDegreeSucc
import Theorems.hex_e4.hex_6a.Thm_GlobalTheory_SW_Step_detIm_pos
import Theorems.hex_5f.hex_62.Thm_GlobalTheory_SW_Step_imH_add
import Theorems.hex_fa.hex_1d.Thm_GlobalTheory_SW_Step_hecke_swd
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_d0.hex_8e.Thm_GlobalTheory_SW_twist_admissible
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SW.rowEmb_apply
attribute [local simp] GlobalTheory.spanCovol_bot



set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory.SW Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Step
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Finset (E →+* ℂ)} {n N : ℕ}
namespace GlobalTheory.SW.Step
theorem _root_.solution (hΨ : IsType Ψ) {k : ℕ} (hN0 : 0 < N) (hN : 4 * N < k + k) {M R q : ℕ}
    {P : Ideal (𝓞 E)} {φ : Fam E (k + k) N} (h : admitted M R φ) (hP : GoodPrime (R * M) q P) {S : ℝ}
    (hS : ∀ 𝔛 : Lt E N, 𝔛.FG → Agree (R * M) 𝔛 (stdL E N) → ∀ Z ∈ Hn Ψ N,
      gidx 𝔛 ^ k * ‖swd Ψ M (twist R 𝔛 φ) Z 0 0‖ * detIm Z ^ k ≤ S)
    (𝔛 : Lt E N) (h1 : 𝔛.FG) (h2 : Agree (R * M) 𝔛 (stdL E N)) (Z : CM Ψ N N)
    (hZ : Z ∈ Hn Ψ N) :
    gidx 𝔛 ^ k * ‖swd Ψ M (twist R 𝔛 φ) Z 0 0‖ * detIm Z ^ k ≤
      (q : ℝ) ^ k * (1 + (q : ℝ) ^ N) / ((q : ℝ) ^ (k + k) + (q : ℝ) ^ N) * S := by
  obtain ⟨A, XA, XB, β, hA, hX, hid⟩ := hecke_swd hΨ ⟨k, rfl⟩ hN h hP h1 h2
  have hq1 : 1 < q := hP.1.one_lt
  have hq : (1 : ℝ) < q := by exact_mod_cast hq1
  have hqN : (1 : ℝ) < (q : ℝ) ^ N := one_lt_pow₀ hq hN0.ne'
  have hA' : (A : ℝ) * ((q : ℝ) - 1) = (q : ℝ) ^ N - 1 := by
    have := congrArg (Nat.cast : ℕ → ℝ) hA
    rwa [Nat.cast_mul, Nat.cast_sub hq1.le, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
      Nat.cast_pow, Nat.cast_one] at this
  have hg : 0 < gidx 𝔛 := (twist_admissible E _ N M R φ 𝔛 h h1 h2).2.2.2.1
  have hd := detIm_pos hZ
  set w : ℝ := gidx 𝔛 ^ k * detIm Z ^ k with hw
  have hw0 : 0 < w := by positivity
  have hqk : (0 : ℝ) < (q : ℝ) ^ k := by positivity
  have hAi : ∀ i, (q : ℝ) ^ k * (w * ‖swd Ψ M (twist R (XA i) φ) Z 0 0‖) ≤ S := fun i => by
    have := hS _ (hX i).1 (hX i).2.1 Z hZ
    rw [(hX i).2.2.1, mul_pow] at this
    exact le_of_eq_of_le (by rw [hw]; ring) this
  have hBi : ∀ i j, w * ‖swd Ψ M (twist R (XB i) φ) (fun τ => Z τ + (β i j).map τ.1) 0 0‖ ≤
      (q : ℝ) ^ k * S := fun i j => by
    have hi := imH_add Z ((hX i).2.2.2.2.2.2 j)
    have := hS _ (hX i).2.2.2.1 (hX i).2.2.2.2.1 (fun τ => Z τ + (β i j).map τ.1)
      (fun τ => by simp only [hi]; exact hZ τ)
    have e : detIm (fun τ : Ψ => Z τ + (β i j).map τ.1) = detIm Z := by simp only [detIm, hi]
    rw [e] at this
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left this hqk.le)
    rw [hw, ← (hX i).2.2.2.2.2.1, mul_pow]; ring
  have hn := congrArg norm (hid Z hZ)
  have n1 : ‖((q : ℂ) ^ N - 1) * ((q : ℂ) ^ (k + k) + (q : ℂ) ^ N)‖ =
      ((q : ℝ) ^ N - 1) * ((q : ℝ) ^ (k + k) + (q : ℝ) ^ N) := by
    rw [← Real.norm_of_nonneg (r := ((q : ℝ) ^ N - 1) * ((q : ℝ) ^ (k + k) + (q : ℝ) ^ N))
      (mul_nonneg (by linarith) (by positivity)), ← Complex.norm_real]
    push_cast; rfl
  have n2 : ‖(q : ℂ) - 1‖ = (q : ℝ) - 1 := by
    rw [← Real.norm_of_nonneg (r := (q : ℝ) - 1) (by linarith), ← Complex.norm_real]
    push_cast; rfl
  rw [norm_mul, n1, norm_mul, n2] at hn
  have hle : w * ‖(q : ℂ) ^ (k + k) * ∑ i, swd Ψ M (twist R (XA i) φ) Z 0 0 +
      ∑ i, ∑ j, swd Ψ M (twist R (XB i) φ) (fun τ => Z τ + (β i j).map τ.1) 0 0‖ ≤
      A * ((q : ℝ) ^ k * (1 + (q : ℝ) ^ N) * S) := by
    calc _ ≤ w * ((q : ℝ) ^ (k + k) * ∑ i, ‖swd Ψ M (twist R (XA i) φ) Z 0 0‖ +
          ∑ i, ∑ j, ‖swd Ψ M (twist R (XB i) φ) (fun τ => Z τ + (β i j).map τ.1) 0 0‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hw0.le
          · rw [norm_mul, norm_pow, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ = (∑ i, (q : ℝ) ^ k * ((q : ℝ) ^ k * (w * ‖swd Ψ M (twist R (XA i) φ) Z 0 0‖))) +
          ∑ i, ∑ j, w * ‖swd Ψ M (twist R (XB i) φ) (fun τ => Z τ + (β i j).map τ.1) 0 0‖ := by
          simp only [← Finset.mul_sum]; ring
      _ ≤ (∑ _i : Fin A, (q : ℝ) ^ k * S) + ∑ _i : Fin A, ∑ _j : Fin (q ^ N), (q : ℝ) ^ k * S :=
          add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAi i) hqk.le)
            (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hBi i j)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 hqN)
  have := mul_le_mul_of_nonneg_left hle (sub_pos.2 hq).le
  rw [mul_left_comm, ← hn, ← mul_assoc ((q : ℝ) - 1), mul_comm ((q : ℝ) - 1), hA'] at this
  exact le_of_eq_of_le (by rw [hw]; ring) this
end GlobalTheory.SW.Step
