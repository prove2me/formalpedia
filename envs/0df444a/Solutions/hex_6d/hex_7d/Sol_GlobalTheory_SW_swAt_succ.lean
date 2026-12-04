-- Prove2me | solution 1 for GlobalTheory.SW.swAt_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:06:48.417157+00:00
-- url     : https://prove2.me/submissions/37f6a2d7-1105-43c3-94a2-6c7ca100b9c1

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
import Theorems.hex_92.hex_fe.Thm_GlobalTheory_SW_Step_bound_step
import Theorems.hex_33.hex_8e.Thm_GlobalTheory_SW_Base_classSum_congr
import Theorems.hex_c0.hex_30.Thm_GlobalTheory_SW_Base_gidx_stdL
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_d0.hex_8e.Thm_GlobalTheory_SW_twist_admissible
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_T_exists_good_split_prime_cmField
import Theorems.hex_26.hex_81.Thm_GlobalTheory_T_twisted_siegelWeil_difference_bounded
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
open GlobalTheory.SW.Step
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Finset (E →+* ℂ)), IsType Ψ → ∀ (n N : ℕ), Even n → 4 * (N + 1) < n → SWAt Ψ n N → SWAt Ψ n (N + 1) := by
  intro E _ _ _ Ψ hΨ n N hn hN hSW M R φ h Z hZ
  obtain ⟨C, hC⟩ := GlobalTheory.T.twisted_siegelWeil_difference_bounded E Ψ hΨ n N hn hN hSW M R φ h
  obtain ⟨k, rfl⟩ := hn
  have ek : ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
  simp only [ek, Real.rpow_natCast] at hC
  obtain ⟨q, P, hP⟩ := GlobalTheory.T.exists_good_split_prime_cmField E (R * M) (Nat.mul_pos h.pos.2 h.pos.1)
  have hq : (1 : ℝ) < q := by exact_mod_cast hP.1.one_lt
  set θ : ℝ := (q : ℝ) ^ k * (1 + (q : ℝ) ^ (N + 1)) / ((q : ℝ) ^ (k + k) + (q : ℝ) ^ (N + 1))
    with hθ
  have θ0 : 0 ≤ θ := by positivity
  have θ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity), pow_add _ k k]
    have a : (q : ℝ) ^ (N + 1) < (q : ℝ) ^ k := pow_lt_pow_right₀ hq (by omega)
    have b : (1 : ℝ) < (q : ℝ) ^ k := one_lt_pow₀ hq (by omega)
    nlinarith [mul_pos (sub_pos.2 a) (sub_pos.2 b)]
  have key : ∀ m : ℕ, ∀ 𝔛 : Lt E (N + 1), 𝔛.FG → Agree (R * M) 𝔛 (stdL E (N + 1)) →
      ∀ Z ∈ Hn Ψ (N + 1),
      gidx 𝔛 ^ k * ‖swd Ψ M (twist R 𝔛 φ) Z 0 0‖ * detIm Z ^ k ≤ θ ^ m * C := by
    intro m
    induction m with
    | zero => simpa using hC
    | succ m ih =>
      intro 𝔛 h1 h2 Z hZ
      rw [pow_succ', mul_assoc θ]
      exact bound_step hΨ N.succ_pos hN h hP ih 𝔛 h1 h2 Z hZ
  have s1 : (stdL E (N + 1)).FG := Submodule.fg_span (Set.finite_range _)
  have s2 : Agree (R * M) (stdL E (N + 1)) (stdL E (N + 1)) :=
    ⟨1, one_pos, Nat.coprime_one_left _, by simp, by simp⟩
  have lim : Tendsto (fun m : ℕ => θ ^ m * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one θ0 θ1).mul_const C
  have le0 := ge_of_tendsto' lim fun m => key m _ s1 s2 Z hZ
  rw [Base.gidx_stdL, one_pow, one_mul] at le0
  have z : ‖swd Ψ M (twist R (stdL E (N + 1)) φ) Z 0 0‖ ≤ 0 :=
    nonpos_of_mul_nonpos_left le0 (pow_pos (detIm_pos hZ) k)
  rw [← norm_le_zero_iff.1 z]
  exact Base.classSum_congr fun Λ hΛ => by
    rw [(twist_admissible E _ _ M R φ _ h s1 s2).2.1 Λ hΛ]
end GlobalTheory.SW
