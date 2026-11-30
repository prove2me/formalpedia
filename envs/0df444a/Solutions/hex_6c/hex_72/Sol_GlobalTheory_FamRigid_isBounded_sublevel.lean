-- Prove2me | solution 1 for GlobalTheory.FamRigid.isBounded_sublevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:51:00.753313+00:00
-- url     : https://prove2.me/submissions/cf0cdddb-c1c0-4301-9377-646f83f07d09

import Mathlib
import Definitions.hex_7d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUniqueStatement
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEqNsmulOfDvdPairing
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_40.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_InversionStatement
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_99.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UniformizationPeriodLatticeChange
import Theorems.hex_25.hex_28.Thm_GlobalTheory_FamRigid_re_eq_imForm
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix nonZeroDivisors
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
open GlobalTheory GlobalTheory.FamRigid
namespace GlobalTheory.FamRigid
theorem _root_.solution {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ)
    (hp : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) (c : ℝ) :
    Bornology.IsBounded {z : Fin g → ℂ | (hermForm Hm z z).re ≤ c} := by
  have hc : Continuous fun z : Fin g → ℂ => (hermForm Hm z z).re := by
    unfold hermForm
    refine Complex.continuous_re.comp ?_
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  obtain ⟨m, hm, hle⟩ := (isCompact_sphere (0 : Fin g → ℂ) 1).exists_forall_le' hc.continuousOn
    (a := 0) (fun b hb => hp b (by rintro rfl; simp at hb))
  refine (Metric.isBounded_closedBall (x := (0 : Fin g → ℂ)) (r := 1 + c / m)).subset ?_
  intro z hz
  simp only [Set.mem_setOf_eq] at hz
  rw [mem_closedBall_zero_iff]
  by_cases h0 : z = 0
  · subst h0
    have : 0 ≤ c := by simpa [hermForm] using hz
    have := div_nonneg this hm.le
    simp only [norm_zero]
    linarith
  · have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
    have h1 := hle ((‖z‖⁻¹ : ℝ) • z) (by simp [norm_smul, hn.ne'])
    have h2 : (hermForm Hm ((‖z‖⁻¹ : ℝ) • z) ((‖z‖⁻¹ : ℝ) • z)).re =
        ‖z‖⁻¹ * ‖z‖⁻¹ * (hermForm Hm z z).re := by
      rw [re_eq_imForm, re_eq_imForm, smul_comm, map_smul, map_smul, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, _root_.mul_assoc]
    rw [h2] at h1
    have h3 : m * (‖z‖ * ‖z‖) ≤ c := by
      have := mul_le_mul_of_nonneg_right h1 (mul_pos hn hn).le
      refine this.trans (le_trans (le_of_eq ?_) hz)
      field_simp
    have h4 : ‖z‖ * ‖z‖ ≤ c / m := by
      rw [le_div_iff₀ hm]; linarith
    nlinarith
end GlobalTheory.FamRigid
