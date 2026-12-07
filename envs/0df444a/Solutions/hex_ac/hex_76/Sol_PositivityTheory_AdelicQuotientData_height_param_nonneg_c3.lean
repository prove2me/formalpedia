-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.height_param_nonneg.c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:36:30.888533+00:00
-- url     : https://prove2.me/submissions/4768b10a-6854-43ba-bba8-78b6f3a51fb0

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_70.hex_a1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightParamNonneg
import Theorems.hex_74.hex_5e.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_dt_mul
import Theorems.hex_3d.hex_ed.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_dt_scalar
import Theorems.hex_63.hex_49.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_height_scalar_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.height_param_nonneg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.height_param_nonneg
theorem _root_.solution (hD : D0) (t : ℝ) (g : GA E k) {ξ : Fin k → E} (hξ : ξ ≠ 0) :
    ht (splitCentre E k t * g) ξ = ht g ξ := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact hξ (Subsingleton.elim _ _)
  rw [GlobalTheory.CuspRep.CuspidalL2GL.splitCentre_eq_scalar]
  set c := infId E (expU fun _ : InfinitePlace E => (t : ℂ))
  have hM : 0 < (GroundTheory.Global.IdeleGroup.ideleModule E c : ℝ) := (GroundTheory.Global.IdeleGroup.ideleModule E c).2
  unfold ht
  rw [height_scalar_mul c g hξ, dt_mul hD, dt_scalar,
    Real.mul_rpow (pow_nonneg hM.le _) ((hD E k).1 g).le, Real.pow_rpow_inv_natCast hM.le hk]
  exact mul_div_mul_left _ _ hM.ne'
end PositivityTheory.AdelicQuotientData.height_param_nonneg
