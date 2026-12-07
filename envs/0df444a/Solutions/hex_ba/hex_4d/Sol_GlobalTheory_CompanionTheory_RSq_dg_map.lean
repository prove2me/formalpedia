-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSq.dg_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:25:46.245503+00:00
-- url     : https://prove2.me/submissions/71f0f69a-284a-41e0-9e29-13442ac6454d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSum
import Definitions.hex_f7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalType
import Theorems.hex_84.hex_07.Thm_GlobalTheory_CompanionTheory_RSq_map_dg
import Theorems.hex_e0.hex_45.Thm_GlobalTheory_CompanionTheory_RSq_coe_pu
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift toReal)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSq
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical UpperHalfPlane
namespace GlobalTheory.CompanionTheory.RSq
theorem _root_.solution {v : Pl} {ϖ : (Qv v)ˣ} (hϖ : (ϖ : Qv v) = (pOf v : ℕ)) {P : ℚˣ} (hP : (P : ℚ) = (pOf v : ℕ)) :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ (Qv v)) (dg2 1 P) = dg2 1 ϖ := by
  have : Units.map (algebraMap ℚ (Qv v)).toMonoidHom P = ϖ := Units.ext ((coe_pu hP).trans hϖ.symm)
  rw [map_dg, map_one, this]
end GlobalTheory.CompanionTheory.RSq
