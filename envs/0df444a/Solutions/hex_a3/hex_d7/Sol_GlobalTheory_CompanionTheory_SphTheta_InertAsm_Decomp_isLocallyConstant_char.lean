-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.InertAsm.Decomp.isLocallyConstant_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:02:09.082465+00:00
-- url     : https://prove2.me/submissions/9642f03b-e185-4aed-81af-fff8d5dde164

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Definitions.hex_d3.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantSeparatingSubalgebraStatement
import Definitions.hex_4c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionWhittakerFormula
import Theorems.hex_01.hex_30.Thm_GroundTheory_LocalField_isOpen_valBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertAsm GlobalTheory.CompanionTheory.SphTheta.InertAsm.Decomp
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GlobalTheory.CompanionTheory.SphTheta.InertAsm.Decomp
theorem _root_.solution {χ : AddChar K Circle} (hχ : IsStd χ) :
    IsLocallyConstant (χ : K → Circle) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
  have h := isTrivialOn_addCharConductor hχ.1 hχ.2.1
  have ho : IsOpen {y : K | y - a ∈ valBall K (addCharConductor χ)} :=
    (isOpen_valBall (addCharConductor χ)).preimage (continuous_id.sub continuous_const)
  filter_upwards [ho.mem_nhds (show a - a ∈ valBall K (addCharConductor χ) by
    rw [sub_self]; exact zero_mem _)] with y hy
  have h1 : χ (y - a) = 1 := h _ hy
  calc χ y = χ ((y - a) + a) := by rw [sub_add_cancel]
    _ = χ a := by rw [AddChar.map_add_eq_mul, h1, one_mul]
end GlobalTheory.CompanionTheory.SphTheta.InertAsm.Decomp
