-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.VsReg.Chart.aeval_ratio_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:19:32.804579+00:00
-- url     : https://prove2.me/submissions/1a657675-e1c1-46be-ae1b-b737a1bae518

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
import Definitions.hex_2b.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFibreNormDehomRoots
import Definitions.hex_1e.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscComponentGrowth
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_50.hex_d4.Thm_GlobalTheory_GenDescent_Compat_ratio
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_ratio
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_UT_CoefField_HE_ratio
import Theorems.hex_ba.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_aeval_eq_zero_of_mem_c09c845f33cd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.VsReg GlobalTheory.CompanionTheory.Ar.VsReg.Chart
open GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.Targets
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.VsReg.Chart
theorem _root_.solution {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} {F : MRing ι} (hF : F ∈ mCoordIdeal y) :
    MvPolynomial.aeval (ratio y c) F = 0 := by
  have e : ratio y c = fun p => y p * (y ⟨p.1, c p.1⟩)⁻¹ := funext fun p => div_eq_mul_inv _ _
  have h := FibreNormDehomRoots.aeval_eq_zero_of_mem hF (fun k => (y ⟨k, c k⟩)⁻¹)
  beta_reduce at h
  rw [e]
  exact h
end GlobalTheory.CompanionTheory.Ar.VsReg.Chart
