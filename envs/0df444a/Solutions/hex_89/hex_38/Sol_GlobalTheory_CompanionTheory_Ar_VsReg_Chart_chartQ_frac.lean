-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.VsReg.Chart.chartQ_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:39:25.596193+00:00
-- url     : https://prove2.me/submissions/fd148184-ffd3-4e9d-9086-4e7206717842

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
import Theorems.hex_46.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_VsReg_Chart_aeval_eq_ratio
import Theorems.hex_22.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_VsReg_Chart_coe_ev
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
variable [Algebra ℚ Ω]
namespace GlobalTheory.CompanionTheory.Ar.VsReg.Chart
theorem _root_.solution {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} (hBir : Birational y) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (x : Ω) : ∃ a ∈ chartQ y c, ∃ b ∈ chartQ y c, b ≠ 0 ∧ x * b = a := by
  obtain ⟨d, g, h, hg, hh, h0, e⟩ := hBir x
  have hT : (∏ k, y ⟨k, c k⟩ ^ d k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k)
  rw [aeval_eq_ratio hc hg, aeval_eq_ratio hc hh] at e
  rw [aeval_eq_ratio hc hh] at h0
  refine ⟨_, (ev y c g).2, _, (ev y c h).2, ?_, ?_⟩
  · change ((ev y c h : chartQ y c) : Ω) ≠ 0
    rw [coe_ev]
    exact left_ne_zero_of_mul h0
  · change x * ((ev y c h : chartQ y c) : Ω) = ((ev y c g : chartQ y c) : Ω)
    rw [coe_ev, coe_ev]
    apply mul_right_cancel₀ hT
    linear_combination -e
end GlobalTheory.CompanionTheory.Ar.VsReg.Chart
