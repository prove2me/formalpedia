-- Prove2me | solution 1 for UpperTheory.Lit.Cusp.average_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:56:54.916824+00:00
-- url     : https://prove2.me/submissions/cf0f65b0-f670-4411-8ea0-b40c3c2f62dc

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
import Definitions.hex_ee.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvEig
import Definitions.hex_e3.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvAssoc
import Definitions.hex_99.hex_d8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BandCc
import Definitions.hex_15.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_KillsOfIdem
import Definitions.hex_50.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BandKill
import Definitions.hex_89.hex_2e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Unfold
import Definitions.hex_03.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_EqZeroOfTest
import Definitions.hex_b9.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Abstract
import Theorems.hex_85.hex_16.Thm_UpperTheory_Lit_Cusp_conv_assoc
import Theorems.hex_38.hex_fa.Thm_UpperTheory_Lit_Cusp_conv_average
import Theorems.hex_ae.hex_7d.Thm_UpperTheory_Lit_Cusp_conv_band
import Theorems.hex_f4.hex_b5.Thm_UpperTheory_Lit_Cusp_conv_isEig
import Theorems.hex_ed.hex_4b.Thm_UpperTheory_Lit_Cusp_eq_zero_of_test
import Theorems.hex_e2.hex_cc.Thm_UpperTheory_Lit_Cusp_isBand_of_compact
import Theorems.hex_d2.hex_0b.Thm_UpperTheory_Lit_Cusp_kills_of_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter UpperTheory.Lit.Cusp
open scoped Topology
namespace UpperTheory.Lit.Cusp
theorem _root_.solution :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
      [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (N : Set G) (a : ℝ → G) (H : G → ℝ)
      (ν : Measure G) [IsFiniteMeasureOnCompacts ν], ν Nᶜ = 0 → (∀ m ∈ N, ν.map (fun x => m * x) = ν) →
      IsRay N a H → ∀ e f : G → ℂ, Continuous e → Integrable e μ → Continuous f → Integrable f μ →
        (∀ x, conv μ e e x = e x) → (∀ x, conv μ e f x = f x) →
        ∀ x, (Continuous fun y => ∫ m, f (x * m * y) ∂ν) → ∀ y, ∫ m, f (x * m * y) ∂ν = 0 := by
  intro G _ _ _ _ _ _ _ _ μ _ N a H ν _ hν hinv hray e f hec hei hfc hfi hee hef x hcont
  have hKe : Kills μ N a e := kills_of_idem G μ N a H e hray hec hei hee
  have hKf : Kills μ N a f := by
    intro s C h hh z
    rw [conv_assoc G μ e f h C hec hei hfc hfi hh.1 hh.2.1 hef z]
    exact hKe s _ _ (conv_isEig G μ N a f h s C hfi hh) z
  refine eq_zero_of_test G μ (fun y => ∫ m, f (x * m * y) ∂ν) hcont ?_
  intro ψ hψ hψc
  rw [← conv_average G μ N a H ν hν hinv hray f ψ hfc hfi hψ hψc x]
  exact conv_band G μ N a H f _ hray hfc hfi hKf
    (isBand_of_compact G N a H ν hν hinv hray ψ hψ hψc).1 x
end UpperTheory.Lit.Cusp
