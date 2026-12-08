-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PcFc.MeanBlocks.setIntegral_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:39:09.000476+00:00
-- url     : https://prove2.me/submissions/07a4dd35-beec-42da-9efd-a1ff68eff544

import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
import Definitions.hex_b8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorOneVariablePreservesSqNormOrthogonal
import Definitions.hex_7d.hex_d4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_BoxIntegrals_MeanBlocks
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.PcFc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcFc GlobalTheory.CompanionTheory.PcFc.MeanBlocks
variable {D : D7} {n ρ p : ℕ}
namespace GlobalTheory.CompanionTheory.PcFc.MeanBlocks
theorem _root_.solution {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    [BorelSpace A] [BorelSpace B] [SecondCountableTopology A] [SecondCountableTopology B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] {s : Set A} {t : Set B} (hs : μ s = 1) (ht : ν t = 1)
    (f : A × B → ℂ) (hf : Continuous f) {C : ℝ} (hC : ∀ u, ‖f u‖ ≤ C) :
    ∫ u in s ×ˢ t, f u ∂(μ.prod ν) = ∫ a in s, ∫ b in t, f (a, b) ∂ν ∂μ := by
  refine setIntegral_prod f (Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable (.of_forall hC))
  rw [Measure.prod_prod, hs, ht, one_mul]
  exact ENNReal.one_ne_top
end GlobalTheory.CompanionTheory.PcFc.MeanBlocks
