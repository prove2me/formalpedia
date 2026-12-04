-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Cpt.bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:55:56.79294+00:00
-- url     : https://prove2.me/submissions/2d207714-91d7-4e52-98d6-a3f2d8bbd7db

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ThK.Dbl
namespace Cpt
theorem _root_.solution (h : Cpt σ J) {f : UA σ J → ℂ} (hc : Continuous f) (hi : ∀ γ ∈ ratU σ J, ∀ g, f (γ * g) = f g) :
    ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C := by
  obtain ⟨Ω, hΩ, cov⟩ := h.cov
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun g => ?_⟩
  obtain ⟨γ, hγ, hg⟩ := cov g
  exact hi γ hγ g ▸ hC _ hg
end Cpt
end GlobalTheory.ThK.Dbl
