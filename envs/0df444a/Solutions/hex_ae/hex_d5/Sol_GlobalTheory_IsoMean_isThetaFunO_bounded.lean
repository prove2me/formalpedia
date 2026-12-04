-- Prove2me | solution 1 for GlobalTheory.IsoMean.isThetaFunO_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:28:26.488501+00:00
-- url     : https://prove2.me/submissions/16969b4e-a1b4-4464-9f38-14b09720ac53

import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousIsotropicSandwichMeanTranslation
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IsoMean
namespace GlobalTheory.IsoMean
theorem _root_.solution {D : D7} (V W : HSp D) (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1))
    (F : WO V W → ℂ) (hF : IsThetaFunO ψ V W F) : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C := by
  obtain ⟨-, -, -, -, -, K, hK, hKc⟩ := GlobalTheory.MixModel.lattice_Mx D W.rank V.rank
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.cont.continuousOn
  refine ⟨C, fun x => ?_⟩
  obtain ⟨γ, ⟨γ', rfl⟩, hx⟩ := hKc x
  have hq := hF.quasi γ' x
  have e : (((incA D).toAddMonoidHom.mapMatrix (m := Fin W.rank) (n := Fin V.rank)) γ') = ratW W V γ' := rfl
  rw [e] at hx
  have h1 := hψ.1.2.1 (-(symplOH V W (ratW W V γ') x))
  have := hC _ hx
  rw [hq, norm_mul, h1, one_mul] at this
  exact this
end GlobalTheory.IsoMean
