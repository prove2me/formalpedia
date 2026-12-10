-- Prove2me | solution 1 for GlobalTheory.Unf.Flat.flatLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T09:18:12.938071+00:00
-- url     : https://prove2.me/submissions/2b14868a-5f28-48dd-ae17-51ee70e8bfc2

import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_9e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaOfHeisenbergIntertwinerBoundedAtZeroStatement
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapIntertwinesCoreHeisenbergOperatorsStatement
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapIntegrableAndBoundedLinearFormStatement
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_28.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctions
import Theorems.hex_c4.hex_a5.Thm_GlobalTheory_Unf_Flat_continuous_coreMap
import Theorems.hex_95.hex_b8.Thm_GlobalTheory_Unf_Flat_coreMap_finPart
import Theorems.hex_6f.hex_d8.Thm_GlobalTheory_Unf_Flat_coreMap_infPart
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8a.hex_1e.Thm_GlobalTheory_AdelicU_exists_isInfFam
import Theorems.hex_8c.hex_f0.Thm_GlobalTheory_T_flatMap_integrable_and_bounded_linearForm
import Theorems.hex_c9.hex_f5.Thm_GlobalTheory_T_flatMap_intertwines_core_heisenbergOperators
import Theorems.hex_f6.hex_54.Thm_GlobalTheory_T_theta_of_heisenberg_intertwiner_bounded_at_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.Flat
variable {D : D7}
namespace GlobalTheory.Unf.Flat
theorem _root_.solution : ∀ D : D7, FlatLaw D := by
  intro D ψ hψ V V₀ W W₀ ρ σ dV dW vS vT vU x hx y Ψ hΨ
  obtain ⟨θ, hθ⟩ := GlobalTheory.AdelicU.exists_isInfFam D
  have hF := GlobalTheory.T.flatMap_integrable_and_bounded_linearForm D ψ hψ θ hθ V V₀ W W₀ ρ σ dV dW vS vT vU x hx y
  refine ⟨hF.1 Ψ hΨ, ?_⟩
  exact GlobalTheory.T.theta_of_heisenberg_intertwiner_bounded_at_zero D ψ hψ θ hθ V W V₀ W₀ (coreMap dV dW) (continuous_coreMap dV dW)
    (coreMap_finPart dV dW) (coreMap_infPart dV dW)
    (fun f => flatAt ψ dV dW vS.μ vS.𝓕 vT.μ vT.𝓕 vU.ν (rat x) y f) (hF.2 0)
    (fun f w hf => ((GlobalTheory.T.flatMap_intertwines_core_heisenbergOperators D ψ hψ V V₀ W W₀ ρ σ dV dW vS vT vU (rat x) y f hf).2.1 w))
    (fun f γ hf => ((GlobalTheory.T.flatMap_intertwines_core_heisenbergOperators D ψ hψ V V₀ W W₀ ρ σ dV dW vS vT vU (rat x) y f hf).2.2 γ)) Ψ hΨ
end GlobalTheory.Unf.Flat
