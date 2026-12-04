-- Prove2me | solution 1 for Formalism.IndefR.Eqv.actO_ratW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:06:48.396512+00:00
-- url     : https://prove2.me/submissions/54905528-8601-4951-bfb4-75234b8f2786

import Definitions.hex_fa.hex_2e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FuncSt
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_08.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsThetaFunOPull
import Theorems.hex_fa.hex_29.Thm_Formalism_IndefR_Eqv_mt_GQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (S T : HSp D) {γ : GA D S} {γ' : GA D T} (hγ : γ ∈ GQ S) (hγ' : γ' ∈ GQ T)
    (ξ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    ∃ ξ' : Matrix (Fin T.rank) (Fin S.rank) D.host.E, actO S T γ γ' (ratW T S ξ) = ratW T S ξ' := by
  obtain ⟨M, hM⟩ := mt_GQ S (inv_mem hγ)
  obtain ⟨M', hM'⟩ := mt_GQ T hγ'
  refine ⟨M' * ξ * M, ?_⟩
  unfold actO ratW
  rw [hM, hM', Matrix.map_mul, Matrix.map_mul]
end Formalism.IndefR.Eqv
