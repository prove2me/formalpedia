-- Prove2me | solution 1 for Formalism.IndefR.Eqv.norm_dH_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:02:32.613598+00:00
-- url     : https://prove2.me/submissions/18145def-a502-4441-a8e4-0b12ac32cae6

import Definitions.hex_5e.hex_c6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContReal
import Definitions.hex_da.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHZeroRight
import Theorems.hex_b5.hex_c2.Thm_Formalism_IndefR_Eqv_Gf_rat
import Theorems.hex_74.hex_ea.Thm_Formalism_IndefR_Eqv_dH_smul_const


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
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ} {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (hψu : ∀ a, ‖ψ a‖ = 1) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    {L : (Fin k → ℝ) →+ WO S T} (hs : ∀ x, ContDiff ℝ ∞ (Gf ψ L f x)) {n : ℕ} (l : Fin n → Fin k)
    (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (x : WO S T) :
    ‖dH ψ L l f (ratW T S γ + x)‖ = ‖dH ψ L l f x‖ := by
  rw [dH_smul_const l _ (Gf_rat hf L γ x) (hs x), norm_mul, hψu, one_mul]
end Formalism.IndefR.Eqv
