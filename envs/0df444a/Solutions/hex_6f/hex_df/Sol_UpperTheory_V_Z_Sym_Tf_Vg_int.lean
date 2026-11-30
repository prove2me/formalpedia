-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Tf.Vg_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:38:15.264553+00:00
-- url     : https://prove2.me/submissions/7f86936b-2b38-4c8b-b922-c9d236919729

import Mathlib
import Definitions.hex_e6.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceNil
import Theorems.hex_a9.hex_0d.Thm_UpperTheory_V_Z_Sym_Tf_Vg_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Tf
variable {Λ M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
namespace UpperTheory.V.Z.Sym.Tf
theorem _root_.solution [DecidableEq (Λ → ℂ)] {u : Λ → End ℂ M} (hc : ∀ a b, Commute (u a) (u b)) : DirectSum.IsInternal (Vg u) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (Vg_indep hc)
  exact Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute u
    (fun i j _ => hc i j) (fun i => Module.End.iSup_maxGenEigenspace_eq_top (u i))
end UpperTheory.V.Z.Sym.Tf
