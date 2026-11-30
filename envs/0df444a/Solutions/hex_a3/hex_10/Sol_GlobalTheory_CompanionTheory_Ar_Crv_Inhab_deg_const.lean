-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.Inhab.deg_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:55:24.413878+00:00
-- url     : https://prove2.me/submissions/b1ae4919-1c57-4f40-a658-9ec92d01b74b

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_isLatOf_latOf
import Theorems.hex_6d.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_deg_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)
open GlobalTheory.CompanionTheory.Ar.Crv.Inhab
variable {V : Type} [AddCommGroup V] [Module K V]
namespace GlobalTheory.CompanionTheory.Ar.Crv.Inhab
theorem _root_.solution [FiniteDimensional K V] (b : Module.Basis (Fin (Module.finrank K V)) K V) :
    deg C (fun i => latOf C i b) = 0 := by
  rw [deg_eq C (fun _ => b) fun i => isLatOf_latOf C i b]
  exact C.prod _ ((Module.finBasis K V).isUnit_det b).ne_zero
end GlobalTheory.CompanionTheory.Ar.Crv.Inhab
