-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.DegEquiv.det_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:26:47.11797+00:00
-- url     : https://prove2.me/submissions/850c7fe5-54ef-46be-817b-c39647f83d4e

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_0f.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeInvariantLinearEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.DegEquiv
open GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K) {V : Type} [AddCommGroup V] [Module K V]
  {V' : Type} [AddCommGroup V'] [Module K V']
namespace GlobalTheory.CompanionTheory.Ar.Crv.DegEquiv
theorem _root_.solution (e : V ≃ₗ[K] V') (a b : Module.Basis (Fin (Module.finrank K V)) K V) :
    (tr e a).det (tr e b) = a.det b := by
  unfold tr
  rw [Module.Basis.coe_reindex, Module.Basis.det_reindex, Module.Basis.det_map]
  congr 1
  funext q
  simp
end GlobalTheory.CompanionTheory.Ar.Crv.DegEquiv
