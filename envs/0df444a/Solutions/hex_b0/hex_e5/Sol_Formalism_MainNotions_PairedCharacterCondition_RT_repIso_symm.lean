-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.repIso_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:12.026354+00:00
-- url     : https://prove2.me/submissions/f6142c38-85b3-45b8-9eb9-ed6b01adb497

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Polynomial CategoryTheory Formalism.MainNotions.PairedCharacterCondition
open Formalism.IrreducibleCountingLemmas.TYPES (RepIso)
variable {Γ : Type} [Group Γ]
variable {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
namespace Formalism.MainNotions.PairedCharacterCondition.RT
theorem _root_.solution {ρ : Representation ℂ Γ V} {ρ' : Representation ℂ Γ W} (h : RepIso ρ ρ') :
    RepIso ρ' ρ := by
  unfold Formalism.IrreducibleCountingLemmas.TYPES.RepIso at h ⊢
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun γ w => ?_⟩
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
end Formalism.MainNotions.PairedCharacterCondition.RT
