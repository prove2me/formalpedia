-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.repIso_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:13:40.729708+00:00
-- url     : https://prove2.me/submissions/afa0152f-fc64-41fc-b8f2-cb23b0c85ba0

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
theorem _root_.solution {ρ : Representation ℂ Γ V} {ρ' : Representation ℂ Γ W}
    {ρ'' : Representation ℂ Γ U} (h : RepIso ρ ρ') (h' : RepIso ρ' ρ'') : RepIso ρ ρ'' := by
  unfold Formalism.IrreducibleCountingLemmas.TYPES.RepIso at h h' ⊢
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun γ v => by rw [LinearEquiv.trans_apply, he, he', LinearEquiv.trans_apply]⟩
end Formalism.MainNotions.PairedCharacterCondition.RT
