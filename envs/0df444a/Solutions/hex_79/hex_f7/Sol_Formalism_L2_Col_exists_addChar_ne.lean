-- Prove2me | solution 1 for Formalism.L2.Col.exists_addChar_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:33:10.143336+00:00
-- url     : https://prove2.me/submissions/6191a264-3262-48a3-980e-e5c66d8fe2ae

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
namespace Formalism.L2.Col
theorem _root_.solution {A M : Type} [CommRing A] [Finite A] [Nontrivial A] [Field M]
    [HasEnoughRootsOfUnity M (Monoid.exponent (Multiplicative A))] : ∃ ψ : AddChar A M, ψ ≠ 1 := by
  have ha : (Multiplicative.ofAdd (1 : A)) ≠ 1 := by
    intro h
    exact one_ne_zero (Multiplicative.ofAdd.injective h)
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative A) M ha
  refine ⟨AddChar.toMonoidHomEquiv.symm ((Units.coeHom M).comp φ), fun h => hφ ?_⟩
  have h1 := DFunLike.congr_fun h 1
  apply Units.ext
  exact h1
end Formalism.L2.Col
