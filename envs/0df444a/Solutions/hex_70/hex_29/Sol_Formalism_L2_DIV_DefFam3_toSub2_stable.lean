-- Prove2me | solution 1 for Formalism.L2.DIV.DefFam3.toSub2_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:23:30.744142+00:00
-- url     : https://prove2.me/submissions/17cc0673-decb-4532-85af-7c46855eb46d

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.DefFam3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 I0 Ty T J : Type} [Fintype J] (F3 : DefFam3 K G Pl0 I0 Ty T J)
variable {F3}
namespace Formalism.L2.DIV.DefFam3
theorem _root_.solution {Zs : DefSub F3.amb3} (hst : Zs.Stable) : (F3.toSub2 Zs).Stable := by
  show (∀ t i, _) ∧ ∀ j t i, _
  refine ⟨fun t i => ?_, fun j t i => ?_⟩
  · rcases i with q | g
    · exact hst.1 t (Sum.inl (Sum.inl q))
    · exact hst.1 t (Sum.inr g)
  · rcases i with q | g
    · exact hst.2 j t (Sum.inl (Sum.inl q))
    · exact hst.2 j t (Sum.inr g)
end Formalism.L2.DIV.DefFam3
