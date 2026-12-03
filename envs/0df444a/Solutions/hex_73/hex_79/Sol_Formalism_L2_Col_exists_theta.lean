-- Prove2me | solution 1 for Formalism.L2.Col.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:33:35.39694+00:00
-- url     : https://prove2.me/submissions/41a5b787-b261-4c78-8dd2-dd0dcfcec447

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
theorem _root_.solution {A : Type} [CommRing A] [Finite A] {p : ℕ} (hp : p.Prime) (hA : Nat.card A = p) :
    ∃ θ : Aˣ →* (ZMod p)ˣ, Function.Surjective θ ∧
      ∀ (a : (ZMod p)ˣ) (x : Aˣ), (x : A) = (((a : ZMod p).val : ℕ) : A) → θ x = a := by
  have : Fintype A := Fintype.ofFinite A
  have : NeZero p := ⟨hp.ne_zero⟩
  let e : ZMod p ≃+* A := ZMod.ringEquivOfPrime A hp (by rw [← Nat.card_eq_fintype_card, hA])
  refine ⟨Units.map e.symm.toRingHom.toMonoidHom, fun a => ⟨Units.map e.toRingHom.toMonoidHom a, ?_⟩, fun a x hx => ?_⟩
  · apply Units.ext
    exact e.symm_apply_apply _
  · apply Units.ext
    show e.symm (x : A) = (a : ZMod p)
    rw [hx, map_natCast, ZMod.natCast_zmod_val]
end Formalism.L2.Col
