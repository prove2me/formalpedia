-- Prove2me | solution 1 for GlobalTheory.EtC.flatS_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:38:49.695227+00:00
-- url     : https://prove2.me/submissions/92bc4e8d-7170-442c-846c-255115a923ff

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_f1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistModuleFreeAndGeneratorSummandStatement
import Definitions.hex_29.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSheafIsLocallyFlat
import Theorems.hex_a2.hex_ef.Thm_GlobalTheory_EtC_toSheafify_loc_bij_lift
import Theorems.hex_f7.hex_bf.Thm_GlobalTheory_TwFree_twist_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
namespace GlobalTheory.EtC
namespace _root_.GlobalTheory.EtC
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (i : ℤ),
    _root_.GlobalTheory.EtC.FlatS (_root_.GlobalTheory.EtC.tw q i) := by
  intro q _ i
  obtain ⟨h1, h2, -⟩ := _root_.GlobalTheory.EtC.toSheafify_loc_bij_lift (ZMod q)
    (Scheme.Γ ⋙ _root_.GlobalTheory.EtC.twF q i)
  refine ⟨_, toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ _root_.GlobalTheory.EtC.twF q i), h1, h2,
    fun U hU => ?_⟩
  obtain ⟨x⟩ := hU
  haveI : Nontrivial Γ(U, ⊤) := (U.presheaf.germ ⊤ x trivial).hom.domain_nontrivial
  haveI := (_root_.GlobalTheory.TwFree.twist_free q i Γ(U, ⊤)).1
  change Module.Flat (ULift.{1} (ZMod q))
    ((_root_.GlobalTheory.EtC.Prim q Γ(U, ⊤) →₀ ULift.{1} (ZMod q)) ⧸
      _root_.GlobalTheory.EtC.twRel q i Γ(U, ⊤))
  infer_instance
end _root_.GlobalTheory.EtC
end GlobalTheory.EtC
