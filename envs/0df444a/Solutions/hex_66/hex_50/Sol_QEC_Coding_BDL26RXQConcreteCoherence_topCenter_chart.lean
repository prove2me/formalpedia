-- Prove2me | solution 1 for QEC.Coding.BDL26RXQConcreteCoherence.topCenter_chart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T07:36:38.69009+00:00
-- url     : https://prove2.me/submissions/8adce545-ec87-46b4-aa15-8daea75a2061

import Definitions.hex_cb.hex_ac.Def_QEC_Coding_FiniteAlternatingConstruction_RXQBlockTransport
import Definitions.hex_5d.hex_ff.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_RXQConcreteCoherence
import Theorems.hex_c8.hex_d6.Thm_QEC_Coding_BDL26RXDecoderAdapter_rxData_coordinates
import Theorems.hex_14.hex_b2.Thm_QEC_Coding_BDL26RZMap1CoordinateBridge_tannerCoboundary1_canonicalBasis_apply
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm
attribute [local simp] QEC.Coding.BDL26RZMap1CoordinateBridge.tannerCoboundary1_canonicalBasis_apply


section
noncomputable section
namespace QEC.Coding.BDL26RXQConcreteCoherence
open MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData (cqComponentTotal)
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26DecodingGraph BDL26IndexedDecoder BDL26AlternatingCochain
open BDL26ReplacementSupport BDL26ReplacementCochainMaps BDL26RXDecoderAdapter
open BDL26RZMap1CoordinateBridge
  (tannerCoboundary0 tannerCoboundary1 tannerCoboundary1_canonicalBasis_apply)
open scoped Classical BigOperators
private theorem heq_apply_cast {A B C : Type} (h : A=B)
    (f : A → C) (g : B → C) (hf : HEq f g) (x : B) :
    f ((Equiv.cast h.symm) x)=g x := by
  cases h
  cases hf
  rfl
variable (S : OddScale) (depth : Nat) (i : StepIndex depth)
end QEC.Coding.BDL26RXQConcreteCoherence
end
end

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXQConcreteCoherence
open MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData (cqComponentTotal)
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26DecodingGraph BDL26IndexedDecoder BDL26AlternatingCochain
open BDL26ReplacementSupport BDL26ReplacementCochainMaps BDL26RXDecoderAdapter
open BDL26RZMap1CoordinateBridge
  (tannerCoboundary0 tannerCoboundary1 tannerCoboundary1_canonicalBasis_apply)
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth)
namespace QEC.Coding.BDL26RXQConcreteCoherence
theorem _root_.solution (h : i.val%2=0)
    (r : RX2 (state S i.val).presentation S) :
    vertexEquiv (state S i.val).presentation
      ((rxData S depth i h).topCenter (physicalZEquiv S depth i h r)) =
        rxSyndromeOwner (state S i.val).presentation S r := by
  have he := heq_apply_cast
    (congrArg (fun C : ConstructionState => C.presentation.Z) (successor_eq S depth i h))
    (rxData S depth i h).topCenter (topCenter (state S i.val).presentation S)
    (rxData_coordinates S depth i h).2.2.2.2.2.2.1 r
  exact (congrArg (vertexEquiv (state S i.val).presentation) he).trans
    (Equiv.apply_symm_apply _ _)
end QEC.Coding.BDL26RXQConcreteCoherence
