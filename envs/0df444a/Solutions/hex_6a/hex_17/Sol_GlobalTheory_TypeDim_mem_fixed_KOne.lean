-- Prove2me | solution 1 for GlobalTheory.TypeDim.mem_fixed_KOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:32:20.865351+00:00
-- url     : https://prove2.me/submissions/68df87c5-926f-448b-b25e-aebb2ffa8426

import Mathlib
import Definitions.hex_e3.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DepthZeroGoodLines
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r t : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {σ : Representation ℂ (GL (Fin r) k) V} {χW χV : kˣ →* ℂˣ}
namespace GlobalTheory.TypeDim
theorem _root_.solution {n : ℕ} {π : Representation ℂ (GL (Fin n) k) V} {v : V} :
    v ∈ fixed π (KOne k (Fin n)) ↔ ∀ a : GL (Fin n) 𝒪[k], red k n a = 1 → π (incl k n a) v = v := by
  rw [GlobalTheory.Parabolic.mem_fixed]
  constructor
  · intro hv a ha
    exact hv _ ⟨a, ha, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩
    exact h a ha
end GlobalTheory.TypeDim
