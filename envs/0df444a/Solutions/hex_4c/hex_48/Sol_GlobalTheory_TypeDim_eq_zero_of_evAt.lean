-- Prove2me | solution 1 for GlobalTheory.TypeDim.eq_zero_of_evAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:32:09.530044+00:00
-- url     : https://prove2.me/submissions/064a801f-672b-4ec0-97a9-8bc0d5a45090

import Mathlib
import Definitions.hex_e3.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DepthZeroGoodLines
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Theorems.hex_20.hex_39.Thm_GlobalTheory_TypeDim_evAt_apply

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
theorem _root_.solution (f : LiftSp t σ χW χV) (h : ∀ g, evAt t σ χW χV g f = 0) : f = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  have hg := h g
  rw [evAt_apply] at hg
  exact (LinearEquiv.map_eq_zero_iff _).mp hg
end GlobalTheory.TypeDim
