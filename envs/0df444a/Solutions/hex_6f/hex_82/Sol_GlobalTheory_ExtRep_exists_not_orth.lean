-- Prove2me | solution 1 for GlobalTheory.ExtRep.exists_not_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:06:15.242656+00:00
-- url     : https://prove2.me/submissions/42b8df06-d360-4fea-bf41-0690c7023364

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalNegativeSets
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_e0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsKStableOfMemLowKSub
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtremalUnitVectorSameHighestImage
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.IndefR.FWT Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ExtRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.ExtRep
theorem _root_.solution {lam : Fin n → ℝ} {x : H} (hx : x ∈ lowKSub ε lam σ) (h0 : x ≠ 0) :
    ∃ S, IsKTypeOf ε σ (Formalism.QuantumDeterminants.lowK ε lam) S ∧ ∃ s ∈ S, ⟪x, s⟫_ℂ ≠ 0 := by
  by_contra h
  push_neg at h
  have h1 : lowKSub ε lam σ ≤ LinearMap.ker (innerSL ℂ x : H →ₗ[ℂ] ℂ) :=
    sSup_le fun S hS s hs => h S hS s hs
  have h2 : ⟪x, x⟫_ℂ = 0 := h1 hx
  exact h0 (inner_self_eq_zero.1 h2)
end GlobalTheory.ExtRep
