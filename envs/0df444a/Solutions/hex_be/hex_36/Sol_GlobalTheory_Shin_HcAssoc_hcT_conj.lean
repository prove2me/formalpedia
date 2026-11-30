-- Prove2me | solution 1 for GlobalTheory.Shin.HcAssoc.hcT_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:21:52.399653+00:00
-- url     : https://prove2.me/submissions/f0801dd4-279d-4699-bb99-d1d93817fb9d

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
import Theorems.hex_9f.hex_f8.Thm_GlobalTheory_Shin_HcAssoc_conj_blocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.HcAssoc
theorem _root_.solution [Fintype F] {a b n : ℕ} (hn : n = a + b) (Φ : GL (Fin a) F → GL (Fin b) F → ℂ)
    (h₁ : GL (Fin a) F) (h₂ : GL (Fin b) F) (x : GL (Fin n) F) :
    hcT a b (fun u v => Φ (h₁⁻¹ * u * h₁) (h₂⁻¹ * v * h₂)) n x = hcT a b Φ n x := by
  obtain ⟨s, hs⟩ := conj_blocks hn h₁ h₂
  unfold hcT
  refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun y => ?_
  have e : (y * s)⁻¹ * x * (y * s) = s⁻¹ * (y⁻¹ * x * y) * s := by group
  simp only [Equiv.coe_mulRight, e]
  by_cases hz : InPar a (y⁻¹ * x * y)
  · rw [if_pos hz, if_pos ((hs _).1.2 hz), ((hs _).2 hz).1, ((hs _).2 hz).2]
  · rw [if_neg hz, if_neg (fun h => hz ((hs _).1.1 h))]
end GlobalTheory.Shin.HcAssoc
