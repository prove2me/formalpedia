-- Prove2me | solution 1 for GlobalTheory.Shin.HcAssoc.conj_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:11:33.182804+00:00
-- url     : https://prove2.me/submissions/030e739f-1f96-4d5e-9cf2-4b67960ef8c9

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
import Theorems.hex_db.hex_b4.Thm_GlobalTheory_T_exists_blockParabolic_subgroup_levi_projection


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
theorem _root_.solution {a b n : ℕ} (hn : n = a + b) (h₁ : GL (Fin a) F) (h₂ : GL (Fin b) F) :
    ∃ s : GL (Fin n) F, ∀ z : GL (Fin n) F, (InPar a (s⁻¹ * z * s) ↔ InPar a z) ∧
      (InPar a z → tlG a (s⁻¹ * z * s) = h₁⁻¹ * tlG a z * h₁ ∧
        brG a b (s⁻¹ * z * s) = h₂⁻¹ * brG a b z * h₂) := by
  obtain ⟨H, π, hH, hsu, hπ, -, -⟩ := GlobalTheory.T.exists_blockParabolic_subgroup_levi_projection F a b n hn
  obtain ⟨s, hs⟩ := hsu (h₁, h₂)
  refine ⟨s.1, fun z => ⟨?_, fun hz => ?_⟩⟩
  · rw [← hH, ← hH]
    constructor
    · intro h
      have := H.mul_mem (H.mul_mem s.2 h) (H.inv_mem s.2)
      rwa [show s.1 * (s.1⁻¹ * z * s.1) * s.1⁻¹ = z by group] at this
    · intro h
      exact H.mul_mem (H.mul_mem (H.inv_mem s.2) h) s.2
  · have hz' : z ∈ H := (hH z).2 hz
    have e := hπ (s⁻¹ * ⟨z, hz'⟩ * s)
    rw [map_mul, map_mul, map_inv, hπ ⟨z, hz'⟩, hs] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv, Subgroup.coe_mul,
      Subgroup.coe_inv] at e1 e2
    exact ⟨e1.symm, e2.symm⟩
end GlobalTheory.Shin.HcAssoc
