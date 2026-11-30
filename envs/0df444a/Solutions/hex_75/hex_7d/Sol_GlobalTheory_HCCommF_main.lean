-- Prove2me | solution 1 for GlobalTheory.HCCommF.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:06:13.456321+00:00
-- url     : https://prove2.me/submissions/2b8745b0-fcaa-48ae-8fa4-b39be463eeaf

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBilinCyclic
import Definitions.hex_96.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLComm
import Theorems.hex_1c.hex_8a.Thm_GlobalTheory_HCCommF_aflipG_coe
import Theorems.hex_9c.hex_99.Thm_GlobalTheory_HCCommF_aflipG_mul
import Theorems.hex_47.hex_8c.Thm_GlobalTheory_HCCommF_aflipG_inv
import Theorems.hex_db.hex_79.Thm_GlobalTheory_HCCommF_aflipG_conj
import Theorems.hex_41.hex_d3.Thm_GlobalTheory_HCCommF_class_aflip
import Theorems.hex_3b.hex_01.Thm_GlobalTheory_HCCommF_inPar_aflip
import Theorems.hex_e9.hex_c4.Thm_GlobalTheory_HCCommF_tl_aflip
import Theorems.hex_2b.hex_5e.Thm_GlobalTheory_HCCommF_br_aflip
import Theorems.hex_d9.hex_f2.Thm_GlobalTheory_HCCommF_gal_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HCCommF
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
namespace GlobalTheory.HCCommF
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F], ∀ (a b n : ℕ) (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ),
    IsCl α → IsCl β → n = a + b → hc a b α β n = hc b a β α n := by
  intro F _ _ a b n α β hα hβ hn
  subst hn
  funext x
  obtain ⟨p, hp⟩ := aflipG_conj x
  unfold hc hcTw
  simp only [gal_id]
  congr 1
  · congr 2
    exact Nat.card_congr ((aflipE (a + b)).subtypeEquiv fun y => (inPar_aflip y).symm)
  · symm
    rw [← finsum_comp_equiv (((aflipE (a + b)).trans (Equiv.mulRight p)).trans (Equiv.inv _))]
    symm
    congr 1
    funext y
    have h1 : (((aflipE (a + b)).trans (Equiv.mulRight p)).trans (Equiv.inv _)) y = (aflipG y * p)⁻¹ := rfl
    have h2 : ((aflipG y * p)⁻¹)⁻¹ * x * (aflipG y * p)⁻¹ = aflipG (y⁻¹ * x * y) := by
      rw [aflipG_mul, aflipG_mul, aflipG_inv, hp]; group
    rw [h1, h2]
    unfold tlG brG
    rw [aflipG_coe, tl_aflip, br_aflip]
    simp only [inPar_aflip, class_aflip hα, class_aflip hβ, mul_comm (β _)]
end GlobalTheory.HCCommF
