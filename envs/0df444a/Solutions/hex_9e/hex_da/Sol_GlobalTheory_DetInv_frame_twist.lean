-- Prove2me | solution 1 for GlobalTheory.DetInv.frame_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:53:50.985849+00:00
-- url     : https://prove2.me/submissions/69863c33-fb44-425b-af5a-fbfcaac664a5

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_75.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOfPadic
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusTwistedFrame
import Theorems.hex_2c.hex_fd.Thm_GlobalTheory_DetInv_Twist_eq_psiR
import Theorems.hex_42.hex_5b.Thm_GlobalTheory_DetInv_Twist_phiR_one_tmul_mul
import Theorems.hex_2f.hex_19.Thm_GlobalTheory_DetInv_Twist_twist_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
open Twist
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (N h : ℕ)
    (ψ : RL p O Λ →+* RL p O Λ) (ρ : Λ → Matrix (Fin h) (Fin h) (Ainf p O))
    (e : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O)), IsPsi ψ → IsFrame ρ e →
    ∃ e' : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O),
      IsFrame (fun l => (ρ l).map (phiInv p O)) e' ∧
        ∀ w, e' (fun i => ψ (w i)) = fun j => phiInv p O (e w j) := by
  intro p _ O _ _ _ Λ _ _ N h ψ ρ e hψ he
  refine ⟨twist e, fun l w => ?_, fun w => ?_⟩
  · rw [twist_apply, twist_apply]
    have h1 : (fun i => phiR ((((1 : Ainf p O) ⊗ₜ[ℤ_[p]] l) • w) i)) =
        ((1 : Ainf p O) ⊗ₜ[ℤ_[p]] l) • fun i => phiR (w i) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, phiR_one_tmul_mul]
    rw [h1, he]
    funext j
    have := RingHom.map_mulVec (phiInv p O) (ρ l) (e (fun i => phiR (w i))) j
    exact this
  · rw [twist_apply]
    funext j
    simp only [eq_psiR hψ, phiR_psiR]
end GlobalTheory.DetInv
