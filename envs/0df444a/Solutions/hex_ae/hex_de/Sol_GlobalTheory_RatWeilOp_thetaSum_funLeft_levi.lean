-- Prove2me | solution 1 for GlobalTheory.RatWeilOp.thetaSum_funLeft_levi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:20:28.680708+00:00
-- url     : https://prove2.me/submissions/1356091c-51f2-4fbc-83bf-0ba83a913e6c

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_3a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRationalWeilOperatorLeviBlock
import Theorems.hex_84.hex_09.Thm_GlobalTheory_RatWeilOp_levi_transpose_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.RatWeilOp
variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Type} [Field F] [NumberField F]
theorem solution {g h : Matrix κ κ F} (hg : gᵀ * h = 1) (Φ : (κ → AF F) → ℂ) :
    thetaSum F (LinearMap.funLeft ℂ ℂ (fun x : κ → AF F => hᵀ.map (algebraMap F (AF F)) *ᵥ x) Φ) = thetaSum F Φ := by
  simp only [thetaSum, LinearMap.funLeft_apply]
  have e : ∀ ξ : κ → F, (hᵀ.map (algebraMap F (AF F)) *ᵥ fun i => algebraMap F (AF F) (ξ i)) =
      fun i => algebraMap F (AF F) ((hᵀ *ᵥ ξ) i) := fun ξ => funext fun i => (RingHom.map_mulVec _ _ _ _).symm
  simp only [e]
  have h1 := levi_transpose_mul hg
  have h2 : g * hᵀ = 1 := (Matrix.mul_eq_one_comm_of_card_eq κ κ F rfl).mp h1
  let eq : (κ → F) ≃ (κ → F) :=
    { toFun := fun ξ => hᵀ *ᵥ ξ, invFun := fun ξ => g *ᵥ ξ,
      left_inv := fun ξ => by
        simp only [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
      right_inv := fun ξ => by
        simp only [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] }
  exact Equiv.tsum_eq eq (fun ξ : κ → F => Φ fun i => algebraMap F (AF F) (ξ i))
