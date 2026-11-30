-- Prove2me | solution 1 for GlobalTheory.DetInv.PartShift.eq_zero_or_factors_of_mem_eigenspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:44:44.054803+00:00
-- url     : https://prove2.me/submissions/31419a39-45e0-4594-a1be-b5de4a9f8469

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse
import Theorems.hex_f4.hex_91.Thm_GlobalTheory_DetInv_PartShift_mem_eig_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PartShift
variable {O : Type} [CommRing O] (C : Type) [Field C] [Algebra O C]
  {Γ Λ : Type} [CommRing Γ] [CommRing Λ] {h h' : ℕ}
  {ρ : Γ → Matrix (Fin h) (Fin h) O} {ρ' : Λ → Matrix (Fin h') (Fin h') O}
  {π : Γ →+* Λ} {e : Γ} {P : Matrix (Fin h') (Fin h) O} {I : Matrix (Fin h) (Fin h') O}
namespace GlobalTheory.DetInv.PartShift
theorem _root_.solution (hPI : P * I = 1) (hIP : I * P = ρ e) (hact : ∀ x, ρ' (π x) = P * ρ x * I)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {1 - e})
    (hinj : Function.Injective (algebraMap O C)) (he2 : IsIdempotentElem e)
    (σ : Γ →+* O) {v : Fin h → C} (hv : v ∈ eig C ρ σ) :
    Matrix.toLin' (P.map (algebraMap O C)) v = 0 ∨ ∃ σ' : Λ →+* O, σ = σ'.comp π := by
  have hidem : IsIdempotentElem (algebraMap O C (σ e)) := by
    unfold IsIdempotentElem; rw [← map_mul, ← map_mul, he2.eq]
  rcases (IsIdempotentElem.iff_eq_zero_or_one.mp hidem) with h0 | h1
  · left
    rw [mem_eig_iff] at hv
    have hP : P = P * ρ e := by rw [← hIP, ← Matrix.mul_assoc, hPI, Matrix.one_mul]
    rw [Matrix.toLin'_apply, hP, Matrix.map_mul, ← Matrix.mulVec_mulVec, hv, h0, zero_smul,
      Matrix.mulVec_zero]
  · right
    have hσe : σ e = 1 := hinj (by rw [h1, map_one])
    have hle : RingHom.ker π ≤ RingHom.ker σ := by
      rw [hker, Ideal.span_le, Set.singleton_subset_iff]
      simp [RingHom.mem_ker, map_sub, hσe]
    refine ⟨π.liftOfRightInverse (Function.surjInv hπ) (Function.rightInverse_surjInv hπ) ⟨σ, hle⟩,
      ?_⟩
    exact (RingHom.liftOfRightInverse_comp π _ _ ⟨σ, hle⟩).symm
end GlobalTheory.DetInv.PartShift
