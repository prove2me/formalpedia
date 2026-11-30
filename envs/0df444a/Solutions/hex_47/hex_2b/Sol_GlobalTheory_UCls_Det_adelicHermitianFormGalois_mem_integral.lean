-- Prove2me | solution 1 for GlobalTheory.UCls.Det.adelicHermitianFormGalois_mem_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:28:47.918284+00:00
-- url     : https://prove2.me/submissions/ab684c41-a980-4c73-9f38-bf2cbd695639

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
import Theorems.hex_29.hex_36.Thm_GlobalTheory_UCls_Det_hermA_add_left
import Theorems.hex_9a.hex_f9.Thm_GlobalTheory_UCls_Det_hermA_add_right
import Theorems.hex_b0.hex_66.Thm_GlobalTheory_UCls_Det_hermA_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.UCls.Det
theorem _root_.solution (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E))
    (hL : ∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ (∑ a, ∑ b, x a * G a b * c (y b))) {x y : Fin n → RA F E}
    (hx : x ∈ hat F L) (hy : y ∈ hat F L) : hermA c G x y ∈ hat1 F {x : E | IsIntegral ℤ x} := by
  induction hx, hy using AddSubgroup.closure_induction₂ with
  | mem x y hx hy =>
    obtain ⟨a, ha, s, hs, rfl⟩ := hx
    obtain ⟨b, hb, t, ht, rfl⟩ := hy
    rw [hermA_tmul]
    exact AddSubgroup.subset_closure ⟨a * b, fun v => mul_mem (ha v) (hb v), _, hL s hs t ht, rfl⟩
  | zero_left x hx => simp [hermA]
  | zero_right x hx => simp [hermA]
  | add_left x y z _ _ _ h1 h2 => rw [hermA_add_left]; exact AddSubgroup.add_mem _ h1 h2
  | add_right x y z _ _ _ h1 h2 => rw [hermA_add_right]; exact AddSubgroup.add_mem _ h1 h2
  | neg_left x y _ _ h => simpa [hermA] using h
  | neg_right x y _ _ h => simpa [hermA] using h
end GlobalTheory.UCls.Det
