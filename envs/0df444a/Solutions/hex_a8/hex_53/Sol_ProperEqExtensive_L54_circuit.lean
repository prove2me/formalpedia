-- Prove2me | solution 1 for ProperEqExtensive.L54.circuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:24:01.768641+00:00
-- url     : https://prove2.me/submissions/48297ff7-1c66-4130-b83c-93f49d5a6624

import Theorems.hex_71.hex_5a.Thm_ProperEqExtensive_L54G_circ_math
import Theorems.hex_e5.hex_e0.Thm_ProperEqExtensive_L54G_test_sound
import Theorems.hex_2b.hex_f3.Thm_ProperEqExtensive_L54G_test_complete
import Theorems.hex_44.hex_e8.Thm_ProperEqExtensive_L54G_gen_poly

open ProperEqExtensive ProperEqExtensive.L54G

theorem solution :
    ∃ A : List Bool → List Bool, CookPvsNP.PolyTimeComputable A ∧
      ∀ Γ : EFG, ∃ (F : Circuit) (t : ℕ), A Γ.enc = encCircuit F ∧
        F.HasShape (1 + Γ.dim + t) (Γ.dim + t) ∧
        F.MapsCube (1 + Γ.dim + t) (Γ.dim + t) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ v : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + Γ.dim + t → v k ∈ Set.Icc (0 : ℝ) 1) →
          (∀ o, o < Γ.dim + t → F.outVal (Function.update v 0 ε) o = v (1 + o)) →
          Γ.IsEpsSeqProperEqFloor ε (Γ.unflat v)) ∧
        (Γ.IsPolymatrix → F.IsPLInParam 0) := by
  obtain ⟨A, hA, hspec⟩ := gen_poly
  refine ⟨A, hA, fun Γ => ⟨gen Γ, 0, hspec Γ, ?_⟩⟩
  have hm := circ_math Γ (polyTest Γ) (test_sound Γ)
  simp only [add_zero]
  exact ⟨hm.1, hm.2.1, hm.2.2.1, fun hp => hm.2.2.2 (test_complete Γ hp)⟩
