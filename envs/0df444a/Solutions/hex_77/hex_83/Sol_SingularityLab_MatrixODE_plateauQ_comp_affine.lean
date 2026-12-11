-- Prove2me | solution 1 for SingularityLab.MatrixODE.plateauQ_comp_affine
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:46:04.315896+00:00
-- url     : https://prove2.me/submissions/bb12e165-68a2-4ea9-989a-5aadac37f41c

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}









private theorem plateau_neg (u : ℝ) : plateau (-u) = plateau u := by
  unfold plateau
  rw [mul_comm]
  congr 1 <;> ring_nf

/-- **Affine change of parameter.**  For `a ≠ 0`, with `r̃(s) = a² r(a s + b)` (the Ricci term of
the velocity of `s ↦ γ(a s + b)`), `Q_{r̃}(s₀,R) = |a| Q_r(a s₀ + b, |a| R)`. -/
private theorem __p2m_sourceProof_84249a1d660cf5f2 (r : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b s₀ R : ℝ) :
    plateauQ (fun s => a ^ 2 * r (a * s + b)) s₀ R =
      |a| * plateauQ r (a * s₀ + b) (|a| * R) := by
  have hb : ∀ s, bumpAt s₀ R s = bumpAt (a * s₀ + b) (|a| * R) (a * s + b) := by
    intro s
    simp only [bumpAt]
    rcases ha.lt_or_gt with h | h
    · rw [abs_of_neg h, show a * s + b - (a * s₀ + b) = (-a) * (-(s - s₀)) by ring,
        mul_div_mul_left _ _ (neg_ne_zero.2 ha), neg_div, plateau_neg]
    · rw [abs_of_pos h, show a * s + b - (a * s₀ + b) = a * (s - s₀) by ring,
        mul_div_mul_left _ _ ha]
  have hL : plateauQ (fun s => a ^ 2 * r (a * s + b)) s₀ R =
      a ^ 2 * ∫ s in (s₀ - 2 * R)..(s₀ + 2 * R),
        (fun t => bumpAt (a * s₀ + b) (|a| * R) t ^ 2 * r t) (a * s + b) := by
    rw [plateauQ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hb s]; ring
  rw [hL, intervalIntegral.integral_comp_mul_add
    (fun t => bumpAt (a * s₀ + b) (|a| * R) t ^ 2 * r t) ha b, smul_eq_mul, plateauQ]
  rcases ha.lt_or_gt with h | h
  · have e1 : a * (s₀ - 2 * R) + b = a * s₀ + b + 2 * (|a| * R) := by rw [abs_of_neg h]; ring
    have e2 : a * (s₀ + 2 * R) + b = a * s₀ + b - 2 * (|a| * R) := by rw [abs_of_neg h]; ring
    rw [e1, e2, intervalIntegral.integral_symm, abs_of_neg h]
    field_simp
  · have e1 : a * (s₀ - 2 * R) + b = a * s₀ + b - 2 * (|a| * R) := by rw [abs_of_pos h]; ring
    have e2 : a * (s₀ + 2 * R) + b = a * s₀ + b + 2 * (|a| * R) := by rw [abs_of_pos h]; ring
    rw [e1, e2, abs_of_pos h]
    field_simp

















end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.__p2m_sourceProof_84249a1d660cf5f2) := @SingularityLab.MatrixODE.__p2m_sourceProof_84249a1d660cf5f2
