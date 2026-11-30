-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.passive_hamiltonian_qram
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:30:52.439774+00:00
-- url     : https://prove2.me/submissions/ba884973-286c-4360-a838-9f01f2aae83e

import Theorems.hex_38.hex_66.Thm_ScalablePassiveQRAM_Device_device_counts
import Theorems.hex_47.hex_e1.Thm_ScalablePassiveQRAM_Device_invariant_transfer_chains
import Theorems.hex_f5.hex_a0.Thm_ScalablePassiveQRAM_Device_deterministic_transfer
import Theorems.hex_dc.hex_b2.Thm_ScalablePassiveQRAM_Device_final_history
import Theorems.hex_e4.hex_91.Thm_ScalablePassiveQRAM_Device_matrix_exp_toolkit

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device

theorem mexpPhq_ket_apply {a : Type} [DecidableEq a] (p i : a) :
    ket p i = if i = p then 1 else 0 := rfl

theorem mexpPhq_mulVec_ket {a b : Type} [Fintype b] [DecidableEq b] (V : Matrix a b ℂ) (j : b) :
    V *ᵥ ket j = fun i => V i j := by
  funext i
  simp [Matrix.mulVec, dotProduct, ket]

theorem mexpPhq_hist0 (n : ℕ) (x : Address n) (b : Bool) (D : Database n) :
    historyConfig n 0 x b D = endpoint n 0 x b D := by
  simp [historyConfig]

theorem mexpPhq_time (n : ℕ) (hn : 1 ≤ n) (Ω : ℝ) (hΩ : 0 < Ω) :
    Real.pi / Ω ≤ 9*Real.pi*(n:ℝ)^2 / (Ω * length n) := by
  have hL := (device_counts n hn).1
  have hLpos : (0:ℝ) < (length n : ℝ) := by rw [hL]; positivity
  rw [div_le_div_iff₀ hΩ (by positivity)]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (length n : ℝ) = 2*(n:ℝ)^2+4*n+3 := by rw [hL]; push_cast; ring
  rw [hL']
  have : 0 ≤ (7*(n:ℝ)+3)*((n:ℝ)-1) := by
    apply mul_nonneg <;> linarith
  have hp := Real.pi_pos
  nlinarith [mul_nonneg (mul_nonneg hp.le hΩ.le) this]

theorem mexpPhq_evolve (n : ℕ) (hn : 1 ≤ n) (Ω : ℝ) (hΩ : 0 < Ω) [DecidableEq (Basis n)] :
    evolve (hamiltonian n Ω) (Real.pi / Ω) * endpointEmbedding n 0 =
      Complex.exp (Complex.I * (phase (length n) : ℂ)) •
        (endpointEmbedding n (length n) * queryUnitary n) := by
  ext i ⟨⟨x, b⟩, D⟩
  set V := historyEmbedding n x b D
  have hI := (invariant_transfer_chains n hn Ω hΩ x b D).2
  have hEv : evolve (hamiltonian n Ω) (Real.pi / Ω) * V =
      V * evolve (pathHamiltonian (length n) Ω) (Real.pi / Ω) :=
    matrix_exp_toolkit.1 _ _ V _ hI
  have hPST := deterministic_transfer (length n) Ω hΩ
  have hcol : (fun k => endpointEmbedding n 0 k ((x, b), D)) =
      V *ᵥ ket (⟨0, by omega⟩ : Fin (length n + 1)) := by
    rw [mexpPhq_mulVec_ket]
    funext k
    simp only [endpointEmbedding, V, historyEmbedding, history, mexpPhq_hist0, mexpPhq_ket_apply]
  have lhs : (evolve (hamiltonian n Ω) (Real.pi / Ω) * endpointEmbedding n 0) i ((x, b), D) =
      (evolve (hamiltonian n Ω) (Real.pi / Ω) *ᵥ (fun k => endpointEmbedding n 0 k ((x, b), D))) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [lhs, hcol, Matrix.mulVec_mulVec, hEv, ← Matrix.mulVec_mulVec]
  have hPST' : evolve (pathHamiltonian (length n) Ω) (Real.pi / Ω) *ᵥ
      ket (⟨0, by omega⟩ : Fin (length n + 1)) =
      Complex.exp (Complex.I * (phase (length n) : ℂ)) • ket (⟨length n, by omega⟩ : Fin (length n + 1)) := by
    convert hPST using 3
  rw [hPST', Matrix.mulVec_smul, mexpPhq_mulVec_ket]
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [V, historyEmbedding, history, final_history n hn x b D, Matrix.mul_apply,
    endpointEmbedding, queryUnitary]
  rw [Finset.sum_eq_single ((x, xor b (D x)), D)]
  · simp only [if_true, mul_one, mexpPhq_ket_apply]
  · intro l _ hl
    rw [if_neg (fun h => hl h), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end ScalablePassiveQRAM.Device

open ScalablePassiveQRAM.Device

section
local instance mexpPhqDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance mexpPhqDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem solution (n : ℕ) (hn : 1 ≤ n) (Ω : ℝ) (hΩ : 0 < Ω) :
    length n = 2*n^2+4*n+3 ∧
    Fintype.card (Qubit n) + 18*n + 36 = 51*2^n ∧
    (∀ j, j < length n → ∀ t ∈ transitions n j, t.support.card ≤ 4 ∧
      supportedOn n (t.support.image Sum.inr)
        (fun i j => if i.1 = j.1 then fullMatrix n t.operator i.2 j.2 else 0)) ∧
    (∀ q : Qubit n, ((List.range (length n)).map fun j =>
      ((transitions n j).filter fun t => decide (q ∈ t.support)).length).sum ≤ 4) ∧
    ((List.range (length n)).map fun j => (transitions n j).length).sum ≤ 204*2^n ∧
    evolve (hamiltonian n Ω) (Real.pi / Ω) * endpointEmbedding n 0 =
      Complex.exp (Complex.I * (phase (length n) : ℂ)) •
        (endpointEmbedding n (length n) * queryUnitary n) ∧
    Real.pi / Ω ≤ 9*Real.pi*(n:ℝ)^2 / (Ω * length n) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := device_counts n hn
  exact ⟨c1, c2, c3, c4, c5, mexpPhq_evolve n hn Ω hΩ, mexpPhq_time n hn Ω hΩ⟩
end
