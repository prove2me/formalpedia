-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P96.representation_block_divisibility
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:38:26.89399+00:00
-- url     : https://prove2.me/submissions/dddf5863-1eae-44c8-82e6-a4113f123b3e

import Definitions.hex_39.hex_08.Def_QAlgorithms_Papers_Independent_Intakethird100_P96

noncomputable section

open scoped TensorProduct Kronecker BigOperators

open QAlgorithms.Papers.Independent.Intakethird100.P96

open QAlgorithms.Papers.Independent.Information100.P26 (Mat)

theorem p96_idem_trace_nat {N : ℕ} (E : Mat N) (hE : E * E = E) :
    ∃ r : ℕ, E.trace = (r : ℂ) := by
  have hid : IsIdempotentElem (Matrix.toLin' E) := by
    have := congrArg Matrix.toLin' hE
    rw [Matrix.toLin'_mul] at this
    exact this
  refine ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' E)), ?_⟩
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hid).trace]

theorem solution (d : ℕ) (hd : 0 < d)
    (count : ℕ) (n : Fin count → ℕ) (hn : ∀ i, 0 < n i)
    (Phi : Mat d →⋆ₐ[ℂ] ((i : Fin count) → Mat (n i))) :
    ∀ i, d ∣ n i := by
  intro i
  let ψ : Mat d →ₐ[ℂ] Mat (n i) := (Pi.evalAlgHom ℂ (fun i => Mat (n i)) i).comp Phi.toAlgHom
  let E : Fin d → Fin d → Mat d := fun k l => Matrix.single k l 1
  let z : Fin d := ⟨0, hd⟩
  have htr : ∀ k, (ψ (E k k)).trace = (ψ (E z z)).trace := by
    intro k
    have h1 : E k k = E k z * E z k := by simp [E]
    have h2 : E z z = E z k * E k z := by simp [E]
    rw [h1, h2, map_mul, map_mul, Matrix.trace_mul_comm]
  have hsum : (∑ k, E k k) = 1 := by
    simp only [E]
    exact Matrix.sum_single_one
  have hn' : (n i : ℂ) = d * (ψ (E z z)).trace := by
    have : (ψ 1).trace = (n i : ℂ) := by simp
    rw [← this, ← hsum, map_sum, Matrix.trace_sum]
    simp [htr]
  obtain ⟨r, hr⟩ := p96_idem_trace_nat (ψ (E z z)) (by rw [← map_mul]; simp [E])
  refine ⟨r, ?_⟩
  rw [hr] at hn'
  exact_mod_cast hn'

end
