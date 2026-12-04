-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.tomography_squared_norm_difference_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T17:50:42.803504+00:00
-- url     : https://prove2.me/submissions/39994ef8-df27-4719-a04e-d1715e16852d

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit

import Theorems.hex_61.hex_cb.Thm_section5_signed_integer_dot_circuit
open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false
theorem solution
    {m n a w : ℕ} (c : Fin a → ℤ)
    (u v : Fin n → Fin a → Fin m)
    (p : Fin w ↪ Fin m) (anc : Fin (w+1) ↪ Fin m) (t : Fin m)
    (hpa : ∀ i j, p i ≠ anc j) (htp : t ∉ Set.range p) (hta : ∀ j, t ≠ anc j)
    (hut : ∀ i j, u i j ≠ t) (hvt : ∀ i j, v i j ≠ t)
    (hup : ∀ i j, u i j ∉ Set.range p) (hvp : ∀ i j, v i j ∉ Set.range p) :
    ∃ C : Circuit gatesRev m, C.size ≤ 2*(16*w+6)*(n*a*a) ∧
      ∀ z : Qubits m, z t = false → (∀ j, z (anc j) = false) →
        ∃ z' : Qubits m, act C.unitary (ket z) = ket z' ∧
          (∀ j, j ∉ Set.range p → z' j = z j) ∧
          (bitsToNatLSB (z' ∘ p) : ZMod (2^w)) =
            (bitsToNatLSB (z ∘ p) : ZMod (2^w)) +
              ((∑ i : Fin n, section5_integer_bit_value c (z ∘ u i)^2) -
                (∑ i : Fin n, section5_integer_bit_value c (z ∘ v i)^2) : ℤ) := by
  classical
  obtain ⟨A,hA,hactA⟩ := section5_signed_integer_dot_circuit c c u u p anc hpa t htp hta
    hut hut hup hup
  obtain ⟨B,hB,hactB⟩ := section5_signed_integer_dot_circuit c (fun j => -c j) v v p anc hpa t htp hta
    hvt hvt hvp hvp
  refine ⟨A ++ B,?_,?_⟩
  · have hs : Circuit.size (A ++ B) = A.size + B.size := by simp [Circuit.size]
    rw [hs]
    calc
      _ ≤ (16*w+6)*(n*a*a)+(16*w+6)*(n*a*a) := Nat.add_le_add hA hB
      _ = _ := by ring
  · intro z ht hz
    obtain ⟨z₁,hact₁,hkeep₁,hval₁⟩ := hactA z ht hz
    have ht₁ : z₁ t = false := (hkeep₁ t htp).trans ht
    have hz₁ (j : Fin (w+1)) : z₁ (anc j) = false :=
      (hkeep₁ (anc j) (fun ⟨i,hi⟩ => hpa i j hi)).trans (hz j)
    obtain ⟨z₂,hact₂,hkeep₂,hval₂⟩ := hactB z₁ ht₁ hz₁
    refine ⟨z₂,?_,fun j h => (hkeep₂ j h).trans (hkeep₁ j h),?_⟩
    · rw [circuit_unitary_append]
      have he : act (B.unitary * A.unitary) (ket z) = act B.unitary (act A.unitary (ket z)) :=
        congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec _ _ _).symm
      rw [he,hact₁,hact₂]
    · have hbits (i : Fin n) : z₁ ∘ v i = z ∘ v i := by
        funext j
        exact hkeep₁ _ (hvp i j)
      have hneg (s : Qubits a) :
          section5_integer_bit_value (fun j => -c j) s = -section5_integer_bit_value c s := by
        unfold section5_integer_bit_value
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        cases s j <;> simp
      simp_rw [hbits,hneg,mul_neg,← pow_two,Finset.sum_neg_distrib] at hval₂
      simp_rw [← pow_two] at hval₁
      rw [hval₂,hval₁]
      push_cast
      ring
