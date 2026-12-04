-- Prove2me | solution 1 for HKOT23.PureTomography.coherent_decoder_output_law
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T19:47:50.631128+00:00
-- url     : https://prove2.me/submissions/3884b09c-fc51-4bd6-bca7-04d8fb52c08d

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

import Theorems.hex_7b.hex_4c.Thm_section5_reversible_circuit_permutation
import Theorems.hex_a1.hex_b7.Thm_section5_basis_permutation_probEvent
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix
open Classical in
theorem solution
    {b m : ℕ} (P : HKOT23.PureTomography b m) (u : EuclideanSpace ℂ (Qubits b))
    (c : ℂ) (hc : Complex.normSq c = (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹)
    (ψ : EuclideanSpace ℂ (Qubits (P.seedBits+m*b+P.workspace)))
    (hψ : ∀ r x, ψ (P.input r x) = c * ∏ j, act (P.basisCircuit r j).unitary u (x j))
    (hclean : ∀ z, (¬ ∃ r x, P.input r x = z) → ψ z = 0)
    (E : EuclideanSpace ℂ (Qubits b) → Prop) :
    probEvent (act P.post.unitary ψ) (fun z => E (P.estimate z)) = P.probability u E := by
  classical
  obtain ⟨f,hf⟩ := section5_reversible_circuit_permutation P.post
  let I := Qubits P.seedBits × (Fin m → Qubits b)
  let J := Qubits (P.seedBits+m*b+P.workspace)
  let emb : I ↪ J := {
    toFun t := P.input t.1 t.2
    inj' := by
      intro t t' h
      apply Prod.ext
      · funext i
        have h' := congrFun h ((i.castAdd (m*b)).castAdd P.workspace)
        simpa only [HKOT23.PureTomography.input, Fin.append_left] using h'
      · funext j i
        have h' := congrFun h ((Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.workspace)
        simpa only [HKOT23.PureTomography.input, Fin.append_left, Fin.append_right,
          HKOT23.PureTomography.flatSamples, Equiv.symm_apply_apply] using h' }
  have hentry (s t : J) : P.post.unitary t s = if f s = t then 1 else 0 := by
    have hh := congrFun (congrArg WithLp.ofLp (hf s)) t
    change (∑ j : J, P.post.unitary t j * (ket s : EuclideanSpace ℂ J) j) =
      (ket (f s) : EuclideanSpace ℂ J) t at hh
    rw [Finset.sum_eq_single s] at hh
    · by_cases h : f s = t
      · subst t
        simpa [ket, PiLp.single_apply] using hh
      · simpa [ket, PiLp.single_apply, h, Ne.symm h] using hh
    · intro j _ hj
      simp [ket, PiLp.single_apply, hj, Ne.symm hj]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hw (s : J) :
      (∑ z : J, if E (P.estimate z) then Complex.normSq (P.post.unitary z s) else 0) =
        if E (P.estimate (f s)) then 1 else 0 := by
    have hterm (z : J) : (if E (P.estimate z) then Complex.normSq (P.post.unitary z s) else 0) =
        if f s = z then (if E (P.estimate (f s)) then 1 else 0) else 0 := by
      rw [hentry]
      by_cases h : f s = z
      · subst z
        simp
      · by_cases g : E (P.estimate z) <;> simp [h,g]
    simp_rw [hterm]
    rw [Finset.sum_eq_single (f s)]
    · simp
    · intro z _ h
      simp [Ne.symm h]
    · exact fun h => (h (Finset.mem_univ _)).elim
  let W (s : J) : ℝ := if E (P.estimate (f s)) then prob ψ s else 0
  have hrestrict : ∑ s : J, W s = ∑ t : I, W (emb t) := by
    rw [← Finset.sum_map]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s _ hs
    have hz : ψ s = 0 := by
      apply hclean s
      rintro ⟨r,x,hrx⟩
      exact hs (Finset.mem_map.mpr ⟨(r,x),Finset.mem_univ _,hrx⟩)
    simp [W,prob,ket,EuclideanSpace.inner_single_left,hz]
  have hprob (r : Qubits P.seedBits) (x : Fin m → Qubits b) :
      prob ψ (P.input r x) =
        (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
          ∏ j, Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) (x j)) := by
    rw [prob,ket,EuclideanSpace.inner_single_left,map_one,one_mul,hψ,
      ← Complex.normSq_eq_norm_sq, map_mul, map_prod,hc]
    rfl
  calc
    _ = ∑ s : J, W s := section5_basis_permutation_probEvent _ f hf ψ _
    _ = ∑ t : I, W (emb t) := hrestrict
    _ = P.probability u E := by
      rw [Fintype.sum_prod_type, HKOT23.PureTomography.probability]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro x _
      change (if E (P.estimate (f (P.input r x))) then prob ψ (P.input r x) else 0) = _
      rw [hprob]
      simp_rw [← mul_assoc]
      rw [← Finset.mul_sum, hw]
      by_cases h : E (P.estimate (f (P.input r x))) <;> simp [h,mul_assoc]
