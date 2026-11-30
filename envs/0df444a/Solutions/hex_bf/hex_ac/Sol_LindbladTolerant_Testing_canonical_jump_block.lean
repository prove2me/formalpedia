-- Prove2me | solution 1 for LindbladTolerant.Testing.canonical_jump_block
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:09:23.865313+00:00
-- url     : https://prove2.me/submissions/e640e4dd-9945-45ea-9a79-0cc145f8e7b4

import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped ComplexOrder BigOperators Matrix ComplexConjugate
namespace LindbladTolerant.Testing.M23
open LindbladTolerant.Testing
variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable abbrev sq (I : Type) [Fintype I] : ℂ := ((Real.sqrt (Fintype.card I : ℝ) : ℝ) : ℂ)
lemma star_sq : star (sq I) = sq I := by simp [sq]
lemma sq_mul_sq : sq I * sq I = (Fintype.card I : ℂ) := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
lemma sq_ne_zero [Nonempty I] : sq I ≠ 0 := by
  intro h
  have h2 := (sq_mul_sq (I := I))
  rw [h, zero_mul] at h2
  have : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
  exact this h2.symm
lemma card_ne_zero' [Nonempty I] : (Fintype.card I : ℂ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α := I)).ne'
lemma ket_apply (x : Op I) (i : I × I) : ket x i = x i.1 i.2 / sq I := rfl
lemma phi_apply (i : I × I) : (phi : I × I → ℂ) i = (if i.1 = i.2 then 1 else 0) / sq I := by
  simp [phi, ket_apply, Matrix.one_apply]
lemma phi_norm [Nonempty I] : ∑ k : I × I, star ((phi : I × I → ℂ) k) * phi k = 1 := by
  have hs := sq_ne_zero (I := I)
  simp only [phi_apply, star_div₀, star_sq]
  rw [Fintype.sum_prod_type]
  have : ∀ a : I, ∑ b : I, star ((if a = b then (1:ℂ) else 0)) / sq I *
      ((if a = b then 1 else 0) / sq I) = 1 / (sq I * sq I) := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [if_true, star_one]; field_simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_const, Finset.card_univ, sq_mul_sq]
  simp [card_ne_zero' (I := I)]
lemma phiProj_mul_outer_left [Nonempty I] (v : I × I → ℂ) :
    outer v phi * (phiProjector : Op (I × I)) = outer v phi := by
  ext i j
  simp only [Matrix.mul_apply, outer, phiProjector]
  calc ∑ k, v i * star (phi k) * (phi k * star (phi j))
      = v i * (∑ k, star ((phi : I × I → ℂ) k) * phi k) * star (phi j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; congr 1; ext k; ring
    _ = v i * star (phi j) := by rw [phi_norm]; ring
lemma phiProj_mul_outer_right [Nonempty I] (w : I × I → ℂ) :
    (phiProjector : Op (I × I)) * outer phi w = outer phi w := by
  ext i j
  simp only [Matrix.mul_apply, outer, phiProjector]
  calc ∑ k, phi i * star (phi k) * (phi k * star (w j))
      = phi i * (∑ k, star ((phi : I × I → ℂ) k) * phi k) * star (w j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; congr 1; ext k; ring
    _ = phi i * star (w j) := by rw [phi_norm]; ring
lemma outer_phi_mul_Pi [Nonempty I] (v : I × I → ℂ) :
    outer v phi * (orthogonalProjector : Op (I × I)) = 0 := by
  rw [orthogonalProjector, Matrix.mul_sub, Matrix.mul_one, phiProj_mul_outer_left, sub_self]
lemma Pi_mul_outer_phi [Nonempty I] (w : I × I → ℂ) :
    (orthogonalProjector : Op (I × I)) * outer phi w = 0 := by
  rw [orthogonalProjector, Matrix.sub_mul, Matrix.one_mul, phiProj_mul_outer_right, sub_self]
lemma inner_phi_ket (L : Op I) (hL : L.trace = 0) :
    ∑ k, star ((phi : I × I → ℂ) k) * ket L k = 0 := by
  simp only [phi_apply, ket_apply, star_div₀, star_sq]
  rw [Fintype.sum_prod_type]
  have : ∀ a : I, ∑ b : I, star (if a = b then (1:ℂ) else 0) / sq I * (L a b / sq I)
      = L a a / (sq I * sq I) := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [if_true, star_one]; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [Finset.sum_congr rfl (fun a _ => this a), ← Finset.sum_div]
  have : ∑ a, L a a = L.trace := rfl
  rw [this, hL, zero_div]
lemma phiProj_mul_outer_ket (L : Op I) (hL : L.trace = 0) :
    (phiProjector : Op (I × I)) * outer (ket L) (ket L) = 0 := by
  ext i j
  simp only [Matrix.mul_apply, outer, phiProjector, Matrix.zero_apply]
  have h := inner_phi_ket L hL
  calc ∑ k, (phi : I × I → ℂ) i * star (phi k) * (ket L k * star (ket L j))
      = phi i * (∑ k, star ((phi : I × I → ℂ) k) * ket L k) * star (ket L j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; congr 1; ext k; ring
    _ = 0 := by rw [h]; ring
lemma outer_ket_mul_phiProj (L : Op I) (hL : L.trace = 0) :
    outer (ket L) (ket L) * (phiProjector : Op (I × I)) = 0 := by
  ext i j
  simp only [Matrix.mul_apply, outer, phiProjector, Matrix.zero_apply]
  have h := inner_phi_ket L hL
  have h' : ∑ k, star (ket L k) * (phi : I × I → ℂ) k = 0 := by
    have := congrArg star h
    rw [star_sum] at this
    simpa [mul_comm] using this
  calc ∑ k, ket L i * star (ket L k) * ((phi : I × I → ℂ) k * star (phi j))
      = ket L i * (∑ k, star (ket L k) * (phi : I × I → ℂ) k) * star (phi j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; congr 1; ext k; ring
    _ = 0 := by rw [h']; ring
lemma Pi_mul_outer_ket (L : Op I) (hL : L.trace = 0) :
    (orthogonalProjector : Op (I × I)) * outer (ket L) (ket L) = outer (ket L) (ket L) := by
  rw [orthogonalProjector, Matrix.sub_mul, Matrix.one_mul, phiProj_mul_outer_ket L hL, sub_zero]
lemma outer_ket_mul_Pi (L : Op I) (hL : L.trace = 0) :
    outer (ket L) (ket L) * (orthogonalProjector : Op (I × I)) = outer (ket L) (ket L) := by
  rw [orthogonalProjector, Matrix.mul_sub, Matrix.mul_one, outer_ket_mul_phiProj L hL, sub_zero]
lemma choi_add (g h : Super I I) : choi (g + h) = choi g + choi h := by
  ext i j; simp [choi, add_div]
lemma choi_sub (g h : Super I I) : choi (g - h) = choi g - choi h := by
  ext i j; simp [choi, sub_div]
lemma choi_smul (c : ℂ) (g : Super I I) : choi (c • g) = c • choi g := by
  ext i j; simp [choi, mul_div_assoc]
lemma choi_sum {α : Type} (s : Finset α) (f : α → Super I I) :
    choi (∑ a ∈ s, f a) = ∑ a ∈ s, choi (f a) := by
  ext i j; simp [choi, Matrix.sum_apply, Finset.sum_div]
lemma choi_conjugation (l : Op I) : choi (conjugation l) = outer (ket l) (ket l) := by
  ext i j
  simp only [choi, conjugation, outer, ket_apply, star_div₀, star_sq]
  rw [← sq_mul_sq (I := I)]
  by_cases h : sq I = 0
  · simp [h]
  · field_simp
lemma choi_leftRight_one (a : Op I) : choi (leftRight a 1) = outer (ket a) phi := by
  ext i j
  simp only [choi, leftRight, outer, ket_apply, phi_apply, star_div₀, star_sq, Matrix.one_apply]
  rw [← sq_mul_sq (I := I)]
  by_cases h : sq I = 0
  · simp [h]
  · by_cases hj : j.1 = j.2
    · simp [hj]; field_simp
    · simp [hj, Ne.symm hj]
lemma choi_one_leftRight (b : Op I) : choi (leftRight 1 b) = outer phi (ket bᴴ) := by
  ext i j
  simp only [choi, leftRight, outer, ket_apply, phi_apply, star_div₀, star_sq, Matrix.one_apply,
    Matrix.conjTranspose_apply, star_star]
  rw [← sq_mul_sq (I := I)]
  by_cases h : sq I = 0
  · simp [h]
  · by_cases hi : i.1 = i.2
    · simp [hi]; field_simp
    · simp [hi]
lemma Pi_choi_leftRight_one [Nonempty I] (a : Op I) :
    (orthogonalProjector : Op (I × I)) * choi (leftRight a 1) * orthogonalProjector = 0 := by
  rw [choi_leftRight_one, Matrix.mul_assoc, outer_phi_mul_Pi, Matrix.mul_zero]
lemma Pi_choi_one_leftRight [Nonempty I] (b : Op I) :
    (orthogonalProjector : Op (I × I)) * choi (leftRight 1 b) * orthogonalProjector = 0 := by
  rw [choi_one_leftRight, Pi_mul_outer_phi, Matrix.zero_mul]
lemma Pi_choi_conj (l : Op I) (hl : l.trace = 0) :
    (orthogonalProjector : Op (I × I)) * choi (conjugation l) * orthogonalProjector =
      outer (ket l) (ket l) := by
  rw [choi_conjugation, Pi_mul_outer_ket l hl, outer_ket_mul_Pi l hl]
lemma inverseChoi_add (c d : Op (I × I)) : inverseChoi (c + d) = inverseChoi c + inverseChoi d := by
  ext i j; simp [inverseChoi, mul_add]
lemma inverseChoi_sum {α : Type} (s : Finset α) (f : α → Op (I × I)) :
    inverseChoi (∑ a ∈ s, f a) = ∑ a ∈ s, inverseChoi (f a) := by
  ext i j; simp [inverseChoi, Matrix.sum_apply, Finset.mul_sum]
lemma inverseChoi_outer_ket (l : Op I) : inverseChoi (outer (ket l) (ket l)) = conjugation l := by
  ext i j
  simp only [inverseChoi, conjugation, outer, ket_apply, star_div₀, star_sq]
  rw [← sq_mul_sq (I := I)]
  by_cases h : sq I = 0
  · 
    have hc : (Fintype.card I : ℂ) = 0 := by rw [← sq_mul_sq (I := I), h, zero_mul]
    have : IsEmpty I := by
      rw [← Fintype.card_eq_zero_iff]; exact_mod_cast hc
    exact (IsEmpty.false i.1).elim
  · field_simp
lemma traceSystem_add (x y : Op (I × I)) : traceSystem (x + y) = traceSystem x + traceSystem y := by
  ext i j; simp [traceSystem, Finset.sum_add_distrib]
lemma traceSystem_sum {α : Type} (s : Finset α) (f : α → Op (I × I)) :
    traceSystem (∑ a ∈ s, f a) = ∑ a ∈ s, traceSystem (f a) := by
  ext i j; simp [traceSystem, Matrix.sum_apply]; rw [Finset.sum_comm]
lemma card_smul_traceSystem_outer_ket (l : Op I) :
    (Fintype.card I : ℂ) • (traceSystem (outer (ket l) (ket l)))ᵀ = lᴴ * l := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.transpose_apply, traceSystem, outer, ket_apply,
    star_div₀, star_sq, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  rw [← sq_mul_sq (I := I)]
  by_cases h : sq I = 0
  · have hc : (Fintype.card I : ℂ) = 0 := by rw [← sq_mul_sq (I := I), h, zero_mul]
    have : IsEmpty I := by
      rw [← Fintype.card_eq_zero_iff]; exact_mod_cast hc
    exact (IsEmpty.false i).elim
  · rw [Finset.mul_sum]; congr 1; ext a; field_simp
theorem canonicalC_generator {n : ℕ} (r : LindbladRepresentation n) :
    canonicalC (generator r) = representationC r := by
  have hc := fun a => Pi_choi_conj (r.jump a) (r.traceless a)
  unfold canonicalC generator hamiltonianGenerator representationD representationC
  rw [choi_add, choi_smul, choi_sub, choi_sub, choi_sum, choi_smul, choi_add]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, Pi_choi_leftRight_one, Pi_choi_one_leftRight,
    hc, sub_zero, smul_zero, add_zero, zero_add]
theorem card_qubits (n : ℕ) : (Fintype.card (Qubits n) : ℂ) = (2 : ℂ) ^ n := by
  simp [Qubits]
theorem canonicalA_generator {n : ℕ} (r : LindbladRepresentation n) :
    canonicalA (generator r) = representationA r := by
  unfold canonicalA
  rw [canonicalC_generator, representationC, traceSystem_sum, Matrix.transpose_sum,
    Finset.smul_sum, representationA]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← card_qubits n, card_smul_traceSystem_outer_ket]
theorem canonicalD_generator {n : ℕ} (r : LindbladRepresentation n) :
    canonicalD (generator r) = representationD r := by
  unfold canonicalD
  rw [canonicalA_generator, canonicalC_generator, representationC, inverseChoi_sum, representationD]
  simp only [inverseChoi_outer_ket]
end LindbladTolerant.Testing.M23
open LindbladTolerant.Testing LindbladTolerant.Testing.M23 in
theorem solution {n : ℕ} (hn : 1 ≤ n) (r : LindbladRepresentation n) :
    representationC r = orthogonalProjector * choi (generator r) * orthogonalProjector ∧
    representationC r = canonicalC (generator r) ∧
    representationA r = canonicalA (generator r) ∧
    representationD r = canonicalD (generator r) ∧
    (representationC r).trace.re = rate (generator r) ∧
    (∀ s : LindbladRepresentation n, generator s = generator r →
      representationC s = representationC r ∧ representationA s = representationA r ∧
      representationD s = representationD r ∧
      (representationC s).trace.re = (representationC r).trace.re) := by
  refine ⟨(canonicalC_generator r).symm, (canonicalC_generator r).symm,
    (canonicalA_generator r).symm, (canonicalD_generator r).symm, ?_, ?_⟩
  · rw [rate, canonicalC_generator]
  · intro s hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← canonicalC_generator s, hs, canonicalC_generator]
    · rw [← canonicalA_generator s, hs, canonicalA_generator]
    · rw [← canonicalD_generator s, hs, canonicalD_generator]
    · rw [← canonicalC_generator s, hs, canonicalC_generator]
