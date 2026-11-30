-- Prove2me | solution 1 for LindbladTolerant.Testing.distance_from_hamiltonian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:45:01.098823+00:00
-- url     : https://prove2.me/submissions/c4c57f61-99d2-4f0a-bb39-a44b88fb6947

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
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped ComplexOrder BigOperators Matrix ComplexConjugate
namespace LindbladTolerant.Testing.M23
open LindbladTolerant.Testing
variable {I : Type} [Fintype I] [DecidableEq I]
def dot (v w : I × I → ℂ) : ℂ := ∑ k, star (v k) * w k
lemma outer_mul_outer (a b c e : I × I → ℂ) :
    outer a b * outer c e = dot b c • outer a e := by
  ext i j
  simp only [Matrix.mul_apply, outer, dot, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_); ring
lemma trace_outer (a b : I × I → ℂ) : (outer a b).trace = dot b a := by
  simp only [Matrix.trace, Matrix.diag, outer, dot]
  refine Finset.sum_congr rfl (fun k _ => ?_); ring
lemma conjTranspose_outer (a b : I × I → ℂ) : (outer a b)ᴴ = outer b a := by
  ext i j; simp [outer, Matrix.conjTranspose_apply, mul_comm]
lemma mul_outer (M : Op (I × I)) (a b : I × I → ℂ) : M * outer a b = outer (M *ᵥ a) b := by
  ext i j
  simp only [Matrix.mul_apply, outer, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_); ring
lemma outer_mul (M : Op (I × I)) (a b : I × I → ℂ) : outer a b * M = outer a (Mᴴ *ᵥ b) := by
  ext i j
  simp only [Matrix.mul_apply, outer, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_); ring
lemma dot_comm_star (a b : I × I → ℂ) : dot a b = star (dot b a) := by
  simp only [dot, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl (fun k _ => ?_); ring
lemma sum_normSq_eq (X : Op (I × I)) :
    ∑ i, ∑ j, Complex.normSq (X i j) = (Xᴴ * X).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Complex.normSq_apply]
  simp [Complex.mul_re]
lemma choi_inverseChoi [Nonempty I] (c : Op (I × I)) : choi (inverseChoi c) = c := by
  ext i j
  simp only [choi, inverseChoi]
  have := card_ne_zero' (I := I)
  field_simp
lemma frobenius_sq_choi [Nonempty I] (g : Super I I) :
    (∑ ij, ∑ rs, Complex.normSq (g ij rs)) / (Fintype.card I : ℝ)^2 =
      ∑ p, ∑ q, Complex.normSq (choi g p q) := by
  have hd : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
  simp only [choi, Complex.normSq_div, Complex.normSq_natCast]
  simp only [Fintype.sum_prod_type, Finset.sum_div]
  have e : ∀ x : ℝ, x / (Fintype.card I : ℝ)^2 = x / ((Fintype.card I : ℝ) * (Fintype.card I : ℝ)) :=
    fun x => by ring
  simp only [e]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
end LindbladTolerant.Testing.M23
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped ComplexOrder BigOperators Matrix ComplexConjugate
namespace LindbladTolerant.Testing.M23
open LindbladTolerant.Testing
variable {I : Type} [Fintype I] [DecidableEq I]
lemma dot_phi_phi [Nonempty I] : dot (phi : I × I → ℂ) phi = 1 := phi_norm
lemma C_mul_outer_phi [Nonempty I] (C : Op (I × I))
    (hP : orthogonalProjector * C * orthogonalProjector = C) (w : I × I → ℂ) :
    C * outer phi w = 0 := by
  rw [← hP, Matrix.mul_assoc, Pi_mul_outer_phi, Matrix.mul_zero]
lemma outer_phi_mul_C [Nonempty I] (C : Op (I × I))
    (hP : orthogonalProjector * C * orthogonalProjector = C) (v : I × I → ℂ) :
    outer v phi * C = 0 := by
  rw [← hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, outer_phi_mul_Pi, Matrix.zero_mul,
    Matrix.zero_mul]
lemma trace_X_sq [Nonempty I] (C : Op (I × I))
    (hP : orthogonalProjector * C * orthogonalProjector = C) (u : I × I → ℂ) :
    ((C - (1/2 : ℂ) • (outer u phi + outer phi u)) *
      (C - (1/2 : ℂ) • (outer u phi + outer phi u))).trace =
      (C * C).trace + (1/4 : ℂ) * (dot phi u * dot phi u + dot u phi * dot u phi
        + 2 * dot u u) := by
  have e1 := C_mul_outer_phi C hP u
  have e2 := outer_phi_mul_C C hP u
  have t1 : (C * outer u phi).trace = 0 := by
    rw [Matrix.trace_mul_comm, e2, Matrix.trace_zero]
  have t2 : (outer phi u * C).trace = 0 := by
    rw [Matrix.trace_mul_comm, e1, Matrix.trace_zero]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, e1, e2, outer_mul_outer, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, t1, t2, trace_outer, Matrix.trace_zero, smul_zero, smul_eq_mul,
    dot_phi_phi, add_zero, zero_add, smul_add]
  ring
lemma dot_phi_ket [Nonempty I] (A : Op I) :
    dot (phi : I × I → ℂ) (ket A) = A.trace / (Fintype.card I : ℂ) := by
  simp only [dot, phi_apply, ket_apply, star_div₀, star_sq]
  rw [Fintype.sum_prod_type]
  have : ∀ a : I, ∑ b : I, star (if a = b then (1:ℂ) else 0) / sq I * (A a b / sq I)
      = A a a / (sq I * sq I) := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [if_true, star_one]; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [Finset.sum_congr rfl (fun a _ => this a), ← Finset.sum_div, sq_mul_sq]
  rfl
lemma dot_ket_ket [Nonempty I] (A : Op I) :
    dot (ket A) (ket A) * (Fintype.card I : ℂ) = (Aᴴ * A).trace := by
  simp only [dot, ket_apply, star_div₀, star_sq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul, ← sq_mul_sq (I := I)]
  have hs := sq_ne_zero (I := I)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  field_simp
lemma trace_traceSystem (x : Op (I × I)) : (traceSystem x).trace = x.trace := by
  simp only [Matrix.trace, Matrix.diag, traceSystem]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
lemma traceSystem_smul (c : ℂ) (x : Op (I × I)) : traceSystem (c • x) = c • traceSystem x := by
  ext i j; simp [traceSystem, Finset.mul_sum]
lemma trace_real_of_herm {J : Type} [Fintype J] (X : Op J) (h : Xᴴ = X) :
    X.trace = ((X.trace.re : ℝ) : ℂ) := by
  have h2 : star X.trace = X.trace := by rw [← Matrix.trace_conjTranspose, h]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have := congrArg Complex.im h2
    simp at this
    linarith
theorem rsi_main {n : ℕ} (g : Super (Qubits n) (Qubits n)) (hl : IsLindblad g)
    (hp : 0 < rate g) :
    frobenius (canonicalD g) = rate g * Real.sqrt (1 + functional (jumpState g hp)) := by
  obtain ⟨r, rfl⟩ := hl
  have hne : Nonempty (Qubits n) := ⟨fun _ => false⟩
  set C := canonicalC (generator r) with hCdef
  set A := canonicalA (generator r) with hAdef
  set T := traceSystem C with hTdef
  have hP : orthogonalProjector * C * orthogonalProjector = C := by
    rw [hCdef, canonicalC]
    rw [Matrix.mul_assoc orthogonalProjector (choi (generator r)) orthogonalProjector]
    have hPP : (orthogonalProjector : Op (Qubits n × Qubits n)) * orthogonalProjector =
        orthogonalProjector := by
      rw [orthogonalProjector, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, Matrix.one_mul, phiProjector, outer_mul_outer, dot_phi_phi, one_smul]
      abel
    simp only [← Matrix.mul_assoc, hPP]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hPP, ← Matrix.mul_assoc]
  have hCh : Cᴴ = C := by
    rw [hCdef, canonicalC_generator, representationC, Matrix.conjTranspose_sum]
    simp only [conjTranspose_outer]
  have hAh : Aᴴ = A := by
    rw [hAdef, canonicalA_generator, representationA, Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hcard : (Fintype.card (Qubits n) : ℂ) = (2 : ℂ) ^ n := card_qubits n
  have hcardR : (Fintype.card (Qubits n) : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast (card_qubits n)
  have hA : A = (Fintype.card (Qubits n) : ℂ) • Tᵀ := by
    rw [hAdef, canonicalA, hcard]
  have hX : choi (canonicalD (generator r)) =
      C - (1/2 : ℂ) • (outer (ket A) phi + outer phi (ket A)) := by
    rw [canonicalD, choi_sub, choi_smul, choi_add, choi_inverseChoi, choi_leftRight_one,
      choi_one_leftRight, ← hAdef, hAh]
  set u := ket A with hu
  set Γ := rate (generator r) with hΓ
  have hTrC : C.trace = (Γ : ℂ) := by
    rw [hΓ, rate, ← hCdef]; exact trace_real_of_herm C hCh
  have hdpu : dot phi u = (Γ : ℂ) := by
    rw [hu, dot_phi_ket, hA, Matrix.trace_smul, Matrix.trace_transpose, hTdef,
      trace_traceSystem, hTrC, smul_eq_mul]
    field_simp [card_ne_zero' (I := Qubits n)]
  have hdup : dot u phi = (Γ : ℂ) := by
    rw [dot_comm_star, hdpu, Complex.star_def, Complex.conj_ofReal]
  have hduu : dot u u = (Fintype.card (Qubits n) : ℂ) * (T * T).trace := by
    have h1 := dot_ket_ket A
    rw [← hu, hAh, hA, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      ← Matrix.transpose_mul, Matrix.trace_transpose, smul_eq_mul, smul_eq_mul] at h1
    have hc := card_ne_zero' (I := Qubits n)
    field_simp at h1
    linear_combination h1
  have hXh : (C - (1/2 : ℂ) • (outer u phi + outer phi u))ᴴ =
      C - (1/2 : ℂ) • (outer u phi + outer phi u) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      conjTranspose_outer, conjTranspose_outer, hCh]
    simp only [star_div₀, star_one, star_ofNat]
    rw [add_comm (outer phi u)]
  have hF2 : (∑ ij, ∑ rs, Complex.normSq (canonicalD (generator r) ij rs)) /
      (Fintype.card (Qubits n) : ℝ)^2 =
      (C * C).trace.re + (Γ^2 + Γ^2 + 2 * ((Fintype.card (Qubits n) : ℝ) * (T*T).trace.re)) / 4 := by
    rw [frobenius_sq_choi, hX, sum_normSq_eq, hXh, trace_X_sq C hP u, hdpu, hdup, hduu]
    simp only [Complex.add_re, Complex.mul_re]
    have h2 : ((2:ℂ)^n) = (((2:ℝ)^n : ℝ) : ℂ) := by push_cast; rfl
    norm_num
    rw [h2, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hTT : ((T * T).trace.re) = ((T * T).trace.re) := rfl
  have hfun : functional (jumpState (generator r) hp) =
      (Γ⁻¹)^2 * (C * C).trace.re +
        ((2:ℝ)^n * ((Γ⁻¹)^2 * (T * T).trace.re) - 1) / 2 := by
    rw [functional, jumpState, ← hCdef, traceSystem_smul, ← hTdef, ← hΓ]
    have hc : ((Γ : ℂ))⁻¹ = ((Γ⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hc]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_smul, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    ring
  have hΓpos : 0 < Γ := hp
  have key : (∑ ij, ∑ rs, Complex.normSq (canonicalD (generator r) ij rs)) /
      (Fintype.card (Qubits n) : ℝ)^2 =
      Γ^2 * (1 + functional (jumpState (generator r) hp)) := by
    rw [hF2, hfun, hcardR]
    field_simp
    ring
  rw [frobenius, key, Real.sqrt_mul (sq_nonneg Γ), Real.sqrt_sq hΓpos.le]
end LindbladTolerant.Testing.M23
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped ComplexOrder BigOperators Matrix ComplexConjugate
namespace LindbladTolerant.Testing.M23
open LindbladTolerant.Testing
lemma dot_ket_ket2 {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (A B : Op I) :
    dot (ket A) (ket B) * (Fintype.card I : ℂ) = (Aᴴ * B).trace := by
  simp only [dot, ket_apply, star_div₀, star_sq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul, ← sq_mul_sq (I := I)]
  have hs := sq_ne_zero (I := I)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  field_simp
lemma outer_isHermitian_self {J : Type} [Fintype J] (v : J → ℂ) :
    (outer v v).PosSemidef := by
  have : outer v v = Matrix.vecMulVec v (star v) := by
    ext i j; simp [outer, Matrix.vecMulVec_apply]
  rw [this]; exact Matrix.posSemidef_vecMulVec_self_star v
lemma trace_sq_herm {J : Type} [Fintype J] [DecidableEq J] (X : Matrix J J ℂ)
    (hX : X.IsHermitian) : (X * X).trace.re = ∑ i, (hX.eigenvalues i) ^ 2 := by
  have hs := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  set U := hX.eigenvectorUnitary
  set D : Matrix J J ℂ := Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)
  have hUU : (star (U : Matrix J J ℂ)) * U = 1 := Unitary.coe_star_mul_self U
  have e : X * X = (U : Matrix J J ℂ) * (D * D) * star (U : Matrix J J ℂ) := by
    rw [hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Matrix J J ℂ)) (U : Matrix J J ℂ), hUU, Matrix.one_mul]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [pow_two]
lemma sum_sq_le_of_sum_zero {J : Type} [Fintype J] [DecidableEq J] (x : J → ℝ) (h : ∑ i, x i = 0) :
    ∑ i, x i ^ 2 ≤ (∑ i, |x i|) ^ 2 / 2 := by
  set S := ∑ i, |x i|
  have hk : ∀ k, 2 * |x k| ≤ S := by
    intro k
    have h1 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ k)
    have h2 := Finset.add_sum_erase Finset.univ (fun i => |x i|) (Finset.mem_univ k)
    have h3 : |x k| = |∑ i ∈ Finset.univ.erase k, x i| := by
      rw [h] at h1
      have : x k = -∑ i ∈ Finset.univ.erase k, x i := by linarith
      rw [this, abs_neg]
    have h4 := Finset.abs_sum_le_sum_abs x (Finset.univ.erase k)
    linarith
  calc ∑ i, x i ^ 2 = ∑ i, |x i| * |x i| := by
        refine Finset.sum_congr rfl (fun i _ => ?_); rw [abs_mul_abs_self, pow_two]
    _ ≤ ∑ i, (S / 2) * |x i| := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have := hk i
        have := abs_nonneg (x i)
        nlinarith
    _ = S ^ 2 / 2 := by rw [← Finset.mul_sum]; ring
section gen
variable {n : ℕ} (r : LindbladRepresentation n)
lemma Qne : Nonempty (Qubits n) := ⟨fun _ => false⟩
lemma PiPi : (orthogonalProjector : Op (Qubits n × Qubits n)) * orthogonalProjector =
    orthogonalProjector := by
  have := Qne (n := n)
  rw [orthogonalProjector, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, phiProjector, outer_mul_outer, dot_phi_phi, one_smul]
  abel
lemma Pi_herm : (orthogonalProjector : Op (Qubits n × Qubits n)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [orthogonalProjector, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, phiProjector,
    conjTranspose_outer]
lemma hP_gen : orthogonalProjector * canonicalC (generator r) * orthogonalProjector =
    canonicalC (generator r) := by
  rw [canonicalC]
  rw [Matrix.mul_assoc orthogonalProjector (choi (generator r)) orthogonalProjector]
  simp only [← Matrix.mul_assoc, PiPi]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, PiPi, ← Matrix.mul_assoc]
lemma C_herm : (canonicalC (generator r))ᴴ = canonicalC (generator r) := by
  rw [canonicalC_generator, representationC, Matrix.conjTranspose_sum]
  simp only [conjTranspose_outer]
lemma C_psd : (canonicalC (generator r)).PosSemidef := by
  rw [canonicalC_generator, representationC]
  exact Matrix.posSemidef_sum _ (fun a _ => outer_isHermitian_self _)
lemma A_herm : (canonicalA (generator r))ᴴ = canonicalA (generator r) := by
  rw [canonicalA_generator, representationA, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
lemma choi_D : choi (canonicalD (generator r)) =
    canonicalC (generator r) - (1/2 : ℂ) • (outer (ket (canonicalA (generator r))) phi +
      outer phi (ket (canonicalA (generator r)))) := by
  have := Qne (n := n)
  rw [canonicalD, choi_sub, choi_smul, choi_add, choi_inverseChoi, choi_leftRight_one,
    choi_one_leftRight, A_herm]
lemma trC : (canonicalC (generator r)).trace = (rate (generator r) : ℂ) :=
  trace_real_of_herm _ (C_herm r)
lemma dot_phi_u : dot phi (ket (canonicalA (generator r))) = (rate (generator r) : ℂ) := by
  have := Qne (n := n)
  have hcard : (Fintype.card (Qubits n) : ℂ) = (2 : ℂ) ^ n := card_qubits n
  rw [dot_phi_ket, canonicalA, Matrix.trace_smul, Matrix.trace_transpose, trace_traceSystem,
    trC, smul_eq_mul, ← hcard]
  field_simp [card_ne_zero' (I := Qubits n)]
lemma dot_u_phi : dot (ket (canonicalA (generator r))) phi = (rate (generator r) : ℂ) := by
  rw [dot_comm_star, dot_phi_u, Complex.star_def, Complex.conj_ofReal]
lemma choi_gen : choi (generator r) =
    (-Complex.I) • (outer (ket r.hamiltonian) phi - outer phi (ket r.hamiltonian)) +
      choi (canonicalD (generator r)) := by
  have hg : generator r = hamiltonianGenerator r.hamiltonian + canonicalD (generator r) := by
    conv_lhs => rw [generator]
    rw [canonicalD_generator]
  have hH : r.hamiltonianᴴ = r.hamiltonian := r.hermitian
  conv_lhs => rw [hg]
  rw [choi_add, hamiltonianGenerator, choi_smul, choi_sub, choi_leftRight_one, choi_one_leftRight, hH]
lemma K_herm (h : Qubits n × Qubits n → ℂ) :
    ((-Complex.I) • (outer h phi - outer phi h))ᴴ = (-Complex.I) • (outer h phi - outer phi h) := by
  ext i j
  simp [outer, Matrix.conjTranspose_apply]
  ring
lemma X_herm : (choi (canonicalD (generator r)))ᴴ = choi (canonicalD (generator r)) := by
  rw [choi_D, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    conjTranspose_outer, conjTranspose_outer, C_herm]
  simp only [star_div₀, star_one, star_ofNat]
  rw [add_comm (outer phi _)]
lemma choi_gen_herm : (choi (generator r)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [choi_gen, Matrix.conjTranspose_add, K_herm, X_herm]
lemma dot_phi_h : dot phi (ket r.hamiltonian) = dot (ket r.hamiltonian) phi := by
  have := Qne (n := n)
  rw [dot_comm_star (ket r.hamiltonian), dot_phi_ket, star_div₀]
  have hH : r.hamiltonianᴴ = r.hamiltonian := r.hermitian
  have ht := trace_real_of_herm _ hH
  rw [ht]
  simp [Complex.star_def]
lemma dot_u_h : dot (ket (canonicalA (generator r))) (ket r.hamiltonian) =
    dot (ket r.hamiltonian) (ket (canonicalA (generator r))) := by
  have := Qne (n := n)
  have h1 := dot_ket_ket2 (canonicalA (generator r)) r.hamiltonian
  have h2 := dot_ket_ket2 r.hamiltonian (canonicalA (generator r))
  have hH : r.hamiltonianᴴ = r.hamiltonian := r.hermitian
  rw [A_herm] at h1
  rw [hH, Matrix.trace_mul_comm] at h2
  have hc := card_ne_zero' (I := Qubits n)
  have : dot (ket (canonicalA (generator r))) (ket r.hamiltonian) * (Fintype.card (Qubits n) : ℂ) =
      dot (ket r.hamiltonian) (ket (canonicalA (generator r))) * (Fintype.card (Qubits n) : ℂ) := by
    rw [h1, h2]
  exact mul_right_cancel₀ hc this
lemma trace_XK : (choi (canonicalD (generator r)) *
    ((-Complex.I) • (outer (ket r.hamiltonian) phi - outer phi (ket r.hamiltonian)))).trace = 0 := by
  have := Qne (n := n)
  have hP := hP_gen r
  have e1 := C_mul_outer_phi (canonicalC (generator r)) hP (ket r.hamiltonian)
  have t1 : (canonicalC (generator r) * outer (ket r.hamiltonian) phi).trace = 0 := by
    rw [Matrix.trace_mul_comm, outer_phi_mul_C _ hP, Matrix.trace_zero]
  rw [choi_D]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, e1, outer_mul_outer, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, t1, trace_outer, Matrix.trace_zero, smul_zero, smul_eq_mul,
    dot_phi_phi, add_zero, zero_add, smul_add, smul_sub, sub_zero, zero_sub]
  simp only [Matrix.trace_neg, one_smul, Matrix.trace_add, Matrix.trace_smul, trace_outer,
    smul_eq_mul, smul_add]
  rw [dot_phi_u, dot_u_phi, dot_phi_h, dot_u_h]
  ring
lemma trace_choi_gen : (choi (generator r)).trace = 0 := by
  rw [choi_gen, choi_D]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, trace_outer, smul_eq_mul]
  rw [trC, dot_phi_u, dot_u_phi, dot_phi_h]
  ring
lemma hs_D_le : (choi (canonicalD (generator r)) * choi (canonicalD (generator r))).trace.re ≤
    (choi (generator r) * choi (generator r)).trace.re := by
  have hXK := trace_XK r
  have hKX : ((-Complex.I) • (outer (ket r.hamiltonian) phi - outer phi (ket r.hamiltonian)) *
      choi (canonicalD (generator r))).trace = 0 := by
    rw [Matrix.trace_mul_comm]; exact hXK
  have hK : 0 ≤ (((-Complex.I) • (outer (ket r.hamiltonian) phi - outer phi (ket r.hamiltonian))) *
      ((-Complex.I) • (outer (ket r.hamiltonian) phi - outer phi (ket r.hamiltonian)))).trace.re := by
    have := sum_normSq_eq ((-Complex.I) • (outer (ket r.hamiltonian) phi - outer phi (ket r.hamiltonian)))
    rw [K_herm] at this
    rw [← this]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))
  rw [choi_gen]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  rw [hXK, hKX, Complex.zero_re]
  linarith
end gen
end LindbladTolerant.Testing.M23
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped ComplexOrder BigOperators Matrix ComplexConjugate
namespace LindbladTolerant.Testing.M23
open LindbladTolerant.Testing
section gen2
variable {n : ℕ} (r : LindbladRepresentation n)
noncomputable def Kop (M : Op (Qubits n)) : Op (Qubits n × Qubits n) :=
  (-Complex.I) • (outer (ket M) phi - outer phi (ket M))
lemma Kop_herm (M : Op (Qubits n)) : (Kop M)ᴴ = Kop M := K_herm _
lemma dot_phi_ketM (M : Op (Qubits n)) (hM : Mᴴ = M) : dot phi (ket M) = dot (ket M) phi := by
  have := Qne (n := n)
  rw [dot_comm_star (ket M), dot_phi_ket, star_div₀]
  have ht := trace_real_of_herm _ hM
  rw [ht]
  simp [Complex.star_def]
lemma dot_u_M (M : Op (Qubits n)) (hM : Mᴴ = M) :
    dot (ket (canonicalA (generator r))) (ket M) = dot (ket M) (ket (canonicalA (generator r))) := by
  have := Qne (n := n)
  have h1 := dot_ket_ket2 (canonicalA (generator r)) M
  have h2 := dot_ket_ket2 M (canonicalA (generator r))
  rw [A_herm] at h1
  rw [hM, Matrix.trace_mul_comm] at h2
  have hc := card_ne_zero' (I := Qubits n)
  have : dot (ket (canonicalA (generator r))) (ket M) * (Fintype.card (Qubits n) : ℂ) =
      dot (ket M) (ket (canonicalA (generator r))) * (Fintype.card (Qubits n) : ℂ) := by
    rw [h1, h2]
  exact mul_right_cancel₀ hc this
lemma trace_XKM (M : Op (Qubits n)) (hM : Mᴴ = M) :
    (choi (canonicalD (generator r)) * Kop M).trace = 0 := by
  have := Qne (n := n)
  have hP := hP_gen r
  have e1 := C_mul_outer_phi (canonicalC (generator r)) hP (ket M)
  have t1 : (canonicalC (generator r) * outer (ket M) phi).trace = 0 := by
    rw [Matrix.trace_mul_comm, outer_phi_mul_C _ hP, Matrix.trace_zero]
  rw [choi_D, Kop]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, e1, outer_mul_outer, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, t1, trace_outer, Matrix.trace_zero, smul_zero, smul_eq_mul,
    dot_phi_phi, add_zero, zero_add, smul_add, smul_sub, sub_zero, zero_sub]
  simp only [Matrix.trace_neg, one_smul, Matrix.trace_add, Matrix.trace_smul, trace_outer,
    smul_eq_mul, smul_add]
  rw [dot_phi_u, dot_u_phi, dot_phi_ketM M hM, dot_u_M r M hM]
  ring
lemma choi_hamGen (M : Op (Qubits n)) (hM : Mᴴ = M) :
    choi (hamiltonianGenerator M) = Kop M := by
  rw [hamiltonianGenerator, choi_smul, choi_sub, choi_leftRight_one, choi_one_leftRight, hM, Kop]
lemma ket_sub' (A B : Op (Qubits n)) : ket (A - B) = ket A - ket B := by
  ext i; simp [ket, sub_div]
lemma Kop_sub (A B : Op (Qubits n)) : Kop A - Kop B = Kop (A - B) := by
  ext i j
  simp only [Kop, ket_sub', Matrix.sub_apply, Matrix.smul_apply, outer, Pi.sub_apply, star_sub,
    smul_eq_mul]
  ring
lemma choi_diff (K : Op (Qubits n)) (hK : Kᴴ = K) :
    choi (generator r - hamiltonianGenerator K) =
      Kop (r.hamiltonian - K) + choi (canonicalD (generator r)) := by
  rw [choi_sub, choi_gen, choi_hamGen K hK, ← Kop_sub]
  change Kop r.hamiltonian + _ - _ = _
  abel
lemma hs_split (K : Op (Qubits n)) (hK : Kᴴ = K) :
    ∑ p, ∑ q, Complex.normSq (choi (generator r - hamiltonianGenerator K) p q) =
      ∑ p, ∑ q, Complex.normSq (Kop (r.hamiltonian - K) p q) +
        ∑ p, ∑ q, Complex.normSq (choi (canonicalD (generator r)) p q) := by
  have hM : (r.hamiltonian - K)ᴴ = r.hamiltonian - K := by
    rw [Matrix.conjTranspose_sub, hK, r.hermitian.eq]
  have hXK := trace_XKM r (r.hamiltonian - K) hM
  have hKX : (Kop (r.hamiltonian - K) * choi (canonicalD (generator r))).trace = 0 := by
    rw [Matrix.trace_mul_comm]; exact hXK
  rw [choi_diff r K hK, sum_normSq_eq, sum_normSq_eq, sum_normSq_eq, Matrix.conjTranspose_add,
    Kop_herm, X_herm]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  rw [hXK, hKX, Complex.zero_re]
  ring
lemma hs_zero_iff {J : Type} [Fintype J] (Y : Matrix J J ℂ) :
    ∑ p, ∑ q, Complex.normSq (Y p q) = 0 ↔ Y = 0 := by
  constructor
  · intro h
    ext p q
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun p' _ =>
      Finset.sum_nonneg (fun q' _ => Complex.normSq_nonneg (Y p' q')))).1 h p (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ =>
      Complex.normSq_nonneg (Y p q))).1 h1 q (Finset.mem_univ _)
    simpa using h2
  · intro h; subst h; simp
lemma hs_nonneg {J : Type} [Fintype J] (Y : Matrix J J ℂ) :
    0 ≤ ∑ p, ∑ q, Complex.normSq (Y p q) :=
  Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ => Complex.normSq_nonneg _))
lemma outer_mulVec (a b w : Qubits n × Qubits n → ℂ) : outer a b *ᵥ w = dot b w • a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, outer, dot, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_); ring
lemma Kop_eq_zero_iff (M : Op (Qubits n)) (hM : Mᴴ = M) :
    Kop M = 0 ↔ ∃ a : ℝ, M = (a : ℂ) • (1 : Op (Qubits n)) := by
  have := Qne (n := n)
  have hs := sq_ne_zero (I := Qubits n)
  constructor
  · intro h
    have h1 : outer (ket M) phi = outer phi (ket M) := by
      rw [Kop, smul_eq_zero] at h
      rcases h with h | h
      · exact absurd h (by simp)
      · exact sub_eq_zero.1 h
    have h2 := congrArg (fun Z => Z *ᵥ (phi : Qubits n × Qubits n → ℂ)) h1
    simp only [outer_mulVec, dot_phi_phi, one_smul] at h2
    set c := dot (ket M) phi
    have hc : c = ((c.re : ℝ) : ℂ) := by
      have e := dot_phi_ketM M hM
      rw [dot_comm_star] at e
      apply Complex.ext
      · simp
      · simp only [Complex.ofReal_im]
        have := congrArg Complex.im e
        simp [Complex.star_def] at this
        linarith
    refine ⟨c.re, ?_⟩
    ext i j
    have h3 := congrFun h2 (i, j)
    simp only [ket_apply, phi_apply, Pi.smul_apply, smul_eq_mul] at h3
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ← hc]
    field_simp at h3
    rw [h3]
  · rintro ⟨a, rfl⟩
    ext i j
    simp only [Kop, outer, ket_apply, phi_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.zero_apply, star_div₀, star_mul', Complex.star_def,
      Complex.conj_ofReal, star_sq]
    split_ifs <;> simp <;> ring
lemma inverseChoi_choi' (g : Super (Qubits n) (Qubits n)) : inverseChoi (choi g) = g := by
  have := Qne (n := n)
  have := card_ne_zero' (I := Qubits n)
  ext i j
  simp only [inverseChoi, choi]
  field_simp
lemma frob_eq (g : Super (Qubits n) (Qubits n)) :
    frobenius g = Real.sqrt (∑ p, ∑ q, Complex.normSq (choi g p q)) := by
  have := Qne (n := n)
  rw [frobenius, frobenius_sq_choi]
end gen2
theorem dfh_main {n : ℕ} (r : LindbladRepresentation n) :
    (∀ K : Op (Qubits n), K.IsHermitian →
      frobenius (canonicalD (generator r)) ≤ frobenius (generator r - hamiltonianGenerator K)) ∧
    (∃ K : Op (Qubits n), K.IsHermitian ∧
      frobenius (generator r - hamiltonianGenerator K) = frobenius (canonicalD (generator r))) ∧
    (∀ K : Op (Qubits n), K.IsHermitian →
      (frobenius (generator r - hamiltonianGenerator K) = frobenius (canonicalD (generator r)) ↔
        ∃ a : ℝ, K - r.hamiltonian = (a : ℂ) • (1 : Op (Qubits n)))) ∧
    (frobenius (canonicalD (generator r)) = 0 ↔
      ∃ K : Op (Qubits n), K.IsHermitian ∧ generator r = hamiltonianGenerator K) := by
  have part1 : ∀ K : Op (Qubits n), K.IsHermitian →
      frobenius (canonicalD (generator r)) ≤ frobenius (generator r - hamiltonianGenerator K) := by
    intro K hK
    rw [frob_eq, frob_eq, hs_split r K hK.eq]
    apply Real.sqrt_le_sqrt
    have := hs_nonneg (Kop (r.hamiltonian - K))
    linarith
  have hHH : ∑ p, ∑ q, Complex.normSq (Kop (r.hamiltonian - r.hamiltonian) p q) = 0 := by
    rw [hs_zero_iff, sub_self]
    have h0 : (0 : Op (Qubits n)) = ((0 : ℝ) : ℂ) • (1 : Op (Qubits n)) := by simp
    exact (Kop_eq_zero_iff (0 : Op (Qubits n)) (by simp)).2 ⟨0, h0⟩
  refine ⟨part1, ⟨r.hamiltonian, r.hermitian, ?_⟩, ?_, ?_⟩
  · rw [frob_eq, frob_eq, hs_split r _ r.hermitian.eq, hHH, zero_add]
  · intro K hK
    have hM : (r.hamiltonian - K)ᴴ = r.hamiltonian - K := by
      rw [Matrix.conjTranspose_sub, hK.eq, r.hermitian.eq]
    rw [frob_eq, frob_eq, hs_split r K hK.eq]
    rw [Real.sqrt_inj (add_nonneg (hs_nonneg _) (hs_nonneg _)) (hs_nonneg _)]
    constructor
    · intro h
      have h0 : ∑ p, ∑ q, Complex.normSq (Kop (r.hamiltonian - K) p q) = 0 := by linarith
      rw [hs_zero_iff, Kop_eq_zero_iff _ hM] at h0
      obtain ⟨a, ha⟩ := h0
      refine ⟨-a, ?_⟩
      rw [Complex.ofReal_neg, neg_smul, ← ha]
      abel
    · rintro ⟨a, ha⟩
      have h0 : Kop (r.hamiltonian - K) = 0 := by
        rw [Kop_eq_zero_iff _ hM]
        refine ⟨-a, ?_⟩
        rw [Complex.ofReal_neg, neg_smul, ← ha]
        abel
      rw [h0]
      simp
  · constructor
    · intro h
      refine ⟨r.hamiltonian, r.hermitian, ?_⟩
      have h1 : frobenius (generator r - hamiltonianGenerator r.hamiltonian) = 0 := by
        rw [frob_eq, hs_split r _ r.hermitian.eq, hHH, zero_add, ← frob_eq, h]
      rw [frob_eq, Real.sqrt_eq_zero (hs_nonneg _), hs_zero_iff] at h1
      have h2 := congrArg inverseChoi h1
      rw [inverseChoi_choi'] at h2
      have h3 : inverseChoi (0 : Op (Qubits n × Qubits n)) = 0 := by
        ext i j; simp [inverseChoi]
      rw [h3] at h2
      exact sub_eq_zero.1 h2
    · rintro ⟨K, hK, hg⟩
      have h1 := part1 K hK
      rw [hg, sub_self] at h1
      have h0 : frobenius (0 : Super (Qubits n) (Qubits n)) = 0 := by simp [frobenius]
      rw [h0] at h1
      have h2 : 0 ≤ frobenius (canonicalD (generator r)) := Real.sqrt_nonneg _
      rw [hg] at h2 ⊢
      linarith
end LindbladTolerant.Testing.M23
open LindbladTolerant.Testing
theorem solution {n : ℕ} (hn : 1 ≤ n) (r : LindbladRepresentation n) :
    (∀ K : Op (Qubits n), K.IsHermitian →
      frobenius (canonicalD (generator r)) ≤ frobenius (generator r - hamiltonianGenerator K)) ∧
    (∃ K : Op (Qubits n), K.IsHermitian ∧
      frobenius (generator r - hamiltonianGenerator K) = frobenius (canonicalD (generator r))) ∧
    (∀ K : Op (Qubits n), K.IsHermitian →
      (frobenius (generator r - hamiltonianGenerator K) = frobenius (canonicalD (generator r)) ↔
        ∃ a : ℝ, K - r.hamiltonian = (a : ℂ) • (1 : Op (Qubits n)))) ∧
    (frobenius (canonicalD (generator r)) = 0 ↔
      ∃ K : Op (Qubits n), K.IsHermitian ∧ generator r = hamiltonianGenerator K) :=
  LindbladTolerant.Testing.M23.dfh_main r
