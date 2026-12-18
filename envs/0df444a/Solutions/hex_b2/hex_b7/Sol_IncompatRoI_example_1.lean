-- Prove2me | solution 1 for IncompatRoI.example_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:56:06.762594+00:00
-- url     : https://prove2.me/submissions/1943dc1d-e2a9-4e45-9d02-22fe9dee0ca3

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
import Definitions.hex_c2.hex_46.Def_IncompatRoI_Examples
import Theorems.hex_2e.hex_89.Thm_IncompatRoI_proposition_4

open scoped Matrix ComplexOrder

open IncompatRoI

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

private lemma one_add_ne' (r : ℝ) (hr : 0 ≤ r) : (1 + (r : ℂ)) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

/-! ## The qubit data -/

private def P0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
private def e0 : Fin 2 → ℂ := ![1, 0]
private def e1 : Fin 2 → ℂ := ![0, 1]

private lemma zPOVM_zero (η : ℝ) :
    zPOVM η 0 = (((1 - η) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((η : ℝ) : ℂ) • P0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zPOVM, pauliZ, P0] <;> push_cast <;> ring

private lemma zPOVM_one' (η : ℝ) :
    zPOVM η 1 = (((1 - η) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((η : ℝ) : ℂ) • P1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zPOVM, pauliZ, P1] <;> push_cast <;> ring

private lemma one_sub_z0 (η : ℝ) : 1 - zPOVM η 0 = zPOVM η 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zPOVM, pauliZ] <;> ring

private lemma one_sub_z1 (η : ℝ) : 1 - zPOVM η 1 = zPOVM η 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zPOVM, pauliZ] <;> ring

private lemma P0_herm : P0ᴴ = P0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P0]
private lemma P1_herm : P1ᴴ = P1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P1]
private lemma P0_idem : P0 * P0 = P0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P0, Matrix.mul_apply, Fin.sum_univ_two]
private lemma P1_idem : P1 * P1 = P1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P1, Matrix.mul_apply, Fin.sum_univ_two]

private lemma P0_psd : P0.PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self P0
  rwa [P0_herm, P0_idem] at this
private lemma P1_psd : P1.PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self P1
  rwa [P1_herm, P1_idem] at this

private lemma z0_e0 (η : ℝ) : zPOVM η 0 *ᵥ e0 = (((1 + η) / 2 : ℝ) : ℂ) • e0 := by
  ext i; fin_cases i <;> simp [zPOVM, pauliZ, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    push_cast <;> ring
private lemma z1_e1 (η : ℝ) : zPOVM η 1 *ᵥ e1 = (((1 + η) / 2 : ℝ) : ℂ) • e1 := by
  ext i; fin_cases i <;> simp [zPOVM, pauliZ, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    push_cast <;> ring
private lemma e0_ne : e0 ≠ 0 := by
  intro h; have := congrFun h 0; simp [e0] at this
private lemma e1_ne : e1 ≠ 0 := by
  intro h; have := congrFun h 1; simp [e1] at this
private lemma e0_dot : star e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Fin.sum_univ_two]
private lemma e1_dot : star e1 ⬝ᵥ e1 = 1 := by simp [e1, dotProduct, Fin.sum_univ_two]

/-- The operator norm of a Hermitian idempotent matrix is at most `1`. -/
private lemma opNorm_proj_le (P : Matrix (Fin 2) (Fin 2) ℂ) (hh : Pᴴ = P) (hi : P * P = P) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P‖ ≤ 1 := by
  set T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P
  have hs : star T = T := by
    simp only [T, ← map_star, Matrix.star_eq_conjTranspose, hh]
  have hm : T * T = T := by
    simp only [T, ← map_mul, hi]
  have h := CStarRing.norm_star_mul_self (x := T)
  rw [hs, hm] at h
  nlinarith [norm_nonneg T]

/-- A lower bound for the operator norm from an eigenvector. -/
private lemma le_opNorm_of_eig (M : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) (hw : w ≠ 0) (c : ℝ)
    (hMw : M *ᵥ w = (c : ℂ) • w) : |c| ≤ opNorm M := by
  unfold opNorm
  have h := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M).le_opNorm (WithLp.toLp 2 w)
  rw [Matrix.toEuclideanCLM_toLp, hMw, WithLp.toLp_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs] at h
  have hpos : 0 < ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin 2))‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hw
    have := congrArg (WithLp.ofLp) h0
    simpa using this
  exact le_of_mul_le_mul_right h hpos

private lemma norm_proj_comb (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hh : Pᴴ = P) (hi : P * P = P) :
    opNorm ((((1 - η) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((η : ℝ) : ℂ) • P) ≤
      (1 + η) / 2 := by
  unfold opNorm
  rw [map_add, map_smul, map_smul, map_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, norm_one,
    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
  have := opNorm_proj_le P hh hi
  nlinarith

private lemma norm_z0 (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : opNorm (zPOVM η 0) = (1 + η) / 2 := by
  apply le_antisymm
  · rw [zPOVM_zero]; exact norm_proj_comb η h0 h1 P0 P0_herm P0_idem
  · have := le_opNorm_of_eig (zPOVM η 0) e0 e0_ne ((1 + η) / 2) (z0_e0 η)
    rwa [abs_of_nonneg (by linarith)] at this

private lemma norm_z1 (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : opNorm (zPOVM η 1) = (1 + η) / 2 := by
  apply le_antisymm
  · rw [zPOVM_one']; exact norm_proj_comb η h0 h1 P1 P1_herm P1_idem
  · have := le_opNorm_of_eig (zPOVM η 1) e1 e1_ne ((1 + η) / 2) (z1_e1 η)
    rwa [abs_of_nonneg (by linarith)] at this

/-- If `E + r N = κ 1` with `N ⪰ 0`, `r ≥ 0` and `E v = μ v` for a unit `v`, then `μ ≤ κ`. -/
private lemma eig_le_of_eq (E N : Matrix (Fin 2) (Fin 2) ℂ) (hN : N.PosSemidef) (r κ μ : ℝ)
    (hr : 0 ≤ r) (v : Fin 2 → ℂ) (hv : star v ⬝ᵥ v = 1) (hEv : E *ᵥ v = (μ : ℂ) • v)
    (h : E + (r : ℂ) • N = (κ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) : μ ≤ κ := by
  have hv' := congrArg (fun M => star v ⬝ᵥ (M *ᵥ v)) h
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hEv, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hv, mul_one] at hv'
  have ht := (Complex.nonneg_iff.1 (hN.dotProduct_mulVec_nonneg v)).1
  have hre := congrArg Complex.re hv'
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre
  nlinarith

private lemma robMeas_z (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : robMeas (zPOVM η) = η := by
  unfold robMeas
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨h0, fun x => if x = 0 then P1 else P0, fun _ => 1 / 2, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x
      dsimp only
      by_cases hx : x = 0
      · rw [if_pos hx]; exact P1_psd
      · rw [if_neg hx]; exact P0_psd
    · rw [Fin.sum_univ_two]
      rw [if_pos rfl, if_neg (by decide)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [P0, P1]
    · intro x; norm_num
    · norm_num [Fin.sum_univ_two]
    · have h1η := one_add_ne' η h0
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [inv_smul_eq_iff₀ h1η]
        dsimp only
        rw [if_pos rfl]
        ext i j; fin_cases i <;> fin_cases j <;> simp [zPOVM, pauliZ, P1] <;> ring
      · rw [inv_smul_eq_iff₀ h1η]
        dsimp only
        rw [if_neg (by decide)]
        ext i j; fin_cases i <;> fin_cases j <;> simp [zPOVM, pauliZ, P0] <;> ring
  · rintro r ⟨hr0, N, q, hN, hq0, hqsum, heq⟩
    have h1r := one_add_ne' r hr0
    have hE : ∀ x, zPOVM η x + (r : ℂ) • N x =
        (((1 + r) * q x : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro x
      have := heq x
      rw [inv_smul_eq_iff₀ h1r] at this
      rw [this, smul_smul]
      push_cast
      ring_nf
    have k0 := eig_le_of_eq (zPOVM η 0) (N 0) (hN.1 0) r _ _ hr0 e0 e0_dot (z0_e0 η) (hE 0)
    have k1 := eig_le_of_eq (zPOVM η 1) (N 1) (hN.1 1) r _ _ hr0 e1 e1_dot (z1_e1 η) (hE 1)
    rw [Fin.sum_univ_two] at hqsum
    nlinarith

private lemma hm_z (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : hmBound (zPOVM η) = η ^ 2 / 16 := by
  unfold hmBound
  have hc : ∀ x : Fin 2, (opNorm (zPOVM η x) + opNorm (1 - zPOVM η x) - 1) ^ 2 = η ^ 2 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [one_sub_z0, norm_z0 η h0 h1, norm_z1 η h0 h1]; ring
    · rw [one_sub_z1, norm_z0 η h0 h1, norm_z1 η h0 h1]; ring
  simp only [hc, ciSup_const]
  ring

private lemma hm_lt (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) :
    η ^ 2 / 16 < 2 * (Real.sqrt (1 + η) - 1) ^ 2 := by
  set s := Real.sqrt (1 + η) with hs
  have hss : s ^ 2 = 1 + η := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 < s := by nlinarith
  have hs2 : s ≤ 2 := by nlinarith
  have hη : η = (s - 1) * (s + 1) := by nlinarith
  rw [hη]
  have hp : 0 < (s - 1) ^ 2 := by positivity
  nlinarith
/-- The map with Choi operator `C`: `ρ ↦ Σ_{r,r'} ρ_{rr'} C_{(·,r),(·,r')}`. -/
private noncomputable def choiInvP5 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (C : Matrix (B × A) (B × A) ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ := Matrix.of fun b b' => ∑ r, ∑ r', ρ r r' * C (b, r) (b', r')
  map_add' ρ σ := by
    ext b b'
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext b b'
    simp [Finset.mul_sum, mul_assoc]

section P5

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma choiInvP5_apply (C : Matrix (B × A) (B × A) ℂ) (ρ : Matrix A A ℂ) (b b' : B) :
    choiInvP5 C ρ b b' = ∑ r, ∑ r', ρ r r' * C (b, r) (b', r') := rfl

private lemma choi_choiInvP5 (C : Matrix (B × A) (B × A) ℂ) : choi (choiInvP5 C) = C := by
  ext p q
  simp only [choi, Matrix.of_apply, choiInvP5_apply, Matrix.single_apply]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

private lemma choiInvP5_choi (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : choiInvP5 (choi Ψ) = Ψ := by
  apply LinearMap.ext
  intro ρ
  ext b b'
  rw [choiInvP5_apply]
  conv_rhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum, Matrix.sum_apply, choi, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun r' _ => ?_))
  rw [show Matrix.single r r' (ρ r r') = ρ r r' • Matrix.single r r' (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma choi_sum {X : Type} [Fintype X] (I : X → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) :
    choi (∑ x, I x) = ∑ x, choi (I x) := by
  ext p q
  simp [choi, LinearMap.sum_apply, Matrix.sum_apply]

private lemma choiInvP5_sum {X : Type} [Fintype X] (C : X → Matrix (B × A) (B × A) ℂ) :
    ∑ x, choiInvP5 (C x) = choiInvP5 (∑ x, C x) := by
  apply LinearMap.ext
  intro ρ
  ext b b'
  simp only [LinearMap.sum_apply, Matrix.sum_apply, choiInvP5_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]

private lemma trace_choiInvP5 (C : Matrix (B × A) (B × A) ℂ) (ρ : Matrix A A ℂ) :
    (choiInvP5 C ρ).trace = ∑ r, ∑ r', ρ r r' * ptraceLeft C r r' := by
  simp only [Matrix.trace, Matrix.diag, choiInvP5_apply, ptraceLeft, Matrix.of_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]

private lemma choi_psd_of_CP (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΨ : IsCP Ψ) :
    (choi Ψ).PosSemidef := by
  let e := Fintype.equivFin A
  let w : (A × Fin (Fintype.card A)) → ℂ := fun p => if p.1 = e.symm p.2 then 1 else 0
  have hΩ : (Matrix.vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have h := hΨ (Fintype.card A) _ hΩ
  have heq : choi Ψ = (ampliate (Fin (Fintype.card A)) Ψ (Matrix.vecMulVec w (star w))).submatrix
      (Prod.map id e) (Prod.map id e) := by
    ext p q
    simp only [Matrix.submatrix_apply, Prod.map, ampliate, choi, Matrix.of_apply, id]
    have hm : Matrix.single p.2 q.2 (1 : ℂ) = Matrix.of fun a a' =>
        Matrix.vecMulVec w (star w) (a, e p.2) (a', e q.2) := by
      ext a a'
      simp only [Matrix.of_apply, Matrix.vecMulVec_apply, w, Matrix.single_apply, Pi.star_apply,
        Equiv.symm_apply_apply]
      by_cases h1 : a = p.2 <;> by_cases h2 : a' = q.2 <;> simp [h1, h2, eq_comm]
    rw [hm]
  rw [heq]
  exact h.submatrix _

/-- Entries of the congruence `K_iᴴ C K_i` used for complete positivity. -/
private lemma congr_entry (C : Matrix (B × A) (B × A) ℂ) {k : ℕ} (u : A × Fin k → ℂ)
    (p q : B × Fin k) :
    ((Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (u (s.2, t.2)) else 0)ᴴ *
        C * (Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (u (s.2, t.2)) else 0))
        p q =
      ∑ r, ∑ r', u (r, p.2) * C (p.1, r) (q.1, r') * star (u (r', q.2)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp only [apply_ite star, star_star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  have hin : ∀ (y : B) (z : A), (∑ x2 : B, ∑ x3 : A, if x2 = p.1 then u (x3, p.2) * C (x2, x3) (y, z)
      else 0) = ∑ x3 : A, u (x3, p.2) * C (p.1, x3) (y, z) := by
    intro y z
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hin, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma CP_of_psd (C : Matrix (B × A) (B × A) ℂ) (hC : C.PosSemidef) :
    IsCP (choiInvP5 C) := by
  intro k X hX
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  let K : Fin m → Matrix (B × A) (B × Fin k) ℂ := fun i =>
    Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (v i (s.2, t.2)) else 0
  have heq : ampliate (Fin k) (choiInvP5 C) X = ∑ i, (K i)ᴴ * C * K i := by
    ext p q
    rw [Matrix.sum_apply]
    simp only [K, congr_entry]
    simp only [ampliate, Matrix.of_apply, choiInvP5_apply, hv, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun r' _ => Finset.sum_congr rfl (fun i _ => by ring))
  rw [heq]
  exact Matrix.posSemidef_sum _ (fun i _ => hC.conjTranspose_mul_mul_same (K i))

end P5

/-! ## General facts on Choi operators -/

section Gen

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma choi_inj {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (h : choi Φ = choi Ψ) : Φ = Ψ := by
  rw [← choiInvP5_choi Φ, ← choiInvP5_choi Ψ, h]

private lemma isCP_iff (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : IsCP Φ ↔ (choi Φ).PosSemidef := by
  refine ⟨choi_psd_of_CP Φ, fun h => ?_⟩
  rw [← choiInvP5_choi Φ]
  exact CP_of_psd _ h

private lemma isTP_of_ptrace (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (h : ptraceLeft (choi Φ) = 1) :
    IsTP Φ := by
  intro ρ
  rw [← choiInvP5_choi Φ, trace_choiInvP5, h]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Matrix.trace, Matrix.diag]

private lemma ptrace_of_isTP (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (h : IsTP Φ) :
    ptraceLeft (choi Φ) = 1 := by
  ext r r'
  have h2 : ptraceLeft (choi Φ) r r' = (Φ (Matrix.single r r' 1)).trace := rfl
  rw [h2, h]
  by_cases hrr : r = r'
  · subst hrr; simp [Matrix.trace, Matrix.single_apply]
  · simp [Matrix.trace, Matrix.single_apply, Matrix.one_apply, hrr]

private lemma choi_smul_add (c r : ℂ) (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choi (c • (Φ + r • Ψ)) = c • (choi Φ + r • choi Ψ) := by
  ext p q
  simp [choi]
  ring

end Gen

private lemma trace_mul_single' {A : Type} [Fintype A] [DecidableEq A] (K : Matrix A A ℂ) (a a' : A) :
    (K * Matrix.single a a' (1 : ℂ)).trace = K a' a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one,
    mul_zero]
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private lemma trace_mul_eq {A : Type} [Fintype A] [DecidableEq A] (K ρ : Matrix A A ℂ) :
    (K * ρ).trace = ∑ a, ∑ a', ρ a a' * K a' a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

private lemma isTP_comb {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (r : ℝ) (hr : 0 ≤ r) (Λ N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsTP Λ) (hN : IsTP N) :
    IsTP ((1 + (r : ℂ))⁻¹ • (Λ + (r : ℂ) • N)) := by
  intro ρ
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Matrix.trace_smul, Matrix.trace_add,
    hΛ ρ, hN ρ, smul_eq_mul]
  have := one_add_ne' r hr
  field_simp


/-! ## The optimal feasible point for `R(id, Z(η))` -/

/-- The unnormalized maximally entangled vector `|ϕ⟩ = Σ_a |a⟩|a⟩`. -/
private def phiV (A : Type) [DecidableEq A] : A × A → ℂ := fun p => if p.1 = p.2 then 1 else 0

private lemma choi_id_eq {A : Type} [Fintype A] [DecidableEq A] :
    choi (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) =
      Matrix.vecMulVec (phiV A) (star (phiV A)) := by
  ext ⟨b, a⟩ ⟨b', a'⟩
  simp only [choi, Matrix.of_apply, LinearMap.id_apply, Matrix.single_apply, Matrix.vecMulVec_apply,
    phiV, Pi.star_apply]
  by_cases h1 : a = b <;> by_cases h2 : a' = b'
  · subst h1; subst h2; simp
  · subst h1
    have : ¬ b' = a' := fun h => h2 h.symm
    simp [h2, this]
  · subst h2
    have : ¬ b = a := fun h => h1 h.symm
    simp [h1, this]
  · have h1' : ¬ b = a := fun h => h1 h.symm
    have h2' : ¬ b' = a' := fun h => h2 h.symm
    simp [h1, h2, h1', h2']

/-- The unitary channel `ρ ↦ σ_z ρ σ_z`. -/
private noncomputable def zConj : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  (LinearMap.mulLeft ℂ pauliZ).comp (LinearMap.mulRight ℂ pauliZ)

private def chiV : Fin 2 × Fin 2 → ℂ := fun t => if t.1 = t.2 then (if t.2 = 0 then 1 else -1) else 0

private lemma choi_zConj : choi zConj = Matrix.vecMulVec chiV (star chiV) := by
  ext ⟨b, a⟩ ⟨b', a'⟩
  fin_cases b <;> fin_cases a <;> fin_cases b' <;> fin_cases a' <;>
    simp [choi, zConj, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, chiV,
      Matrix.vecMulVec_apply]

private lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma isChannel_zConj : IsChannel zConj := by
  refine ⟨(isCP_iff zConj).mpr (by rw [choi_zConj]; exact Matrix.posSemidef_vecMulVec_self_star _), ?_⟩
  intro ρ
  simp only [zConj, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, pauliZ_sq, Matrix.mul_one]

private lemma flipPOVM : IsPOVM (fun x : Fin 2 => if x = 0 then P1 else P0) := by
  constructor
  · intro x
    dsimp only
    by_cases hx : x = 0
    · rw [if_pos hx]; exact P1_psd
    · rw [if_neg hx]; exact P0_psd
  · rw [Fin.sum_univ_two]
    rw [if_pos rfl, if_neg (by decide)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P0, P1]

private lemma feasible_star (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∃ (N : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      IsChannel N ∧ IsPOVM M ∧
        ChannelPOVMCompatible
          (((1 + (((Real.sqrt (1 + η) - 1) ^ 2 : ℝ) : ℂ))⁻¹) •
            (LinearMap.id + (((Real.sqrt (1 + η) - 1) ^ 2 : ℝ) : ℂ) • N))
          (fun x => ((1 + (((Real.sqrt (1 + η) - 1) ^ 2 : ℝ) : ℂ))⁻¹) •
            (zPOVM η x + (((Real.sqrt (1 + η) - 1) ^ 2 : ℝ) : ℂ) • M x)) := by
  set s := Real.sqrt (1 + η) with hsdef
  set r : ℝ := (s - 1) ^ 2 with hrdef
  have hss : s ^ 2 = 1 + η := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 ≤ s := by nlinarith
  have hs2 : s ≤ 2 := by nlinarith
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r ≤ 1 := by rw [hrdef]; nlinarith
  set cr : ℝ := (1 + r)⁻¹ with hcr
  have hcrpos : 0 < cr := by rw [hcr]; positivity
  have hcr1 : cr * (1 + r) = 1 := by rw [hcr]; field_simp
  have hc : (1 + (r : ℂ))⁻¹ = ((cr : ℝ) : ℂ) := by rw [hcr]; push_cast; ring
  set p : ℝ := cr * (1 + η) / 2 with hpdef
  have h1p : 1 - p = cr * ((1 - η) / 2 + r) := by
    rw [hpdef]; nlinarith
  have hp0 : 0 ≤ p := by rw [hpdef]; positivity
  have hp1 : 0 ≤ 1 - p := by rw [h1p]; exact mul_nonneg hcrpos.le (by linarith)
  have hkey : p * (1 - p) = (cr * (1 - r) / 2) ^ 2 := by
    rw [h1p, hpdef]
    have hη : η = s ^ 2 - 1 := by linarith
    have : (1 + η) * ((1 - η) / 2 + r) = (1 - r) ^ 2 / 2 := by
      rw [hrdef, hη]; ring
    calc cr * (1 + η) / 2 * (cr * ((1 - η) / 2 + r))
        = cr ^ 2 / 2 * ((1 + η) * ((1 - η) / 2 + r)) := by ring
      _ = cr ^ 2 / 2 * ((1 - r) ^ 2 / 2) := by rw [this]
      _ = (cr * (1 - r) / 2) ^ 2 := by ring
  set sp := Real.sqrt p with hspdef
  set sq := Real.sqrt (1 - p) with hsqdef
  have hsp2 : sp * sp = p := Real.mul_self_sqrt hp0
  have hsq2 : sq * sq = 1 - p := Real.mul_self_sqrt hp1
  have hspsq : sp * sq = cr * (1 - r) / 2 := by
    rw [hspdef, hsqdef, ← Real.sqrt_mul hp0, hkey, Real.sqrt_sq]
    exact div_nonneg (mul_nonneg hcrpos.le (by linarith)) (by norm_num)
  -- the Choi blocks
  set w : Fin 2 → Fin 2 × Fin 2 → ℂ := fun x t =>
    if t = (0, 0) then (if x = 0 then (sp : ℂ) else (sq : ℂ))
    else if t = (1, 1) then (if x = 0 then (sq : ℂ) else (sp : ℂ)) else 0 with hwdef
  set C : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun x =>
    Matrix.vecMulVec (w x) (star (w x)) with hCdef
  have hCpsd : ∀ x, (C x).PosSemidef := fun x => Matrix.posSemidef_vecMulVec_self_star _
  have hsum1 : (sp : ℂ) * sp + (sq : ℂ) * sq = (cr : ℂ) * (1 + (r : ℂ)) := by
    have : sp * sp + sq * sq = cr * (1 + r) := by rw [hsp2, hsq2, hcr1]; ring
    exact_mod_cast this
  have hsum2 : (sq : ℂ) * sq + (sp : ℂ) * sp = (cr : ℂ) * (1 + (r : ℂ)) := by
    rw [add_comm]; exact hsum1
  have hsum3 : (sp : ℂ) * sq + (sq : ℂ) * sp = (cr : ℂ) * (1 - (r : ℂ)) := by
    have : sp * sq + sq * sp = cr * (1 - r) := by rw [mul_comm sq sp, hspsq]; ring
    exact_mod_cast this
  have hsum4 : (sq : ℂ) * sp + (sp : ℂ) * sq = (cr : ℂ) * (1 - (r : ℂ)) := by
    rw [add_comm]; exact hsum3
  have hCsum : ∑ x, C x = choi (((1 + (r : ℂ))⁻¹) • (LinearMap.id + (r : ℂ) • zConj)) := by
    rw [choi_smul_add, choi_id_eq, choi_zConj, hc, Fin.sum_univ_two]
    ext ⟨b, a⟩ ⟨b', a'⟩
    fin_cases b <;> fin_cases a <;> fin_cases b' <;> fin_cases a' <;>
      simp [hCdef, hwdef, Matrix.vecMulVec_apply, phiV, chiV, Complex.conj_ofReal] <;>
      first | exact hsum1 | exact hsum2 | exact hsum3 | exact hsum4
  have hA : (sp : ℂ) * sp = (cr : ℂ) * (1 + (η : ℂ)) / 2 := by
    have : sp * sp = cr * (1 + η) / 2 := by rw [hsp2]
    exact_mod_cast this
  have hB : (sq : ℂ) * sq = (cr : ℂ) * ((1 - (η : ℂ)) / 2 + (r : ℂ)) := by
    have : sq * sq = cr * ((1 - η) / 2 + r) := by rw [hsq2, h1p]
    exact_mod_cast this
  have hCtr : ∀ x, ptraceLeft (C x) =
      (((1 + (r : ℂ))⁻¹) • (zPOVM η x + (r : ℂ) • (fun x : Fin 2 => if x = 0 then P1 else P0) x))ᵀ := by
    rw [hc]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · ext a a'
      fin_cases a <;> fin_cases a' <;>
        simp [ptraceLeft, Fin.sum_univ_two, hCdef, hwdef, Matrix.vecMulVec_apply, zPOVM, pauliZ,
          P0, P1, Complex.conj_ofReal] <;>
        first | linear_combination hA | linear_combination hB
    · ext a a'
      fin_cases a <;> fin_cases a' <;>
        simp [ptraceLeft, Fin.sum_univ_two, hCdef, hwdef, Matrix.vecMulVec_apply, zPOVM, pauliZ,
          P0, P1, Complex.conj_ofReal] <;>
        first | linear_combination hA | linear_combination hB
  refine ⟨zConj, fun x => if x = 0 then P1 else P0, isChannel_zConj, flipPOVM,
    fun x => choiInvP5 (C x), fun x => CP_of_psd _ (hCpsd x), ?_, ?_, ?_⟩
  · rw [choiInvP5_sum, hCsum, choiInvP5_choi]
    exact isTP_comb r hr0 LinearMap.id zConj (fun _ => rfl) isChannel_zConj.2
  · rw [choiInvP5_sum, hCsum, choiInvP5_choi]
  · intro x ρ
    rw [trace_choiInvP5, trace_mul_eq]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [hCtr x, Matrix.transpose_apply]

private lemma zPOVM_isPOVM (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : IsPOVM (zPOVM η) := by
  have hc1 : (0 : ℂ) ≤ (((1 - η) / 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by linarith)
  have hc2 : (0 : ℂ) ≤ ((η : ℝ) : ℂ) := Complex.zero_le_real.mpr h0
  constructor
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [zPOVM_zero]; exact (Matrix.PosSemidef.one.smul hc1).add (P0_psd.smul hc2)
    · rw [zPOVM_one']; exact (Matrix.PosSemidef.one.smul hc1).add (P1_psd.smul hc2)
  · rw [Fin.sum_univ_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [zPOVM, pauliZ] <;> ring

theorem solution (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (∀ j, opNorm (zPOVM η j) = (1 + η) / 2) ∧
      robMeas (zPOVM η) = η ∧
      hmBound (zPOVM η) = η ^ 2 / 16 ∧
      (0 < η → η ^ 2 / 16 < 2 * (Real.sqrt (1 + η) - 1) ^ 2) ∧
      RoIChannelPOVM (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
          (zPOVM η) = (Real.sqrt (1 + η) - 1) ^ 2 := by
  have hrob := robMeas_z η h0 h1
  refine ⟨Fin.forall_fin_two.mpr ⟨norm_z0 η h0 h1, norm_z1 η h0 h1⟩, hrob, hm_z η h0 h1,
    fun hη => hm_lt η hη h1, ?_⟩
  apply le_antisymm
  · unfold RoIChannelPOVM
    apply csInf_le ⟨0, fun y hy => hy.1⟩
    exact ⟨sq_nonneg _, feasible_star η h0 h1⟩
  · have h := IncompatRoI.proposition_4 (A := Fin 2) (X := Fin 2) (by simp) (zPOVM η)
      (zPOVM_isPOVM η h0 h1)
    rw [hrob, Fintype.card_fin] at h
    have h21 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [h21, div_one, add_comm] at h
    exact h
