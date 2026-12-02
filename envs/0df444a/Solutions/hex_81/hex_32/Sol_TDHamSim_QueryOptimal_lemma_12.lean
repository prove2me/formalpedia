-- Prove2me | solution 1 for TDHamSim.QueryOptimal.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:40:27.903156+00:00
-- url     : https://prove2.me/submissions/c2ae0821-367c-48c8-84eb-4c4f0f14637e

import Definitions.hex_7a.hex_28.Def_TDHamSim_QueryOptimal_Model
import Theorems.hex_c8.hex_f6.Thm_TDHamSim_QueryOptimal_eq_81

section
open scoped Matrix.Norms.L2Operator

namespace TDHamSim.QueryOptimal.Dev.L12

open Matrix

theorem act_eq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (M : Matrix ι κ ℂ) (v : Ket κ) : act M v = Matrix.toEuclideanLin M v := rfl

theorem act_mul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (M : Matrix ι κ ℂ)
    (N : Matrix κ μ ℂ) (v : Ket μ) : act (M * N) v = act M (act N v) := by
  unfold act
  congr 1
  rw [← Matrix.mulVec_mulVec]

theorem act_add {ι κ : Type} [Fintype κ] (M N : Matrix ι κ ℂ) (v : Ket κ) :
    act (M + N) v = act M v + act N v := by
  unfold act
  ext i
  simp [Matrix.add_mulVec]

theorem act_sub {ι κ : Type} [Fintype κ] (M N : Matrix ι κ ℂ) (v : Ket κ) :
    act (M - N) v = act M v - act N v := by
  unfold act
  ext i
  simp [Matrix.sub_mulVec]

theorem act_smul {ι κ : Type} [Fintype κ] (c : ℂ) (M : Matrix ι κ ℂ) (v : Ket κ) :
    act (c • M) v = c • act M v := by
  unfold act
  ext i
  simp [Matrix.smul_mulVec]

theorem act_one {ι : Type} [Fintype ι] [DecidableEq ι] (v : Ket ι) : act (1 : Mat ι) v = v := by
  unfold act
  ext i
  simp

theorem inner_act {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (M : Matrix ι κ ℂ) (x : Ket κ) (y : Ket ι) :
    inner ℂ (act M x) y = inner ℂ x (act Mᴴ y) := by
  rw [act_eq, act_eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

theorem norm_act_sq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (M : Matrix ι κ ℂ) (v : Ket κ) :
    ‖act M v‖ ^ 2 = RCLike.re (inner ℂ v (act (Mᴴ * M) v)) := by
  rw [act_mul, ← inner_act, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem norm_act_le {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (M : Matrix ι κ ℂ) (v : Ket κ) : ‖act M v‖ ≤ opNorm M * ‖v‖ := by
  unfold act opNorm
  exact Matrix.l2_opNorm_mulVec M v

theorem opNorm_unitary_le {ι : Type} [Fintype ι] [DecidableEq ι] (U : Mat ι) (h : IsUnitary U) :
    opNorm U ≤ 1 := by
  unfold opNorm
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h1 := norm_act_sq U x
  rw [h.1, act_one, inner_self_eq_norm_sq_to_K] at h1
  have : ‖act U x‖ = ‖x‖ := by
    have h2 : ‖act U x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [h1]; norm_cast
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  simpa [act_eq] using this.le

end TDHamSim.QueryOptimal.Dev.L12
end

section
namespace TDHamSim.QueryOptimal.Dev.Eq81

open Matrix

noncomputable def J {κ ι : Type} [DecidableEq κ] [DecidableEq ι] (z : κ) : Matrix (κ × ι) ι ℂ :=
  fun x y => if x.1 = z ∧ x.2 = y then 1 else 0

theorem J_adj_mul {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (z : κ) :
    (J (ι := ι) z)ᴴ * J (ι := ι) z = (1 : Mat ι) := by
  refine Matrix.ext fun x y => ?_
  simp only [J, mul_apply, conjTranspose_apply]
  rw [Finset.sum_eq_single (z, x)]
  · by_cases h : x = y <;> simp [h, one_apply]
  · intro b _ hb
    by_cases h : b.1 = z ∧ b.2 = x
    · exfalso; apply hb; ext <;> simp [h.1, h.2]
    · simp [h]
  · simp

theorem J_mul_adj {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (z : κ) :
    J (ι := ι) z * (J (ι := ι) z)ᴴ = (zeroProj z : Matrix (κ × ι) (κ × ι) ℂ) := by
  refine Matrix.ext fun x y => ?_
  simp only [J, Matrix.mul_apply, Matrix.conjTranspose_apply, zeroProj]
  by_cases h : x = y ∧ x.1 = z
  · rw [Finset.sum_eq_single x.2]
    · simp [h.1, h.2]
    · intro b _ hb
      have : ¬ (x.2 = b ∧ y.1 = z ∧ y.2 = b) := by
        rintro ⟨h1, _, h3⟩; apply hb; rw [← h1]
      by_cases h4 : x.1 = z ∧ x.2 = b <;> simp_all
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b _
    by_cases h1 : x.1 = z ∧ x.2 = b
    · by_cases h2 : y.1 = z ∧ y.2 = b
      · exfalso; apply h; refine ⟨?_, h1.1⟩; ext <;> simp_all
      · simp [h2]
    · simp [h1]

theorem block_eq {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (z : κ)
    (M : Mat (κ × ι)) : block z M = (J (ι := ι) z)ᴴ * M * J (ι := ι) z := by
  refine Matrix.ext fun x y => ?_
  simp only [block, J, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (z, y)]
  · rw [Finset.sum_eq_single (z, x)]
    · simp
    · intro b _ hb
      by_cases h : b.1 = z ∧ b.2 = x
      · exfalso; apply hb; ext <;> simp [h.1, h.2]
      · simp [h]
    · simp
  · intro b _ hb
    by_cases h : b.1 = z ∧ b.2 = y
    · exfalso; apply hb; ext <;> simp [h.1, h.2]
    · simp [h]
  · simp

end TDHamSim.QueryOptimal.Dev.Eq81

namespace TDHamSim.QueryOptimal

end TDHamSim.QueryOptimal
end

section
open scoped Matrix.Norms.L2Operator

namespace TDHamSim.QueryOptimal.Dev.L12

open Matrix

/-- the cubic map applied to M -/
noncomputable def cub {ι : Type} [Fintype ι] [DecidableEq ι] (M : Mat ι) : Mat ι :=
  (3/2 : ℂ) • M - (1/2 : ℂ) • (M * Mᴴ * M)

theorem alg_gram {ι : Type} [Fintype ι] [DecidableEq ι] (M U : Mat ι) (hU : Uᴴ * U = 1) :
    (2 : ℂ) • (1 : Mat ι) - (cub M)ᴴ * U - Uᴴ * cub M +
      (1/4 : ℂ) • ((M * (1 - Mᴴ * M))ᴴ * (M * (1 - Mᴴ * M))) =
    (cub M - U)ᴴ * (cub M - U) + (1 - Mᴴ * M)ᴴ * (1 - Mᴴ * M) := by
  unfold cub
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, hU,
    Matrix.mul_add, Matrix.add_mul]
  have : star (3/2 : ℂ) = 3/2 := by simp
  have h2 : star (1/2 : ℂ) = 1/2 := by simp
  simp only [this, h2, smul_sub, smul_smul]
  module

theorem alg_diff {ι : Type} [Fintype ι] [DecidableEq ι] (U E : Mat ι) (hU : Uᴴ * U = 1)
    (hU' : U * Uᴴ = 1) :
    cub (U + E) - U = (1/2 : ℂ) • E - (1/2 : ℂ) • (U * Eᴴ * U) -
      (1/2 : ℂ) • (E * Eᴴ * U + E * Uᴴ * E + U * Eᴴ * E + E * Eᴴ * E) := by
  unfold cub
  simp only [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have a1 : U * (Uᴴ * U) = U := by rw [hU, Matrix.mul_one]
  have a2 : E * (Uᴴ * U) = E := by rw [hU, Matrix.mul_one]
  have a3 : U * (Uᴴ * E) = E := by rw [← Matrix.mul_assoc, hU', Matrix.one_mul]
  simp only [a1, a2, a3]
  module

theorem alg_Y {ι : Type} [Fintype ι] [DecidableEq ι] (U E : Mat ι) (hU : Uᴴ * U = 1) :
    (1 : Mat ι) - (U + E)ᴴ * (U + E) = -(Eᴴ * (U + E)) - Uᴴ * E := by
  simp only [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, hU]
  abel


theorem nm_mul {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Mat ι) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  Matrix.l2_opNorm_mul A B

theorem nm_ct {ι : Type} [Fintype ι] [DecidableEq ι] (A : Mat ι) : ‖Aᴴ‖ = ‖A‖ :=
  Matrix.l2_opNorm_conjTranspose A

theorem diff_norm {ι : Type} [Fintype ι] [DecidableEq ι] (U E : Mat ι) (hU : IsUnitary U) :
    ‖cub (U + E) - U‖ ≤ ‖E‖ + 3/2 * ‖E‖ ^ 2 + 1/2 * ‖E‖ ^ 3 := by
  rw [alg_diff U E hU.1 hU.2]
  have hu : ‖U‖ ≤ 1 := opNorm_unitary_le U hU
  have e0 := norm_nonneg E
  have n1 : ‖U * Eᴴ * U‖ ≤ ‖E‖ := by
    calc ‖U * Eᴴ * U‖ ≤ ‖U * Eᴴ‖ * ‖U‖ := nm_mul _ _
      _ ≤ (‖U‖ * ‖Eᴴ‖) * ‖U‖ := by gcongr; exact nm_mul _ _
      _ ≤ (1 * ‖E‖) * 1 := by rw [nm_ct]; gcongr
      _ = ‖E‖ := by ring
  have n2 : ‖E * Eᴴ * U‖ ≤ ‖E‖ ^ 2 := by
    calc ‖E * Eᴴ * U‖ ≤ ‖E * Eᴴ‖ * ‖U‖ := nm_mul _ _
      _ ≤ (‖E‖ * ‖Eᴴ‖) * 1 := by gcongr; exact nm_mul _ _
      _ = ‖E‖ ^ 2 := by rw [nm_ct]; ring
  have n3 : ‖E * Uᴴ * E‖ ≤ ‖E‖ ^ 2 := by
    calc ‖E * Uᴴ * E‖ ≤ ‖E * Uᴴ‖ * ‖E‖ := nm_mul _ _
      _ ≤ (‖E‖ * ‖Uᴴ‖) * ‖E‖ := by gcongr; exact nm_mul _ _
      _ ≤ (‖E‖ * 1) * ‖E‖ := by rw [nm_ct]; gcongr
      _ = ‖E‖ ^ 2 := by ring
  have n4 : ‖U * Eᴴ * E‖ ≤ ‖E‖ ^ 2 := by
    calc ‖U * Eᴴ * E‖ ≤ ‖U * Eᴴ‖ * ‖E‖ := nm_mul _ _
      _ ≤ (‖U‖ * ‖Eᴴ‖) * ‖E‖ := by gcongr; exact nm_mul _ _
      _ ≤ (1 * ‖E‖) * ‖E‖ := by rw [nm_ct]; gcongr
      _ = ‖E‖ ^ 2 := by ring
  have n5 : ‖E * Eᴴ * E‖ ≤ ‖E‖ ^ 3 := by
    calc ‖E * Eᴴ * E‖ ≤ ‖E * Eᴴ‖ * ‖E‖ := nm_mul _ _
      _ ≤ (‖E‖ * ‖Eᴴ‖) * ‖E‖ := by gcongr; exact nm_mul _ _
      _ = ‖E‖ ^ 3 := by rw [nm_ct]; ring
  have hS : ‖E * Eᴴ * U + E * Uᴴ * E + U * Eᴴ * E + E * Eᴴ * E‖ ≤ 3 * ‖E‖ ^ 2 + ‖E‖ ^ 3 := by
    calc _ ≤ ‖E * Eᴴ * U‖ + ‖E * Uᴴ * E‖ + ‖U * Eᴴ * E‖ + ‖E * Eᴴ * E‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ _ := by linarith
  have hh : ‖(1/2 : ℂ)‖ = 1/2 := by simp
  calc _ ≤ ‖(1/2 : ℂ) • E - (1/2 : ℂ) • (U * Eᴴ * U)‖ +
        ‖(1/2 : ℂ) • (E * Eᴴ * U + E * Uᴴ * E + U * Eᴴ * E + E * Eᴴ * E)‖ := norm_sub_le _ _
    _ ≤ (‖(1/2 : ℂ) • E‖ + ‖(1/2 : ℂ) • (U * Eᴴ * U)‖) +
        ‖(1/2 : ℂ) • (E * Eᴴ * U + E * Uᴴ * E + U * Eᴴ * E + E * Eᴴ * E)‖ := by
          gcongr; exact norm_sub_le _ _
    _ ≤ _ := by
      simp only [norm_smul, hh]
      nlinarith

theorem Y_norm {ι : Type} [Fintype ι] [DecidableEq ι] (U E : Mat ι) (hU : IsUnitary U) :
    ‖(1 : Mat ι) - (U + E)ᴴ * (U + E)‖ ≤ 2 * ‖E‖ + ‖E‖ ^ 2 := by
  rw [alg_Y U E hU.1]
  have hu : ‖U‖ ≤ 1 := opNorm_unitary_le U hU
  have e0 := norm_nonneg E
  have hn : ‖U + E‖ ≤ 1 + ‖E‖ := (norm_add_le _ _).trans (by linarith)
  calc ‖-(Eᴴ * (U + E)) - Uᴴ * E‖ ≤ ‖-(Eᴴ * (U + E))‖ + ‖Uᴴ * E‖ := norm_sub_le _ _
    _ ≤ ‖Eᴴ‖ * ‖U + E‖ + ‖Uᴴ‖ * ‖E‖ := by
        rw [norm_neg]; gcongr <;> exact nm_mul _ _
    _ ≤ ‖E‖ * (1 + ‖E‖) + 1 * ‖E‖ := by
        rw [nm_ct, nm_ct]; gcongr
    _ = 2 * ‖E‖ + ‖E‖ ^ 2 := by ring

end TDHamSim.QueryOptimal.Dev.L12
end

section
open scoped Matrix.Norms.L2Operator

namespace TDHamSim.QueryOptimal.Dev.L12

open Matrix

theorem amp_unitary {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (z : κ) (V : Mat (κ × ι)) (hV : IsUnitary V) : (amplify z V)ᴴ * amplify z V = 1 := by
  obtain ⟨h1, h2⟩ := hV
  have hJ := Dev.Eq81.J_adj_mul (ι := ι) z
  have hJJ := Dev.Eq81.J_mul_adj (ι := ι) z
  unfold amplify
  rw [← hJJ]
  generalize Dev.Eq81.J (ι := ι) z = a at hJ ⊢
  set P : Mat (κ × ι) := a * aᴴ with hP
  have hPP : P * P = P := by
    rw [hP, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, hJ, Matrix.one_mul]
  have hPh : Pᴴ = P := by rw [hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  set R : Mat (κ × ι) := (2 : ℂ) • P - 1 with hR
  have hRh : Rᴴ = R := by
    rw [hR, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hPh, Matrix.conjTranspose_one]
    simp
  have hRR : R * R = 1 := by
    rw [hR]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hPP, Matrix.mul_one,
      Matrix.one_mul, smul_smul]
    module
  simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hRh, Matrix.conjTranspose_conjTranspose,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have e1 : ∀ X : Mat (κ × ι), Vᴴ * (V * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have e2 : ∀ X : Mat (κ × ι), V * (Vᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have e3 : ∀ X : Mat (κ × ι), R * (R * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hRR, Matrix.one_mul]
  simp only [Matrix.mul_assoc, e1, e2, e3, h1]

end TDHamSim.QueryOptimal.Dev.L12

namespace TDHamSim.QueryOptimal

open Matrix

theorem chk_lemma_12 {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (z : κ) (V : Mat (κ × ι)) (hV : IsUnitary V) (U Uapprox : Mat ι)
    (hU : IsUnitary U) (hblock : block z V = (1/2 : ℂ) • Uapprox)
    (hη : opNorm (Uapprox-U) ≤ 1/8) :
    ∀ v : Ket ι, ‖v‖ = 1 →
      ‖act (amplify z V) (zeroIn z v) - zeroIn z (act U v)‖ ≤ 3*opNorm (Uapprox-U) := by
  intro v hv
  open Dev.L12 in
  have hB : block z (amplify z V) = cub Uapprox := by
    have := (TDHamSim.QueryOptimal.eq_81 z V hV Uapprox hblock).2
    rw [this]; unfold cub; rfl
  open Dev.L12 in
  have hWW := amp_unitary z V hV
  have hJ := Dev.Eq81.J_adj_mul (ι := ι) z
  have hb := Dev.Eq81.block_eq (ι := ι) z
  set W := amplify z V with hWdef
  set J := Dev.Eq81.J (ι := ι) z with hJdef
  have hzero : ∀ x : Ket ι, zeroIn z x = act J x := by
    intro x
    unfold zeroIn act
    ext y
    simp only [Matrix.mulVec, dotProduct, hJdef, Dev.Eq81.J]
    rw [Finset.sum_eq_single y.2]
    · by_cases h : y.1 = z <;> simp [h]
    · intro b _ hb'
      have : ¬ (y.1 = z ∧ y.2 = b) := fun h => hb' h.2.symm
      simp [this]
    · simp
  open Dev.L12 in
  have hNN : ∀ N : Matrix (κ × ι) ι ℂ, N = W * J - J * U →
      Nᴴ * N = (2 : ℂ) • (1 : Mat ι) - (cub Uapprox)ᴴ * U - Uᴴ * cub Uapprox := by
    intro N hN
    have hc1 : Jᴴ * (W * J) = cub Uapprox := by rw [← hB, hb, Matrix.mul_assoc]
    have hc2 : Jᴴ * (Wᴴ * J) = (cub Uapprox)ᴴ := by
      rw [← hc1]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hc2' : ∀ X : Mat ι, Jᴴ * (Wᴴ * (J * X)) = (cub Uapprox)ᴴ * X := fun X => by
      rw [← hc2]; simp only [Matrix.mul_assoc]
    have f1 : ∀ X : Matrix (κ × ι) ι ℂ, Wᴴ * (W * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hWW, Matrix.one_mul]
    have g1 : ∀ X : Mat ι, Jᴴ * (J * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
    rw [hN]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, f1, g1, hc1, hc2', hU.1, hJ]
    module
  open Dev.L12 in
  have hvec : act W (zeroIn z v) - zeroIn z (act U v) = act (W * J - J * U) v := by
    rw [hzero, hzero, act_sub, act_mul, act_mul]
  rw [hvec]
  open Dev.L12 in
  have hid := alg_gram Uapprox U hU.1
  rw [← hNN _ rfl] at hid
  open Dev.L12 in
  have φadd : ∀ A B : Mat ι, RCLike.re (inner ℂ v (act (A + B) v)) =
      RCLike.re (inner ℂ v (act A v)) + RCLike.re (inner ℂ v (act B v)) := by
    intro A B
    rw [act_add, inner_add_right, map_add]
  open Dev.L12 in
  have φsmul : ∀ A : Mat ι, RCLike.re (inner ℂ v (act ((1/4 : ℂ) • A) v)) =
      1/4 * RCLike.re (inner ℂ v (act A v)) := by
    intro A
    rw [act_smul, inner_smul_right]
    simp [Complex.mul_re]
  open Dev.L12 in
  have hphi := congrArg (fun A : Mat ι => RCLike.re (inner ℂ v (act A v))) hid
  simp only [φadd, φsmul] at hphi
  open Dev.L12 in
  rw [← norm_act_sq, ← norm_act_sq, ← norm_act_sq, ← norm_act_sq] at hphi
  open Dev.L12 in
  have hd := diff_norm U (Uapprox - U) hU
  open Dev.L12 in
  have hY := Y_norm U (Uapprox - U) hU
  rw [add_sub_cancel] at hd hY
  have hη0 : 0 ≤ ‖Uapprox - U‖ := norm_nonneg _
  have hη' : ‖Uapprox - U‖ ≤ 1/8 := hη
  have hb1 : ‖act (Dev.L12.cub Uapprox - U) v‖ ≤ ‖Uapprox - U‖ + 3/2 * ‖Uapprox - U‖ ^ 2 +
      1/2 * ‖Uapprox - U‖ ^ 3 := by
    refine (Dev.L12.norm_act_le _ v).trans ?_
    rw [hv, mul_one]; exact hd
  have hc1 : ‖act (1 - Uapproxᴴ * Uapprox) v‖ ≤ 2 * ‖Uapprox - U‖ + ‖Uapprox - U‖ ^ 2 := by
    refine (Dev.L12.norm_act_le _ v).trans ?_
    rw [hv, mul_one]; exact hY
  set η := ‖Uapprox - U‖ with hηdef
  have hbn := norm_nonneg (act (Dev.L12.cub Uapprox - U) v)
  have hcn := norm_nonneg (act (1 - Uapproxᴴ * Uapprox) v)
  have hdn := sq_nonneg ‖act (Uapprox * (1 - Uapproxᴴ * Uapprox)) v‖
  have hsq : ‖act (W * J - J * U) v‖ ^ 2 ≤ (3 * η) ^ 2 := by
    have h1 : ‖act (Dev.L12.cub Uapprox - U) v‖ ^ 2 ≤ (η + 3/2 * η ^ 2 + 1/2 * η ^ 3) ^ 2 :=
      pow_le_pow_left₀ hbn hb1 2
    have h2 : ‖act (1 - Uapproxᴴ * Uapprox) v‖ ^ 2 ≤ (2 * η + η ^ 2) ^ 2 :=
      pow_le_pow_left₀ hcn hc1 2
    have h3 : (η + 3/2 * η ^ 2 + 1/2 * η ^ 3) ^ 2 + (2 * η + η ^ 2) ^ 2 ≤ (3 * η) ^ 2 := by
      nlinarith [mul_nonneg hη0 hη0, mul_nonneg (mul_nonneg hη0 hη0) hη0,
        mul_nonneg (mul_nonneg hη0 hη0) (sub_nonneg.2 hη'), mul_nonneg hη0 (sub_nonneg.2 hη')]
    nlinarith [hphi, h1, h2, h3, hdn]
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

end TDHamSim.QueryOptimal
end

theorem solution : type_of% @TDHamSim.QueryOptimal.chk_lemma_12 := @TDHamSim.QueryOptimal.chk_lemma_12
