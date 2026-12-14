-- Prove2me | solution 1 for RaritaSchwinger.massive_polarization_count
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:46:41.921229+00:00
-- url     : https://prove2.me/submissions/63685d75-8b4b-436f-8d33-eceebab200fc

import Definitions.hex_aa.hex_6a.Def_RaritaSchwinger_core

open DiracEquation

open RaritaSchwinger

namespace P2M_a43b3608
open Matrix

/-! ### The Levi-Civita symbol -/

lemma levi_swap01 (a b c d : Fin 4) : levi b a c d = -levi a b c d := by
  unfold levi
  rw [show (Matrix.of ![(Pi.single b 1 : Fin 4 → ℂ), Pi.single a 1, Pi.single c 1,
      Pi.single d 1]) = (Matrix.of ![(Pi.single a 1 : Fin 4 → ℂ), Pi.single b 1, Pi.single c 1,
      Pi.single d 1]).submatrix (Equiv.swap 0 1) id by
    ext i j; fin_cases i <;> rfl]
  rw [Matrix.det_permute, Equiv.Perm.sign_swap (by decide)]
  simp

lemma levi_swap12 (a b c d : Fin 4) : levi a c b d = -levi a b c d := by
  unfold levi
  rw [show (Matrix.of ![(Pi.single a 1 : Fin 4 → ℂ), Pi.single c 1, Pi.single b 1,
      Pi.single d 1]) = (Matrix.of ![(Pi.single a 1 : Fin 4 → ℂ), Pi.single b 1, Pi.single c 1,
      Pi.single d 1]).submatrix (Equiv.swap 1 2) id by
    ext i j; fin_cases i <;> rfl]
  rw [Matrix.det_permute, Equiv.Perm.sign_swap (by decide)]
  simp

lemma levi_swap23 (a b c d : Fin 4) : levi a b d c = -levi a b c d := by
  unfold levi
  rw [show (Matrix.of ![(Pi.single a 1 : Fin 4 → ℂ), Pi.single b 1, Pi.single d 1,
      Pi.single c 1]) = (Matrix.of ![(Pi.single a 1 : Fin 4 → ℂ), Pi.single b 1, Pi.single c 1,
      Pi.single d 1]).submatrix (Equiv.swap 2 3) id by
    ext i j; fin_cases i <;> rfl]
  rw [Matrix.det_permute, Equiv.Perm.sign_swap (by decide)]
  simp

lemma levi_0123 : levi 0 1 2 3 = 1 := by
  unfold levi
  rw [show (Matrix.of ![(Pi.single 0 1 : Fin 4 → ℂ), Pi.single 1 1, Pi.single 2 1,
      Pi.single 3 1]) = 1 by
    ext i j; fin_cases i <;> fin_cases j <;> rfl]
  exact Matrix.det_one

lemma ls01 (a b c d : Fin 4) (_h : b < a) : levi a b c d = -levi b a c d :=
  levi_swap01 b a c d
lemma ls12 (a b c d : Fin 4) (_h : c < b) : levi a b c d = -levi a c b d :=
  levi_swap12 a c b d
lemma ls23 (a b c d : Fin 4) (_h : d < c) : levi a b c d = -levi a b d c :=
  levi_swap23 a b d c

lemma z1 (a b c : Fin 4) : levi a a b c = 0 := by
  unfold levi; exact Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) rfl
lemma z2 (a b c : Fin 4) : levi a b a c = 0 := by
  unfold levi; exact Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
lemma z3 (a b c : Fin 4) : levi a b c a = 0 := by
  unfold levi; exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl
lemma z4 (a b c : Fin 4) : levi b a a c = 0 := by
  unfold levi; exact Matrix.det_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl
lemma z5 (a b c : Fin 4) : levi b a c a = 0 := by
  unfold levi; exact Matrix.det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl
lemma z6 (a b c : Fin 4) : levi b c a a = 0 := by
  unfold levi; exact Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl

/-! ### Auxiliary definitions -/

/-- the slashed momentum -/
noncomputable def Pm (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ := ∑ μ, (p μ : ℂ) • g μ

/-- raised momentum -/
noncomputable def pu (p : Fin 4 → ℝ) (ν : Fin 4) : ℂ := eta ν ν * (p ν : ℂ)

/-- an auxiliary covector orthogonal to `p` -/
noncomputable def qc (p : Fin 4 → ℝ) : Fin 4 → ℂ := ![(p 1 : ℂ), (p 0 : ℂ), 0, 0]

noncomputable def Qm (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ := ∑ μ, qc p μ • g μ

noncomputable def Sv (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (u : Fin 4 → Fin 4 → ℂ) :
    Fin 4 → ℂ := ∑ ν, g ν *ᵥ u ν

noncomputable def Tv (p : Fin 4 → ℝ) (u : Fin 4 → Fin 4 → ℂ) : Fin 4 → ℂ := ∑ ν, pu p ν • u ν

noncomputable def Yv (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) (m : ℝ)
    (u : Fin 4 → Fin 4 → ℂ) : Fin 4 → ℂ :=
  (Pm g p + (m : ℂ) • 1) *ᵥ Sv g u - Tv p u

noncomputable def Ev (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) (m : ℝ)
    (u : Fin 4 → Fin 4 → ℂ) (μ : Fin 4) : Fin 4 → ℂ :=
  g μ *ᵥ Yv g p m u - pu p μ • Sv g u + eta μ μ • ((Pm g p - (m : ℂ) • 1) *ᵥ u μ)

lemma eta_sq (μ : Fin 4) : eta μ μ * eta μ μ = 1 := by fin_cases μ <;> simp [eta]
lemma eta_ne (μ : Fin 4) : eta μ μ ≠ 0 := by fin_cases μ <;> simp [eta]
lemma sum_eta (μ : Fin 4) (X : Fin 4 → Fin 4 → ℂ) : ∑ ν, eta μ ν • X ν = eta μ μ • X μ := by
  rw [Finset.sum_eq_single μ]
  · intro b _ hb; simp [eta, Ne.symm hb]
  · simp

lemma psq (p : Fin 4 → ℝ) (m : ℝ) (hp : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = m ^ 2) :
    ∑ μ, (p μ : ℂ) * pu p μ = (m : ℂ) ^ 2 := by
  have hpc : (m : ℂ) ^ 2 = (p 0 : ℂ) ^ 2 - (p 1 : ℂ) ^ 2 - (p 2 : ℂ) ^ 2 - (p 3 : ℂ) ^ 2 := by
    exact_mod_cast hp.symm
  rw [hpc]; simp [Fin.sum_univ_four, pu, eta]; ring

lemma sum3 {V : Type*} [AddCommMonoid V] (F : Fin 4 → Fin 4 → Fin 4 → V) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ a, ∑ c, F a b c := Finset.sum_comm
  _ = ∑ b, ∑ c, ∑ a, F a b c := Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
  _ = ∑ c, ∑ b, ∑ a, F a b c := Finset.sum_comm

lemma L1 (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (c : Fin 4 → ℂ) (X : Fin 4 → ℂ) :
    ∑ μ, c μ • (g μ *ᵥ X) = (∑ μ, c μ • g μ) *ᵥ X := by
  rw [sum_mulVec]; simp only [smul_mulVec]

lemma reindex (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) (m : ℝ)
    (u : Fin 4 → Fin 4 → ℂ) (μ : Fin 4) :
    ∑ ν, (g μ * (Pm g p + (m : ℂ) • 1) * g ν - pu p ν • g μ
      + eta μ ν • (Pm g p - (m : ℂ) • 1) - pu p μ • g ν) *ᵥ u ν = Ev g p m u μ := by
  simp only [sub_mulVec, add_mulVec, smul_mulVec, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_eta, Ev, Yv, Sv, Tv, mulVec_sub, mulVec_add, mulVec_sum, mulVec_smul, Finset.smul_sum,
    ← mulVec_mulVec]
  abel

lemma pd_pw (p : Fin 4 → ℝ) (v : Fin 4 → ℂ) (ρ : Fin 4) (x : Fin 4 → ℝ) :
    pd (planeWave p v) ρ x =
      (Complex.exp (Complex.I * ∑ μ, (p μ : ℂ) * (x μ : ℂ)) * (Complex.I * (p ρ : ℂ))) • v := by
  let L : (Fin 4 → ℝ) →L[ℝ] ℂ :=
    ∑ μ, (Complex.I * (p μ : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj μ))
  have hL : ∀ y : Fin 4 → ℝ, L y = Complex.I * ∑ μ, (p μ : ℂ) * (y μ : ℂ) := by
    intro y
    simp [L, Finset.mul_sum, mul_assoc]
  have hφ : HasFDerivAt (fun y : Fin 4 → ℝ => Complex.I * ∑ μ, (p μ : ℂ) * (y μ : ℂ)) L x := by
    have hfun : (fun y : Fin 4 → ℝ => Complex.I * ∑ μ, (p μ : ℂ) * (y μ : ℂ)) = ⇑L := by
      funext y; exact (hL y).symm
    rw [hfun]; exact L.hasFDerivAt
  have h := hφ.cexp.smul_const v
  unfold pd planeWave
  rw [h.fderiv, ContinuousLinearMap.smulRight_apply]
  congr 1
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hL]
  congr 2
  rw [Finset.sum_eq_single ρ]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-! ### Clifford algebra computations -/

section rules
variable {g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hg : IsGammaFamily g)
include hg

lemma anti (a b : Fin 4) (hab : a ≠ b) : g a * g b = -(g b * g a) := by
  have h := hg a b
  simp only [eta, if_neg hab, mul_zero, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

lemma anti' (a b : Fin 4) (hab : a ≠ b) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    g a * (g b * X) = -(g b * (g a * X)) := by
  rw [← mul_assoc, anti hg a b hab, neg_mul, mul_assoc]

lemma sq (a : Fin 4) : g a * g a = (eta a a) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h := hg a a
  have h2 : (2 : ℂ) • (g a * g a) = (2 : ℂ) • ((eta a a) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [two_smul, h, smul_smul]
  exact smul_right_injective _ two_ne_zero h2

lemma sq' (a : Fin 4) (X : Matrix (Fin 4) (Fin 4) ℂ) : g a * (g a * X) = (eta a a) • X := by
  rw [← mul_assoc, sq hg a, smul_mul_assoc, one_mul]

lemma a10 : g 1 * g 0 = -(g 0 * g 1) := anti hg 1 0 (by decide)
lemma a20 : g 2 * g 0 = -(g 0 * g 2) := anti hg 2 0 (by decide)
lemma a30 : g 3 * g 0 = -(g 0 * g 3) := anti hg 3 0 (by decide)
lemma a21 : g 2 * g 1 = -(g 1 * g 2) := anti hg 2 1 (by decide)
lemma a31 : g 3 * g 1 = -(g 1 * g 3) := anti hg 3 1 (by decide)
lemma a32 : g 3 * g 2 = -(g 2 * g 3) := anti hg 3 2 (by decide)
lemma b10 (X : Matrix (Fin 4) (Fin 4) ℂ) : g 1 * (g 0 * X) = -(g 0 * (g 1 * X)) :=
  anti' hg 1 0 (by decide) X
lemma b20 (X : Matrix (Fin 4) (Fin 4) ℂ) : g 2 * (g 0 * X) = -(g 0 * (g 2 * X)) :=
  anti' hg 2 0 (by decide) X
lemma b30 (X : Matrix (Fin 4) (Fin 4) ℂ) : g 3 * (g 0 * X) = -(g 0 * (g 3 * X)) :=
  anti' hg 3 0 (by decide) X
lemma b21 (X : Matrix (Fin 4) (Fin 4) ℂ) : g 2 * (g 1 * X) = -(g 1 * (g 2 * X)) :=
  anti' hg 2 1 (by decide) X
lemma b31 (X : Matrix (Fin 4) (Fin 4) ℂ) : g 3 * (g 1 * X) = -(g 1 * (g 3 * X)) :=
  anti' hg 3 1 (by decide) X
lemma b32 (X : Matrix (Fin 4) (Fin 4) ℂ) : g 3 * (g 2 * X) = -(g 2 * (g 3 * X)) :=
  anti' hg 3 2 (by decide) X
lemma s0 : g 0 * g 0 = 1 := by rw [sq hg 0]; simp [eta]
lemma s1 : g 1 * g 1 = -1 := by rw [sq hg 1]; simp [eta]
lemma s2 : g 2 * g 2 = -1 := by rw [sq hg 2]; simp [eta]
lemma s3 : g 3 * g 3 = -1 := by rw [sq hg 3]; simp [eta]
lemma t0 (X : Matrix (Fin 4) (Fin 4) ℂ) : g 0 * (g 0 * X) = X := by rw [sq' hg 0]; simp [eta]
lemma t1 (X : Matrix (Fin 4) (Fin 4) ℂ) : g 1 * (g 1 * X) = -X := by rw [sq' hg 1]; simp [eta]
lemma t2 (X : Matrix (Fin 4) (Fin 4) ℂ) : g 2 * (g 2 * X) = -X := by rw [sq' hg 2]; simp [eta]
lemma t3 (X : Matrix (Fin 4) (Fin 4) ℂ) : g 3 * (g 3 * X) = -X := by rw [sq' hg 3]; simp [eta]

lemma G0 : gamma5 g * gammaLower g 0 = Complex.I • (g 1 * (g 2 * g 3)) := by
  simp [gamma5, gammaLower, eta, mul_assoc, a10 hg, a20 hg, a30 hg, a21 hg, a31 hg, a32 hg,
    b10 hg, b20 hg, b30 hg, b21 hg, b31 hg, b32 hg, s0 hg, s1 hg, s2 hg, s3 hg,
    t0 hg, t1 hg, t2 hg, t3 hg, smul_mul_assoc, mul_smul_comm, smul_smul]

lemma G1 : gamma5 g * gammaLower g 1 = -(Complex.I • (g 0 * (g 2 * g 3))) := by
  simp [gamma5, gammaLower, eta, mul_assoc, a10 hg, a20 hg, a30 hg, a21 hg, a31 hg, a32 hg,
    b10 hg, b20 hg, b30 hg, b21 hg, b31 hg, b32 hg, s0 hg, s1 hg, s2 hg, s3 hg,
    t0 hg, t1 hg, t2 hg, t3 hg, smul_mul_assoc, mul_smul_comm, smul_smul]

lemma G2 : gamma5 g * gammaLower g 2 = Complex.I • (g 0 * (g 1 * g 3)) := by
  simp [gamma5, gammaLower, eta, mul_assoc, a10 hg, a20 hg, a30 hg, a21 hg, a31 hg, a32 hg,
    b10 hg, b20 hg, b30 hg, b21 hg, b31 hg, b32 hg, s0 hg, s1 hg, s2 hg, s3 hg,
    t0 hg, t1 hg, t2 hg, t3 hg, smul_mul_assoc, mul_smul_comm, smul_smul]

lemma G3 : gamma5 g * gammaLower g 3 = -(Complex.I • (g 0 * (g 1 * g 2))) := by
  simp [gamma5, gammaLower, eta, mul_assoc, a10 hg, a20 hg, a30 hg, a21 hg, a31 hg, a32 hg,
    b10 hg, b20 hg, b30 hg, b21 hg, b31 hg, b32 hg, s0 hg, s1 hg, s2 hg, s3 hg,
    t0 hg, t1 hg, t2 hg, t3 hg, smul_mul_assoc, mul_smul_comm, smul_smul]

lemma E5 (μ ρ ν : Fin 4) : ∑ κ, levi μ κ ρ ν • (gamma5 g * gammaLower g κ) =
    (-Complex.I) • (g μ * g ρ * g ν - eta ρ ν • g μ + eta μ ν • g ρ - eta μ ρ • g ν) := by
  fin_cases μ <;> fin_cases ρ <;> fin_cases ν <;>
  simp [Fin.sum_univ_four, ls01, ls12, ls23, levi_0123, z1, z2, z3, z4, z5, z6,
    G0 hg, G1 hg, G2 hg, G3 hg, eta, mul_assoc, a10 hg, a20 hg, a30 hg, a21 hg, a31 hg, a32 hg,
    b10 hg, b20 hg, b30 hg, b21 hg, b31 hg, b32 hg, s0 hg, s1 hg, s2 hg, s3 hg,
    t0 hg, t1 hg, t2 hg, t3 hg, smul_mul_assoc, mul_smul_comm, smul_smul]

section P
variable (p : Fin 4 → ℝ)

lemma F1 (μ : Fin 4) :
    g μ * Pm g p + Pm g p * g μ = (2 * pu p μ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases μ <;>
  simp [Pm, pu, Fin.sum_univ_four, mul_add, add_mul, eta, mul_assoc,
    a10 hg, a20 hg, a30 hg, a21 hg, a31 hg, a32 hg,
    b10 hg, b20 hg, b30 hg, b21 hg, b31 hg, b32 hg, s0 hg, s1 hg, s2 hg, s3 hg,
    t0 hg, t1 hg, t2 hg, t3 hg, smul_mul_assoc, mul_smul_comm, smul_smul] <;> module

lemma F2 (m : ℝ) (hp : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = m ^ 2) :
    Pm g p * Pm g p = ((m : ℂ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hpc : (m : ℂ) ^ 2 = (p 0 : ℂ) ^ 2 - (p 1 : ℂ) ^ 2 - (p 2 : ℂ) ^ 2 - (p 3 : ℂ) ^ 2 := by
    exact_mod_cast hp.symm
  rw [hpc]
  simp [Pm, Fin.sum_univ_four, mul_add, add_mul, mul_assoc,
    a10 hg, a20 hg, a30 hg, a21 hg, a31 hg, a32 hg,
    b10 hg, b20 hg, b30 hg, b21 hg, b31 hg, b32 hg, s0 hg, s1 hg, s2 hg, s3 hg,
    t0 hg, t1 hg, t2 hg, t3 hg, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

omit hg in
lemma F4 : ∑ μ, (eta μ μ * pu p μ) • g μ = Pm g p := by
  simp [Fin.sum_univ_four, eta, pu, Pm]

lemma QP : Qm g p * Pm g p = -(Pm g p * Qm g p) := by
  simp [Qm, qc, Pm, Fin.sum_univ_four, mul_add, add_mul, mul_assoc,
    a10 hg, a20 hg, a30 hg, a21 hg, a31 hg, a32 hg,
    b10 hg, b20 hg, b30 hg, b21 hg, b31 hg, b32 hg, s0 hg, s1 hg, s2 hg, s3 hg,
    t0 hg, t1 hg, t2 hg, t3 hg, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

lemma QQ : Qm g p * Qm g p = ((p 1 : ℂ) ^ 2 - (p 0 : ℂ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  simp [Qm, qc, Fin.sum_univ_four, mul_add, add_mul, mul_assoc,
    a10 hg, a20 hg, a30 hg, a21 hg, a31 hg, a32 hg,
    b10 hg, b20 hg, b30 hg, b21 hg, b31 hg, b32 hg, s0 hg, s1 hg, s2 hg, s3 hg,
    t0 hg, t1 hg, t2 hg, t3 hg, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

lemma MatId (m : ℝ) (μ ν : Fin 4) :
    ∑ ρ, (p ρ : ℂ) • ∑ κ, levi μ κ ρ ν • (gamma5 g * gammaLower g κ) - (m : ℂ) • sigma g μ ν =
    (-Complex.I) • (g μ * (Pm g p + (m : ℂ) • 1) * g ν - pu p ν • g μ
      + eta μ ν • (Pm g p - (m : ℂ) • 1) - pu p μ • g ν) := by
  simp only [E5 hg]
  fin_cases μ <;> fin_cases ν <;>
  simp [Pm, pu, sigma, Fin.sum_univ_four, mul_add, add_mul, mul_sub, sub_mul, eta, mul_assoc,
    a10 hg, a20 hg, a30 hg, a21 hg, a31 hg, a32 hg,
    b10 hg, b20 hg, b30 hg, b21 hg, b31 hg, b32 hg, s0 hg, s1 hg, s2 hg, s3 hg,
    t0 hg, t1 hg, t2 hg, t3 hg, smul_mul_assoc, mul_smul_comm, smul_smul] <;> module

end P

lemma F3 : ∑ μ, eta μ μ • (g μ * g μ) = (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  simp [Fin.sum_univ_four, eta, s0 hg, s1 hg, s2 hg, s3 hg]
  module

/-! ### Contractions -/

lemma Ca (p : Fin 4 → ℝ) (m : ℝ) (u : Fin 4 → Fin 4 → ℂ)
    (hp : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = m ^ 2) :
    ∑ μ, (p μ : ℂ) • Ev g p m u μ = (m : ℂ) • (Pm g p *ᵥ Sv g u - Tv p u) := by
  have h3 : ∑ μ, ((p μ : ℂ) * eta μ μ) • ((Pm g p - (m : ℂ) • 1) *ᵥ u μ)
      = (Pm g p - (m : ℂ) • 1) *ᵥ Tv p u := by
    rw [Tv, mulVec_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [mulVec_smul, pu, mul_comm]
  have h1 : ∑ μ, (p μ : ℂ) • (g μ *ᵥ Yv g p m u) = Pm g p *ᵥ Yv g p m u := L1 g _ _
  have h2 : ∑ μ, ((p μ : ℂ) * pu p μ) • Sv g u = ((m : ℂ) ^ 2) • Sv g u := by
    rw [← Finset.sum_smul, psq p m hp]
  simp only [Ev, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_smul,
    h1, h2, h3]
  simp only [Yv, mulVec_sub, mulVec_add, mulVec_smul, mulVec_mulVec, F2 hg p m hp,
    add_mulVec, smul_mulVec, one_mulVec, sub_mulVec]
  module

lemma Cb (p : Fin 4 → ℝ) (m : ℝ) (u : Fin 4 → Fin 4 → ℂ) :
    ∑ μ, eta μ μ • (g μ *ᵥ Ev g p m u μ) =
      (2 : ℂ) • (Pm g p *ᵥ Sv g u) + (3 * (m : ℂ)) • Sv g u - (2 : ℂ) • Tv p u := by
  have e1 : ∑ μ, eta μ μ • (g μ *ᵥ g μ *ᵥ Yv g p m u) = (4 : ℂ) • Yv g p m u := by
    simp only [mulVec_mulVec, ← smul_mulVec]
    rw [← sum_mulVec, F3 hg, smul_mulVec, one_mulVec]
  have e2 : ∑ μ, eta μ μ • (g μ *ᵥ (pu p μ • Sv g u)) = Pm g p *ᵥ Sv g u := by
    simp only [mulVec_smul, smul_smul]
    rw [L1, F4]
  have e3 : ∑ μ, eta μ μ • (g μ *ᵥ (eta μ μ • ((Pm g p - (m : ℂ) • 1) *ᵥ u μ))) =
      (2 : ℂ) • Tv p u - Pm g p *ᵥ Sv g u - (m : ℂ) • Sv g u := by
    have hF : ∀ μ, g μ * Pm g p =
        (2 * pu p μ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - Pm g p * g μ :=
      fun μ => eq_sub_of_add_eq (F1 hg p μ)
    simp only [mulVec_smul, smul_smul, eta_sq, one_smul, mulVec_mulVec]
    simp only [mul_sub, mul_smul_comm, mul_one, hF, sub_mulVec, smul_mulVec, one_mulVec,
      Finset.sum_sub_distrib]
    simp only [Tv, Sv, Finset.smul_sum, mulVec_sum, ← mulVec_mulVec, smul_smul]
  simp only [Ev, mulVec_add, mulVec_sub, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, e1, e2, e3]
  simp only [Yv, add_mulVec, smul_mulVec, one_mulVec]
  module

/-! ### The plane wave reduction -/

lemma RSexpr (p : Fin 4 → ℝ) (m : ℝ) (u : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    (∑ κ, ∑ ρ, ∑ ν, levi μ κ ρ ν • (gamma5 g * gammaLower g κ) *ᵥ
        (pd (comp (vectorSpinorPlaneWave p u) ν) ρ x))
      - (Complex.I * (m : ℂ)) • ∑ ν, sigma g μ ν *ᵥ (vectorSpinorPlaneWave p u x ν)
    = Complex.exp (Complex.I * ∑ μ, (p μ : ℂ) * (x μ : ℂ)) • Ev g p m u μ := by
  have hpd : ∀ ν ρ, pd (comp (vectorSpinorPlaneWave p u) ν) ρ x
      = (Complex.exp (Complex.I * ∑ μ, (p μ : ℂ) * (x μ : ℂ)) * (Complex.I * (p ρ : ℂ))) • u ν :=
    fun ν ρ => pd_pw p (u ν) ρ x
  have hv : ∀ ν, vectorSpinorPlaneWave p u x ν
      = Complex.exp (Complex.I * ∑ μ, (p μ : ℂ) * (x μ : ℂ)) • u ν := fun ν => rfl
  have hM : ∀ ν, g μ * (Pm g p + (m : ℂ) • 1) * g ν - pu p ν • g μ
      + eta μ ν • (Pm g p - (m : ℂ) • 1) - pu p μ • g ν
      = Complex.I • (∑ ρ, (p ρ : ℂ) • ∑ κ, levi μ κ ρ ν • (gamma5 g * gammaLower g κ)
          - (m : ℂ) • sigma g μ ν) := by
    intro ν; rw [MatId hg p m μ ν, smul_smul]; simp
  simp only [hpd, hv]
  rw [← reindex g p m u μ]
  simp only [hM]
  rw [sum3]
  simp only [smul_mulVec, sub_mulVec, sum_mulVec, mulVec_smul, Finset.smul_sum, smul_sub,
    Finset.sum_sub_distrib, smul_smul]
  simp only [mul_comm, mul_left_comm, mul_assoc]

lemma RS_iff (p : Fin 4 → ℝ) (m : ℝ) (u : Fin 4 → Fin 4 → ℂ) :
    IsMassiveRSSolution g m (vectorSpinorPlaneWave p u) ↔ ∀ μ, Ev g p m u μ = 0 := by
  unfold IsMassiveRSSolution
  simp only [RSexpr hg p m u]
  constructor
  · intro h μ
    have := h 0 μ
    exact (smul_eq_zero.mp this).resolve_left (Complex.exp_ne_zero _)
  · intro h x μ; rw [h μ, smul_zero]

lemma Ev_iff (p : Fin 4 → ℝ) (m : ℝ) (hm : m ≠ 0)
    (hp : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = m ^ 2) (u : Fin 4 → Fin 4 → ℂ) :
    (∀ μ, Ev g p m u μ = 0) ↔
      ((∀ ν, (Pm g p - (m : ℂ) • 1) *ᵥ u ν = 0) ∧ Sv g u = 0 ∧ Tv p u = 0) := by
  constructor
  · intro h
    have ha := Ca hg p m u hp
    have hb := Cb hg p m u
    simp only [h, smul_zero, mulVec_zero, Finset.sum_const_zero] at ha hb
    have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    have h1 : Pm g p *ᵥ Sv g u = Tv p u := by
      have := (smul_eq_zero.mp ha.symm).resolve_left hmc
      exact sub_eq_zero.mp this
    have hS : Sv g u = 0 := by
      rw [h1] at hb
      have h3 : (3 * (m : ℂ)) • Sv g u = 0 := by
        have h4 := hb.symm
        rw [show (2 : ℂ) • Tv p u + (3 * (m : ℂ)) • Sv g u - (2 : ℂ) • Tv p u
          = (3 * (m : ℂ)) • Sv g u by abel] at h4
        exact h4
      exact (smul_eq_zero.mp h3).resolve_left (mul_ne_zero three_ne_zero hmc)
    have hT : Tv p u = 0 := by rw [← h1, hS, mulVec_zero]
    refine ⟨fun ν => ?_, hS, hT⟩
    have := h ν
    simp only [Ev, Yv, hS, hT, mulVec_zero, sub_zero, smul_zero, zero_add] at this
    exact (smul_eq_zero.mp this).resolve_left (eta_ne ν)
  · rintro ⟨h1, hS, hT⟩ μ
    simp only [Ev, Yv, hS, hT, h1, mulVec_zero, sub_zero, smul_zero, add_zero]

end rules

/-! ### Dimension count -/

noncomputable def K (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) (m : ℝ) :
    Submodule ℂ (Fin 4 → ℂ) := LinearMap.ker (Pm g p - (m : ℂ) • 1).mulVecLin

noncomputable def K' (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) (m : ℝ) :
    Submodule ℂ (Fin 4 → ℂ) := LinearMap.ker (Pm g p + (m : ℂ) • 1).mulVecLin

lemma mem_K (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) (m : ℝ) (v : Fin 4 → ℂ) :
    v ∈ K g p m ↔ Pm g p *ᵥ v = (m : ℂ) • v := by
  simp only [K, LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec,
    sub_eq_zero]

lemma mem_K0 (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) (m : ℝ) (v : Fin 4 → ℂ) :
    v ∈ K g p m ↔ (Pm g p - (m : ℂ) • 1) *ᵥ v = 0 := by
  simp only [K, LinearMap.mem_ker, Matrix.mulVecLin_apply]

lemma mem_K' (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) (m : ℝ) (v : Fin 4 → ℂ) :
    v ∈ K' g p m ↔ Pm g p *ᵥ v = -((m : ℂ) • v) := by
  simp only [K', LinearMap.mem_ker, Matrix.mulVecLin_apply, add_mulVec, smul_mulVec, one_mulVec,
    add_eq_zero_iff_eq_neg]

lemma fr_le {A B : Submodule ℂ (Fin 4 → ℂ)} (f : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ))
    (hf : Function.Injective f) (h : ∀ v ∈ A, f v ∈ B) :
    Module.finrank ℂ A ≤ Module.finrank ℂ B := by
  have hle : A.map f ≤ B := by
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  calc Module.finrank ℂ A = Module.finrank ℂ (A.map f) :=
        (Submodule.equivMapOfInjective f hf A).finrank_eq
    _ ≤ Module.finrank ℂ B := Submodule.finrank_mono hle

noncomputable def TL (p : Fin 4 → ℝ) : (Fin 4 → Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun u := Tv p u
  map_add' u v := by simp [Tv, smul_add, Finset.sum_add_distrib]
  map_smul' c u := by simp [Tv, Finset.smul_sum, smul_comm (pu p _) c]

noncomputable def SL (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    (Fin 4 → Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun u := Sv g u
  map_add' u v := by simp [Sv, mulVec_add, Finset.sum_add_distrib]
  map_smul' c u := by simp [Sv, mulVec_smul, Finset.smul_sum]

noncomputable def iL (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) (m : ℝ) :
    (Fin 4 → ↥(K g p m)) →ₗ[ℂ] (Fin 4 → Fin 4 → ℂ) :=
  LinearMap.pi (fun ν => (K g p m).subtype ∘ₗ LinearMap.proj ν)

lemma iL_apply (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) (m : ℝ)
    (f : Fin 4 → ↥(K g p m)) (ν : Fin 4) : iL g p m f ν = (f ν : Fin 4 → ℂ) := rfl

lemma iL_inj (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) (m : ℝ) :
    Function.Injective (iL g p m) := by
  intro f f' h
  funext ν
  exact Subtype.ext (congrFun h ν)

section dim2
variable {g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hg : IsGammaFamily g) (p : Fin 4 → ℝ) (m : ℝ)
include hg

lemma Q_K (v : Fin 4 → ℂ) (hv : v ∈ K g p m) : Qm g p *ᵥ v ∈ K' g p m := by
  rw [mem_K] at hv
  have hPQ : Pm g p * Qm g p = -(Qm g p * Pm g p) := by rw [QP hg p, neg_neg]
  rw [mem_K', mulVec_mulVec, hPQ, neg_mulVec, ← mulVec_mulVec, hv, mulVec_smul]

lemma Q_K' (v : Fin 4 → ℂ) (hv : v ∈ K' g p m) : Qm g p *ᵥ v ∈ K g p m := by
  rw [mem_K'] at hv
  have hPQ : Pm g p * Qm g p = -(Qm g p * Pm g p) := by rw [QP hg p, neg_neg]
  rw [mem_K, mulVec_mulVec, hPQ, neg_mulVec, ← mulVec_mulVec, hv, mulVec_neg, mulVec_smul,
    neg_neg]

variable (hm : 0 < m) (hp : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = m ^ 2)
include hm hp

omit hg in
lemma qq_ne : (p 1 : ℂ) ^ 2 - (p 0 : ℂ) ^ 2 ≠ 0 := by
  have h : p 1 ^ 2 - p 0 ^ 2 < 0 := by nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
  exact_mod_cast h.ne

lemma Q_inj : Function.Injective (Qm g p).mulVecLin := by
  intro v w h
  simp only [Matrix.mulVecLin_apply] at h
  have h2 : Qm g p *ᵥ (Qm g p *ᵥ v) = Qm g p *ᵥ (Qm g p *ᵥ w) := by rw [h]
  rw [mulVec_mulVec, mulVec_mulVec, QQ hg p, smul_mulVec, smul_mulVec, one_mulVec,
    one_mulVec] at h2
  exact smul_right_injective _ (qq_ne p m hm hp) h2

lemma sum_fin : Module.finrank ℂ (K g p m) + Module.finrank ℂ (K' g p m) = 4 := by
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hinf : K g p m ⊓ K' g p m = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, mem_K, mem_K'] at hv
    rw [Submodule.mem_bot]
    have h := hv.1.symm.trans hv.2
    have h2 : (2 * (m : ℂ)) • v = 0 := by
      rw [mul_smul, two_smul]
      rw [eq_neg_iff_add_eq_zero] at h
      exact h
    exact (smul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hmc)
  have hsup : K g p m ⊔ K' g p m = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    rw [Submodule.mem_sup]
    refine ⟨(1 / (2 * (m : ℂ))) • ((Pm g p + (m : ℂ) • 1) *ᵥ v), ?_,
      -(1 / (2 * (m : ℂ))) • ((Pm g p - (m : ℂ) • 1) *ᵥ v), ?_, ?_⟩
    · rw [mem_K]
      simp only [mulVec_smul, add_mulVec, sub_mulVec, mulVec_add, mulVec_mulVec, F2 hg p m hp,
        smul_mulVec, one_mulVec]
      module
    · rw [mem_K']
      simp only [mulVec_smul, add_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec, F2 hg p m hp,
        smul_mulVec, one_mulVec]
      module
    · simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
      calc _ = ((1 / (2 * (m : ℂ))) * (2 * (m : ℂ))) • v := by module
        _ = v := by rw [one_div_mul_cancel (mul_ne_zero two_ne_zero hmc), one_smul]
  have := Submodule.finrank_sup_add_finrank_inf_eq (K g p m) (K' g p m)
  rw [hsup, hinf, finrank_top, finrank_bot, Module.finrank_fin_fun] at this
  omega

lemma fr_K : Module.finrank ℂ (K g p m) = 2 ∧ Module.finrank ℂ (K' g p m) = 2 := by
  have h1 := fr_le (Qm g p).mulVecLin (Q_inj hg p m hm hp) (fun v hv => Q_K hg p m v hv)
  have h2 := fr_le (Qm g p).mulVecLin (Q_inj hg p m hm hp) (fun v hv => Q_K' hg p m v hv)
  have h3 := sum_fin hg p m hm hp
  omega

end dim2

lemma Tv_mem {g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (p : Fin 4 → ℝ) (m : ℝ)
    (u : Fin 4 → Fin 4 → ℂ) (hu : ∀ ν, u ν ∈ K g p m) : Tv p u ∈ K g p m :=
  Submodule.sum_mem _ (fun ν _ => Submodule.smul_mem _ _ (hu ν))

section dim3
variable {g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hg : IsGammaFamily g) (p : Fin 4 → ℝ) (m : ℝ)
include hg

lemma PS (u : Fin 4 → Fin 4 → ℂ) (hu : ∀ ν, u ν ∈ K g p m) :
    (Pm g p + (m : ℂ) • 1) *ᵥ Sv g u = (2 : ℂ) • Tv p u := by
  have hF' : ∀ ν, Pm g p * g ν =
      (2 * pu p ν) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - g ν * Pm g p :=
    fun ν => eq_sub_of_add_eq' (F1 hg p ν)
  rw [Sv, mulVec_sum, Tv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hν := (mem_K g p m (u ν)).mp (hu ν)
  have e : (Pm g p + (m : ℂ) • 1) *ᵥ (g ν *ᵥ u ν)
      = Pm g p *ᵥ (g ν *ᵥ u ν) + (m : ℂ) • (g ν *ᵥ u ν) := by
    rw [add_mulVec, smul_mulVec, one_mulVec]
  have e2 : Pm g p *ᵥ (g ν *ᵥ u ν) = (2 * pu p ν) • u ν - (m : ℂ) • (g ν *ᵥ u ν) := by
    rw [mulVec_mulVec, hF', sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hν, mulVec_smul]
  rw [e, e2, smul_smul]
  abel

lemma G_mem (hm : m ≠ 0) (u : Fin 4 → Fin 4 → ℂ) (hu : ∀ ν, u ν ∈ K g p m) :
    Sv g u - (1 / (m : ℂ)) • Tv p u ∈ K' g p m := by
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hT := (mem_K g p m _).mp (Tv_mem p m u hu)
  simp only [K', LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_sub, mulVec_smul,
    PS hg p m u hu]
  rw [add_mulVec, smul_mulVec, one_mulVec, hT]
  calc _ = ((2 : ℂ) - (1 / (m : ℂ)) * (2 * (m : ℂ))) • Tv p u := by module
    _ = 0 := by
      rw [show (1 / (m : ℂ)) * (2 * (m : ℂ)) = 2 by field_simp]
      simp

end dim3

noncomputable def FT (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℝ) (m : ℝ) :
    (Fin 4 → ↥(K g p m)) →ₗ[ℂ] ↥(K g p m) :=
  LinearMap.codRestrict (K g p m) ((TL p).comp (iL g p m))
    (fun f => Tv_mem p m _ (fun ν => (f ν).2))

noncomputable def FG (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (hg : IsGammaFamily g)
    (p : Fin 4 → ℝ) (m : ℝ) (hm : m ≠ 0) :
    (Fin 4 → ↥(K g p m)) →ₗ[ℂ] ↥(K' g p m) :=
  LinearMap.codRestrict (K' g p m) ((SL g - (1 / (m : ℂ)) • TL p).comp (iL g p m))
    (fun f => G_mem hg p m hm _ (fun ν => (f ν).2))

lemma dim_main {g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hg : IsGammaFamily g) (p : Fin 4 → ℝ)
    (m : ℝ) (hm : 0 < m) (hp : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = m ^ 2) :
    ∃ V : Submodule ℂ (Fin 4 → Fin 4 → ℂ), Module.finrank ℂ V = 4 ∧
      ∀ u, u ∈ V ↔ ((∀ ν, (Pm g p - (m : ℂ) • 1) *ᵥ u ν = 0) ∧ Sv g u = 0 ∧ Tv p u = 0) := by
  have hm0 : m ≠ 0 := hm.ne'
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0
  let F := (FT g p m).prod (FG g hg p m hm0)
  have hsurj : Function.Surjective F := by
    rintro ⟨a, b⟩
    have hc0 : (p 1 : ℂ) ^ 2 - (p 0 : ℂ) ^ 2 ≠ 0 := qq_ne p m hm hp
    let w : Fin 4 → ℂ := (1 / ((p 1 : ℂ) ^ 2 - (p 0 : ℂ) ^ 2)) • (Qm g p *ᵥ (b : Fin 4 → ℂ))
    have hwK : w ∈ K g p m := Submodule.smul_mem _ _ (Q_K' hg p m _ b.2)
    let f : Fin 4 → ↥(K g p m) := fun ν =>
      ⟨((p ν : ℂ) / (m : ℂ) ^ 2) • (a : Fin 4 → ℂ) + qc p ν • w,
        Submodule.add_mem _ (Submodule.smul_mem _ _ a.2) (Submodule.smul_mem _ _ hwK)⟩
    have hf : iL g p m f = fun ν => ((p ν : ℂ) / (m : ℂ) ^ 2) • (a : Fin 4 → ℂ) + qc p ν • w :=
      rfl
    have s1 : ∑ ν, pu p ν * ((p ν : ℂ) / (m : ℂ) ^ 2) = 1 := by
      have hm2 : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hmc
      calc ∑ ν, pu p ν * ((p ν : ℂ) / (m : ℂ) ^ 2)
          = (∑ ν, (p ν : ℂ) * pu p ν) / (m : ℂ) ^ 2 := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun ν _ => by ring
        _ = 1 := by rw [psq p m hp, div_self hm2]
    have s2 : ∑ ν, pu p ν * qc p ν = 0 := by
      simp [Fin.sum_univ_four, pu, qc, eta]
      ring
    have hT : Tv p (iL g p m f) = a := by
      rw [hf]
      simp only [Tv, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, s1, s2,
        one_smul, zero_smul, add_zero]
    have hP : ∑ ν, ((p ν : ℂ) / (m : ℂ) ^ 2) • g ν = (1 / (m : ℂ) ^ 2) • Pm g p := by
      rw [Pm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [smul_smul]
      congr 1
      ring
    have hS : Sv g (iL g p m f) = (1 / (m : ℂ)) • (a : Fin 4 → ℂ) + b := by
      rw [hf]
      simp only [Sv, mulVec_add, mulVec_smul, Finset.sum_add_distrib]
      rw [L1 g (fun ν => (p ν : ℂ) / (m : ℂ) ^ 2) a, L1 g (qc p) w, hP, smul_mulVec,
        (mem_K g p m a).mp a.2]
      rw [show (∑ ν, qc p ν • g ν) = Qm g p from rfl]
      simp only [w, mulVec_smul, mulVec_mulVec, QQ hg p, smul_mulVec, one_mulVec, smul_smul]
      rw [one_div_mul_cancel hc0, one_smul,
        show (1 / (m : ℂ) ^ 2) * (m : ℂ) = 1 / (m : ℂ) by field_simp]
    refine ⟨f, ?_⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact hT
    · change Sv g (iL g p m f) - (1 / (m : ℂ)) • Tv p (iL g p m f) = (b : Fin 4 → ℂ)
      rw [hS, hT]
      abel
  have hrange : LinearMap.range F = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hK := fr_K hg p m hm hp
  have hX : Module.finrank ℂ (Fin 4 → ↥(K g p m)) = 8 := by
    rw [Module.finrank_pi_fintype]
    simp [hK.1]
  have hker : Module.finrank ℂ (LinearMap.ker F) = 4 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker F
    rw [hrange, finrank_top, Module.finrank_prod, hK.1, hK.2, hX] at h1
    omega
  refine ⟨(LinearMap.ker F).map (iL g p m), ?_, ?_⟩
  · rw [← (Submodule.equivMapOfInjective (iL g p m) (iL_inj g p m) (LinearMap.ker F)).finrank_eq,
      hker]
  · intro u
    constructor
    · rintro ⟨f, hf, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hf
      have h1 : Tv p (iL g p m f) = 0 := congrArg Subtype.val (congrArg Prod.fst hf)
      have h2 : Sv g (iL g p m f) - (1 / (m : ℂ)) • Tv p (iL g p m f) = 0 :=
        congrArg Subtype.val (congrArg Prod.snd hf)
      refine ⟨fun ν => ?_, ?_, h1⟩
      · exact (mem_K0 g p m _).mp (f ν).2
      · rw [h1, smul_zero, sub_zero] at h2
        exact h2
    · rintro ⟨h1, hS, hT⟩
      refine ⟨fun ν => ⟨u ν, (mem_K0 g p m _).mpr (h1 ν)⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · exact hT
      · change Sv g u - (1 / (m : ℂ)) • Tv p u = 0
        rw [hS, hT, smul_zero, sub_zero]

end P2M_a43b3608

theorem solution (g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (hg : IsGammaFamily g) (m : ℝ) (hm : 0 < m) (p : Fin 4 → ℝ)
    (hp : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = m ^ 2) :
    ∃ V : Submodule ℂ (Fin 4 → Fin 4 → ℂ), Module.finrank ℂ V = 4 ∧
      ∀ u, u ∈ V ↔ IsMassiveRSSolution g m (vectorSpinorPlaneWave p u) := by
  obtain ⟨V, hV, hmem⟩ := P2M_a43b3608.dim_main hg p m hm hp
  refine ⟨V, hV, fun u => ?_⟩
  rw [hmem u, P2M_a43b3608.RS_iff hg p m u, P2M_a43b3608.Ev_iff hg p m hm.ne' hp u]
