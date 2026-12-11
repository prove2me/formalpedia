-- Prove2me | solution 1 for DaviesMFHeis.proposition_C_5
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T20:49:49.198706+00:00
-- url     : https://prove2.me/submissions/29726e88-f20e-4fd7-92e9-b1d853a32a1e

/- Adapted from the Apache-2.0 Formal Papers formalization of arXiv:2607.21798v1. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

section

/-! # Spin commutation relations on the mission's qubit space -/

namespace DaviesPort

open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}

private def tensorMatrix (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)

private theorem tensorMatrix_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem siteOp_as_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensorMatrix (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensorMatrix, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]

theorem siteOp_mul (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

theorem siteOp_commute {i j : Fin n} (h : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    Commute (siteOp i A) (siteOp j B) := by
  change _ * _ = _ * _
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext k
  by_cases hk : k = i <;> by_cases hk' : k = j <;> simp_all


end DaviesPort

end

section

/-! # Local half-Pauli algebra for the longitudinal trial observable -/

namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}

theorem spinAt_eq_half (i : Fin n) (a : Fin 3) :
    spinAt i a = (1 / 2 : ℂ) • pauliAt i a := by
  ext x y
  simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem localSpin_hermitian (i : Fin n) (a : Fin 3) : (spinAt i a).IsHermitian := by
  rw [spinAt_eq_half]
  exact (pauliAt_isHermitian i a).smul (by simp [IsSelfAdjoint])

private theorem siteOp_one (i : Fin n) : siteOp i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.one_apply]
  by_cases he : x = y
  · subst y
    simp
  · by_cases hn : ∀ j ≠ i, x j = y j
    · have hi : x i ≠ y i := by
        intro hi
        apply he
        funext j
        by_cases hj : j = i
        · simpa [hj] using hi
        · exact hn j hj
      simp [hi, he]
    · simp [hn, he]

theorem localSpin_sq (i : Fin n) (a : Fin 3) :
    spinAt i a ^ 2 = (1 / 4 : ℂ) • (1 : Op n) := by
  have hpauli : pauli a * pauli a = 1 := by
    fin_cases a <;> ext x y <;> cases x <;> cases y <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, Complex.I_mul_I]
  have hsite : pauliAt i a * pauliAt i a = 1 :=
    (DaviesPort.siteOp_mul i (pauli a) (pauli a)).trans (hpauli ▸ siteOp_one i)
  rw [spinAt_eq_half, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsite]
  norm_num


end DaviesMissionPort

end

section

/- Released under Apache 2.0. The local-spin decomposition is adapted from
Formal Papers' CasimirTwirl module for arXiv:2607.21798v1. -/

namespace DaviesPort.Twirl
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort

local notation "BitObs[" n "]" => Op n

noncomputable abbrev siteSpin {n : ℕ} (a : Fin 3) (i : Fin n) := spinAt i a
noncomputable def collectiveSpin (n : ℕ) (a : Fin 3) := ∑ i : Fin n, siteSpin a i
noncomputable def totalSpinSquared (n : ℕ) := ∑ a : Fin 3, collectiveSpin n a ^ 2

theorem collectiveSpin_eq (n : ℕ) (a : Fin 3) : collectiveSpin n a = Stot n a := by
  simp only [collectiveSpin, siteSpin, spinAt_eq_half, ← Finset.smul_sum, Stot]

theorem totalSpinSquared_eq (n : ℕ) : totalSpinSquared n = S2tot n := by
  simp only [totalSpinSquared, collectiveSpin_eq, S2tot, pow_two]

theorem siteSpin_commute_of_ne {n : ℕ} (a b : Fin 3) {i j : Fin n} (hij : i ≠ j) :
    Commute (siteSpin a i) (siteSpin b j) := DaviesPort.siteOp_commute hij _ _

theorem siteSpin_sq {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin a i ^ 2 = (1 / 4 : ℂ) • (1 : Op n) := localSpin_sq i a

theorem site_casimir {n : ℕ} (i : Fin n) : ∑ a, siteSpin a i ^ 2 = (3 / 4 : ℂ) • 1 := by
  simp only [siteSpin_sq, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module

theorem siteSpin_isHermitian {n : ℕ} (a : Fin 3) (i : Fin n) : (siteSpin a i).IsHermitian :=
  localSpin_hermitian i a

theorem siteSpin_mul_cyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin a i * siteSpin (a + 1) i = (Complex.I / 2) • siteSpin (a + 2) i := by
  have h : pauli a * pauli (a + 1) = Complex.I • pauli (a + 2) := by
    fin_cases a
    · change pauli 0 * pauli 1 = Complex.I • pauli 2
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool]
    · change pauli 1 * pauli 2 = Complex.I • pauli 0
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool]
    · change pauli 2 * pauli 0 = Complex.I • pauli 1
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I]
  have hp : pauliAt i a * pauliAt i (a + 1) = Complex.I • pauliAt i (a + 2) := by
    change siteOp i _ * siteOp i _ = _
    rw [DaviesPort.siteOp_mul, h]
    ext x y
    simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  simp only [siteSpin, spinAt_eq_half, Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul]
  congr 1
  ring

/-- The reversed multiplication law follows by taking adjoints. -/
theorem siteSpin_mul_anticyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin (a + 1) i * siteSpin a i = (-Complex.I / 2) • siteSpin (a + 2) i := by
  have h := congrArg Matrix.conjTranspose (siteSpin_mul_cyclic a i)
  simpa [Matrix.conjTranspose_mul, (siteSpin_isHermitian _ _).eq] using h

/-- The three-axis unfiltered twirl contributed by one site. -/
noncomputable def siteTwirl {n : ℕ} (i : Fin n) : BitObs[n] →ₗ[ℂ] BitObs[n] where
  toFun x := ∑ a, siteSpin a i * x * siteSpin a i
  map_add' x y := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

/-- The full Pauli twirl of Appendix C. -/
noncomputable def spinTwirl (n : ℕ) : BitObs[n] →ₗ[ℂ] BitObs[n] := ∑ i, siteTwirl i

/-- The twirl agrees with the sum of Hermitian one-site jump conjugations. -/
theorem spinTwirl_apply (n : ℕ) (x : BitObs[n]) :
    spinTwirl n x = ∑ i, ∑ a, (siteSpin a i)ᴴ * x * siteSpin a i := by
  simp [spinTwirl, siteTwirl, (siteSpin_isHermitian _ _).eq]

private theorem siteTwirl_one {n : ℕ} (i : Fin n) : siteTwirl i 1 = (3 / 4 : ℂ) • 1 := by
  simpa [siteTwirl, pow_two] using site_casimir i

/-- Equation C.17, the zeroth power of the Casimir. -/
theorem spinTwirl_one (n : ℕ) : spinTwirl n 1 = (3 * n / 4 : ℂ) • 1 := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module

private theorem siteSpin_anticomm {n : ℕ} (i : Fin n) {a b : Fin 3} (hab : a ≠ b) :
    siteSpin a i * siteSpin b i = -(siteSpin b i * siteSpin a i) := by
  have h : b = a + 1 ∨ a = b + 1 := by
    fin_cases a <;> fin_cases b <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact (hab rfl).elim
  rcases h with rfl | rfl
  · rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic]
    module
  · rw [siteSpin_mul_anticyclic, siteSpin_mul_cyclic]
    module

private theorem siteTwirl_local {n : ℕ} (i : Fin n) (a : Fin 3) :
    siteTwirl i (siteSpin a i) = (-1 / 4 : ℂ) • siteSpin a i := by
  have h (b : Fin 3) : siteSpin b i * siteSpin a i * siteSpin b i =
      (if b = a then (1 / 4 : ℂ) else -1 / 4) • siteSpin a i := by
    have hb : siteSpin b i * siteSpin b i = (1 / 4 : ℂ) • 1 := by
      simpa only [sq] using siteSpin_sq b i
    by_cases hba : b = a
    · subst a
      rw [hb, Matrix.smul_mul, one_mul, if_pos rfl]
    · rw [siteSpin_anticomm i hba, neg_mul, mul_assoc, hb, Matrix.mul_smul, mul_one,
        if_neg hba]
      module
  change ∑ b : Fin 3, siteSpin b i * siteSpin a i * siteSpin b i = _
  simp_rw [h]
  rw [← Finset.sum_smul]
  congr 1
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [Fin.sum_univ_three, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]

private theorem siteTwirl_pull_left {n : ℕ} (i : Fin n) (x y : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) x) : siteTwirl i (x * y) = x * siteTwirl i y := by
  change ∑ a : Fin 3, siteSpin a i * (x * y) * siteSpin a i =
    x * ∑ a : Fin 3, siteSpin a i * y * siteSpin a i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc (siteSpin a i) x y, (h a).eq, mul_assoc x, mul_assoc x]

private theorem siteTwirl_pull_right {n : ℕ} (i : Fin n) (x y : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) y) : siteTwirl i (x * y) = siteTwirl i x * y := by
  change ∑ a : Fin 3, siteSpin a i * (x * y) * siteSpin a i =
    (∑ a : Fin 3, siteSpin a i * x * siteSpin a i) * y
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_assoc, (h a).eq]

/-- Sum of spins along an axis over all sites other than `i`. -/
private noncomputable def otherSpin {n : ℕ} (i : Fin n) (a : Fin 3) : BitObs[n] :=
  ∑ j ∈ Finset.univ.erase i, siteSpin a j

private noncomputable def otherCasimir {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, otherSpin i a ^ 2

private noncomputable def siteCoupling {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, otherSpin i a * siteSpin a i

private theorem site_other_commute {n : ℕ} (i : Fin n) (a b : Fin 3) :
    Commute (siteSpin a i) (otherSpin i b) :=
  Commute.sum_right _ _ _ fun _ hj ↦ siteSpin_commute_of_ne a b (Finset.ne_of_mem_erase hj).symm

private theorem site_otherCasimir_commute {n : ℕ} (i : Fin n) (a : Fin 3) :
    Commute (siteSpin a i) (otherCasimir i) :=
  Commute.sum_right _ _ _ fun b _ ↦ (site_other_commute i a b).pow_right 2

private theorem other_add_site {n : ℕ} (i : Fin n) (a : Fin 3) :
    otherSpin i a + siteSpin a i = collectiveSpin n a :=
  Finset.sum_erase_add _ _ (Finset.mem_univ _)

private theorem casimir_split {n : ℕ} (i : Fin n) :
    totalSpinSquared n = otherCasimir i + (3 / 4 : ℂ) • 1 + (2 : ℂ) • siteCoupling i := by
  have h (a : Fin 3) : collectiveSpin n a ^ 2 =
      otherSpin i a ^ 2 + siteSpin a i ^ 2 + (2 : ℂ) • (otherSpin i a * siteSpin a i) := by
    rw [← other_add_site i a, pow_two, add_mul, mul_add, mul_add, (site_other_commute i a a).eq]
    simp only [sq, two_smul]
    abel
  unfold totalSpinSquared
  simp_rw [h, Finset.sum_add_distrib, ← Finset.smul_sum, site_casimir i]
  rfl

private theorem sum_siteCoupling (n : ℕ) :
    ∑ i : Fin n, siteCoupling i = totalSpinSquared n - (3 * n / 4 : ℂ) • 1 := by
  have h (i : Fin n) (a : Fin 3) : otherSpin i a * siteSpin a i =
      collectiveSpin n a * siteSpin a i - (1 / 4 : ℂ) • 1 := by
    rw [← other_add_site i a, add_mul, ← sq, siteSpin_sq, add_sub_cancel_right]
  unfold siteCoupling
  rw [Finset.sum_comm]
  have hcoll (a : Fin 3) : ∑ j, siteSpin (n := n) a j = collectiveSpin n a := rfl
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hcoll, ← sq]
  change totalSpinSquared n - _ = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module

private theorem siteTwirl_coupling {n : ℕ} (i : Fin n) :
    siteTwirl i (siteCoupling i) = (-1 / 4 : ℂ) • siteCoupling i := by
  unfold siteCoupling
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [siteTwirl_pull_left i _ _ (fun b ↦ site_other_commute i b a), siteTwirl_local,
      Matrix.mul_smul]

private theorem siteTwirl_other {n : ℕ} (i : Fin n) (x : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) x) : siteTwirl i x = (3 / 4 : ℂ) • x := by
  calc
    _ = siteTwirl i (x * 1) := by rw [mul_one]
    _ = x * siteTwirl i 1 := siteTwirl_pull_left i _ _ h
    _ = _ := by rw [siteTwirl_one, Matrix.mul_smul, mul_one]

private theorem siteTwirl_casimir {n : ℕ} (i : Fin n) :
    siteTwirl i (totalSpinSquared n) =
      (3 / 4 : ℂ) • totalSpinSquared n - (2 : ℂ) • siteCoupling i := by
  rw [casimir_split i]
  simp only [map_add, map_smul, siteTwirl_other i (otherCasimir i) (site_otherCasimir_commute i),
    siteTwirl_one, siteTwirl_coupling]
  module

/-- Equation C.18 for the first power of the collective Casimir. -/
theorem spinTwirl_casimir (n : ℕ) :
    spinTwirl n (totalSpinSquared n) =
      (3 * n / 2 : ℂ) • 1 + (3 * n / 4 - 2 : ℂ) • totalSpinSquared n := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_casimir, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, sum_siteCoupling,
    ← Nat.cast_smul_eq_nsmul ℂ]
  module

private theorem otherSpin_commutator {n : ℕ} (i : Fin n) (a : Fin 3) :
    otherSpin i a * otherSpin i (a + 1) - otherSpin i (a + 1) * otherSpin i a =
      Complex.I • otherSpin i (a + 2) := by
  let s := Finset.univ.erase i
  have h (j k : Fin n) :
      siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j =
        if k = j then Complex.I • siteSpin (a + 2) j else 0 := by
    by_cases hkj : k = j
    · subst k
      rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, if_pos rfl]
      module
    · rw [if_neg hkj, sub_eq_zero]
      exact (siteSpin_commute_of_ne a (a + 1) (Ne.symm hkj)).eq
  calc
    _ = ∑ j ∈ s, ∑ k ∈ s,
        (siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j) := by
      simp only [otherSpin, s, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j k ↦ siteSpin (a + 1) k * siteSpin a j)]
      congr 1
      exact Finset.sum_comm
    _ = ∑ j ∈ s, Complex.I • siteSpin (a + 2) j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [h, Finset.sum_ite_eq', hj, ite_true]
    _ = _ := (Finset.smul_sum ..).symm

private theorem coupling_square {n : ℕ} (i : Fin n) :
    siteCoupling i ^ 2 = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • siteCoupling i := by
  let r := otherSpin i
  let s := fun a ↦ siteSpin a i
  let p := fun a b ↦ (r a * s a) * (r b * s b)
  have h (a b : Fin 3) : p a b = (r a * r b) * (s a * s b) := by
    change (r a * s a) * (r b * s b) = _
    rw [mul_assoc, ← mul_assoc (s a) (r b) _, (site_other_commute i a b).eq]
    simp only [mul_assoc]
    rfl
  have hdiag (a : Fin 3) : p a a = (1 / 4 : ℂ) • r a ^ 2 := by
    rw [h, ← sq, show s a * s a = (1 / 4 : ℂ) • 1 by simpa only [sq] using siteSpin_sq a i,
      Matrix.mul_smul, mul_one]
  have hcross (a : Fin 3) : p a (a + 1) + p (a + 1) a =
      (-1 / 2 : ℂ) • (r (a + 2) * s (a + 2)) := by
    rw [h, h]
    change (_ * _) * (siteSpin a i * siteSpin (a + 1) i) +
      (_ * _) * (siteSpin (a + 1) i * siteSpin a i) = _
    rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, Matrix.mul_smul, Matrix.mul_smul]
    calc
      _ = (Complex.I / 2) • ((r a * r (a + 1) - r (a + 1) * r a) * s (a + 2)) := by
        rw [sub_mul]
        dsimp only [s]
        module
      _ = _ := by
        change (Complex.I / 2) • ((otherSpin i a * otherSpin i (a + 1) -
          otherSpin i (a + 1) * otherSpin i a) * _) = _
        rw [otherSpin_commutator, Matrix.smul_mul, smul_smul]
        congr 1
        rw [div_mul_eq_mul_div, Complex.I_mul_I]
  have hsum : ∑ a, ∑ b, p a b =
      ∑ a, p a a + ∑ a, (p a (a + 1) + p (a + 1) a) := by
    simp only [Fin.sum_univ_three]
    change p 0 0 + p 0 1 + p 0 2 + (p 1 0 + p 1 1 + p 1 2) + (p 2 0 + p 2 1 + p 2 2) =
      p 0 0 + p 1 1 + p 2 2 + ((p 0 1 + p 1 0) + (p 1 2 + p 2 1) + (p 2 0 + p 0 2))
    abel
  have hcyc : ∑ a : Fin 3, r (a + 2) * s (a + 2) = siteCoupling i := by
    simp only [siteCoupling, Fin.sum_univ_three]
    change r 2 * s 2 + r 0 * s 0 + r 1 * s 1 = r 0 * s 0 + r 1 * s 1 + r 2 * s 2
    abel
  calc
    _ = ∑ a, ∑ b, p a b := by rw [siteCoupling, sq, Fintype.sum_mul_sum]
    _ = _ := by
      rw [hsum]
      simp_rw [hdiag, hcross, ← Finset.smul_sum, hcyc]
      change (1 / 4 : ℂ) • otherCasimir i + _ = _
      module

/-- The complementary Casimir commutes with one site, and obeys the quadratic
coupling relation for adding a spin one-half. -/
theorem exists_siteComplementCasimir {n : ℕ} (i : Fin n) :
    ∃ Q : BitObs[n], (∀ a, Commute (siteSpin a i) Q) ∧ Commute (totalSpinSquared n) Q ∧
      Q ^ 2 = (2 : ℂ) • (totalSpinSquared n * Q) + (1 / 2 : ℂ) • Q - totalSpinSquared n ^ 2 +
        (1 / 2 : ℂ) • totalSpinSquared n + (3 / 16 : ℂ) • 1 := by
  let K := siteCoupling i
  let Q := otherCasimir i
  have hk : K * K = (1 / 4 : ℂ) • Q - (1 / 2 : ℂ) • K := by
    simpa only [sq] using coupling_square i
  have hq : Q = (4 : ℂ) • (K * K) + (2 : ℂ) • K := by rw [hk]; module
  have hc : Commute K Q := by
    rw [hq]
    exact (((Commute.refl K).mul_right (Commute.refl K)).smul_right _).add_right
      ((Commute.refl K).smul_right _)
  refine ⟨Q, site_otherCasimir_commute i, ?_, ?_⟩
  · rw [casimir_split i]
    exact ((Commute.refl Q).add_left ((Commute.one_left _).smul_left _)).add_left (hc.smul_left _)
  · rw [casimir_split i]
    change Q ^ 2 = (2 : ℂ) • ((Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) * Q) +
      (1 / 2 : ℂ) • Q - (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) ^ 2 +
      (1 / 2 : ℂ) • (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) + (3 / 16 : ℂ) • 1
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hc.eq, hk]
    module

private theorem siteTwirl_casimir_sq {n : ℕ} (i : Fin n) :
    siteTwirl i (totalSpinSquared n ^ 2) = (3 / 4 : ℂ) • totalSpinSquared n ^ 2 -
      (2 : ℂ) • (totalSpinSquared n * siteCoupling i + siteCoupling i * totalSpinSquared n) +
      (2 : ℂ) • totalSpinSquared n - (3 / 2 : ℂ) • 1 - (6 : ℂ) • siteCoupling i := by
  let A := otherCasimir i + (3 / 4 : ℂ) • (1 : BitObs[n])
  let K := siteCoupling i
  have hc : totalSpinSquared n = A + (2 : ℂ) • K := casimir_split i
  have ha (a : Fin 3) : Commute (siteSpin a i) A :=
    (site_otherCasimir_commute i a).add_right ((Commute.one_right _).smul_right _)
  have hs : totalSpinSquared n ^ 2 = A ^ 2 + (2 : ℂ) • (A * K + K * A) + (4 : ℂ) • K ^ 2 := by
    rw [hc]
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module
  have hk : K ^ 2 = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • K := coupling_square i
  have hkk : K * K = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • K := by simpa only [sq] using hk
  rw [hs, hc]
  simp only [map_add, map_smul, siteTwirl_other i (A ^ 2) (fun a ↦ (ha a).pow_right 2),
    siteTwirl_pull_left i A K ha, siteTwirl_pull_right i K A ha, hk, map_sub,
    siteTwirl_other i (otherCasimir i) (site_otherCasimir_commute i)]
  simp only [K, siteTwirl_coupling] at *
  simp only [A, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hkk]
  module

/-- Equation C.19 for the square of the collective Casimir. -/
theorem spinTwirl_casimir_sq (n : ℕ) : spinTwirl n (totalSpinSquared n ^ 2) =
    (3 * n : ℂ) • 1 + (5 * n - 6 : ℂ) • totalSpinSquared n +
      (3 * n / 4 - 4 : ℂ) • totalSpinSquared n ^ 2 := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_casimir_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_siteCoupling,
    ← Nat.cast_smul_eq_nsmul ℂ, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, ← sq]
  module

theorem spinTwirl_eq (n : ℕ) : spinTwirl n = pauliTwirl n := by
  ext1 x
  simp [spinTwirl, siteTwirl, pauliTwirl, LinearMap.sum_apply, LinearMap.comp_apply, siteSpin,
    mul_assoc]

/-- **Proposition C.5** (p. 35). `T((S²_tot)^0) = (3/4) n·1`,
`T(S²_tot) = (3/2) n·1 + ((3/4) n − 2) S²_tot`,
`T((S²_tot)²) = 3n·1 + (5n − 6) S²_tot + ((3/4) n − 4)(S²_tot)²`. -/
theorem proposition_C_5 (n : ℕ) :
    pauliTwirl n 1 = ((3 / 4 : ℂ) * n) • (1 : Op n) ∧
    pauliTwirl n (S2tot n) =
      ((3 / 2 : ℂ) * n) • (1 : Op n) + ((3 / 4 : ℂ) * n - 2) • S2tot n ∧
    pauliTwirl n (S2tot n * S2tot n) =
      ((3 : ℂ) * n) • (1 : Op n) + ((5 : ℂ) * n - 6) • S2tot n +
        ((3 / 4 : ℂ) * n - 4) • (S2tot n * S2tot n) := by
  rw [← spinTwirl_eq, ← totalSpinSquared_eq, ← pow_two,
    spinTwirl_one, spinTwirl_casimir, spinTwirl_casimir_sq]
  have h₁ : 3 * (n : ℂ) / 4 = 3 / 4 * n := by ring
  have h₂ : 3 * (n : ℂ) / 2 = 3 / 2 * n := by ring
  simp only [h₁, h₂, and_self]

end DaviesPort.Twirl

end

open Matrix DaviesMFHeis MFHeisGibbs

theorem solution (n : ℕ) :
    pauliTwirl n 1 = ((3 / 4 : ℂ) * n) • (1 : Op n) ∧
    pauliTwirl n (S2tot n) =
      ((3 / 2 : ℂ) * n) • (1 : Op n) + ((3 / 4 : ℂ) * n - 2) • S2tot n ∧
    pauliTwirl n (S2tot n * S2tot n) =
      ((3 : ℂ) * n) • (1 : Op n) + ((5 : ℂ) * n - 6) • S2tot n +
        ((3 / 4 : ℂ) * n - 4) • (S2tot n * S2tot n) := DaviesPort.Twirl.proposition_C_5 n
