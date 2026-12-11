-- Prove2me | solution 1 for DaviesMFHeis.observation_3_16
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T21:39:09.061824+00:00
-- url     : https://prove2.me/submissions/da53ba19-de94-40ad-8cc8-dad0cede56dc

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Theorems.hex_f9.hex_61.Thm_DaviesMFHeis_observation_3_4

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

private theorem total_commutator (a b c : Fin 3)
    (h : pauli a * pauli b - pauli b * pauli a = (2 * Complex.I) • pauli c) :
    Stot n a * Stot n b - Stot n b * Stot n a = Complex.I • Stot n c := by
  have localRel (i j : Fin n) :
      pauliAt i a * pauliAt j b - pauliAt j b * pauliAt i a =
      if i = j then (2 * Complex.I) • pauliAt i c else 0 := by
    change siteOp i _ * siteOp j _ - siteOp j _ * siteOp i _ = _
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, siteOp_mul, siteOp_mul]
      ext x y
      have hxy := congrFun (congrFun h (x i)) (y i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
      simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp_all
    · rw [if_neg he, sub_eq_zero]
      exact (siteOp_commute he _ _).eq
  have hsum : (∑ i, pauliAt i a) * (∑ j, pauliAt j b) -
      (∑ j, pauliAt j b) * (∑ i, pauliAt i a) = (2 * Complex.I) • ∑ i : Fin n, pauliAt i c := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i ↦ pauliAt i a * pauliAt j b)]
    simp only [← Finset.sum_sub_distrib, localRel, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.smul_sum]
  simp only [Stot, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hsum, smul_smul]
  congr 1
  ring

/-- The three commutators of the physical half-Pauli total spins. -/
theorem Stot_commutators (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    X * Y - Y * X = Complex.I • Z ∧ Y * Z - Z * Y = Complex.I • X ∧
      Z * X - X * Z = Complex.I • Y := by
  dsimp only
  refine ⟨total_commutator _ _ _ ?_, total_commutator _ _ _ ?_, total_commutator _ _ _ ?_⟩
  all_goals ext x y; cases x <;> cases y <;>
    norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc] <;> ring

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


end DaviesMissionPort

end

section

/-! # The physical magnetization variance is one third of the Casimir expectation -/

namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis

private theorem casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel

/-- The total-spin Casimir commutes with every total spin component. -/
theorem casimir_commutes (n : ℕ) (a : Fin 3) : Commute (S2tot n) (Stot n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := Stot_commutators n
  rw [S2tot, Fin.sum_univ_three]
  simp only [← pow_two]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((Stot n 0) ^ 2)]
    exact casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((Stot n 2) ^ 2), ← add_assoc]
    exact casimir_commutes_first _ _ _ hzx hyz


end DaviesPort

end

namespace HeisenbergPort
open Matrix
variable {d : Type} [Fintype d] [DecidableEq d]
theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl
end HeisenbergPort

section

/-! # The local Davies generator commutes with infinitesimal collective rotations -/

namespace DaviesMissionPort.Infinitesimal
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}

private theorem deriv_mul {d : Type} [Fintype d] [DecidableEq d] (S X Y : Matrix d d ℂ) :
    adL S (X*Y) = adL S X * Y + X * adL S Y := by
  change S * (X * Y) - (X * Y) * S = (S * X - X * S) * Y + X * (S * Y - Y * S)
  noncomm_ring

private theorem deriv_star {d : Type} [Fintype d] [DecidableEq d] {S : Matrix d d ℂ}
    (hS : S.IsHermitian) (X : Matrix d d ℂ) : adL S Xᴴ = -(adL S X)ᴴ := by
  change S * Xᴴ - Xᴴ * S = -(S * X - X * S)ᴴ
  simp only [conjTranspose_sub,conjTranspose_mul,hS.eq,neg_sub]

private theorem triple {d : Type} [Fintype d] [DecidableEq d] {S : Matrix d d ℂ}
    (hS : S.IsHermitian) (A B C X : Matrix d d ℂ)
    (hA : adL S A = 0) (hB : adL S B = Complex.I • C) (hC : adL S C = (-Complex.I) • B) :
    adL S (Aᴴ*X*A + Bᴴ*X*B + Cᴴ*X*C) =
      Aᴴ*adL S X*A + Bᴴ*adL S X*B + Cᴴ*adL S X*C := by
  have ha : adL S Aᴴ = 0 := by rw [deriv_star hS,hA]; simp
  have hb : adL S Bᴴ = Complex.I • Cᴴ := by rw [deriv_star hS,hB,conjTranspose_smul]; simp
  have hc : adL S Cᴴ = (-Complex.I) • Bᴴ := by rw [deriv_star hS,hC,conjTranspose_smul]; simp
  simp only [map_add, deriv_mul, ha,hb,hc,hA,hB,hC, zero_mul,mul_zero,zero_add,add_zero,
    Matrix.smul_mul, Matrix.mul_smul, add_mul, neg_smul, neg_mul, mul_neg]
  abel

private theorem local_axis (i : Fin n) (a b c : Fin 3) (z : ℂ)
    (h : pauli a * pauli b - pauli b * pauli a = (2 * z) • pauli c) :
    adL (Stot n a) (spinAt i b) = z • spinAt i c := by
  have hsame : pauliAt i a * pauliAt i b - pauliAt i b * pauliAt i a =
      (2 * z) • pauliAt i c := by
    change siteOp i _ * siteOp i _ - siteOp i _ * siteOp i _ = _
    rw [DaviesPort.siteOp_mul, DaviesPort.siteOp_mul]
    ext x y
    have hxy := congrFun (congrFun h (x i)) (y i)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
    simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp_all
  have hsum : ∑ j, (pauliAt j a * pauliAt i b - pauliAt i b * pauliAt j a) =
      (2 * z) • pauliAt i c := by
    rw [Finset.sum_eq_single i]
    · exact hsame
    · intro j _ hji
      exact sub_eq_zero.mpr (DaviesPort.siteOp_commute hji _ _).eq
    · simp
  change Stot n a * spinAt i b - spinAt i b * Stot n a = _
  simp only [spinAt_eq_half, Stot, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← smul_sub, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, hsum, smul_smul]
  congr 1
  ring

private theorem filter_deriv {d : Type} [Fintype d] [DecidableEq d] {H S : Matrix d d ℂ}
    (hH : H.IsHermitian) (hc : Commute H S) (J : Matrix d d ℂ) (ω : ℝ) :
    adL S (bohrComp hH J ω) = bohrComp hH (adL S J) ω := by
  have hp (r : ℝ) : adL S (specProj hH r) = 0 := by
    change S * specProj hH r - specProj hH r * S = 0
    rw [sub_eq_zero, HeisenbergPort.specProj_cfc]
    exact (hc.cfc_real _).symm.eq
  unfold bohrComp
  simp only [map_sum]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  split_ifs <;> simp only [map_zero,deriv_mul,hp,zero_mul,mul_zero,zero_add,add_zero]

private theorem filter_smul {d : Type} [Fintype d] [DecidableEq d] {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) (z : ℂ) :
    bohrComp hH (z • J) ω = z • bohrComp hH J ω := by
  simp only [bohrComp, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  split_ifs <;> simp

private theorem gain_axis (i : Fin n) (a : Fin 3) (ω : ℝ) (X : Op n) :
    let B := fun j ↦ bohrComp (Hn_isHermitian n) (spinAt i j) ω
    adL (Stot n a) (∑ j, (B j)ᴴ * X * B j) = ∑ j, (B j)ᴴ * adL (Stot n a) X * B j := by
  intro B
  let b := a+1
  let c := a+2
  have hrot (q r : Fin 3) (z : ℂ) (h : pauli a * pauli q - pauli q * pauli a = (2*z) • pauli r) :
      adL (Stot n a) (B q) = z • B r := by
    have hh : Commute (Hn n) (Stot n a) := (DaviesPort.casimir_commutes n a).smul_left _
    calc
      _ = bohrComp (Hn_isHermitian n) (adL (Stot n a) (spinAt i q)) ω :=
        filter_deriv (Hn_isHermitian n) hh _ _
      _ = bohrComp (Hn_isHermitian n) (z • spinAt i r) ω := by rw [local_axis i a q r z h]
      _ = _ := filter_smul (Hn_isHermitian n) _ _ _
  have hA : adL (Stot n a) (B a) = 0 := by simpa using hrot a a 0 (by simp)
  have hB : adL (Stot n a) (B b) = Complex.I • B c := by
    apply hrot
    dsimp [b,c]
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    have h12 : (1 : Fin 3) + 2 = 0 := by decide
    have h21 : (2 : Fin 3) + 1 = 0 := by decide
    have h22 : (2 : Fin 3) + 2 = 1 := by decide
    fin_cases a <;> change (pauli _ * pauli _ - _ = (2 * _) • pauli _)
    all_goals
      simp only [zero_add,h11,h12,h21,h22,Fin.reduceFinMk]
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool,
        Complex.I_mul_I, mul_assoc] <;> ring
  have hC : adL (Stot n a) (B c) = (-Complex.I) • B b := by
    apply hrot
    dsimp [b,c]
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    have h12 : (1 : Fin 3) + 2 = 0 := by decide
    have h21 : (2 : Fin 3) + 1 = 0 := by decide
    have h22 : (2 : Fin 3) + 2 = 1 := by decide
    fin_cases a <;> change (pauli _ * pauli _ - _ = (2 * _) • pauli _)
    all_goals
      simp only [zero_add,h11,h12,h21,h22,Fin.reduceFinMk]
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool,
        Complex.I_mul_I, mul_assoc] <;> ring
  have h := triple (Stot_isHermitian n a) (B a) (B b) (B c) X hA hB hC
  have hs (Y : Op n) : ∑ j, (B j)ᴴ * Y * B j = (B a)ᴴ*Y*B a + (B b)ᴴ*Y*B b + (B c)ᴴ*Y*B c := by
    let f := fun j ↦ (B j)ᴴ * Y * B j
    change ∑ j, f j = _
    rw [← Equiv.sum_comp (Equiv.addLeft a) f, Fin.sum_univ_three]
    change f (a + 0) + f (a + 1) + f (a + 2) = f a + f b + f c
    rw [add_zero]
  simpa only [hs] using h

private theorem dissipators_eq {d J : Type} [Fintype d] [DecidableEq d] [Fintype J] (A : J → Matrix d d ℂ) (X : Matrix d d ℂ) :
    (∑ j, dissipator (A j)) X = jumpTwirl A X -
      (1 / 2 : ℂ) • (jumpTwirl A 1 * X + X * jumpTwirl A 1) := by
  simp only [LinearMap.sum_apply, dissipator, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.add_apply,
    jumpTwirl, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_one, mul_assoc]


/-- On the exact public generator all three collective commutator operators
commute with the dissipative dynamics, by rotation of each filtered jump triple. -/
theorem Lloc_adL (n : ℕ) (β : ℝ) (a : Fin 3) (X : Op n) :
    adL (Stot n a) (Lloc β n X) = Lloc β n (adL (Stot n a) X) := by
  let S := Stot n a
  let B (ω : ℝ) (k : Fin n × Fin 3) := bohrComp (Hn_isHermitian n) (spinAt k.1 k.2) ω
  have hg (ω : ℝ) (Y : Op n) : adL S (jumpTwirl (B ω) Y) = jumpTwirl (B ω) (adL S Y) := by
    simp only [jumpTwirl, Fintype.sum_prod_type, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa only [map_sum] using gain_axis i a ω Y
  have hl (ω : ℝ) : adL S (jumpTwirl (B ω) 1) = 0 := by
    rw [hg, show adL S 1 = 0 by change S * 1 - 1 * S = 0; simp]
    simp [jumpTwirl]
  have freq (ω : ℝ) : adL S ((∑ j, dissipator (B ω j)) X) = (∑ j, dissipator (B ω j)) (adL S X) := by
    rw [dissipators_eq, dissipators_eq, map_sub, map_smul, map_add, deriv_mul, deriv_mul, hg, hl]
    simp
  unfold Lloc daviesGen
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [LinearMap.smul_apply, map_smul]
  congr 1
  exact freq ω


end DaviesMissionPort.Infinitesimal

end

section

/-! # The Davies generator preserves the magnetic component -/

namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis

/-- Observation 3.16 holds for every integer magnetic label, including labels
whose joint eigenspace is zero. -/
theorem observation_3_16 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) (ℓ : ℕ) (q : ℤ) :
    ∀ X ∈ Asec2 n ℓ q, Lloc β n X ∈ Asec2 n ℓ q := by
  intro X hX
  refine ⟨(DaviesMFHeis.observation_3_4 β hβ n hn).1 ℓ X hX.1, ?_⟩
  have hm : adL (Stot n 2) X = (q : ℂ) • X := sub_eq_zero.mp (LinearMap.mem_ker.mp hX.2)
  apply LinearMap.mem_ker.mpr
  change adL (Stot n 2) (Lloc β n X) - (q : ℂ) • Lloc β n X = 0
  rw [Infinitesimal.Lloc_adL, hm, map_smul, sub_self]

end DaviesMissionPort

end

open Matrix MFHeisGibbs DaviesMFHeis

theorem solution (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) (ℓ : ℕ) (q : ℤ) :
    ∀ X ∈ Asec2 n ℓ q, Lloc β n X ∈ Asec2 n ℓ q := DaviesMissionPort.observation_3_16 β hβ n hn ℓ q
