-- Prove2me | solution 1 for MFInterchange.lemma_G_4
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:47:42.66062+00:00
-- url     : https://prove2.me/submissions/2128fdce-eb91-441b-943e-6f24c9865e01

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_7d.hex_8c.Thm_MFInterchange_proposition_2_2

/-
Lemma G.4 (MFInterchange): Bohr bandwidth and modular norm of single-site jumps.

Strategy: split `H = H_rest + H_site`, where `H_site = -(1/n) Σ_{pairs containing i} T_jk`
(norm ≤ (n-1)/n ≤ 1) and `H_rest` (pairs avoiding `i`) commutes with every single-site
operator at `i` and with `H_site` (since `H` commutes with all permutations).
* Bohr: on the commutant of `H_rest`, `ad_H = ad_{H_site}`, so
  `P_{E'} (ad_H^k X) P_E = (E'-E)^k P_{E'} X P_E` has norm ≤ 2^k ‖X‖; hence the block
  vanishes when `|E'-E| > 2`, and `d + 1 ≥ 3 > 2`.
* Modular norm: `e^{aH} X e^{-aH} = e^{a H_site} X e^{-a H_site}`, of norm ≤ e^{2|a|}‖X‖,
  and with `a = β/4` this is ≤ e^{β/2}‖X‖ ≤ e^{β(d+1)/4}‖X‖; ‖J‖ ≤ ‖λ_α‖ ≤ 2d².
-/

open Matrix Filter Topology

namespace G4Aux
open MFInterchange
open scoped Matrix.Norms.L2Operator

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

theorem norm_pow_le' (X : Matrix ι ι ℂ) (k : ℕ) : ‖X ^ k‖ ≤ ‖X‖ ^ k := by
  induction k with
  | zero => simpa using norm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem norm_exp_le (X : Matrix ι ι ℂ) : ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X)).trans ?_
  refine Summable.tsum_le_tsum (fun k => ?_) (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X)
    (Real.summable_pow_div_factorial ‖X‖)
  rw [norm_smul, div_eq_inv_mul]
  have h1 : ‖((k.factorial : ℂ)⁻¹)‖ = ((k.factorial : ℝ))⁻¹ := by
    rw [norm_inv]; simp
  rw [h1]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' X k) (by positivity)



theorem specProj_norm_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) :
    ‖MFHeisGibbs.specProj hH E‖ ≤ 1 := by
  unfold MFHeisGibbs.specProj
  have hU : (hH.eigenvectorUnitary : Matrix ι ι ℂ) ∈ unitary (Matrix ι ι ℂ) :=
    hH.eigenvectorUnitary.property
  have hU' : (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ ∈ unitary (Matrix ι ι ℂ) :=
    Unitary.star_mem hU
  rw [CStarRing.norm_mul_mem_unitary _ hU', CStarRing.norm_mem_unitary_mul _ hU,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  split_ifs <;> simp

theorem ham_mul_specProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) :
    H * MFHeisGibbs.specProj hH E = (E : ℂ) • MFHeisGibbs.specProj hH E := by
  unfold MFHeisGibbs.specProj
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hu : Uᴴ * U = 1 := hH.eigenvectorUnitary.property.1
  have hh : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := hH.spectral_theorem
  have hd : diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
      diagonal (fun k => if hH.eigenvalues k = E then (1 : ℂ) else 0) =
      (E : ℂ) • diagonal (fun k => if hH.eigenvalues k = E then (1 : ℂ) else 0) := by
    rw [diagonal_mul_diagonal, ← diagonal_smul]
    congr 1; funext k
    by_cases h : hH.eigenvalues k = E <;> simp [h]
  calc H * (U * diagonal (fun k => if hH.eigenvalues k = E then (1 : ℂ) else 0) * Uᴴ)
      = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ *
        (U * diagonal (fun k => if hH.eigenvalues k = E then (1 : ℂ) else 0) * Uᴴ) :=
        congrArg (· * (U * diagonal (fun k => if hH.eigenvalues k = E then (1 : ℂ) else 0) * Uᴴ)) hh
    _ = U * (diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) *
        diagonal (fun k => if hH.eigenvalues k = E then (1 : ℂ) else 0)) * Uᴴ := by
        simp only [mul_assoc]
    _ = _ := by rw [hu, mul_one, hd, Matrix.mul_smul, Matrix.smul_mul]

theorem specProj_mul_ham {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E * H = (E : ℂ) • MFHeisGibbs.specProj hH E := by
  have hsp : (MFHeisGibbs.specProj hH E)ᴴ = MFHeisGibbs.specProj hH E := by
    have hr : star (fun k ↦ if hH.eigenvalues k = E then (1 : ℂ) else 0) =
        (fun k ↦ if hH.eigenvalues k = E then (1 : ℂ) else 0) := by
      funext k
      by_cases h : hH.eigenvalues k = E <;> simp [Pi.star_apply, h]
    simp [MFHeisGibbs.specProj, Matrix.conjTranspose_mul, Matrix.mul_assoc, hr]
  have h := congrArg Matrix.conjTranspose (ham_mul_specProj hH E)
  rw [conjTranspose_mul, hsp, hH.eq, conjTranspose_smul, hsp] at h
  simpa using h

/-- Bohr selection: if `H = Ha + Hb` with `[Ha,Hb]=0`, `[Ha,X]=0`, `‖Hb‖ ≤ 1`, then the
spectral blocks of `X` between energies more than `2` apart vanish. -/
theorem block_zero {H Ha Hb X P P' : Matrix ι ι ℂ} {E E' : ℝ}
    (hsplit : H = Ha + Hb) (hab : Commute Ha Hb) (haX : Commute Ha X) (hb : ‖Hb‖ ≤ 1)
    (hP : H * P = (E : ℂ) • P) (hP' : P' * H = (E' : ℂ) • P') (nP : ‖P‖ ≤ 1) (nP' : ‖P'‖ ≤ 1)
    (hgap : 2 < |E' - E|) : P' * X * P = 0 := by
  let ad : Matrix ι ι ℂ → Matrix ι ι ℂ := fun M => Hb * M - M * Hb
  have hcomm : ∀ k, Commute Ha (ad^[k] X) := by
    intro k
    induction k with
    | zero => simpa using haX
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hab.mul_right ih).sub_right (ih.mul_right hab)
  have hstep : ∀ M, Commute Ha M → P' * ad M * P = ((E' : ℂ) - E) • (P' * M * P) := by
    intro M hM
    have e1 : P' * (H * M - M * H) * P = ((E' : ℂ) - E) • (P' * M * P) := by
      have : P' * (H * M - M * H) * P = (P' * H) * M * P - P' * M * (H * P) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, mul_assoc]
      rw [this, hP, hP']
      simp [sub_smul, mul_assoc]
    rw [← e1]
    congr 2
    simp only [ad, hsplit, Matrix.add_mul, Matrix.mul_add, hM.eq]
    abel
  have hk : ∀ k : ℕ, P' * (ad^[k] X) * P = ((E' : ℂ) - E) ^ k • (P' * X * P) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hstep _ (hcomm k), ih, smul_smul, pow_succ, mul_comm]
  have hnorm : ∀ k : ℕ, ‖ad^[k] X‖ ≤ 2 ^ k * ‖X‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc ‖Hb * ad^[k] X - ad^[k] X * Hb‖ ≤ ‖Hb * ad^[k] X‖ + ‖ad^[k] X * Hb‖ := norm_sub_le _ _
        _ ≤ ‖Hb‖ * ‖ad^[k] X‖ + ‖ad^[k] X‖ * ‖Hb‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ 1 * ‖ad^[k] X‖ + ‖ad^[k] X‖ * 1 := by gcongr
        _ ≤ 2 ^ (k + 1) * ‖X‖ := by rw [pow_succ]; nlinarith [norm_nonneg (ad^[k] X)]
  by_contra hne
  have hpos : 0 < ‖P' * X * P‖ := norm_pos_iff.mpr hne
  have hb' : ∀ k : ℕ, (|E' - E| / 2) ^ k ≤ ‖X‖ / ‖P' * X * P‖ := by
    intro k
    rw [le_div_iff₀ hpos, div_pow]
    have h1 : ‖P' * (ad^[k] X) * P‖ ≤ ‖ad^[k] X‖ := by
      calc ‖P' * (ad^[k] X) * P‖ ≤ ‖P'‖ * ‖ad^[k] X‖ * ‖P‖ := by
            refine (norm_mul_le _ _).trans ?_
            exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ 1 * ‖ad^[k] X‖ * 1 := by gcongr
        _ = _ := by ring
    rw [hk, norm_smul, norm_pow] at h1
    have h2 : ‖((E' : ℂ) - E)‖ = |E' - E| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [h2] at h1
    have h3 := h1.trans (hnorm k)
    have h4 : (0 : ℝ) < 2 ^ k := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ h4]
    linarith
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (‖X‖ / ‖P' * X * P‖)
    (show 1 < |E' - E| / 2 by linarith)
  exact absurd (hb' k) (not_le.mpr hk')




theorem conj_norm_le {H Ha Hb X : Matrix ι ι ℂ}
    (hsplit : H = Ha + Hb) (hab : Commute Ha Hb) (haX : Commute Ha X) (hb : ‖Hb‖ ≤ 1)
    (a b : ℂ) (h0 : a + b = 0) :
    ‖NormedSpace.exp (a • H) * X * NormedSpace.exp (b • H)‖ ≤ Real.exp (‖a‖ + ‖b‖) * ‖X‖ := by
  have e1 : NormedSpace.exp (a • H) = NormedSpace.exp (a • Hb) * NormedSpace.exp (a • Ha) := by
    rw [← Matrix.exp_add_of_commute _ _ ((hab.smul_left a).smul_right a).symm, hsplit, smul_add,
      add_comm]
  have e2 : NormedSpace.exp (b • H) = NormedSpace.exp (b • Ha) * NormedSpace.exp (b • Hb) := by
    rw [← Matrix.exp_add_of_commute _ _ ((hab.smul_left b).smul_right b), hsplit, smul_add]
  have e3 : NormedSpace.exp (a • Ha) * X * NormedSpace.exp (b • Ha) = X := by
    rw [((haX.smul_left a).exp_left).eq, mul_assoc,
      ← Matrix.exp_add_of_commute _ _ ((Commute.refl Ha).smul_left a |>.smul_right b), ← add_smul,
      h0, zero_smul, NormedSpace.exp_zero, mul_one]
  have e4 : NormedSpace.exp (a • H) * X * NormedSpace.exp (b • H) =
      NormedSpace.exp (a • Hb) * (NormedSpace.exp (a • Ha) * X * NormedSpace.exp (b • Ha)) *
        NormedSpace.exp (b • Hb) := by
    rw [e1, e2]; simp only [mul_assoc]
  rw [e4, e3]
  have n1 : ‖NormedSpace.exp (a • Hb)‖ ≤ Real.exp ‖a‖ := by
    refine (norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul]; nlinarith [norm_nonneg a]
  have n2 : ‖NormedSpace.exp (b • Hb)‖ ≤ Real.exp ‖b‖ := by
    refine (norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul]; nlinarith [norm_nonneg b]
  calc ‖NormedSpace.exp (a • Hb) * X * NormedSpace.exp (b • Hb)‖
      ≤ ‖NormedSpace.exp (a • Hb)‖ * ‖X‖ * ‖NormedSpace.exp (b • Hb)‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ Real.exp ‖a‖ * ‖X‖ * Real.exp ‖b‖ := by gcongr
    _ = Real.exp (‖a‖ + ‖b‖) * ‖X‖ := by rw [Real.exp_add]; ring

open scoped ComplexOrder in
theorem partition_pos [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < (Matrix.trace (NormedSpace.exp ((-(β : ℂ)) • H))).re := by
  set c : ℂ := ((-(β / 2) : ℝ) : ℂ)
  set M := NormedSpace.exp (c • H)
  have hsplit : (-(β : ℂ)) • H = c • H + c • H := by
    rw [← add_smul]; congr 1; simp [c]; ring
  have hM : NormedSpace.exp ((-(β : ℂ)) • H) = Mᴴ * M := by
    have hh : (c • H).IsHermitian := by
      simp [Matrix.IsHermitian, conjTranspose_smul, hH.eq, c]
    rw [hsplit, Matrix.exp_add_of_commute _ _ (Commute.refl _), (hh.exp).eq]
  have hne : M ≠ 0 := by
    intro h0
    have : M * NormedSpace.exp (-(c • H)) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (c • H)).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have h1 : 0 ≤ (Mᴴ * M).trace := (posSemidef_conjTranspose_mul_self M).trace_nonneg
  have h2 : (Mᴴ * M).trace ≠ 0 := fun h => hne (trace_conjTranspose_mul_self_eq_zero_iff.mp h)
  rw [hM]
  have h3 := (Complex.le_def.mp h1)
  rcases lt_or_eq_of_le h3.1 with h | h
  · simpa using h
  · exfalso; apply h2
    apply Complex.ext
    · simp [← h]
    · simp [← h3.2]


theorem modNorm_le [Nonempty ι] {H Ha Hb X : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hsplit : H = Ha + Hb) (hab : Commute Ha Hb) (haX : Commute Ha X) (hb : ‖Hb‖ ≤ 1) (β : ℝ) :
    MFInterchange.modNorm β H X ≤ Real.exp (|β| / 2) * ‖X‖ := by
  have hZ := partition_pos hH β
  set Z := (Matrix.trace (NormedSpace.exp ((-(β : ℂ)) • H))).re
  have hprod : Z ^ (-(-1 / 4 : ℝ)) * Z ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hZ]; norm_num
  have hprod' : Z ^ (-(1 / 4 : ℝ)) * Z ^ (-(-1 / 4 : ℝ)) = 1 := by
    rw [mul_comm, hprod]
  have key : ∀ s t : ℝ, Z ^ (-s) * Z ^ (-t) = 1 → s + t = 0 → |s| = 1 / 4 → |t| = 1 / 4 →
      ‖SysBathGibbs.gibbsPow β H s * X * SysBathGibbs.gibbsPow β H t‖ ≤
        Real.exp (|β| / 2) * ‖X‖ := by
    intro s t hst h0 hs ht
    unfold SysBathGibbs.gibbsPow
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul]
    rw [mul_comm (Z ^ (-t)), hst, Complex.ofReal_one, one_smul]
    refine (conj_norm_le hsplit hab haX hb _ _ ?_).trans_eq ?_
    · rw [← neg_add, ← Complex.ofReal_add, ← add_mul, h0, zero_mul, Complex.ofReal_zero, neg_zero]
    · congr 2
      simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, hs, ht]
      ring
  unfold MFInterchange.modNorm DaviesMFHeis.opNorm
  rw [← Matrix.cstar_norm_def, ← Matrix.cstar_norm_def]
  refine max_le (key _ _ hprod (by norm_num) (by norm_num) (by norm_num))
    (key _ _ hprod' (by norm_num) (by norm_num) (by norm_num))

end Generic

section Model
variable {d n : ℕ}


theorem perm_left (π : Equiv.Perm (Fin n)) (X : Op d n) (x y : Fin n → Fin d) :
    (P d π * X) x y = X (x ∘ π) y := by
  classical
  have key (w : Fin n → Fin d) : x = w ∘ π.symm ↔ w = x ∘ π := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, key,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem perm_right (π : Equiv.Perm (Fin n)) (X : Op d n) (x y : Fin n → Fin d) :
    (X * P d π) x y = X x (y ∘ π.symm) := by
  classical
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem perm_unitary (π : Equiv.Perm (Fin n)) : P d π ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change P d π * (P d π)ᴴ = 1
  ext x y
  have h (z : Fin n → Fin d) : (z ∘ π) ∘ π.symm = z := by ext; simp
  rw [perm_left, Matrix.conjTranspose_apply]
  by_cases he : x = y <;> simp [P, QAlgorithms.Schur.tensorPermutation, h, Matrix.one_apply, he, eq_comm]


theorem swapOp_norm_le (i j : Fin n) : ‖swapOp d i j‖ ≤ 1 := by
  have h := CStarRing.norm_mem_unitary_mul (1 : Op d n) (perm_unitary (d := d) (Equiv.swap i j))
  rw [mul_one] at h
  exact h.le.trans norm_one_le |>.trans_eq' rfl

theorem swap_site_comm (i j k : Fin n) (hj : j ≠ i) (hk : k ≠ i) (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute (swapOp d j k) (siteOp i A) := by
  ext x y
  change (P d (Equiv.swap j k) * siteOp i A) x y = (siteOp i A * P d (Equiv.swap j k)) x y
  rw [perm_left, perm_right]
  have hs : Equiv.swap j k i = i := Equiv.swap_apply_of_ne_of_ne hj.symm hk.symm
  simp only [siteOp, Matrix.of_apply, Function.comp_apply, Equiv.symm_swap, hs]
  congr 1
  apply propext
  constructor
  · intro h l hl
    have hl' : Equiv.swap j k l ≠ i := fun e => hl (by rw [← Equiv.swap_apply_self j k l, e, hs])
    have := h _ hl'
    simpa using this
  · intro h l hl
    have hl' : Equiv.swap j k l ≠ i := fun e => hl (by rw [← Equiv.swap_apply_self j k l, e, hs])
    have := h _ hl'
    simpa using this.symm |>.symm



theorem siteOp_mul (i : Fin n) (A B : Matrix (Fin d) (Fin d) ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  classical
  ext x y
  simp only [Matrix.mul_apply, siteOp, Matrix.of_apply]
  by_cases hxy : ∀ j, j ≠ i → x j = y j
  · rw [if_pos hxy]
    have himg : ∀ z ∉ Finset.univ.image (fun c => Function.update x i c),
        (if ∀ j, j ≠ i → x j = z j then A (x i) (z i) else 0) *
          (if ∀ j, j ≠ i → z j = y j then B (z i) (y i) else 0) = 0 := by
      intro z hz
      have : ¬ ∀ j, j ≠ i → x j = z j := by
        intro h
        apply hz
        refine Finset.mem_image.mpr ⟨z i, Finset.mem_univ _, ?_⟩
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj]; exact h j hj
      rw [if_neg this, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => himg z hz),
      Finset.sum_image (fun a _ b _ h => Function.update_injective x i h)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 : ∀ j, j ≠ i → x j = Function.update x i c j := fun j hj => by
      rw [Function.update_of_ne hj]
    have h2 : ∀ j, j ≠ i → Function.update x i c j = y j := fun j hj => by
      rw [Function.update_of_ne hj]; exact hxy j hj
    rw [if_pos h1, if_pos h2, Function.update_self]
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ j, j ≠ i → x j = z j
    · have h2 : ¬ ∀ j, j ≠ i → z j = y j := fun h2 => hxy fun j hj => (h1 j hj).trans (h2 j hj)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem siteOp_one (i : Fin n) : siteOp i (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [siteOp, Matrix.one_apply]
  · by_cases ho : ∀ j, j ≠ i → x j = y j
    · have hi : x i ≠ y i := fun e ↦ h (funext fun j ↦ by
        by_cases hj : j = i
        · simpa [hj] using e
        · exact ho j hj)
      simp [siteOp, Matrix.one_apply, h, hi]
    · simp [siteOp, Matrix.one_apply, h, ho]

theorem siteOp_add (i : Fin n) (A B : Matrix (Fin d) (Fin d) ℂ) :
    siteOp i (A + B) = siteOp i A + siteOp i B := by
  ext x y; simp only [siteOp, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem siteOp_smul (i : Fin n) (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    siteOp i (c • A) = c • siteOp i A := by
  ext x y; simp only [siteOp, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

theorem siteOp_zero (i : Fin n) : siteOp i (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  ext x y; simp [siteOp]

theorem siteOp_conjTranspose (i : Fin n) (A : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp i A)ᴴ = siteOp i Aᴴ := by
  ext x y
  simp only [siteOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  have : (∀ j, j ≠ i → y j = x j) ↔ (∀ j, j ≠ i → x j = y j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j, j ≠ i → x j = y j
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h, star_zero]

noncomputable def siteHom (i : Fin n) : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] Op d n where
  toFun := siteOp i
  map_one' := siteOp_one i
  map_mul' A B := (siteOp_mul i A B).symm
  map_zero' := siteOp_zero i
  map_add' := siteOp_add i
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [siteOp_smul, siteOp_one]
  map_star' A := (siteOp_conjTranspose i A).symm

theorem siteOp_norm_le (i : Fin n) (A : Matrix (Fin d) (Fin d) ℂ) : ‖siteOp i A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (siteHom i) A

theorem single_norm_le (a b : Fin d) : ‖(Matrix.single a b (1 : ℂ))‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.single a b (1 : ℂ))
  have e : (Matrix.single a b (1 : ℂ))ᴴ * Matrix.single a b 1 = diagonal (Pi.single b 1) := by
    rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
    ext x y
    simp only [Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply]
    by_cases hx : x = b <;> by_cases hy : y = b <;> simp_all [eq_comm]
  rw [e, Matrix.l2_opNorm_diagonal] at h
  have h1 : ‖(Pi.single b (1 : ℂ) : Fin d → ℂ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
    by_cases hk : k = b
    · subst hk; simp
    · simp [hk]
  nlinarith [norm_nonneg (Matrix.single a b (1 : ℂ))]

theorem gm_entry_le (G : GellMann d) (α : Fin (d ^ 2 - 1)) (a b : Fin d) :
    ‖G.gm α a b‖ ≤ 2 := by
  have htr := G.orth α α
  rw [if_pos rfl] at htr
  have e : (G.gm α * G.gm α).trace = ∑ j, ∑ k, ((‖G.gm α k j‖ ^ 2 : ℝ) : ℂ) := by
    have hm : G.gm α * G.gm α = (G.gm α)ᴴ * G.gm α := by rw [(G.herm α).eq]
    rw [hm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    show (starRingEnd ℂ) _ * _ = _
    rw [Complex.conj_mul']
    push_cast; rfl
  rw [e] at htr
  have hre := congrArg Complex.re htr
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  have h1 : ‖G.gm α a b‖ ^ 2 ≤ ∑ j, ∑ k, ‖G.gm α k j‖ ^ 2 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ k, ‖G.gm α k j‖ ^ 2)
      (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ b))
    exact Finset.single_le_sum (f := fun k => ‖G.gm α k b‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ a)
  rw [hre] at h1
  norm_num at h1
  nlinarith [norm_nonneg (G.gm α a b)]

theorem gm_norm_le (G : GellMann d) (α : Fin (d ^ 2 - 1)) : ‖G.gm α‖ ≤ 2 * (d : ℝ) ^ 2 := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single (G.gm α)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖∑ b, Matrix.single a b (G.gm α a b)‖ ≤ ∑ a : Fin d, ∑ b : Fin d, (2 : ℝ) := by
        refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun b _ => ?_
        rw [show Matrix.single a b (G.gm α a b) = G.gm α a b • Matrix.single a b (1 : ℂ) by
          rw [Matrix.smul_single, smul_eq_mul, mul_one], norm_smul]
        nlinarith [gm_entry_le G α a b, single_norm_le a b, norm_nonneg (G.gm α a b),
          norm_nonneg (Matrix.single a b (1 : ℂ))]
    _ = 2 * (d : ℝ) ^ 2 := by simp; ring



/-- The part of `H` involving the site `i`. -/
noncomputable def Hsite (d : ℕ) {n : ℕ} (i : Fin n) : Op d n :=
  (-((n : ℂ)⁻¹)) • ∑ j : Fin n, ∑ k : Fin n, if j < k ∧ (j = i ∨ k = i) then swapOp d j k else 0

/-- The part of `H` not involving the site `i`. -/
noncomputable def Hrest (d : ℕ) {n : ℕ} (i : Fin n) : Op d n :=
  (-((n : ℂ)⁻¹)) • ∑ j : Fin n, ∑ k : Fin n, if j < k ∧ ¬ (j = i ∨ k = i) then swapOp d j k else 0

theorem ham_split (i : Fin n) : Ham d n = Hrest d i + Hsite d i := by
  unfold Ham Hrest Hsite
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : j < k <;> by_cases h2 : (j = i ∨ k = i) <;> simp [h1, h2]

theorem hrest_comm_site (i : Fin n) (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute (Hrest d i) (siteOp i A) := by
  unfold Hrest
  refine Commute.smul_left (Commute.sum_left _ _ _ fun j _ => Commute.sum_left _ _ _ fun k _ => ?_) _
  split_ifs with h
  · push Not at h
    exact swap_site_comm i j k h.2.1 h.2.2 A
  · exact Commute.zero_left _

theorem ham_comm_hsite (hd : 2 ≤ d) (hn : 2 ≤ n) (i : Fin n) : Commute (Ham d n) (Hsite d i) := by
  have hP := (proposition_2_2 d n hd hn).2.2.1
  unfold Hsite
  refine Commute.smul_right (Commute.sum_right _ _ _ fun j _ => Commute.sum_right _ _ _ fun k _ => ?_) _
  split_ifs
  · exact hP (Equiv.swap j k)
  · exact Commute.zero_right _

theorem hsite_norm_le (hn : 1 ≤ n) (i : Fin n) : ‖Hsite d i‖ ≤ 1 := by
  unfold Hsite
  rw [norm_smul, norm_neg, norm_inv, Complex.norm_natCast]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [inv_mul_le_iff₀ hn', mul_one]
  have hcount : ∀ j k : Fin n, (if j < k ∧ (j = i ∨ k = i) then (1 : ℝ) else 0) ≤
      (if j = i then (if i < k then 1 else 0) else 0) + (if k = i then (if j < i then 1 else 0) else 0) := by
    intro j k
    by_cases h1 : j = i <;> by_cases h2 : k = i
    · subst h1; subst h2; simp
    · subst h1; by_cases h3 : j < k <;> simp [h3, h2]
    · subst h2; by_cases h3 : j < k <;> simp [h3, h1]
    · simp [h1, h2]
  calc ‖∑ j : Fin n, ∑ k : Fin n, if j < k ∧ (j = i ∨ k = i) then swapOp d j k else 0‖
      ≤ ∑ j : Fin n, ∑ k : Fin n, (if j < k ∧ (j = i ∨ k = i) then (1 : ℝ) else 0) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        split_ifs
        · exact swapOp_norm_le j k
        · simp
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, ((if j = i then (if i < k then (1 : ℝ) else 0) else 0) +
          (if k = i then (if j < i then 1 else 0) else 0)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hcount j k
    _ = ∑ l : Fin n, ((if i < l then (1 : ℝ) else 0) + (if l < i then 1 else 0)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        congr 1
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
        simp
    _ ≤ ∑ l : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases h1 : i < l
        · have : ¬ l < i := fun h => lt_asymm h h1
          simp [h1, this]
        · by_cases h2 : l < i <;> simp [h1, h2]
    _ = n := by simp

theorem J_norm_le (G : GellMann d) (i : Fin n) (α : Fin (d ^ 2 - 1)) (hd : 1 ≤ d) :
    ‖MFInterchange.J G i α‖ ≤ 2 * (d : ℝ) ^ 2 := by
  unfold MFInterchange.J
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : 1 ≤ Real.sqrt (2 * d) := by
    rw [Real.one_le_sqrt]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2 : (Real.sqrt (2 * d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  calc (Real.sqrt (2 * d))⁻¹ * ‖siteOp i (G.gm α)‖ ≤ 1 * ‖siteOp i (G.gm α)‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ 2 * (d : ℝ) ^ 2 := by rw [one_mul]; exact (siteOp_norm_le i _).trans (gm_norm_le G α)

end Model
end G4Aux

open MFInterchange G4Aux
open scoped Matrix.Norms.L2Operator

theorem solution (d : ℕ) (hd : 2 ≤ d) :
    ∃ Cd : ℝ, ∀ (G : GellMann d) (n : ℕ), 2 ≤ n → ∀ β : ℝ, 0 < β →
      ∀ (i : Fin n) (α : Fin (d ^ 2 - 1)),
        (∀ ω : ℝ, (d : ℝ) + 1 < |ω| → MFHeisGibbs.bohrComp (Ham_isHermitian d n) (J G i α) ω = 0) ∧
        modNorm β (Ham d n) (J G i α) ≤ Cd * Real.exp (β * ((d : ℝ) + 1) / 4) := by
  refine ⟨2 * (d : ℝ) ^ 2, ?_⟩
  intro G n hn β hβ i α
  have hsplit := ham_split (d := d) i
  have hb := hsite_norm_le (d := d) (by omega) i
  have haX : Commute (Hrest d i) (J G i α) := (hrest_comm_site i (G.gm α)).smul_right _
  have hab : Commute (Hrest d i) (Hsite d i) := by
    have h := ((ham_comm_hsite hd hn i).sub_left (Commute.refl (Hsite d i)))
    rwa [hsplit, add_sub_cancel_right] at h
  have hX := J_norm_le G i α (by omega)
  have hd1 : (3 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨?_, ?_⟩
  · intro ω hω
    unfold MFHeisGibbs.bohrComp
    refine Finset.sum_eq_zero fun E' _ => Finset.sum_eq_zero fun E _ => ?_
    split_ifs with h
    · refine block_zero hsplit hab haX hb (ham_mul_specProj _ E) (specProj_mul_ham _ E')
        (specProj_norm_le _ E) (specProj_norm_le _ E') ?_
      rw [h]; linarith
    · rfl
  · have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
    refine (modNorm_le (Ham_isHermitian d n) hsplit hab haX hb β).trans ?_
    rw [abs_of_pos hβ, mul_comm (2 * (d : ℝ) ^ 2)]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) hX (norm_nonneg _) (Real.exp_pos _).le
    nlinarith
