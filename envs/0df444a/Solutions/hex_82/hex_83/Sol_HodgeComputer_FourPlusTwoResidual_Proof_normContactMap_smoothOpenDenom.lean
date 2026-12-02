-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_smoothOpenDenom
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:07:18.914091+00:00
-- url     : https://prove2.me/submissions/729bb098-6415-43ac-b996-00482f5e9763

import Definitions.hex_ae.hex_f5.Def_HodgeComputerFPT_NormContactMap_R1Pre

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

private theorem r0ToLGamma_aeval_tParamR0 (p : Polynomial K) :
    r0ToLGamma (Polynomial.aeval tParamR0 p) = algebraMap (Polynomial K) LGamma p := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [Polynomial.aeval_C]
    change r0ToLGamma (kToR0 c) = polyKToLGamma (Polynomial.C c)
    rw [polyKToLGamma, Polynomial.aeval_C]
    rfl
  | add p1 p2 hp1 hp2 =>
    simp only [map_add, hp1, hp2]
  | monomial n c _ =>
    rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, r0ToLGamma_tParamR0]
    congr 1
    · change r0ToLGamma (kToR0 c) = polyKToLGamma (Polynomial.C c)
      rw [polyKToLGamma, Polynomial.aeval_C]
      rfl
    · congr 1
      change tParamL = polyKToLGamma Polynomial.X
      simp [polyKToLGamma]

/-- Every `x ∈ L_Γ` that is algebraic over `K(t)` becomes integral over `K[t]` after multiplying
by a nonzero polynomial `g ∈ K[t]`. -/
private theorem exists_polyK_mul_mem_O0 (x : LGamma) (hx : IsAlgebraic KtField x) :
    ∃ g : Polynomial K, g ≠ 0 ∧ algebraMap (Polynomial K) LGamma g * x ∈ integralClosure (Polynomial K) LGamma := by
  obtain ⟨P, hPne, hPx⟩ := hx
  let Q : Polynomial (Polynomial K) :=
    IsLocalization.integerNormalization (nonZeroDivisors (Polynomial K)) P
  have hQne : Q ≠ 0 :=
    (IsFractionRing.integerNormalization_eq_zero_iff (A := Polynomial K) (K := KtField)).not.mpr hPne
  have hQx : Polynomial.aeval x Q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors (Polynomial K)) P hPx
  refine ⟨Q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hQne, ?_⟩
  rw [mem_integralClosure_iff]
  exact isIntegral_leadingCoeff_smul _ _ hQx

/-- Existence of a single nonzero element `s ∈ O0Ring` that simultaneously:
1. clears all `K[t]`-denominators of the 45 generators `z_0, …, z_44` (so `ZPoly ⊆ O0Ring[1/s]`),
2. is divisible in `O0Ring` by `gAll^{kΔ} * deltaJac * deltaC0 * deltaArt` (so all three are units in `O0Ring[1/s]`),
3. clears all `R₀`-denominators of `O0Ring` (so `O0Ring ⊆ R₀[1/s]`),
4. lies in `R₀` itself (so `O0Ring[1/s] ≃ₐ[K] R₀[1/s]`), and also is divisible by `tParamL`. -/
theorem exists_smoothOpenDenom :
    ∃ s : O0Ring, s ≠ 0 ∧
      (∀ j : Fin 45, ∃ (a : O0Ring) (k : ℕ),
        (algebraMap O0Ring LGamma s) ^ k * algebraMap ZPoly LGamma (MvPolynomial.X j) =
          algebraMap O0Ring LGamma a) ∧
      (∃ (a : O0Ring) (k : ℕ),
        (algebraMap O0Ring LGamma s) ^ k =
          algebraMap O0Ring LGamma a * algebraMap ZPoly LGamma (deltaJac * deltaC0 * deltaArt)) ∧
      (∃ (a : O0Ring),
        algebraMap O0Ring LGamma s = algebraMap O0Ring LGamma a * tParamL) ∧
      (∀ b : O0Ring, ∃ (n : R0) (k : ℕ),
        (algebraMap O0Ring LGamma s) ^ k * algebraMap O0Ring LGamma b = r0ToLGamma n) ∧
      (∃ (r : R0), r0ToLGamma r = algebraMap O0Ring LGamma s) := by
  classical
  -- Step 1: For each `j : Fin 45`, pick nonzero `g j ∈ K[t]` with `g j * z_j ∈ O0Ring`.
  choose gOf hgOf hgzOf using fun j : Fin 45 =>
    exists_polyK_mul_mem_O0 (algebraMap ZPoly LGamma (MvPolynomial.X j)) (isAlgebraic_zVar_over_Kt j)
  let gAll : Polynomial K := ∏ j : Fin 45, gOf j
  have hgAll_ne : gAll ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hgOf j
  have hpolyO0 : ∀ p : Polynomial K,
      algebraMap O0Ring LGamma (algebraMap (Polynomial K) O0Ring p) = algebraMap (Polynomial K) LGamma p :=
    fun p => (IsScalarTower.algebraMap_apply (Polynomial K) O0Ring LGamma p).symm
  -- Every polynomial `p ∈ ZPoly` lies in `O0Ring[1/gAll]`:
  have hz_mem : ∀ p : ZPoly, ∃ (a : O0Ring) (k : ℕ),
      (algebraMap (Polynomial K) LGamma gAll) ^ k * algebraMap ZPoly LGamma p =
        algebraMap O0Ring LGamma a := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨algebraMap (Polynomial K) O0Ring (Polynomial.C (algebraMap ℂ K c)), 0, ?_⟩
      simp only [pow_zero, one_mul, hpolyO0]
      have h1 : algebraMap (Polynomial K) LGamma (Polynomial.C (algebraMap ℂ K c)) =
          algebraMap K LGamma (algebraMap ℂ K c) :=
        (IsScalarTower.algebraMap_apply K (Polynomial K) LGamma (algebraMap ℂ K c)).symm
      rw [h1]
      have h2 : algebraMap ℂ K c = algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c) :=
        IsScalarTower.algebraMap_apply ℂ FptSymbols.ParamPoly K c
      rw [h2]
      change algebraMap ZPoly LGamma (MvPolynomial.C c) = kToLGamma (algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c))
      rw [kToLGamma_algebraMap]
      simp [psiPullback]
    | add p q hp hq =>
      obtain ⟨ap, kp, hkp⟩ := hp
      obtain ⟨aq, kq, hkq⟩ := hq
      let gO : O0Ring := algebraMap (Polynomial K) O0Ring gAll
      have hgO : algebraMap O0Ring LGamma gO = algebraMap (Polynomial K) LGamma gAll := hpolyO0 gAll
      refine ⟨gO ^ kq * ap + gO ^ kp * aq, kp + kq, ?_⟩
      simp only [map_add, map_mul, map_pow, hgO, mul_add]
      have h1 : algebraMap (Polynomial K) LGamma gAll ^ (kp + kq) * algebraMap ZPoly LGamma p =
          algebraMap (Polynomial K) LGamma gAll ^ kq *
            (algebraMap (Polynomial K) LGamma gAll ^ kp * algebraMap ZPoly LGamma p) := by
        rw [pow_add]; ring
      have h2 : algebraMap (Polynomial K) LGamma gAll ^ (kp + kq) * algebraMap ZPoly LGamma q =
          algebraMap (Polynomial K) LGamma gAll ^ kp *
            (algebraMap (Polynomial K) LGamma gAll ^ kq * algebraMap ZPoly LGamma q) := by
        rw [pow_add]; ring
      rw [h1, h2, hkp, hkq]
    | mul_X p j ih =>
      obtain ⟨ap, kp, hkp⟩ := ih
      let gRest : O0Ring := algebraMap (Polynomial K) O0Ring (∏ i ∈ Finset.univ.erase j, gOf i)
      let zjO : O0Ring := ⟨algebraMap (Polynomial K) LGamma (gOf j) * algebraMap ZPoly LGamma (MvPolynomial.X j),
        hgzOf j⟩
      refine ⟨ap * (gRest * zjO), kp + 1, ?_⟩
      have hsplit : algebraMap (Polynomial K) LGamma gAll =
          algebraMap O0Ring LGamma gRest * algebraMap (Polynomial K) LGamma (gOf j) := by
        have : gAll = (∏ i ∈ Finset.univ.erase j, gOf i) * gOf j := by
          rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ gOf (Finset.mem_univ j)).symm
        rw [this, map_mul, hpolyO0]
      have hzjL : algebraMap O0Ring LGamma zjO =
          algebraMap (Polynomial K) LGamma (gOf j) * algebraMap ZPoly LGamma (MvPolynomial.X j) := rfl
      rw [map_mul, map_mul, map_mul, hzjL, pow_succ]
      calc
        algebraMap (Polynomial K) LGamma gAll ^ kp * algebraMap (Polynomial K) LGamma gAll *
            (algebraMap ZPoly LGamma p * algebraMap ZPoly LGamma (MvPolynomial.X j))
          = (algebraMap (Polynomial K) LGamma gAll ^ kp * algebraMap ZPoly LGamma p) *
            (algebraMap (Polynomial K) LGamma gAll * algebraMap ZPoly LGamma (MvPolynomial.X j)) := by ring
        _ = algebraMap O0Ring LGamma ap *
            (algebraMap O0Ring LGamma gRest * algebraMap (Polynomial K) LGamma (gOf j) *
              algebraMap ZPoly LGamma (MvPolynomial.X j)) := by rw [hkp, hsplit]
        _ = algebraMap O0Ring LGamma ap *
            (algebraMap O0Ring LGamma gRest *
              (algebraMap (Polynomial K) LGamma (gOf j) * algebraMap ZPoly LGamma (MvPolynomial.X j))) := by ring
  -- Step 2: Obtain `aΔ ∈ O0Ring` representing `gAll^kΔ * (deltaJac * deltaC0 * deltaArt)`.
  let Δ := deltaJac * deltaC0 * deltaArt
  have hΔne : Δ ≠ 0 := by
    have h0 : evalSeedZ Δ ≠ 0 := by
      simp only [Δ, map_mul]
      exact mul_ne_zero (mul_ne_zero evalSeedZ_deltaJac_ne_zero evalSeedZ_deltaC0_ne_zero)
        evalSeedZ_deltaArt_ne_zero
    intro h; exact h0 (by rw [h, map_zero])
  obtain ⟨aΔ, kΔ, haΔ⟩ := hz_mem Δ
  have haΔne : aΔ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at haΔ
    have hg0 : algebraMap (Polynomial K) LGamma gAll ≠ 0 :=
      fun h => hgAll_ne (tParamL_transcendental (h.trans (map_zero _).symm))
    have hΔL : algebraMap ZPoly LGamma Δ ≠ 0 :=
      fun h => hΔne (IsFractionRing.injective ZPoly LGamma (h.trans (map_zero _).symm))
    exact mul_ne_zero (pow_ne_zero kΔ hg0) hΔL haΔ
  -- Step 3: Pick a finite `K[t]`-generating set `Bfin` of `O0Ring` and clear their `ZPoly`-denominators!
  have hfg : (⊤ : Submodule (Polynomial K) O0Ring).FG := Module.Finite.fg_top
  obtain ⟨Bfin, hBspan⟩ := hfg
  have hfrac : ∀ b : Bfin, ∃ (n d : ZPoly), d ≠ 0 ∧
      algebraMap O0Ring LGamma b.1 * algebraMap ZPoly LGamma d = algebraMap ZPoly LGamma n := by
    intro b
    obtain ⟨⟨n, d⟩, heq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors ZPoly) (algebraMap O0Ring LGamma b.1)
    dsimp only at heq
    refine ⟨n, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, ?_⟩
    rw [← heq, mul_comm]
    exact IsLocalization.mk'_spec' LGamma n d
  choose nB dB hdB hEqB using hfrac
  let dAll : ZPoly := ∏ b : Bfin, dB b
  have hdAll_ne : dAll ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hdB b
  obtain ⟨adAll, kdAll, hadAll⟩ := hz_mem dAll
  have hadAll_ne : adAll ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hadAll
    have hg0 : algebraMap (Polynomial K) LGamma gAll ≠ 0 :=
      fun h => hgAll_ne (tParamL_transcendental (h.trans (map_zero _).symm))
    have hdL : algebraMap ZPoly LGamma dAll ≠ 0 :=
      fun h => hdAll_ne (IsFractionRing.injective ZPoly LGamma (h.trans (map_zero _).symm))
    exact mul_ne_zero (pow_ne_zero kdAll hg0) hdL hadAll
  let rgAll : R0 := Polynomial.aeval tParamR0 gAll
  have hrgAll : r0ToLGamma rgAll = algebraMap (Polynomial K) LGamma gAll :=
    r0ToLGamma_aeval_tParamR0 gAll
  -- Set `s := tO * gO * aΔ * adAll ∈ O0Ring`:
  let tO : O0Ring := algebraMap (Polynomial K) O0Ring Polynomial.X
  have htOL : algebraMap O0Ring LGamma tO = tParamL := by
    rw [hpolyO0]
    change polyKToLGamma Polynomial.X = tParamL
    simp [polyKToLGamma]
  have htO_ne : tO ≠ 0 := fun h0 => tParamL_ne_zero (by rw [← htOL, h0, map_zero])
  let gO : O0Ring := algebraMap (Polynomial K) O0Ring gAll
  have hgOL : algebraMap O0Ring LGamma gO = algebraMap (Polynomial K) LGamma gAll := hpolyO0 gAll
  have hgO_ne : gO ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap O0Ring LGamma) h0
    rw [map_zero, hgOL] at h1
    exact hgAll_ne (tParamL_transcendental (h1.trans (map_zero _).symm))
  let s : O0Ring := tO * gO * aΔ * adAll
  have hs_ne : s ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero htO_ne hgO_ne) haΔne) hadAll_ne
  have hsL : algebraMap O0Ring LGamma s =
      tParamL * algebraMap (Polynomial K) LGamma gAll * algebraMap O0Ring LGamma aΔ *
        algebraMap O0Ring LGamma adAll := by
    simp only [s, map_mul, htOL, hgOL]
  let rs : R0 :=
    tParamR0 * rgAll * (rgAll ^ kΔ * algebraMap ZPoly R0 Δ) * (rgAll ^ kdAll * algebraMap ZPoly R0 dAll)
  have hrs : r0ToLGamma rs = algebraMap O0Ring LGamma s := by
    rw [hsL, ← haΔ, ← hadAll]
    simp only [rs, map_mul, map_pow, r0ToLGamma_tParamR0, hrgAll, r0ToLGamma_algebraMap]
  refine ⟨s, hs_ne, ?_, ?_, ?_, ?_, ⟨rs, hrs⟩⟩
  · -- (1) Every `z_j` has denominator a power of `s`:
    intro j
    obtain ⟨aj, kj, haj⟩ := hz_mem (MvPolynomial.X j)
    refine ⟨(tO * aΔ * adAll) ^ kj * aj, kj, ?_⟩
    have hs_eq : algebraMap O0Ring LGamma s =
        algebraMap (Polynomial K) LGamma gAll * algebraMap O0Ring LGamma (tO * aΔ * adAll) := by
      rw [hsL, map_mul, map_mul, htOL]; ring
    rw [hs_eq, mul_pow, mul_comm (algebraMap (Polynomial K) LGamma gAll ^ kj), mul_assoc, haj]
    simp only [map_mul, map_pow]
  · -- (2) `Δ = deltaJac * deltaC0 * deltaArt` divides `s` (`k = 1`):
    refine ⟨tO * gO ^ (kΔ + 1) * adAll, 1, ?_⟩
    rw [pow_one, hsL, ← haΔ]
    simp only [Δ, map_mul, map_pow, htOL, hgOL, pow_succ]
    ring
  · -- (3) `tParamL` divides `s`:
    refine ⟨gO * aΔ * adAll, ?_⟩
    rw [hsL]; simp only [map_mul, hgOL]; ring
  · -- (4) Every `b ∈ O0Ring` becomes an element of `R₀` after multiplying by a power of `s`:
    intro b
    have hb_mem : b ∈ Submodule.span (Polynomial K) (Bfin : Set O0Ring) := by
      rw [hBspan]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb_mem
    · intro x hx
      let xb : Bfin := ⟨x, hx⟩
      let rRest : R0 := algebraMap ZPoly R0 (∏ c ∈ Finset.univ.erase xb, dB c)
      let rNum : R0 := algebraMap ZPoly R0 (nB xb)
      let rDelta : R0 := rgAll ^ kΔ * algebraMap ZPoly R0 Δ
      refine ⟨tParamR0 * rgAll * rDelta * (rgAll ^ kdAll * (rNum * rRest)), 1, ?_⟩
      rw [pow_one, hsL, ← haΔ, ← hadAll]
      have hdSplit : algebraMap ZPoly LGamma dAll * algebraMap O0Ring LGamma x =
          algebraMap ZPoly LGamma (nB xb) * algebraMap ZPoly LGamma (∏ c ∈ Finset.univ.erase xb, dB c) := by
        have h1 : dAll = dB xb * ∏ c ∈ Finset.univ.erase xb, dB c :=
          (Finset.mul_prod_erase Finset.univ dB (Finset.mem_univ xb)).symm
        rw [h1, map_mul, mul_comm (algebraMap ZPoly LGamma (dB xb)), mul_assoc,
          mul_comm _ (algebraMap O0Ring LGamma x), hEqB xb, mul_comm]
      simp only [rDelta, rNum, rRest, map_mul, map_pow, r0ToLGamma_tParamR0, hrgAll, r0ToLGamma_algebraMap]
      calc
        tParamL * algebraMap (Polynomial K) LGamma gAll *
            (algebraMap (Polynomial K) LGamma gAll ^ kΔ * algebraMap ZPoly LGamma Δ) *
            (algebraMap (Polynomial K) LGamma gAll ^ kdAll * algebraMap ZPoly LGamma dAll) *
            algebraMap O0Ring LGamma x
          = tParamL * algebraMap (Polynomial K) LGamma gAll *
            (algebraMap (Polynomial K) LGamma gAll ^ kΔ * algebraMap ZPoly LGamma Δ) *
            (algebraMap (Polynomial K) LGamma gAll ^ kdAll *
              (algebraMap ZPoly LGamma dAll * algebraMap O0Ring LGamma x)) := by ring
        _ = _ := by rw [hdSplit]
    · exact ⟨0, 0, by simp⟩
    · intro x y _ _ ⟨nx, kx, hkx⟩ ⟨ny, ky, hky⟩
      refine ⟨rs ^ ky * nx + rs ^ kx * ny, kx + ky, ?_⟩
      simp only [map_add, map_mul, map_pow, hrs, mul_add]
      have h1 : algebraMap O0Ring LGamma s ^ (kx + ky) * algebraMap O0Ring LGamma x =
          algebraMap O0Ring LGamma s ^ ky * (algebraMap O0Ring LGamma s ^ kx * algebraMap O0Ring LGamma x) := by
        rw [pow_add]; ring
      have h2 : algebraMap O0Ring LGamma s ^ (kx + ky) * algebraMap O0Ring LGamma y =
          algebraMap O0Ring LGamma s ^ kx * (algebraMap O0Ring LGamma s ^ ky * algebraMap O0Ring LGamma y) := by
        rw [pow_add]; ring
      rw [h1, h2, hkx, hky]
    · intro p x _ ⟨nx, kx, hkx⟩
      refine ⟨Polynomial.aeval tParamR0 p * nx, kx, ?_⟩
      have hsm : algebraMap O0Ring LGamma (p • x) =
          algebraMap (Polynomial K) LGamma p * algebraMap O0Ring LGamma x := by
        rw [Algebra.smul_def, map_mul, hpolyO0]
      rw [hsm, map_mul r0ToLGamma, r0ToLGamma_aeval_tParamR0, ← hkx]
      ring

/-! ### Seed-Compatible Base `B₀`, Smooth Open Ring `R₁`, `derR1`, and `Ω¹_{R₁/K} ≃ R₁` -/

end FptNormContactMap

end

open FptNormContactMap

theorem solution :
    ∃ s : O0Ring, s ≠ 0 ∧
      (∀ j : Fin 45, ∃ (a : O0Ring) (k : ℕ),
        (algebraMap O0Ring LGamma s) ^ k * algebraMap ZPoly LGamma (MvPolynomial.X j) =
          algebraMap O0Ring LGamma a) ∧
      (∃ (a : O0Ring) (k : ℕ),
        (algebraMap O0Ring LGamma s) ^ k =
          algebraMap O0Ring LGamma a * algebraMap ZPoly LGamma (deltaJac * deltaC0 * deltaArt)) ∧
      (∃ (a : O0Ring),
        algebraMap O0Ring LGamma s = algebraMap O0Ring LGamma a * tParamL) ∧
      (∀ b : O0Ring, ∃ (n : R0) (k : ℕ),
        (algebraMap O0Ring LGamma s) ^ k * algebraMap O0Ring LGamma b = r0ToLGamma n) ∧
      (∃ (r : R0), r0ToLGamma r = algebraMap O0Ring LGamma s) :=
  FptNormContactMap.exists_smoothOpenDenom
