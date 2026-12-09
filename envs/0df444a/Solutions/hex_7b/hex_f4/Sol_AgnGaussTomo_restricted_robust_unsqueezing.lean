-- Prove2me | solution 1 for AgnGaussTomo.restricted_robust_unsqueezing
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T01:49:38.429007+00:00
-- url     : https://prove2.me/submissions/a57e7a19-e06c-4abd-9301-5e426dac56de

import Theorems.hex_d0.hex_ed.Thm_AgnGaussTomo_iterative_gaussian_reconstruction
import Mathlib
import Definitions.hex_8e.hex_cb.Def_AgnGaussTomo_LL
namespace AgnGaussTomo
open Real
theorem restricted_unsqueezing_copy_bound (n K B M : ℕ) (o δ κ C : ℝ)
    (hn : 1 ≤ n) (ho : 0 < o) (ho1 : o ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1/2)
    (hC : 10^25 ≤ C) (hK : (K : ℝ) ≤ 5 * LL κ)
    (hregime : log (1 + 5 * LL κ) ≤ n / o^2)
    (hB : (B : ℝ) ≤ 32768 * ((n+n : ℕ) : ℝ)^2 *
      log (exp 1 + (n+n : ℕ) + ((K : ℝ)+1)/(δ/2) + 20000) * 20000^2)
    (hM : (M : ℝ) ≤ 32768 * ((n+n : ℕ) : ℝ)^2 *
      log (exp 1 + (n+n : ℕ) + 1/(δ/2) + 1/(o * (1 + |log o|))) /
      (o * (1 + |log o|))^2) :
    ((B*K+M : ℕ) : ℝ) ≤ C * (n : ℝ)^3 / o^2 * LL κ * log (1/δ)^5 := by
  let D := log (1/δ)
  let R := 1 + |log o|
  let A := (n : ℝ)/o^2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ LL κ := le_max_left _ _
  have hD : 1/2 ≤ D := by
    refine le_trans (by linarith [log_two_gt_d9] : (1/2 : ℝ) ≤ log 2) (log_le_log (by norm_num) ?_)
    apply (le_div_iff₀ hδ).mpr
    linarith
  have hD0 : 0 ≤ D := by linarith
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg (log o)]
  have hR0 : 0 < R := by linarith
  have hR2 : R ≤ R^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) hR0.le]
  have ho2 : o^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ho1) (show 0 ≤ 1+o by linarith)]
  have hnA : (n : ℝ) ≤ A := by
    apply (le_div_iff₀ (by positivity : 0 < o^2)).mpr
    simpa using mul_le_mul_of_nonneg_left ho2 (show 0 ≤ (n : ℝ) by positivity)
  have hA : 1 ≤ A := hn1.trans hnA
  have hδinv : 1 ≤ 1/δ := (one_le_div hδ).mpr (by linarith)
  have hoinv : 1 ≤ 1/o := (one_le_div ho).mpr ho1
  have hK1 : 1 ≤ (K : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hKlog : log ((K : ℝ)+1) ≤ A :=
    (log_le_log (by positivity) (show (K : ℝ)+1 ≤ 1+5*LL κ by linarith)).trans hregime
  let H := 20010 + ((n+n : ℕ) : ℝ)
  have hH : 0 < H := by dsimp [H]; positivity
  have hHlog : log H ≤ 20012*(n : ℝ) := by
    refine (log_le_self hH.le).trans ?_
    dsimp [H]
    push_cast
    linarith
  have hlogB : log (exp 1 + (n+n : ℕ) + ((K : ℝ)+1)/(δ/2) + 20000) ≤
      41000 * A * D := by
    let Z := ((K : ℝ)+1)*(1/δ)
    have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hK1 hδinv
    have he : exp 1 + ((n+n : ℕ) : ℝ) + 20000 ≤ H-2 := by dsimp [H]; linarith [exp_one_lt_three]
    have hub : exp 1 + (n+n : ℕ) + ((K : ℝ)+1)/(δ/2) + 20000 ≤ H*Z := by
      have hx := mul_le_mul_of_nonneg_left hZ (show 0 ≤ H-2 by dsimp [H]; push_cast; linarith)
      have heq : ((K : ℝ)+1)/(δ/2) = 2*Z := by dsimp [Z]; ring
      linarith only [he,hx,heq,show (H-2)*Z = H*Z-2*Z by ring]
    have h := log_le_log (by positivity) hub
    dsimp only [Z] at h
    rw [log_mul hH.ne' (by positivity),log_mul (by positivity) (by positivity)] at h
    change _ ≤ log H + (log ((K : ℝ)+1) + D) at h
    have ha := mul_le_mul_of_nonneg_left hD (show 0 ≤ A by linarith)
    have hb := mul_le_mul_of_nonneg_right hA hD0
    linarith only [h,hHlog,hKlog,hnA,ha,hb]
  have hlogM : log (exp 1 + (n+n : ℕ) + 1/(δ/2) + 1/(o*R)) ≤
      41000 * (n : ℝ) * D * R^2 := by
    let Z := (1/δ)*(1/o)
    have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hδinv hoinv
    have hdZ : 1/δ ≤ Z := by simpa [Z] using mul_le_mul_of_nonneg_left hoinv (by positivity : 0 ≤ 1/δ)
    have hoZ : 1/o ≤ Z := by simpa [Z] using mul_le_mul_of_nonneg_right hδinv (by positivity : 0 ≤ 1/o)
    have ht : 1/(o*R) ≤ 1/o := by apply one_div_le_one_div_of_le ho; simpa using mul_le_mul_of_nonneg_left hR ho.le
    have he : exp 1 + ((n+n : ℕ) : ℝ) ≤ H-3 := by dsimp [H]; linarith [exp_one_lt_three]
    have hub : exp 1 + (n+n : ℕ) + 1/(δ/2) + 1/(o*R) ≤ H*Z := by
      have hx := mul_le_mul_of_nonneg_left hZ (show 0 ≤ H-3 by dsimp [H]; push_cast; linarith)
      linarith only [he,hx,hdZ,hoZ,ht,show 1/(δ/2)=2*(1/δ) by ring,show (H-3)*Z=H*Z-3*Z by ring]
    have h := log_le_log (by positivity) hub
    dsimp only [Z] at h
    rw [log_mul hH.ne' (by positivity),log_mul (by positivity) (by positivity),
      show log (1/o) = -log o by rw [one_div, log_inv]] at h
    change _ ≤ log H + (D + -log o) at h
    have hlo : -log o ≤ R := by dsimp [R]; linarith [neg_le_abs (log o)]
    have hnD : (n : ℝ)*(1/2) ≤ n*D := mul_le_mul_of_nonneg_left hD (by positivity)
    have hnD' : D ≤ (n : ℝ)*D := by simpa using mul_le_mul_of_nonneg_right hn1 hD0
    have hR' : (n : ℝ)*D ≤ n*D*R^2 := by
      simpa using mul_le_mul_of_nonneg_left (hR.trans hR2) (by positivity : 0 ≤ (n : ℝ)*D)
    have hR'' := mul_le_mul_of_nonneg_right (show (1/2 : ℝ) ≤ n*D by linarith) (sq_nonneg R)
    linarith only [h,hHlog,hlo,hnD,hnD',hR',hR'',hR2]
  let X := (n : ℝ)^3 / o^2 * LL κ * D
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hb : (B : ℝ)*K ≤ 10^20 * X := by
    calc _ ≤ (32768 * ((n+n : ℕ) : ℝ)^2 * (41000*A*D) * 20000^2) * (5*LL κ) := by
           apply mul_le_mul (hB.trans ?_) hK (by positivity) (by positivity)
           gcongr
         _ = 10747904000000000000 * X := by dsimp [A,X]; push_cast; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hX
  have hm : (M : ℝ) ≤ 10^10 * X := by
    calc _ ≤ 32768 * ((n+n : ℕ) : ℝ)^2 * (41000*n*D*R^2) / (o*R)^2 := hM.trans (by gcongr)
         _ = 5373952000 * ((n : ℝ)^3 / o^2 * D) := by push_cast; field_simp [ho.ne',hR0.ne']; ring
         _ ≤ 10^10 * X := by
           have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ (n : ℝ)^3 / o^2 by positivity)
           dsimp [X]
           gcongr <;> first | simpa using h | norm_num
  have hpow : (1/16 : ℝ) ≤ D^4 := by
    calc (1/16 : ℝ) = (1/2 : ℝ)^4 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) hD 4
  push_cast
  change (B : ℝ)*K+M ≤ C*n^3/o^2*LL κ*D^5
  calc _ ≤ (10^20+10^10)*X := by linarith only [hb,hm]
       _ ≤ 10^25 * (1/16) * X := mul_le_mul_of_nonneg_right (by norm_num) hX
       _ ≤ C*D^4*X := by gcongr
       _ = _ := by dsimp [X]; ring

end AgnGaussTomo

namespace AgnGaussTomo
open MeasureTheory ProbabilityTheory BosonicLearn Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open scoped ENNReal

private lemma adjusted_radius {o : ℝ} (ho : 0 < o) (hs : o ≤ 1/10^12) :
    o ≤ o*(1+|Real.log o|) ∧ o*(1+|Real.log o|) ≤ 1/20000 := by
  have hr := Real.sqrt_pos.mpr ho
  have hr2 := Real.sq_sqrt ho.le
  have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hr)
  rw [one_div,Real.log_inv, Real.log_sqrt ho.le] at hlog
  have ha := Real.log_nonpos ho.le (by linarith only [hs] : o ≤ 1)
  constructor
  · apply le_mul_of_one_le_right ho.le
    linarith only [abs_nonneg (Real.log o)]
  rw [abs_of_nonpos ha]
  have hmul := mul_le_mul_of_nonneg_right hlog ho.le
  have hi : (Real.sqrt o)⁻¹*o = Real.sqrt o := by
    conv_lhs => rhs; rw [← hr2,sq]
    rw [inv_mul_cancel_left₀ hr.ne']
  have hsr : Real.sqrt o ≤ 1/10^6 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num at hs ⊢; linarith⟩
  nlinarith only [hmul,hi,hsr,ho.le]

/-- The explicit calibration bound gives the copy budget of Theorem 3.4 whenever
the logarithm of the number of calibration rounds is at most n/o². -/
theorem restricted_robust_unsqueezing (n : ℕ) (hn : 1≤n) (δ κ o : ℝ)
    (hδ : 0<δ) (hδ' : δ<1/2) (hκ : 1≤κ) (ho : 0<o) (hos : o≤1/10^12)
    (hregime : Real.log (1+5*LL κ) ≤ n/o^2) :
    ∃ (N : ℕ) (S : AdaptiveScheme n N ((Fin n ⊕ Fin n → ℝ) × ℝ))
      (est : (Fin N → (Fin n ⊕ Fin n → ℝ) × ℝ) → State (Occupation (Fin n))),
      (N:ℝ) ≤ (10^25:ℝ)*(n:ℝ)^3/o^2*LL κ*Real.log (1/δ)^5 ∧
      AgnGaussTomo.IsGaussianScheme S ∧ (∀ x, est x ∈ OptGaussTomo.boseGauss n) ∧
      ∀ (ρ π : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
        (V : OscillatorCovariance (Fin n)), GaussianAt π.coefficients m V → opNorm V⁻¹ ≤ κ →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o →
        Succeeds S ρ.coefficients (fun x => traceDist ρ.coefficients (est x).coefficients ≤
          ENNReal.ofReal (60000*(n:ℝ)*(o*(1+|Real.log o|)))) δ := by
  obtain ⟨hle,hsmall⟩ := adjusted_radius ho hos
  obtain ⟨K,B,M,S,est,hK,hB,hM,hS,hout,hgood⟩ :=
    iterative_gaussian_reconstruction n hn κ δ (o*(1+|Real.log o|)) hκ hδ (by linarith)
      (lt_of_lt_of_le ho hle) hsmall
  exact ⟨B*K+M,S,est,restricted_unsqueezing_copy_bound n K B M o δ κ (10^25)
    hn ho (by linarith) hδ hδ' (le_refl _) hK hregime hB hM,hS,hout,
    fun ρ π m V hp hv hc => hgood ρ π m V hp hv (hc.trans (ENNReal.ofReal_le_ofReal hle))⟩

end AgnGaussTomo

open MeasureTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open scoped ENNReal

open AgnGaussTomo
theorem solution (n : ℕ) (hn : 1≤n) (δ κ o : ℝ)
    (hδ : 0<δ) (hδ' : δ<1/2) (hκ : 1≤κ) (ho : 0<o) (hos : o≤1/10^12)
    (hregime : Real.log (1+5*LL κ) ≤ n/o^2) :
    ∃ (N : ℕ) (S : AdaptiveScheme n N ((Fin n ⊕ Fin n → ℝ) × ℝ))
      (est : (Fin N → (Fin n ⊕ Fin n → ℝ) × ℝ) → State (Occupation (Fin n))),
      (N:ℝ) ≤ (10^25:ℝ)*(n:ℝ)^3/o^2*LL κ*Real.log (1/δ)^5 ∧
      AgnGaussTomo.IsGaussianScheme S ∧ (∀ x, est x ∈ OptGaussTomo.boseGauss n) ∧
      ∀ (ρ π : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
        (V : OscillatorCovariance (Fin n)), GaussianAt π.coefficients m V → opNorm V⁻¹ ≤ κ →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o →
        Succeeds S ρ.coefficients (fun x => traceDist ρ.coefficients (est x).coefficients ≤
          ENNReal.ofReal (60000*(n:ℝ)*(o*(1+|Real.log o|)))) δ :=
  restricted_robust_unsqueezing n hn δ κ o hδ hδ' hκ ho hos hregime
