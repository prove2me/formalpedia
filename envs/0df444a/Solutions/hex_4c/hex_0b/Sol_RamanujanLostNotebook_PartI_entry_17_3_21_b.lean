-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_21_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:59:59.64173+00:00
-- url     : https://prove2.me/submissions/6fa708a4-c77c-4d78-87fa-fd471c36d163

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_1b.hex_d6.Def_RNotes_PartI_Chapter17_Entry_17_3_10
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_21_b`

Title: Degree-3 elliptic modular identity, component b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.21, p. 391.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

namespace E17321b
open RNotes RNotes.PartI.Chapter17
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open Filter Topology
open scoped BigOperators

set_option maxHeartbeats 4000000

-- Local copies of the already proved private theta-series adapters from
-- Chapter17.Entry_17_3_10 and the normalized theta-two limit from Entry_17_3_18.
private def tcResidue (m n : ℤ) : Fin 2 :=
  ⟨Int.toNat ((m+n)%2), by
    have h0 : 0 ≤ (m+n)%2 := Int.emod_nonneg _ (by norm_num)
    have h2 : (m+n)%2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    omega⟩

/-- Bijection between (Fin 2 × ℤ × ℤ) and (ℤ × ℤ). -/
private def tcParity : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2.1+p.2.2+(p.1.val : ℤ), p.2.1-p.2.2)
  invFun p :=
    (tcResidue p.1 p.2, (p.1+p.2)/2, (p.1+p.2)/2-p.2)
  left_inv p := by
    rcases p with ⟨r,s,t⟩
    have hr0 : 0 ≤ (r.val : ℤ) := by positivity
    have hr2 : (r.val : ℤ) < 2 := by exact_mod_cast r.isLt
    have hm : (s+t+(r.val : ℤ)+(s-t))%2 = (r.val : ℤ) := by omega
    have hd : (s+t+(r.val : ℤ)+(s-t))/2 = s := by omega
    apply Prod.ext
    · apply Fin.ext
      change Int.toNat ((s+t+(r.val : ℤ)+(s-t))%2) = r.val
      rw [hm]
      simp
    · change ((s+t+(r.val : ℤ)+(s-t))/2,
          (s+t+(r.val : ℤ)+(s-t))/2-(s-t)) = (s,t)
      rw [hd]
      congr 1
      ring
  right_inv p := by
    rcases p with ⟨m,n⟩
    have h0 : 0 ≤ (m+n)%2 := Int.emod_nonneg _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    change ((m+n)/2+((m+n)/2-n)+
        (Int.toNat ((m+n)%2) : ℤ),
        (m+n)/2-((m+n)/2-n)) = (m,n)
    rw [hc]
    apply Prod.ext <;> dsimp <;> omega


private noncomputable def tcA (q : ℝ) (n : ℤ) : ℝ :=
  q ^ (n ^ 2)

private noncomputable def tcB (q : ℝ) (n : ℤ) : ℝ :=
  q ^ (n ^ 2 + n)

private noncomputable def tcC (q : ℝ) (n : ℤ) : ℝ :=
  (-1 : ℝ) ^ n * q ^ (n ^ 2)

private noncomputable def tcBval (q : ℝ) : ℝ :=
  (ramanujanTheta ((q : ℂ) ^ 2) 1).re

private lemma tc_real_hasSum (a b : ℂ) (f : ℤ → ℝ)
    (hab : ‖a*b‖ < 1)
    (h : ∀ n, ramanujanThetaTerm a b n = (f n : ℂ)) :
    HasSum f (ramanujanTheta a b).re := by
  have hs : Summable (ramanujanThetaTerm a b) :=
    thetaSummable_of_norm_mul_lt_one a b hab
  have ht : HasSum (fun n => (ramanujanThetaTerm a b n).re)
      (ramanujanTheta a b).re := Complex.hasSum_re hs.hasSum
  simpa only [h, Complex.ofReal_re] using ht

private lemma tc_complex_sq_disk (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ‖(q : ℂ) ^ 2‖ < 1 := by
  rw [norm_pow]
  have h : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq0] using hq1
  exact pow_lt_one₀ (norm_nonneg _) h (by norm_num)

private lemma tc_hasA (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (tcA q) (thetaThree q) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  unfold thetaThree
  refine tc_real_hasSum (q : ℂ) (q : ℂ) (tcA q) ?_ ?_
  · rw [← pow_two]
    exact tc_complex_sq_disk q hq0 hq1
  · intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq (q : ℂ) (q : ℂ) (q : ℂ)
      hqC hqC (by ring) n, div_self hqC, one_zpow, one_mul]
    simp only [tcA, Complex.ofReal_zpow]

private lemma tc_hasB (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (tcB q) (tcBval q) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  unfold tcBval
  refine tc_real_hasSum ((q : ℂ)^2) 1 (tcB q) ?_ ?_
  · rw [mul_one]
    exact tc_complex_sq_disk q hq0 hq1
  · intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq ((q : ℂ)^2) 1 (q : ℂ)
      (pow_ne_zero 2 hqC) one_ne_zero (by ring) n]
    rw [show (q : ℂ)^2 / (q : ℂ) = (q : ℂ) by
      field_simp [hqC] <;> ring, ← zpow_add₀ hqC]
    simp only [tcB, Complex.ofReal_zpow]
    rw [add_comm n (n^2)]

private lemma tc_hasC (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (tcC q) (thetaFour q) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  unfold thetaFour
  refine tc_real_hasSum (-(q : ℂ)) (-(q : ℂ)) (tcC q) ?_ ?_
  · rw [← pow_two, neg_sq]
    exact tc_complex_sq_disk q hq0 hq1
  · intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq (-(q : ℂ)) (-(q : ℂ)) (q : ℂ)
      (neg_ne_zero.mpr hqC) (neg_ne_zero.mpr hqC) (by ring) n]
    rw [show -(q : ℂ) / (q : ℂ) = -1 by
      field_simp [hqC] <;> ring]
    simp only [tcC, Complex.ofReal_mul, Complex.ofReal_zpow,
      Complex.ofReal_neg, Complex.ofReal_one]

private lemma tc_pair_hasSum {f g : ℤ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ℤ × ℤ => f p.1 * g p.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

/-- Parity parameterization of the integer lattice. -/
private def cubicParity : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (2*p.2.1-p.2.2+(p.1.val : ℤ),p.2.2)
  invFun p := (tcResidue p.1 p.2,(p.1+p.2)/2,p.2)
  left_inv p := by
    rcases p with ⟨r,s,t⟩
    have hr0 : 0 ≤ (r.val : ℤ) := by positivity
    have hr2 : (r.val : ℤ) < 2 := by exact_mod_cast r.isLt
    have hm : (2*s-t+(r.val : ℤ)+t)%2 = (r.val : ℤ) := by omega
    have hd : (2*s-t+(r.val : ℤ)+t)/2 = s := by omega
    apply Prod.ext
    · apply Fin.ext
      change Int.toNat ((2*s-t+(r.val : ℤ)+t)%2) = r.val
      rw [hm]
      simp
    · change ((2*s-t+(r.val : ℤ)+t)/2,t) = (s,t)
      rw [hd]
  right_inv p := by
    rcases p with ⟨m,n⟩
    have h0 : 0 ≤ (m+n)%2 := Int.emod_nonneg _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    change (2*((m+n)/2)-n+(Int.toNat ((m+n)%2) : ℤ),n) = (m,n)
    rw [hc]
    apply Prod.ext <;> dsimp <;> omega

private def cubicReflect : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2,p.1+1)
  invFun p := (p.2-1,p.1)
  left_inv p := by rcases p with ⟨s,t⟩; simp
  right_inv p := by rcases p with ⟨s,t⟩; simp

private lemma split_sum (e : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ))
    (w : ℤ × ℤ → ℝ) (hw : Summable w) :
    (∑' p : ℤ × ℤ, w p) =
      (∑' p : ℤ × ℤ, w (e (0,p))) +
      (∑' p : ℤ × ℤ, w (e (1,p))) := by
  let w' : Fin 2 × ℤ × ℤ → ℝ := fun p => w (e p)
  have hw' : Summable w' := (e.summable_iff (f := w)).mpr hw
  calc
    _ = ∑' p : Fin 2 × ℤ × ℤ, w' p := (e.tsum_eq w).symm
    _ = (∑' p : ℤ × ℤ, w' (0,p)) + (∑' p : ℤ × ℤ, w' (1,p)) := by
      rw [hw'.tsum_prod, tsum_fintype, Fin.sum_univ_two]
    _ = _ := rfl

private noncomputable def W (q : ℝ) (p : ℤ × ℤ) : ℝ :=
  tcA q p.1 * tcA (q^3) p.2

private noncomputable def V (q : ℝ) (p : ℤ × ℤ) : ℝ :=
  tcC q p.1 * tcC (q^3) p.2

private noncomputable def B (q : ℝ) (p : ℤ × ℤ) : ℝ :=
  tcB q p.1 * tcB (q^3) p.2

private lemma cube_zpow (q : ℝ) (n : ℤ) :
    (q ^ (3 : ℕ)) ^ n = q ^ ((3 : ℤ)*n) := by
  calc
    (q ^ (3 : ℕ)) ^ n = (q ^ ((3 : ℕ) : ℤ)) ^ n := by
      simp only [zpow_natCast]
    _ = q ^ ((3 : ℤ)*n) := by
      rw [zpow_mul]
      exact congrArg (fun k : ℤ => (q ^ k) ^ n)
        (by decide : ((3 : ℕ) : ℤ) = (3 : ℤ))

private lemma cubic_sign (q : ℝ) (r : Fin 2) (p : ℤ × ℤ) :
    V q (cubicParity (r,p)) =
      (-1 : ℝ) ^ (r.val : ℤ) * W q (cubicParity (r,p)) := by
  rcases p with ⟨s,t⟩
  let m : ℤ := 2*s-t+(r.val : ℤ)
  change ((-1 : ℝ)^m * q^(m^2)) *
      ((-1 : ℝ)^t * (q^3)^(t^2)) =
      (-1 : ℝ)^(r.val : ℤ) * (q^(m^2)*(q^3)^(t^2))
  have hsign : (-1 : ℝ)^m * (-1 : ℝ)^t = (-1 : ℝ)^(r.val : ℤ) := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      show m+t = 2*s+(r.val : ℤ) by dsimp [m]; ring,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      zpow_mul]
    norm_num
  calc
    _ = ((-1 : ℝ)^m * (-1 : ℝ)^t) *
      (q^(m^2)*(q^3)^(t^2)) := by ring
    _ = _ := by rw [hsign]

private lemma cubic_odd (q : ℝ) (hq : q ≠ 0) (p : ℤ × ℤ) :
    W q (cubicParity (1,p)) = q * B q (tcParity (0,p)) := by
  rcases p with ⟨s,t⟩
  change q^((2*s-t+1)^2) * (q^3)^(t^2) =
    q * (q^((s+t+0)^2+(s+t+0)) * (q^3)^((s-t)^2+(s-t)))
  simp only [add_zero]
  calc
    _ = q^((2*s-t+1)^2+3*t^2) := by
      rw [cube_zpow, zpow_add₀ hq]
    _ = q^(1+((s+t)^2+(s+t)+3*((s-t)^2+(s-t)))) := by
      congr 1 <;> ring
    _ = _ := by
      rw [zpow_add₀ hq, zpow_one, zpow_add₀ hq, ← cube_zpow]

private lemma cubic_half_reflection (q : ℝ) (p : ℤ × ℤ) :
    B q (tcParity (1,p)) = B q (tcParity (0,cubicReflect p)) := by
  rcases p with ⟨s,t⟩
  change q^((s+t+1)^2+(s+t+1)) * (q^3)^((s-t)^2+(s-t)) =
    q^((t+(s+1)+0)^2+(t+(s+1)+0)) *
      (q^3)^((t-(s+1))^2+(t-(s+1)))
  simp only [add_zero]
  rw [show s+t+1 = t+(s+1) by ring,
    show (s-t)^2+(s-t) = (t-(s+1))^2+(t-(s+1)) by ring]

/-- Jacobi's degree-three theta identity, by a parity split and a reflection
of the two half-integer lanes of m²+3n². -/
private theorem theta_degree_three (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    thetaThree q * thetaThree (q^3) =
      thetaTwo q * thetaTwo (q^3) + thetaFour q * thetaFour (q^3) := by
  have hq30 : 0 < q^3 := pow_pos hq0 _
  have hq31 : q^3 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hw : HasSum (W q) (thetaThree q * thetaThree (q^3)) :=
    tc_pair_hasSum (tc_hasA q hq0 hq1) (tc_hasA (q^3) hq30 hq31)
  have hv : HasSum (V q) (thetaFour q * thetaFour (q^3)) :=
    tc_pair_hasSum (tc_hasC q hq0 hq1) (tc_hasC (q^3) hq30 hq31)
  have hb : HasSum (B q) (tcBval q * tcBval (q^3)) :=
    tc_pair_hasSum (tc_hasB q hq0 hq1) (tc_hasB (q^3) hq30 hq31)
  have hwsp := split_sum cubicParity (W q) hw.summable
  rw [hw.tsum_eq] at hwsp
  have hvsp := split_sum cubicParity (V q) hv.summable
  rw [hv.tsum_eq] at hvsp
  have hv0 : (∑' p : ℤ × ℤ, V q (cubicParity (0,p))) =
      ∑' p : ℤ × ℤ, W q (cubicParity (0,p)) := by
    apply tsum_congr
    intro p
    simpa using cubic_sign q 0 p
  have hv1 : (∑' p : ℤ × ℤ, V q (cubicParity (1,p))) =
      -(∑' p : ℤ × ℤ, W q (cubicParity (1,p))) := by
    calc
      _ = ∑' p : ℤ × ℤ, (-W q (cubicParity (1,p))) := by
        apply tsum_congr
        intro p
        simpa using cubic_sign q 1 p
      _ = _ := tsum_neg
  rw [hv0,hv1] at hvsp
  have hbsp := split_sum tcParity (B q) hb.summable
  rw [hb.tsum_eq] at hbsp
  have hb1 : (∑' p : ℤ × ℤ, B q (tcParity (1,p))) =
      ∑' p : ℤ × ℤ, B q (tcParity (0,p)) := by
    calc
      _ = ∑' p : ℤ × ℤ, B q (tcParity (0,cubicReflect p)) :=
        tsum_congr (cubic_half_reflection q)
      _ = _ := cubicReflect.tsum_eq (fun p => B q (tcParity (0,p)))
  rw [hb1] at hbsp
  have hodd : (∑' p : ℤ × ℤ, W q (cubicParity (1,p))) =
      q * (∑' p : ℤ × ℤ, B q (tcParity (0,p))) := by
    calc
      _ = ∑' p : ℤ × ℤ, (q * B q (tcParity (0,p))) :=
        tsum_congr (cubic_odd q hq0.ne')
      _ = _ := tsum_mul_left
  have hroot : q^((1:ℝ)/4) * (q^3)^((1:ℝ)/4) = q := by
    rw [← Real.rpow_natCast_mul hq0.le 3 ((1:ℝ)/4), ← Real.rpow_add hq0]
    rw [show (1:ℝ)/4+((3:ℕ):ℝ)*((1:ℝ)/4)=1 by norm_num, Real.rpow_one]
  have htwo : thetaTwo q * thetaTwo (q^3) =
      q * (tcBval q * tcBval (q^3)) := by
    change (q^((1:ℝ)/4)*tcBval q)*((q^3)^((1:ℝ)/4)*tcBval (q^3)) = _
    calc
      _ = (q^((1:ℝ)/4)*(q^3)^((1:ℝ)/4)) *
          (tcBval q*tcBval (q^3)) := by ring
      _ = _ := by rw [hroot]
  rw [htwo]
  linear_combination hwsp - hvsp + 2*hodd - q*hbsp

private lemma K_bridge (x : ℝ) (hx : 0 ≤ x) :
    K x = completeEllipticK (Real.sqrt x) := by
  unfold K completeEllipticK
  rw [Real.sq_sqrt hx]

private lemma nome_bridge (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ellipticNome (Real.sqrt x) = nome x := by
  unfold ellipticNome ratioNome nome
  rw [show RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt x) = Real.sqrt (1-x) by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt hx0.le],
    ← K_bridge (1-x) (by linarith), ← K_bridge x hx0.le]
  congr 1 <;> ring

private lemma powlt31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (k : ℕ) (hk : 0 < k) : q ^ k < 1 :=
  pow_lt_one₀ h0.le h1 hk.ne'

private noncomputable def N31 (q : ℝ) : ℝ :=
  thetaTwo q / q ^ ((1 : ℝ) / 4)

private lemma euler_limit31 {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun m => realQPoch (f m) (f m)) atTop (𝓝 1) := by
  let E := RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk643
  have hE (x : ℝ) : realQPoch x x = (E (x : ℂ)).re := by
    unfold realQPoch qPochhammerInfinity
    dsimp only [E, RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk643]
    congr 1
    apply tprod_congr
    intro n
    simp only [qPochhammerFactor, pow_succ']
  have hc : ContinuousAt E 0 :=
    (RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk_differentiableOn643.differentiableAt
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).continuousAt
  have hfc : Tendsto (fun m => (f m : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hf
  have hlim := (Complex.continuous_re.tendsto (E 0)).comp (hc.tendsto.comp hfc)
  simpa only [Function.comp_def, ← hE, E,
    RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk_zero643,
    Complex.one_re] using hlim

private lemma neg_euler31 (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    realQPoch (-x) x = realQPoch (x ^ 2) (x ^ 2) / realQPoch x x := by
  have hx : |x| < 1 := by simpa [abs_of_pos h0] using h1
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have h : realQPoch x x * realQPoch (-x) x =
      realQPoch (x ^ 2) (x ^ 2) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul, ofReal_realQPoch _ _ hx,
      ofReal_realQPoch _ _ hx2, Complex.ofReal_neg, Complex.ofReal_pow]
    exact qPochhammerInfinity_mul_neg (x : ℂ) (x : ℂ) (by simpa using hx)
  apply (eq_div_iff (realQPoch_pos x x hx hx).ne').2
  simpa only [mul_comm] using h

private lemma N_limit31 {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0))
    (h0 : ∀ n, 0 < f n) (h1 : ∀ n, f n < 1) :
    Tendsto (fun n => N31 (f n)) atTop (𝓝 2) := by
  have hf2 : Tendsto (fun n => f n ^ 2) atTop (𝓝 0) := by
    simpa using hf.pow 2
  have hf4 : Tendsto (fun n => (f n ^ 2) ^ 2) atTop (𝓝 0) := by
    simpa using hf2.pow 2
  have hE2 := euler_limit31 hf2
  have hE4 := euler_limit31 hf4
  have hW : Tendsto (fun n => realQPoch (-(f n ^ 2)) (f n ^ 2))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun n =>
        realQPoch ((f n ^ 2) ^ 2) ((f n ^ 2) ^ 2) /
          realQPoch (f n ^ 2) (f n ^ 2)) atTop (𝓝 (1 : ℝ)) := by
      first | exact hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0)
    exact ht.congr (fun n => (neg_euler31 (f n ^ 2) (pow_pos (h0 n) _)
      (powlt31 (f n) (h0 n) (h1 n) 2 (by norm_num))).symm)
  have hform (n : ℕ) : N31 (f n) =
      2 * realQPoch (f n ^ 2) (f n ^ 2) *
        realQPoch (-(f n ^ 2)) (f n ^ 2) ^ 2 := by
    unfold N31
    rw [thetaTwo_product (f n) (h0 n) (h1 n)]
    apply (div_eq_iff (Real.rpow_pos_of_pos (h0 n) _).ne').2
    ring
  have ht : Tendsto (fun n => 2 * realQPoch (f n ^ 2) (f n ^ 2) *
        realQPoch (-(f n ^ 2)) (f n ^ 2) ^ 2) atTop (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hE2).mul (hW.pow 2)
  exact ht.congr (fun n => (hform n).symm)

private lemma thetaTwo_power31 (q : ℝ) (hq : 0 < q) (k : ℕ) :
    thetaTwo (q ^ k) = q ^ ((k : ℝ) / 4) * N31 (q ^ k) := by
  have hr : (q ^ k) ^ ((1 : ℝ) / 4) = q ^ ((k : ℝ) / 4) := by
    rw [← Real.rpow_natCast_mul hq.le k]
    congr 1
    ring
  unfold N31
  rw [← hr]
  have hp : 0 < (q ^ k) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (pow_pos hq _) _
  field_simp [hp.ne']

-- The multiplier defect is invariant after division by the fourth power
-- of the theta-three ratio. We establish this by exact dyadic descent.
private noncomputable def F (q : ℝ) : ℝ :=
  thetaModulus (q^3)/thetaModulus q +
    thetaComplement (q^3)/thetaComplement q -
    (thetaModulus (q^3)/thetaModulus q)*
      (thetaComplement (q^3)/thetaComplement q)

private noncomputable def G (q : ℝ) : ℝ :=
  (thetaThree q/thetaThree (q^3))^4

private noncomputable def H (q : ℝ) : ℝ := F q/G q

private lemma dup_data (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    let x := thetaTwo (q^2)/thetaThree (q^2)
    thetaModulus q=2*x/(1+x^2) ∧
      thetaComplement q=(1-x^2)/(1+x^2) ∧
      thetaThree q^2=thetaThree (q^2)^2*(1+x^2) := by
  dsimp only
  obtain ⟨h3,h4,h2⟩ := theta_duplication q h0 h1
  obtain ⟨hp2,hp3,hp4⟩ := theta_constants_pos (q^2) (pow_pos h0 _)
    (powlt31 q h0 h1 2 (by norm_num))
  have hs : thetaThree (q^2)^2+thetaTwo (q^2)^2 ≠ 0 :=
    (add_pos (pow_pos hp3 2) (pow_pos hp2 2)).ne'
  have ht : 1+(thetaTwo (q^2)/thetaThree (q^2))^2 ≠ 0 :=
    (show 0 < 1+(thetaTwo (q^2)/thetaThree (q^2))^2 by positivity).ne'
  refine ⟨?_,?_,?_⟩
  · unfold thetaModulus
    rw [h2,h3]
    field_simp [hp3.ne',hs,ht] <;> ring
  · unfold thetaComplement
    rw [h4,h3]
    field_simp [hp3.ne',hs,ht] <;> ring
  · rw [h3]
    field_simp [hp3.ne'] <;> ring

private lemma normalized_cubic (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (thetaTwo q/thetaThree q)*
        (thetaTwo (q^3)/thetaThree (q^3))+
      (thetaFour q/thetaThree q)*
        (thetaFour (q^3)/thetaThree (q^3))=1 := by
  have h := theta_degree_three q h0 h1
  have hn := (theta_constants_pos q h0 h1).2.1.ne'
  have hn3 := (theta_constants_pos (q^3) (pow_pos h0 _)
    (powlt31 q h0 h1 3 (by norm_num))).2.1.ne'
  field_simp [hn,hn3] <;> linear_combination -h

private lemma normalized_quartic (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (thetaTwo q/thetaThree q)^4+(thetaFour q/thetaThree q)^4=1 := by
  have h := theta_quartic q h0 h1
  have hn := (theta_constants_pos q h0 h1).2.1.ne'
  field_simp [hn] <;> linear_combination -h

private lemma scalar_step (x y c d : ℝ) (hx : 0 < x) (hc : 0 < c)
    (hx2 : x^2<1) (hxy : x*y+c*d=1) (hq : x^4+c^4=1) :
    let r := (1+x^2)/(1+y^2)
    let p := (y/x)*r
    let s := ((1-y^2)/(1-x^2))*r
    p+s-p*s=r^2*(y^2/x^2+d^2/c^2-(y^2/x^2)*(d^2/c^2)) := by
  dsimp only
  have hc4 : c^4=1-x^4 := by linarith only [hq]
  have hcd : c*d=1-x*y := by linarith only [hxy]
  have hdc : d^2/c^2=(1-x*y)^2/(1-x^4) := by
    rw [← hc4,← hcd]
    field_simp [hc.ne'] <;> ring
  have hp : 1+x^2 ≠ 0 := (show 0 < 1+x^2 by positivity).ne'
  have hp' : 1+y^2 ≠ 0 := (show 0 < 1+y^2 by positivity).ne'
  have hm : 1-x^2 ≠ 0 := (sub_pos.mpr hx2).ne'
  have h4 : 1-x^4 ≠ 0 := by rw [← hc4]; exact pow_ne_zero 4 hc.ne'
  rw [hdc]
  have hf : 1-x^4=(1-x^2)*(1+x^2) := by ring
  rw [hf]
  field_simp [hx.ne',hp,hp',hm] <;> ring

private theorem FG_step (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ∃ r : ℝ, 0 < r ∧ F q=r^2*F (q^2) ∧ G q=r^2*G (q^2) := by
  have h20 : 0 < q^2 := pow_pos h0 _
  have h21 : q^2<1 := powlt31 q h0 h1 2 (by norm_num)
  have h30 : 0 < q^3 := pow_pos h0 _
  have h31 : q^3<1 := powlt31 q h0 h1 3 (by norm_num)
  have h60 : 0 < (q^2)^3 := pow_pos h20 _
  have h61 : (q^2)^3<1 := powlt31 (q^2) h20 h21 3 (by norm_num)
  let x := thetaTwo (q^2)/thetaThree (q^2)
  let y := thetaTwo ((q^2)^3)/thetaThree ((q^2)^3)
  let c := thetaFour (q^2)/thetaThree (q^2)
  let d := thetaFour ((q^2)^3)/thetaThree ((q^2)^3)
  let r := (1+x^2)/(1+y^2)
  obtain ⟨ha2,ha3,ha4⟩ := theta_constants_pos (q^2) h20 h21
  obtain ⟨hb2,hb3,hb4⟩ := theta_constants_pos ((q^2)^3) h60 h61
  have hx : 0 < x := div_pos ha2 ha3
  have hc : 0 < c := div_pos ha4 ha3
  have hx2 : x^2<1 := by
    have h := (theta_modulus_properties (q^2) h20 h21).2.1
    change thetaTwo (q^2)^2/thetaThree (q^2)^2<1 at h
    simpa only [x,div_pow] using h
  have hr : 0 < r := by dsimp only [r]; positivity
  have hpow : (q^3)^2=(q^2)^3 := by ring
  have hA := dup_data q h0 h1
  have hB := dup_data (q^3) h30 h31
  dsimp only at hA hB
  rw [hpow] at hB
  change thetaModulus q=2*x/(1+x^2) ∧
    thetaComplement q=(1-x^2)/(1+x^2) ∧
    thetaThree q^2=thetaThree (q^2)^2*(1+x^2) at hA
  change thetaModulus (q^3)=2*y/(1+y^2) ∧
    thetaComplement (q^3)=(1-y^2)/(1+y^2) ∧
    thetaThree (q^3)^2=thetaThree ((q^2)^3)^2*(1+y^2) at hB
  have hxplus : 1+x^2 ≠ 0 := (show 0 < 1+x^2 by positivity).ne'
  have hyplus : 1+y^2 ≠ 0 := (show 0 < 1+y^2 by positivity).ne'
  have hxminus : 1-x^2 ≠ 0 := (sub_pos.mpr hx2).ne'
  have hp : thetaModulus (q^3)/thetaModulus q=(y/x)*r := by
    rw [hA.1,hB.1]
    dsimp only [r]
    field_simp [hx.ne',hxplus,hyplus] <;> ring
  have hs : thetaComplement (q^3)/thetaComplement q=
      ((1-y^2)/(1-x^2))*r := by
    rw [hA.2.1,hB.2.1]
    dsimp only [r]
    field_simp [hxplus,hyplus,hxminus] <;> ring
  have hxy : x*y+c*d=1 := normalized_cubic (q^2) h20 h21
  have hquart : x^4+c^4=1 := normalized_quartic (q^2) h20 h21
  have hF2 : F (q^2)=y^2/x^2+d^2/c^2-(y^2/x^2)*(d^2/c^2) := by
    simp only [F,thetaModulus,thetaComplement,x,y,c,d,div_pow]
  have hF : F q=r^2*F (q^2) := by
    -- Keep the second factor grouped as the normalized formula.
    change thetaModulus (q^3)/thetaModulus q+
      thetaComplement (q^3)/thetaComplement q-
        (thetaModulus (q^3)/thetaModulus q)*
          (thetaComplement (q^3)/thetaComplement q)=r^2*F (q^2)
    rw [hp,hs,hF2]
    exact scalar_step x y c d hx hc hx2 hxy hquart
  have hg : (thetaThree q/thetaThree (q^3))^2=
      r*(thetaThree (q^2)/thetaThree ((q^2)^3))^2 := by
    simp only [div_pow]
    rw [hA.2.2,hB.2.2]
    dsimp only [r]
    field_simp [hb3.ne',hyplus] <;> ring
  have hG : G q=r^2*G (q^2) := by
    unfold G
    calc
      _ = ((thetaThree q/thetaThree (q^3))^2)^2 := by ring
      _ = _ := by rw [hg]; ring
  exact ⟨r,hr,hF,hG⟩

private theorem H_step (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    H q=H (q^2) := by
  obtain ⟨r,hr,hF,hG⟩ := FG_step q h0 h1
  unfold H
  rw [hF,hG]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')

private lemma theta_two_ratio (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaTwo (q^3)/thetaTwo q=
      Real.sqrt q*(N31 (q^3)/N31 q) := by
  have h1' : thetaTwo q=q^((1:ℝ)/4)*N31 q := by
    simpa only [pow_one,Nat.cast_one] using thetaTwo_power31 q h0 1
  have h3' : thetaTwo (q^3)=q^((3:ℝ)/4)*N31 (q^3) := by
    simpa only [Nat.cast_ofNat] using thetaTwo_power31 q h0 3
  have hn : N31 q ≠ 0 := by
    unfold N31
    exact div_ne_zero (theta_constants_pos q h0 h1).1.ne'
      (Real.rpow_pos_of_pos h0 _).ne'
  have he : q^((3:ℝ)/4)=Real.sqrt q*q^((1:ℝ)/4) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add h0]
    congr 1 <;> norm_num
  rw [h3',h1',he]
  field_simp [(Real.rpow_pos_of_pos h0 ((1:ℝ)/4)).ne',hn] <;> ring

private theorem FG_equal (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    F q=G q := by
  let u : ℕ → ℝ := fun n => q^(2^n : ℕ)
  have hu0 (n : ℕ) : 0 < u n := pow_pos h0 _
  have hu1 (n : ℕ) : u n < 1 := powlt31 q h0 h1 _ (by positivity)
  have hu : Tendsto u atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ)<2))
  have hstep (n : ℕ) : u (n+1)=u n^2 := by
    change q^(2^(n+1):ℕ)=(q^(2^n:ℕ))^2
    rw [pow_succ,pow_mul]
  have hcomm (n : ℕ) : (q^3)^(2^n:ℕ)=u n^3 := by
    change (q^3)^(2^n:ℕ)=(q^(2^n:ℕ))^3
    simp only [← pow_mul,Nat.mul_comm]
  obtain ⟨h3,h4,_⟩ := theta_dyadic_limits q h0 h1
  obtain ⟨h33',h43',_⟩ := theta_dyadic_limits (q^3) (pow_pos h0 _)
    (powlt31 q h0 h1 3 (by norm_num))
  have h33 : Tendsto (fun n => thetaThree (u n^3)) atTop (𝓝 1) :=
    h33'.congr (fun n => congrArg thetaThree (hcomm n))
  have h43 : Tendsto (fun n => thetaFour (u n^3)) atTop (𝓝 1) :=
    h43'.congr (fun n => congrArg thetaFour (hcomm n))
  have h3u : Tendsto (fun n => thetaThree (u n)) atTop (𝓝 1) := h3
  have h4u : Tendsto (fun n => thetaFour (u n)) atTop (𝓝 1) := h4
  have hN := N_limit31 hu hu0 hu1
  have hu3 : Tendsto (fun n => u n^3) atTop (𝓝 0) := by
    simpa using hu.pow 3
  have hN3 := N_limit31 hu3 (fun n => pow_pos (hu0 n) 3)
    (fun n => powlt31 (u n) (hu0 n) (hu1 n) 3 (by norm_num))
  have hNr : Tendsto (fun n => N31 (u n^3)/N31 (u n)) atTop (𝓝 1) := by
    have ht : Tendsto (fun n => N31 (u n^3)/N31 (u n))
        atTop (𝓝 ((2:ℝ)/2)) :=
      hN3.div hN (by norm_num : (2:ℝ)≠0)
    rwa [show (2:ℝ)/2=1 by norm_num] at ht
  have hsu : Tendsto (fun n => Real.sqrt (u n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0:ℝ)).comp hu
  have h2r : Tendsto (fun n => thetaTwo (u n^3)/thetaTwo (u n)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => Real.sqrt (u n)*(N31 (u n^3)/N31 (u n)))
        atTop (𝓝 0) := by simpa only [zero_mul] using hsu.mul hNr
    exact hh.congr (fun n => (theta_two_ratio (u n) (hu0 n) (hu1 n)).symm)
  have h3r : Tendsto (fun n => thetaThree (u n)/thetaThree (u n^3))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun n => thetaThree (u n)/thetaThree (u n^3))
        atTop (𝓝 ((1:ℝ)/1)) := h3u.div h33 (one_ne_zero : (1:ℝ)≠0)
    rwa [div_one] at ht
  have h4r : Tendsto (fun n => thetaFour (u n^3)/thetaFour (u n))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun n => thetaFour (u n^3)/thetaFour (u n))
        atTop (𝓝 ((1:ℝ)/1)) := h43.div h4u (one_ne_zero : (1:ℝ)≠0)
    rwa [div_one] at ht
  have hm : Tendsto (fun n => thetaModulus (u n^3)/thetaModulus (u n))
      atTop (𝓝 0) := by
    have hh : Tendsto (fun n => ((thetaTwo (u n^3)/thetaTwo (u n))*
        (thetaThree (u n)/thetaThree (u n^3)))^2) atTop (𝓝 0) := by
      simpa using (h2r.mul h3r).pow 2
    apply hh.congr
    intro n
    obtain ⟨hp2,hp3,hp4⟩ := theta_constants_pos (u n) (hu0 n) (hu1 n)
    obtain ⟨hq2,hq3,hq4⟩ := theta_constants_pos (u n^3) (pow_pos (hu0 n) _)
      (powlt31 (u n) (hu0 n) (hu1 n) 3 (by norm_num))
    unfold thetaModulus
    field_simp [hp2.ne',hp3.ne',hq3.ne'] <;> ring
  have hc : Tendsto (fun n => thetaComplement (u n^3)/thetaComplement (u n))
      atTop (𝓝 1) := by
    have hh : Tendsto (fun n => ((thetaFour (u n^3)/thetaFour (u n))*
        (thetaThree (u n)/thetaThree (u n^3)))^2) atTop (𝓝 1) := by
      simpa using (h4r.mul h3r).pow 2
    apply hh.congr
    intro n
    obtain ⟨hp2,hp3,hp4⟩ := theta_constants_pos (u n) (hu0 n) (hu1 n)
    obtain ⟨hq2,hq3,hq4⟩ := theta_constants_pos (u n^3) (pow_pos (hu0 n) _)
      (powlt31 (u n) (hu0 n) (hu1 n) 3 (by norm_num))
    unfold thetaComplement
    field_simp [hp4.ne',hp3.ne',hq3.ne'] <;> ring
  have hF : Tendsto (fun n => F (u n)) atTop (𝓝 1) := by
    simpa only [F,zero_add,zero_mul,sub_zero] using (hm.add hc).sub (hm.mul hc)
  have hG : Tendsto (fun n => G (u n)) atTop (𝓝 1) := by
    simpa only [G,one_pow] using h3r.pow 4
  have hH : Tendsto (fun n => H (u n)) atTop (𝓝 1) := by
    change Tendsto (fun n => F (u n)/G (u n)) atTop (𝓝 1)
    have ht : Tendsto (fun n => F (u n)/G (u n))
        atTop (𝓝 ((1:ℝ)/1)) :=
      hF.div hG (one_ne_zero : (1:ℝ)≠0)
    rwa [div_one] at ht
  have hconst (n : ℕ) : H (u n)=H q := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [hstep,← H_step (u n) (hu0 n) (hu1 n),ih]
  have ht : Tendsto (fun n => H (u n)) atTop (𝓝 (H q)) :=
    tendsto_const_nhds.congr (fun n => (hconst n).symm)
  have he : H q=1 := tendsto_nhds_unique ht hH
  have hg : G q ≠ 0 := by
    unfold G
    exact pow_ne_zero _ (div_ne_zero (theta_constants_pos q h0 h1).2.1.ne'
      (theta_constants_pos (q^3) (pow_pos h0 _)
        (powlt31 q h0 h1 3 (by norm_num))).2.1.ne')
  change F q/G q=1 at he
  simpa only [one_mul] using (div_eq_iff hg).mp he

private theorem parameter_data (a : ℝ) (ha0 : 0 < a) (ha1 : a<1) :
    let q := nome a
    0 < q ∧ q < 1 ∧ Real.sqrt a=thetaModulus q ∧
      Real.sqrt (1-a)=thetaComplement q ∧
      K a=Real.pi/2*thetaThree q^2 := by
  have hk0 := Real.sqrt_pos.2 ha0
  have hk1 : Real.sqrt a<1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [nome_bridge a ha0 ha1] at h
  obtain ⟨hq0,hq1,hk,hc,hK⟩ := h
  unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl at hc
  rw [Real.sq_sqrt ha0.le] at hc
  exact ⟨hq0,hq1,hk,hc,(K_bridge a ha0.le).trans hK⟩

private theorem K_pos' (a : ℝ) (ha0 : 0 < a) (ha1 : a<1) :
    0 < K a := by
  obtain ⟨hq0,hq1,_,_,hK⟩ := parameter_data a ha0 ha1
  rw [hK]
  exact mul_pos (div_pos Real.pi_pos (by norm_num))
    (pow_pos (theta_constants_pos _ hq0 hq1).2.1 _)

private theorem multiplier_forward (a b : ℝ) (hd : Degree 3 a b) :
    (K a/K b)^2=Real.sqrt (b/a)+Real.sqrt ((1-b)/(1-a))-
      Real.sqrt (b*(1-b)/(a*(1-a))) := by
  rcases hd with ⟨ha0,ha1,hb0,hb1,hn⟩
  let q := nome a
  let r := nome b
  obtain ⟨hq0,hq1,ha,hac,hKa⟩ := parameter_data a ha0 ha1
  obtain ⟨hr0,hr1,hb,hbc,hKb⟩ := parameter_data b hb0 hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change 0 < r at hr0
  change r < 1 at hr1
  change r=q^3 at hn
  change Real.sqrt a=thetaModulus q at ha
  change Real.sqrt (1-a)=thetaComplement q at hac
  change Real.sqrt b=thetaModulus r at hb
  change Real.sqrt (1-b)=thetaComplement r at hbc
  change K a=Real.pi/2*thetaThree q^2 at hKa
  change K b=Real.pi/2*thetaThree r^2 at hKb
  have h1 : Real.sqrt (b/a)=thetaModulus r/thetaModulus q := by
    rw [Real.sqrt_div hb0.le,hb,ha]
  have h2 : Real.sqrt ((1-b)/(1-a))=thetaComplement r/thetaComplement q := by
    rw [Real.sqrt_div (sub_nonneg.mpr hb1.le),hbc,hac]
  have h3 : Real.sqrt (b*(1-b)/(a*(1-a)))=
      (thetaModulus r/thetaModulus q)*(thetaComplement r/thetaComplement q) := by
    rw [Real.sqrt_div (mul_nonneg hb0.le (sub_nonneg.mpr hb1.le)),
      Real.sqrt_mul hb0.le,Real.sqrt_mul ha0.le,hb,hbc,ha,hac,
      div_mul_div_comm]
  have hG : (K a/K b)^2=G q := by
    rw [hKa,hKb]
    unfold G
    rw [← hn]
    have hr3 := (theta_constants_pos r hr0 hr1).2.1
    field_simp [Real.pi_ne_zero,hr3.ne'] <;> ring
  rw [h1,h2,h3,hG,hn]
  exact (FG_equal q hq0 hq1).symm

private theorem degree_of_ratio (a b : ℝ)
    (ha0 : 0<a) (ha1 : a<1) (hb0 : 0<b) (hb1 : b<1)
    (hr : 3*(K (1-a)/K a)=K (1-b)/K b) : Degree 3 a b := by
  refine ⟨ha0,ha1,hb0,hb1,?_⟩
  unfold nome
  rw [← Real.exp_nat_mul]
  apply congrArg Real.exp
  simp only [Nat.cast_ofNat,mul_div_assoc]
  rw [← hr]
  ring

theorem finish (a b : ℝ) (ha0 : 0<a) (ha1 : a<1) (hb0 : 0<b) (hb1 : b<1)
    (hr : 3*(K (1-a)/K a)=K (1-b)/K b) :
    9/(K a/K b)^2=Real.sqrt (a/b)+Real.sqrt ((1-a)/(1-b))-
      Real.sqrt (a*(1-a)/(b*(1-b))) := by
  have hac0 : 0 < 1-a := by linarith
  have hac1 : 1-a < 1 := by linarith
  have hbc0 : 0 < 1-b := by linarith
  have hbc1 : 1-b < 1 := by linarith
  have hKa := K_pos' a ha0 ha1
  have hKb := K_pos' b hb0 hb1
  have hKca := K_pos' (1-a) hac0 hac1
  have hKcb := K_pos' (1-b) hbc0 hbc1
  have hprod : 3*K (1-a)*K b=K (1-b)*K a := by
    field_simp [hKa.ne',hKb.ne'] at hr
    linear_combination hr
  have hrec : 3*(K b/K (1-b))=K a/K (1-a) := by
    field_simp [hKca.ne',hKcb.ne'] <;> linear_combination hprod
  have hd : Degree 3 (1-b) (1-a) := by
    apply degree_of_ratio _ _ hbc0 hbc1 hac0 hac1
    simpa only [show 1-(1-b)=b by ring,show 1-(1-a)=a by ring] using hrec
  have hm : K (1-b)/K (1-a)=3/(K a/K b) := by
    field_simp [hKca.ne',hKa.ne',hKb.ne'] <;> linear_combination -hprod
  have he := multiplier_forward (1-b) (1-a) hd
  rw [hm,div_pow] at he
  norm_num only [show (3:ℝ)^2=9 by norm_num] at he
  simpa only [show 1-(1-b)=b by ring,show 1-(1-a)=a by ring,
    mul_comm,add_comm] using he

end E17321b

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 3 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (9 / (m ^ 2)) = (((Real.sqrt (a / b)) + (Real.sqrt ((1 - a) / (1 - b)))) - (Real.sqrt ((a * (1 - a)) / (b * (1 - b))))) := by
  have hr : (3:ℝ)*(RNotes.PartI.Chapter17.K (1-a)/
      RNotes.PartI.Chapter17.K a)=
      RNotes.PartI.Chapter17.K (1-b)/RNotes.PartI.Chapter17.K b := by
    change ((3:ℕ):ℝ)*RNotes.PartI.Chapter17.K (1-a)/
      RNotes.PartI.Chapter17.K a=
      RNotes.PartI.Chapter17.K (1-b)/RNotes.PartI.Chapter17.K b at hdegree
    simpa only [Nat.cast_ofNat,mul_div_assoc] using hdegree
  exact E17321b.finish a b ha0 ha1 hb0 hb1 hr