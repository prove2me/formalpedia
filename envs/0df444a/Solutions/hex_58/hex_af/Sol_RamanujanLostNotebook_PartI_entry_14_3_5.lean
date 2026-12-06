-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_14_3_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:07:40.989906+00:00
-- url     : https://prove2.me/submissions/49f7e4e4-0108-49eb-ba95-c679818348de

import Definitions.hex_b6.hex_af.Def_RamanujanLostNotebook_PartI_ch14_ch14A
import Definitions.hex_03.hex_c2.Def_RamanujanLostNotebook_PartI_ch14_ch14Chi3
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_03.hex_da.Def_RNotes_PartI_Chapter14_Entry_14_3_5
import Definitions.hex_32.hex_77.Def_RNotes_PartIII_Chapter06_EulerDiskContinuity
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_14_3_5`

Title: Two-point integral for the character eta product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.3.5, p. 318.
Follows from: only in part, from `RNotes.PartI.Chapter14.Entry_14_3_5.entry_14_3_5`. Proves the statement def RNotes.PartI.Chapter14.entry_14_3_5: exists F with F' = f(-q)^9/(q f(-q^3)^3) and q^(1/9) * weightedProduct q = exp(F(q)/9); the node's two-point form A(q) = A(q₀) exp((1/9) integral_{q₀}^q) follows by FTC. ch14A/ch14Chi3 definitions were not available locally to compare (the nl says A(x)=x^(1/9) prod (1-x^n)^(n chi3(n))). Confidence medium.
Difference: the node states the identity between two points q and q₀ in (0,1); rnote proves an indefinite-integral form `∃ F : ℂ → ℂ, (∀ q, 0<q<1 → HasDerivAt F (integrand) q) ∧ ∀ q, 0<q<1 → LHS = exp(±F q / c)`, so the two-point form needs F(q) - F(q₀) = ∫_{q₀}^q (fundamental theorem of calculus, using continuity of the integrand on (0,1))
Difference: the node adds conjuncts absent from rnote: `Multipliable` of the real product at q and q₀, positivity of each factor `1 - q^(n+1)`, nonvanishing of `f(-t^3)^3 t` on the interval, and `IntervalIntegrable` of the integrand; rnote's `weightedProduct` is a complex `tprod` (value 1 if not multipliable), so multipliability needs separate proof
Difference: rnote `weightedProduct` is a complex product with `ℤ`-power exponents `(n+1) * chi3 (n+1)`; the node's `ch14A q` is the real analogue times `q^(1/9)`; `chi3` and `eulerF` agree up to naming (`eulerF q = qPochhammerInfinity q q`, rnote `fMinus`)
Difference: the rnote statement is an equation in `ℂ` with `Complex.exp` of a complex interval integral and complex `phi`/`psi`; the node is real: `.re` of the theta values, `Real.exp`, and a real interval integral
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology

-- The two character conventions agree on all three residues.
private lemma p1435_char (n : ℕ) :
    ch14Chi3 n = RNotes.PartI.Chapter14.chi3 n := by
  have hlt := Nat.mod_lt n (by decide : 0 < 3)
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;>
    simp [ch14Chi3, RNotes.PartI.Chapter14.chi3, h]

private lemma p1435_factor_pos (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ) :
    0 < 1 - t^(n+1) :=
  sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by omega))

private lemma p1435_norm_cast (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ‖(t : ℂ)‖ < 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] using ht1

private lemma p1435_weight_bound (n : ℕ) :
    ‖((((n+1 : ℕ) : ℤ)*ch14Chi3 (n+1) : ℤ) : ℝ)‖ ≤ ((n+1 : ℕ) : ℝ) := by
  have hc : ‖(ch14Chi3 (n+1) : ℝ)‖ ≤ 1 := by
    unfold ch14Chi3
    split_ifs <;> norm_num
  rw [Int.cast_mul, Int.cast_natCast, norm_mul,
    show ‖((n+1 : ℕ) : ℝ)‖ = ((n+1 : ℕ) : ℝ) by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (n+1))]]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (n+1))

-- The factor logarithm is O(t^(n+1)); after multiplying by the
-- integer weight, the majorant is a summable polynomial-geometric series.
private lemma p1435_log_summable (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    Summable (fun n : ℕ =>
      Real.log ((1-t^(n+1))^(((n+1 : ℕ) : ℤ)*ch14Chi3 (n+1)))) := by
  have ht : ‖t‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_pos ht0] using ht1
  have hg : Summable (fun n : ℕ => (n : ℝ)^1*t^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 ht
  have hg' : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)*t^(n+1)) := by
    simpa only [pow_one] using (summable_nat_add_iff 1).2 hg
  apply (hg'.mul_left (3/2 : ℝ)).of_norm_bounded_eventually_nat
  have hp : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht1
  filter_upwards [hp.eventually
    (eventually_lt_nhds (show (0 : ℝ) < 1/2 by norm_num))] with n hn
  have hn' : t^(n+1) ≤ 1/2 := by
    exact (pow_le_pow_of_le_one ht0.le ht1.le (Nat.le_succ n)).trans hn.le
  have hnrm : ‖-((t : ℂ)^(n+1))‖ = t^(n+1) := by
    rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  have hb := Complex.norm_log_one_add_half_le_self (hnrm.trans_le hn')
  have he : (1 : ℂ) + -((t : ℂ)^(n+1)) = ((1-t^(n+1) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, ← Complex.ofReal_log (p1435_factor_pos t ht0 ht1 n).le,
    Complex.norm_real, hnrm] at hb
  rw [Real.log_zpow, norm_mul]
  calc
    _ ≤ ((n+1 : ℕ) : ℝ)*((3/2 : ℝ)*t^(n+1)) :=
      mul_le_mul (p1435_weight_bound n) hb (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by ring

-- In addition to convergence this proves strict positivity of A;
-- hence taking norms of the complex exponential identity loses no sign.
private lemma p1435_product_data (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    Multipliable (fun n : ℕ =>
      (1 - t ^ (n + 1)) ^ (((n + 1 : ℕ) : ℤ) * ch14Chi3 (n + 1))) ∧
    0 < ch14A t := by
  let f : ℕ → ℝ := fun n =>
    (1-t^(n+1))^(((n+1 : ℕ) : ℤ)*ch14Chi3 (n+1))
  have hf : ∀ n, 0 < f n := fun n =>
    zpow_pos (p1435_factor_pos t ht0 ht1 n) _
  have hs : Summable (fun n => Real.log (f n)) := p1435_log_summable t ht0 ht1
  refine ⟨Real.multipliable_of_summable_log hf hs, ?_⟩
  change 0 < Real.rpow t (1/9 : ℝ) * (∏' n : ℕ, f n)
  rw [← Real.rexp_tsum_eq_tprod hf hs]
  exact mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.exp_pos _)

-- Transporting a real tprod to C is valid for the literal totalized
-- products as well: ofReal is a multiplicative closed embedding.
private lemma p1435_cast_tprod (f : ℕ → ℝ) :
    ((∏' n : ℕ, f n : ℝ) : ℂ) = ∏' n : ℕ, (f n : ℂ) := by
  exact Function.LeftInverse.map_tprod (g := Complex.ofRealHom) f
    Complex.continuous_ofReal Complex.continuous_re (fun x => Complex.ofReal_re x)

private lemma p1435_A_cast (t : ℝ) :
    (ch14A t : ℂ) = (Real.rpow t (1/9) : ℂ) *
      RNotes.PartI.Chapter14.weightedProduct (t : ℂ) := by
  unfold ch14A RNotes.PartI.Chapter14.weightedProduct
  rw [Complex.ofReal_mul, p1435_cast_tprod]
  apply congrArg (fun z : ℂ => (Real.rpow t (1/9) : ℂ)*z)
  apply tprod_congr
  intro n
  simp [p1435_char, Nat.cast_add]

-- Use the already established literal Euler product continuity and
-- nonvanishing leaf. Its definition uses the same factors with shifted index.
private lemma p1435_euler_eq (z : ℂ) :
    eulerF z = RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct z := by
  unfold eulerF qPochInf RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct
  apply tprod_congr
  intro n
  rw [pow_succ']

private lemma p1435_fMinus_eq (z : ℂ) :
    RNotes.PartI.Chapter14.fMinus z = eulerF z := rfl

private lemma p1435_euler_cont (z : ℂ) (hz : ‖z‖ < 1) :
    ContinuousAt eulerF z := by
  rw [show eulerF = RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct from
    funext p1435_euler_eq]
  exact RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct_continuousAt hz

private lemma p1435_euler_ne (z : ℂ) (hz : ‖z‖ < 1) :
    eulerF z ≠ 0 := by
  rw [p1435_euler_eq]
  exact RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct_ne_zero hz

private lemma p1435_euler_real (t : ℝ) :
    eulerF (t : ℂ) = ((eulerF (t : ℂ)).re : ℂ) := by
  have he : ((∏' n : ℕ, (1-t^(n+1)) : ℝ) : ℂ) = eulerF (t : ℂ) := by
    rw [p1435_cast_tprod, p1435_euler_eq]
    unfold RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct
    apply tprod_congr
    intro n
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  rw [← he, Complex.ofReal_re]

private lemma p1435_euler_real_cube (t : ℝ) :
    eulerF ((t : ℂ)^3) = ((eulerF ((t : ℂ)^3)).re : ℂ) := by
  have he : ((t ^ (3 : ℕ) : ℝ) : ℂ) = (t : ℂ) ^ (3 : ℕ) :=
    Complex.ofReal_pow t 3
  rw [← he]
  exact p1435_euler_real (t ^ (3 : ℕ))

private lemma p1435_cube_norm (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ‖(t : ℂ)^3‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (p1435_norm_cast t ht0 ht1) (by decide)

private lemma p1435_cube_re_ne (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (eulerF ((t : ℂ)^3)).re ≠ 0 := by
  intro he
  apply p1435_euler_ne ((t : ℂ)^3) (p1435_cube_norm t ht0 ht1)
  rw [p1435_euler_real_cube t, he, Complex.ofReal_zero]


end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
theorem solution (q q₀ : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (h00 : 0 < q₀) (h01 : q₀ < 1) :
    Multipliable (fun n : ℕ =>
      (1 - q ^ (n + 1)) ^ (((n + 1 : ℕ) : ℤ) * ch14Chi3 (n + 1))) ∧
    Multipliable (fun n : ℕ =>
      (1 - q₀ ^ (n + 1)) ^ (((n + 1 : ℕ) : ℤ) * ch14Chi3 (n + 1))) ∧
    (∀ n : ℕ, 0 < 1 - q ^ (n + 1)) ∧
    (∀ n : ℕ, 0 < 1 - q₀ ^ (n + 1)) ∧
    (∀ t : ℝ, t ∈ Set.uIcc q₀ q →
      (eulerF ((t : ℂ) ^ 3)).re ^ 3 * t ≠ 0) ∧
    IntervalIntegrable
      (fun t : ℝ =>
        (eulerF (t : ℂ)).re ^ 9 /
          ((eulerF ((t : ℂ) ^ 3)).re ^ 3 * t))
      MeasureTheory.volume q₀ q ∧
    ch14A q = ch14A q₀ *
      Real.exp ((1 / 9 : ℝ) *
        ∫ t in q₀..q,
          (eulerF (t : ℂ)).re ^ 9 /
            ((eulerF ((t : ℂ) ^ 3)).re ^ 3 * t)) := by
  obtain ⟨F, hF, hExp⟩ :=
    RNotes.PartI.Chapter14.Entry_14_3_5.entry_14_3_5
  let G : ℝ → ℝ := fun t => (F (t : ℂ)).re
  let g : ℝ → ℝ := fun t =>
    (eulerF (t : ℂ)).re ^ 9 / ((eulerF ((t : ℂ)^3)).re ^ 3 * t)
  have hdom (t : ℝ) (ht : t ∈ Set.uIcc q₀ q) : 0 < t ∧ t < 1 := by
    rcases Set.mem_uIcc.mp ht with ht | ht
    · exact ⟨h00.trans_le ht.1, ht.2.trans_lt h1⟩
    · exact ⟨h0.trans_le ht.1, ht.2.trans_lt h01⟩
  have hden (t : ℝ) (ht : t ∈ Set.uIcc q₀ q) :
      (eulerF ((t : ℂ)^3)).re ^ 3 * t ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (p1435_cube_re_ne t (hdom t ht).1 (hdom t ht).2))
      (hdom t ht).1.ne'
  have hcont₁ : ContinuousOn (fun t : ℝ => (eulerF (t : ℂ)).re) (Set.uIcc q₀ q) := by
    intro t ht
    have hd := hdom t ht
    have ha : ContinuousAt (fun s : ℝ => (s : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt
    have hb := (p1435_euler_cont _ (p1435_norm_cast t hd.1 hd.2)).comp' ha
    exact (Complex.continuous_re.continuousAt.comp' hb).continuousWithinAt
  have hcont₃ : ContinuousOn (fun t : ℝ => (eulerF ((t : ℂ)^3)).re) (Set.uIcc q₀ q) := by
    intro t ht
    have hd := hdom t ht
    have ha : ContinuousAt (fun s : ℝ => (s : ℂ)^3) t :=
      (Complex.continuous_ofReal.pow 3).continuousAt
    have hb : ContinuousAt (fun s : ℝ => eulerF ((s : ℂ)^3)) t :=
      ContinuousAt.comp' (f := fun s : ℝ => (s : ℂ)^3) (x := t)
        (p1435_euler_cont ((t : ℂ)^3) (p1435_cube_norm t hd.1 hd.2)) ha
    exact (ContinuousAt.comp' (f := fun s : ℝ => eulerF ((s : ℂ)^3)) (x := t)
      Complex.continuous_re.continuousAt hb).continuousWithinAt
  have hcont : ContinuousOn g (Set.uIcc q₀ q) := by
    exact (hcont₁.pow 9).div ((hcont₃.pow 3).mul continuous_id.continuousOn) hden
  have hi : IntervalIntegrable g MeasureTheory.volume q₀ q :=
    hcont.intervalIntegrable
  have hcast (t : ℝ) :
      (g t : ℂ) =
        RNotes.PartI.Chapter14.fMinus (t : ℂ)^9 /
          ((t : ℂ)*RNotes.PartI.Chapter14.fMinus ((t : ℂ)^3)^3) := by
    dsimp only [g]
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_pow,
      ← p1435_euler_real t, ← p1435_euler_real_cube t,
      p1435_fMinus_eq, p1435_fMinus_eq]
    rw [mul_comm ((eulerF ((t : ℂ)^3))^3) (t : ℂ)]
  have hder (t : ℝ) (ht : t ∈ Set.uIcc q₀ q) :
      HasDerivAt G (g t) t := by
    have hd := (hF t (hdom t ht)).real_of_complex
    rw [← hcast t, Complex.ofReal_re] at hd
    exact hd
  have hFTC : (∫ t in q₀..q, g t) = G q - G q₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  have hA (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      ch14A t = Real.exp (G t/9) := by
    have he : (ch14A t : ℂ) = Complex.exp (F (t : ℂ)/9) :=
      (p1435_A_cast t).trans (hExp t ⟨ht0, ht1⟩)
    have hh := congrArg (fun z : ℂ => ‖z‖) he
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (p1435_product_data t ht0 ht1).2, Complex.norm_exp] at hh
    have hre : (F (t : ℂ)/9).re = G t/9 := by
      change (F (t : ℂ)/9).re = (F (t : ℂ)).re/9
      rw [show (9 : ℂ) = ((9 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    rw [hre] at hh
    exact hh
  refine ⟨(p1435_product_data q h0 h1).1, (p1435_product_data q₀ h00 h01).1,
    p1435_factor_pos q h0 h1, p1435_factor_pos q₀ h00 h01, hden, hi, ?_⟩
  change ch14A q = ch14A q₀ * Real.exp ((1/9 : ℝ)*(∫ t in q₀..q, g t))
  rw [hA q h0 h1, hA q₀ h00 h01, hFTC, ← Real.exp_add]
  congr 1
  ring
