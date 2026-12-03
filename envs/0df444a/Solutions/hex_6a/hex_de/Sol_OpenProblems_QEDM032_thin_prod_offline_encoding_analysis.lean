-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_prod_offline_encoding_analysis
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-03T00:51:40.084233+00:00
-- url     : https://prove2.me/submissions/9d81066a-d945-4ba3-a8e2-b799407b630a

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction

set_option maxHeartbeats 4000000

open scoped Real
open Real

namespace OpenProblems.QEDM032

noncomputable section


lemma ThinInst.one_le_N {ε : ℝ} {K : ℕ} (hε : 0 < ε) (x : ThinInst ε K) : 1 ≤ x.N := by
  rcases Nat.eq_zero_or_pos x.N with h | h
  · exfalso
    have hD := x.hD
    have hN0 : (x.N : ℝ) = 0 := by exact_mod_cast h
    rw [hN0, Real.zero_rpow hε.ne'] at hD
    have hpos : (0 : ℝ) < (x.D : ℝ) := by exact_mod_cast hD.1
    linarith [hD.2]
  · exact h


open Real

/-- The platform entropy `H` is Mathlib's binary entropy on `(0,1)`. -/
lemma H_eq_binEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    H x = Real.binEntropy x := by
  unfold H Real.binEntropy
  rw [Real.log_inv, Real.log_inv]
  ring

lemma padLevel_pos (D : ℕ) : 0 < padLevel D := by
  unfold padLevel
  split <;> omega

lemma le_pow_padLevel (D : ℕ) : D ≤ 4 ^ padLevel D := by
  unfold padLevel
  split
  · omega
  · rename_i h
    have hlt : D - 1 < 4 ^ (Nat.log 4 (D - 1) + 1) :=
      Nat.lt_pow_succ_log_self (b := 4) (by norm_num) (D - 1)
    omega

lemma pow_padLevel_sub_one_lt (D : ℕ) (hD : 2 ≤ D) :
    4 ^ (padLevel D - 1) < D := by
  unfold padLevel
  rw [if_neg (by omega)]
  have hpos : D - 1 ≠ 0 := by omega
  have h1 : 4 ^ Nat.log 4 (D - 1) ≤ D - 1 := Nat.pow_log_le_self 4 hpos
  have h2 : Nat.log 4 (D - 1) + 1 - 1 = Nat.log 4 (D - 1) := by omega
  rw [h2]
  omega

lemma padLevel_le_log (D : ℕ) (hD : 2 ≤ D) :
    (padLevel D : ℝ) ≤ Real.log (D : ℝ) / (2 * Real.log 2) + 1 := by
  have hlt := pow_padLevel_sub_one_lt D hD
  have hpos : (0 : ℝ) < (4 : ℝ) ^ (padLevel D - 1) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hlog : Real.log ((4 : ℝ) ^ (padLevel D - 1)) < Real.log (D : ℝ) := by
    apply Real.log_lt_log hpos
    exact_mod_cast hlt
  rw [Real.log_pow] at hlog
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h4] at hlog
  have hm : ((padLevel D - 1 : ℕ) : ℝ) = (padLevel D : ℝ) - 1 := by
    have h1 : 1 ≤ padLevel D := padLevel_pos D
    push_cast [Nat.cast_sub h1]
    ring
  rw [hm] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h' : (padLevel D : ℝ) - 1 < Real.log (D : ℝ) / (2 * Real.log 2) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]
    linarith
  linarith

lemma levelCount_le (c : ℝ) (hc : 1 < c) (D : ℕ) :
    (levelCount c D : ℝ) ≤ (c + 1) * (padLevel D : ℝ) := by
  unfold levelCount
  have hm : (0 : ℝ) ≤ (padLevel D : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (padLevel D : ℝ) := by exact_mod_cast padLevel_pos D
  have hc0 : (0 : ℝ) ≤ c := le_of_lt (lt_trans zero_lt_one hc)
  have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ c * (padLevel D : ℝ) by positivity)
  have hle := Nat.le_ceil (c * (padLevel D : ℝ))
  nlinarith

/-- A two-sided version of Stirling: `n! ≤ e √n (n/e)^n`. -/
lemma factorial_le_exp_sqrt_mul (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * (n / Real.exp 1) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp_apply] at hanti
  have h1 : Stirling.stirlingSeq (k + 1) =
      ((k + 1).factorial : ℝ) / (Real.sqrt (2 * (k + 1 : ℝ)) * ((k + 1 : ℝ) / Real.exp 1) ^ (k + 1)) := by
    simp [Stirling.stirlingSeq]
  rw [h1, Stirling.stirlingSeq_one] at hanti
  have hpos : (0 : ℝ) < Real.sqrt (2 * (k + 1 : ℝ)) * ((k + 1 : ℝ) / Real.exp 1) ^ (k + 1) := by
    positivity
  rw [div_le_iff₀ hpos] at hanti
  have hsimp : Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * (k + 1 : ℝ)) * ((k + 1 : ℝ) / Real.exp 1) ^ (k + 1))
      = Real.exp 1 * Real.sqrt (k + 1 : ℝ) * ((k + 1 : ℝ) / Real.exp 1) ^ (k + 1) := by
    rw [show Real.sqrt (2 * (k + 1 : ℝ)) = Real.sqrt 2 * Real.sqrt (k + 1 : ℝ) from by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]]
    field_simp
  rw [hsimp] at hanti
  push_cast at hanti ⊢
  exact hanti

/-- The ratio of the Stirling main terms is the exponential of `L * H(m/L)`. -/
lemma stirling_ratio_eq (L m : ℕ) (hm : 1 ≤ m) (hmL : m + 1 ≤ L) :
    (((L : ℝ) / Real.exp 1) ^ L) /
        (((m : ℝ) / Real.exp 1) ^ m * (((L - m : ℕ) : ℝ) / Real.exp 1) ^ (L - m))
      = Real.exp ((L : ℝ) * Real.binEntropy ((m : ℝ) / L)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hLmpos : (0 : ℝ) < ((L - m : ℕ) : ℝ) := by
    have : 0 < L - m := by omega
    exact_mod_cast this
  have hE : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hEL : (0 : ℝ) < (L : ℝ) / Real.exp 1 := by positivity
  have hEm : (0 : ℝ) < (m : ℝ) / Real.exp 1 := by positivity
  have hELm : (0 : ℝ) < ((L - m : ℕ) : ℝ) / Real.exp 1 := by positivity
  have hlogE : Real.log (Real.exp 1) = 1 := Real.log_exp 1
  -- rewrite each power as an exponential
  have hLrw : ((L : ℝ) / Real.exp 1) ^ L =
      Real.exp ((L : ℝ) * Real.log ((L : ℝ) / Real.exp 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log hEL]
  have hmrw : ((m : ℝ) / Real.exp 1) ^ m =
      Real.exp ((m : ℝ) * Real.log ((m : ℝ) / Real.exp 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log hEm]
  have hLmrw : (((L - m : ℕ) : ℝ) / Real.exp 1) ^ (L - m) =
      Real.exp (((L - m : ℕ) : ℝ) * Real.log (((L - m : ℕ) : ℝ) / Real.exp 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log hELm]
  rw [hLrw, hmrw, hLmrw]
  rw [← Real.exp_add, ← Real.exp_sub]
  congr 1
  -- now an identity of logarithms
  have hcast : ((L - m : ℕ) : ℝ) = (L : ℝ) - (m : ℝ) := by
    push_cast [Nat.cast_sub (by omega : m ≤ L)]
    ring
  have hbin2 : (L : ℝ) * Real.binEntropy ((m : ℝ) / L) =
      (L : ℝ) * Real.log L - (m : ℝ) * Real.log m -
        ((L - m : ℕ) : ℝ) * Real.log ((L - m : ℕ) : ℝ) := by
    have hone : (1 : ℝ) - (m : ℝ) / L = ((L - m : ℕ) : ℝ) / L := by
      rw [hcast]; field_simp
    unfold Real.binEntropy
    rw [Real.log_inv, Real.log_inv, hone, Real.log_div hmpos.ne' hLpos.ne',
      Real.log_div hLmpos.ne' hLpos.ne', hcast]
    field_simp
    ring
  rw [hbin2]
  rw [Real.log_div hLpos.ne' hE.ne', Real.log_div hmpos.ne' hE.ne',
    Real.log_div hLmpos.ne' hE.ne', hlogE]
  rw [hcast]
  ring

/-- The binomial coefficient is bounded below by the entropy exponential, up to a
polynomial factor. -/
lemma choose_ge_entropy (L m : ℕ) (hm : 1 ≤ m) (hmL : m + 1 ≤ L) :
    (L.choose m : ℝ) ≥
      Real.sqrt (2 * π * L) /
          (Real.exp 1 ^ 2 * Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ))) *
        Real.exp ((L : ℝ) * Real.binEntropy ((m : ℝ) / L)) := by
  have hmle : m ≤ L := by omega
  have hLm1 : 1 ≤ L - m := by omega
  have hL1 : 1 ≤ L := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hLmR : (0 : ℝ) < ((L - m : ℕ) : ℝ) := by exact_mod_cast hLm1
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hE : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hLb := Stirling.le_factorial_stirling L
  have hmb := factorial_le_exp_sqrt_mul m hm
  have hLmb := factorial_le_exp_sqrt_mul (L - m) hLm1
  have hposB : (0 : ℝ) < Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
    positivity
  have hposC : (0 : ℝ) <
      Real.exp 1 * Real.sqrt ((L - m : ℕ) : ℝ) *
        (((L - m : ℕ) : ℝ) / Real.exp 1) ^ (L - m) := by positivity
  rw [Nat.cast_choose ℝ hmle]
  have hstep : (Real.sqrt (2 * π * L) * ((L : ℝ) / Real.exp 1) ^ L) /
        ((Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) *
          (Real.exp 1 * Real.sqrt ((L - m : ℕ) : ℝ) *
            (((L - m : ℕ) : ℝ) / Real.exp 1) ^ (L - m)))
      ≤ (L.factorial : ℝ) / ((m.factorial : ℝ) * ((L - m).factorial : ℝ)) := by
    have hden : (m.factorial : ℝ) * ((L - m).factorial : ℝ) ≤
        (Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) *
          (Real.exp 1 * Real.sqrt ((L - m : ℕ) : ℝ) *
            (((L - m : ℕ) : ℝ) / Real.exp 1) ^ (L - m)) := by
      apply mul_le_mul hmb hLmb (by positivity) (by positivity)
    exact div_le_div₀ (by positivity) hLb (by positivity) hden
  have hkey : (Real.sqrt (2 * π * L) * ((L : ℝ) / Real.exp 1) ^ L) /
        ((Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) *
          (Real.exp 1 * Real.sqrt ((L - m : ℕ) : ℝ) *
            (((L - m : ℕ) : ℝ) / Real.exp 1) ^ (L - m)))
      = Real.sqrt (2 * π * L) /
          (Real.exp 1 ^ 2 * Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ))) *
        Real.exp ((L : ℝ) * Real.binEntropy ((m : ℝ) / L)) := by
    have hkey1 : (Real.sqrt (2 * π * L) * ((L : ℝ) / Real.exp 1) ^ L) /
        ((Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) *
          (Real.exp 1 * Real.sqrt ((L - m : ℕ) : ℝ) *
            (((L - m : ℕ) : ℝ) / Real.exp 1) ^ (L - m)))
        = Real.sqrt (2 * π * L) /
            (Real.exp 1 ^ 2 * Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ))) *
          (((L : ℝ) / Real.exp 1) ^ L /
            (((m : ℝ) / Real.exp 1) ^ m * (((L - m : ℕ) : ℝ) / Real.exp 1) ^ (L - m))) := by
      rw [show Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ)) =
        Real.sqrt (m : ℝ) * Real.sqrt ((L - m : ℕ) : ℝ) from
        Real.sqrt_mul (by positivity) _]
      have hmne : Real.sqrt (m : ℝ) ≠ 0 := by positivity
      have hLmne : Real.sqrt ((L - m : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hkey1, stirling_ratio_eq L m hm hmL]
  rw [← hkey]
  exact hstep

/-- The tangent bound for the binary entropy, from concavity. -/
lemma binEntropy_tangent (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    Real.binEntropy q - Real.binEntropy p ≤ (q - p) * Real.log ((1 - p) / p) := by
  rcases lt_or_eq_of_le hpq with hlt | rfl
  · have hp1 : p < 1 := lt_trans hlt hq
    have hpmem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.le, hp1.le⟩
    have hqmem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hp.le hlt.le, hq.le⟩
    have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => -Real.binEntropy x) :=
      Real.strictConcave_binEntropy.concaveOn.neg
    have hdiff : DifferentiableAt ℝ (fun x => -Real.binEntropy x) p :=
      (Real.differentiableAt_binEntropy hp.ne' hp1.ne).neg
    have hd := ConvexOn.deriv_le_slope hconv hpmem hqmem hlt hdiff
    have hd' : -(Real.log (1 - p) - Real.log p) ≤
        ((-Real.binEntropy q) - (-Real.binEntropy p)) / (q - p) := by
      rw [show (fun x => -Real.binEntropy x) = -Real.binEntropy from rfl] at hd
      rw [deriv.neg, Real.deriv_binEntropy, slope_def_field] at hd
      exact hd
    have hqp : 0 < q - p := by linarith
    have h2 : (Real.binEntropy q - Real.binEntropy p) / (q - p) ≤
        Real.log (1 - p) - Real.log p := by
      rw [show -Real.binEntropy q - -Real.binEntropy p =
        -(Real.binEntropy q - Real.binEntropy p) by ring, neg_div] at hd'
      linarith
    have h3 : Real.binEntropy q - Real.binEntropy p ≤
        (q - p) * (Real.log (1 - p) - Real.log p) := by
      rw [div_le_iff₀ hqp] at h2
      linarith
    have hlogdiv : Real.log (1 - p) - Real.log p = Real.log ((1 - p) / p) := by
      rw [Real.log_div (by linarith : (1 : ℝ) - p ≠ 0) hp.ne']
    rw [hlogdiv] at h3
    exact h3
  · simp

/-- The entropy of `m/L` is at most one unit below `cm/L` times the entropy of `1/c`. -/
lemma level_entropy_bound (c : ℝ) (hc : 2 < c) (m L : ℕ) (hm : 0 < m)
    (hLge : c * (m : ℝ) ≤ (L : ℝ)) (hLlt : (L : ℝ) < c * (m : ℝ) + 1) :
    c * (m : ℝ) * Real.binEntropy (1 / c) - 1 ≤
      (L : ℝ) * Real.binEntropy ((m : ℝ) / L) := by
  have hc0 : 0 < c := by linarith
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hLR : 0 < (L : ℝ) := by nlinarith [hLge, hmR, hc0]
  have hq0 : 0 < 1 / c := by positivity
  have hq1 : 1 / c < 1 := by rw [div_lt_one hc0]; linarith
  have hp0 : 0 < (m : ℝ) / L := by positivity
  have hpq : (m : ℝ) / L ≤ 1 / c := by
    rw [div_le_div_iff₀ hLR hc0]
    nlinarith
  have hp1 : (m : ℝ) / L < 1 := lt_of_le_of_lt hpq hq1
  have hp_ge : 1 / (c + 1) ≤ (m : ℝ) / L := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < c + 1) hLR]
    nlinarith [hLlt, hmR, hm1]
  have hratio : (1 - (m : ℝ) / L) / ((m : ℝ) / L) ≤ c := by
    rw [div_le_iff₀ hp0]
    have h1 : (1 : ℝ) ≤ (m : ℝ) / L * (c + 1) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < c + 1)] at hp_ge
      linarith
    nlinarith
  have hpos_ratio : 0 < (1 - (m : ℝ) / L) / ((m : ℝ) / L) := by
    apply div_pos
    · linarith
    · exact hp0
  have hlog : Real.log ((1 - (m : ℝ) / L) / ((m : ℝ) / L)) ≤ Real.log c :=
    Real.log_le_log hpos_ratio hratio
  have htan := binEntropy_tangent ((m : ℝ) / L) (1 / c) hp0 hpq hq1
  have hmain : Real.binEntropy (1 / c) - Real.binEntropy ((m : ℝ) / L) ≤
      (1 / c - (m : ℝ) / L) * Real.log c := by
    calc Real.binEntropy (1 / c) - Real.binEntropy ((m : ℝ) / L)
        ≤ (1 / c - (m : ℝ) / L) * Real.log ((1 - (m : ℝ) / L) / ((m : ℝ) / L)) := htan
      _ ≤ (1 / c - (m : ℝ) / L) * Real.log c := by
          apply mul_le_mul_of_nonneg_left hlog
          linarith
  have hLsub : (L : ℝ) * (1 / c - (m : ℝ) / L) < 1 / c := by
    have h1 : (L : ℝ) * (1 / c - (m : ℝ) / L) = (L : ℝ) / c - (m : ℝ) := by
      field_simp
    have hdiv : (L : ℝ) / c < (m : ℝ) + 1 / c := by
      rw [div_lt_iff₀ hc0]
      have hc1 : ((m : ℝ) + 1 / c) * c = (m : ℝ) * c + 1 := by field_simp
      nlinarith [hLlt]
    linarith
  have hlogc : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos hc0
  have hlogc1 : (1 / c) * Real.log c ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hc0]
    linarith
  have hfinal : (L : ℝ) * Real.binEntropy (1 / c) -
      (L : ℝ) * Real.binEntropy ((m : ℝ) / L) ≤ 1 := by
    have h1 : (L : ℝ) * (Real.binEntropy (1 / c) - Real.binEntropy ((m : ℝ) / L)) ≤
        (L : ℝ) * ((1 / c - (m : ℝ) / L) * Real.log c) :=
      mul_le_mul_of_nonneg_left hmain hLR.le
    have h2 : (L : ℝ) * ((1 / c - (m : ℝ) / L) * Real.log c) =
        ((L : ℝ) * (1 / c - (m : ℝ) / L)) * Real.log c := by ring
    have h3 : ((L : ℝ) * (1 / c - (m : ℝ) / L)) * Real.log c < (1 / c) * Real.log c := by
      apply mul_lt_mul_of_pos_right hLsub
      exact Real.log_pos (by linarith)
    have h4 : ((L : ℝ) * (1 / c - (m : ℝ) / L)) * Real.log c < 1 := lt_of_lt_of_le h3 hlogc1
    nlinarith
  have hHq : 0 ≤ Real.binEntropy (1 / c) := Real.binEntropy_nonneg hq0.le hq1.le
  nlinarith

/-- `m ≤ C (log D + 1)` for the padded level. -/
lemma padLevel_le_log_one (D : ℕ) (hD : 1 ≤ D) :
    (padLevel D : ℝ) ≤ (3 / (2 * Real.log 2)) * (Real.log (D : ℝ) + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le hD with h1 | h2
  · subst h1
    have hpad : padLevel 1 = 1 := by unfold padLevel; norm_num
    rw [hpad]
    have hlog1 : Real.log (1 : ℝ) = 0 := Real.log_one
    push_cast
    rw [hlog1]
    have : (1 : ℝ) ≤ 3 / (2 * Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.log_two_lt_d9]
    linarith
  · have h := padLevel_le_log D (by omega)
    have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
    have h3 : Real.log (D : ℝ) / (2 * Real.log 2) + 1 ≤
        (3 / (2 * Real.log 2)) * (Real.log (D : ℝ) + 1) := by
      rw [div_add' _ _ _ (by positivity : (2:ℝ) * Real.log 2 ≠ 0)]
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.log 2)]
      field_simp
      nlinarith [hlogD, Real.log_two_lt_d9]
    linarith

/-- `L ≤ C (log D + 1)`. -/
lemma levelCount_le_log_one (c : ℝ) (hc : 1 < c) (D : ℕ) (hD : 1 ≤ D) :
    (levelCount c D : ℝ) ≤ (c + 1) * (3 / (2 * Real.log 2)) * (Real.log (D : ℝ) + 1) := by
  have h1 := levelCount_le c hc D
  have h2 := padLevel_le_log_one D hD
  have hc0 : 0 < c + 1 := by linarith
  calc (levelCount c D : ℝ) ≤ (c + 1) * (padLevel D : ℝ) := h1
    _ ≤ (c + 1) * ((3 / (2 * Real.log 2)) * (Real.log (D : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left h2 hc0.le
    _ = (c + 1) * (3 / (2 * Real.log 2)) * (Real.log (D : ℝ) + 1) := by ring

/-- Polylogarithmic factors are absorbed by any positive power of `N`. -/
lemma exists_polylog_bound (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → (Real.log (N : ℝ) + 1) ^ k ≤ C * (N : ℝ) ^ δ := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    refine ⟨1, by norm_num, fun N hN => ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hN) hδ.le
  · set K : ℝ := (k : ℝ) / δ + 1 with hK
    have hKpos : 0 < K := by rw [hK]; positivity
    refine ⟨K ^ k, by positivity, fun N hN => ?_⟩
    have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR
    have hε : (0 : ℝ) < δ / (k : ℝ) := by positivity
    have hlog := Real.log_le_rpow_div hNpos.le hε
    have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (δ / (k : ℝ)) :=
      Real.one_le_rpow hNR (by positivity)
    have hlog' : Real.log (N : ℝ) ≤ ((k : ℝ) / δ) * (N : ℝ) ^ (δ / (k : ℝ)) := by
      calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (δ / (k : ℝ)) / (δ / (k : ℝ)) := hlog
        _ = ((k : ℝ) / δ) * (N : ℝ) ^ (δ / (k : ℝ)) := by field_simp
    have hsum : Real.log (N : ℝ) + 1 ≤ K * (N : ℝ) ^ (δ / (k : ℝ)) := by
      have h2 : ((k : ℝ) / δ) * (N : ℝ) ^ (δ / (k : ℝ)) + 1 ≤
          K * (N : ℝ) ^ (δ / (k : ℝ)) := by
        rw [hK]
        nlinarith [hpow1]
      linarith
    have hk1 : (Real.log (N : ℝ) + 1) ^ k ≤ (K * (N : ℝ) ^ (δ / (k : ℝ))) ^ k := by
      apply pow_le_pow_left₀ (by linarith) hsum
    calc (Real.log (N : ℝ) + 1) ^ k ≤ (K * (N : ℝ) ^ (δ / (k : ℝ))) ^ k := hk1
      _ = K ^ k * ((N : ℝ) ^ (δ / (k : ℝ))) ^ k := by rw [mul_pow]
      _ = K ^ k * (N : ℝ) ^ δ := by
          have hpow : ((N : ℝ) ^ (δ / (k : ℝ))) ^ k = (N : ℝ) ^ δ := by
            rw [← Real.rpow_mul_natCast hNpos.le (δ / (k : ℝ)) k]
            congr 1
            field_simp
          rw [hpow]



/-- `log 2 < A c` for every `c > 1`. -/
lemma A_gt_log_two {c : ℝ} (hc : 1 < c) : Real.log 2 < A c := by
  have hc0 : 0 < c := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : 0 < 1 / c := by positivity
  have hq1 : 1 / c < 1 := by rw [div_lt_one hc0]; linarith
  have hHle : H (1 / c) ≤ Real.log 2 := by
    rw [H_eq_binEntropy hq0 hq1]
    exact Real.binEntropy_le_log_two
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog5 : (3 / 2) * Real.log 2 < Real.log 5 := by
    have h45 : Real.log 4 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [hlog4] at h45
    linarith
  have h1 : c * ((3 / 2) * Real.log 2) < c * Real.log 5 :=
    mul_lt_mul_of_pos_left hlog5 hc0
  have h2 : c * H (1 / c) ≤ c * Real.log 2 :=
    mul_le_mul_of_nonneg_left hHle hc0.le
  unfold A
  rw [hlog4]
  nlinarith [h1, h2, hc0, hlog2]

/-- If `b c y < 0` with `0 < y < 1`, then `2 < c`. -/
lemma two_lt_of_b_neg {c y : ℝ} (hc : 1 < c) (hy0 : 0 < y) (hy1 : y < 1)
    (hb : b c y < 0) : 2 < c := by
  by_contra hle
  push_neg at hle
  have hc0 : 0 < c := by linarith
  have hy0le : 0 ≤ y := hy0.le
  have hy1le : 0 ≤ 1 - y := by linarith
  have ha0 : 0 < 1 / c := by positivity
  have ha1 : 1 / c < 1 := by rw [div_lt_one hc0]; linarith
  have hconc := Real.strictConcave_binEntropy.concaveOn
  have hmem_a : (1 / c) ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  have hmem_0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hchord := hconc.2 hmem_a hmem_0 hy1le hy0le (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, binEntropy_zero, mul_zero, add_zero] at hchord
  have harg : (1 - y) * (1 / c) = (1 - y) / c := by ring
  rw [harg] at hchord
  have harg0 : 0 < (1 - y) / c := by positivity
  have harg1 : (1 - y) / c < 1 := by rw [div_lt_one hc0]; linarith
  have hH1 : H ((1 - y) / c) = Real.binEntropy ((1 - y) / c) := H_eq_binEntropy harg0 harg1
  have hH2 : H (1 / c) = Real.binEntropy (1 / c) := H_eq_binEntropy ha0 ha1
  have hHle : H (1 / c) ≤ Real.log 2 := by
    rw [hH2]
    exact Real.binEntropy_le_log_two
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : Real.log 2 ≤ (1 / c) * Real.log 4 := by
    rw [hlog4]
    have h1 : (1 : ℝ) ≤ 2 * (1 / c) := by
      rw [show (1 : ℝ) = 2 * (1 / 2) by norm_num]
      exact mul_le_mul_of_nonneg_left (by rw [le_div_iff₀ hc0]; linarith) (by norm_num)
    nlinarith [hlog2]
  have hkey : c * (Real.binEntropy ((1 - y) / c) - Real.binEntropy (1 / c)) ≥
      -y * Real.log 4 := by
    have h4 : -y * Real.binEntropy (1 / c) ≤
        Real.binEntropy ((1 - y) / c) - Real.binEntropy (1 / c) := by linarith
    have h5 : -y * Real.log 2 ≤ -y * Real.binEntropy (1 / c) := by nlinarith [hHle, hy0le]
    have h6 : -y * ((1 / c) * Real.log 4) ≤ -y * Real.log 2 := by nlinarith [hcoef, hy0le]
    have h4' : c * (-y * Real.binEntropy (1 / c)) ≤
        c * (Real.binEntropy ((1 - y) / c) - Real.binEntropy (1 / c)) :=
      mul_le_mul_of_nonneg_left h4 hc0.le
    have h5' : c * (-y * Real.log 2) ≤ c * (-y * Real.binEntropy (1 / c)) :=
      mul_le_mul_of_nonneg_left h5 hc0.le
    have h6' : c * (-y * ((1 / c) * Real.log 4)) ≤ c * (-y * Real.log 2) :=
      mul_le_mul_of_nonneg_left h6 hc0.le
    have h7 : c * (-y * ((1 / c) * Real.log 4)) = -y * Real.log 4 := by
      field_simp
    linarith
  have hnonneg : 0 ≤ b c y := by
    unfold b
    rw [hH1, hH2]
    linarith
  linarith

/-- `γ < 1/4` under the theorem's hypotheses. -/
lemma gamma_lt_quarter {c y γ : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0)
    (hb : b c y < 0)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2)) : γ < 1 / 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hHnonneg : 0 ≤ H y := by
    rw [H_eq_binEntropy hy0 hy1]
    exact Real.binEntropy_nonneg hy0.le hy1.le
  have hlog4nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hy4 : 0 ≤ y * Real.log 4 := mul_nonneg hy0.le hlog4nn
  have hfy : -(1 / 2) * Real.log 2 ≤ f y := by
    unfold f
    linarith
  have hmax : f y ≤ max (f y) (b c y) := le_max_left _ _
  have hneg : -(max (f y) (b c y)) ≤ (1 / 2) * Real.log 2 := by linarith
  have h1 : -(max (f y) (b c y)) / (2 * Real.log 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]
    nlinarith
  linarith



lemma blockCount_le_goodSetCount (c : ℝ) (D : ℕ) :
    (blockCount c D : ℝ) ≤ 288 * (goodSetCount c D : ℝ) := by
  unfold blockCount goodSetCount
  set K : ℕ := Nat.choose (levelCount c D) (padLevel D)
  have hdiv : K = 144 * (K / 144) + K % 144 := (Nat.div_add_mod K 144).symm
  have hmod : K % 144 < 144 := Nat.mod_lt _ (by norm_num)
  have h1 : K ≤ 144 * (K / 144) + 143 := by omega
  have h2 : K / 144 ≤ max 1 (K / 144) := le_max_right _ _
  have h3 : 1 ≤ max 1 (K / 144) := le_max_left _ _
  have h4 : 144 * (K / 144) + 143 ≤ 288 * max 1 (K / 144) := by
    nlinarith
  have h5 : K ≤ 288 * max 1 (K / 144) := le_trans h1 h4
  exact_mod_cast h5

/-- The band-encoding term is `O(N²/D^γ)`. -/
lemma encodingOps_bound (ε c γ : ℝ) (hε : 0 < ε) (hc2 : 2 < c) (hγ : 0 < γ)
    (hAlog : Real.log 2 < A c)
    (hδ : 0 < 1 - ε * (A c / Real.log 2 + γ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (x : ThinInst ε K),
      encodingOps c x.N x.D ≤ C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA0 : 0 < A c := by linarith
  have hc0 : 0 < c := by linarith
  set δv : ℝ := 1 - ε * (A c / Real.log 2 + γ) with hδv
  have hδvpos : 0 < δv := by rw [hδv]; linarith
  -- constants
  obtain ⟨Cp, hCp_nn, hCp⟩ := exists_polylog_bound 2 (δ := δv / 2) (by linarith)
  set Cm : ℝ := 3 / (2 * Real.log 2) with hCm
  have hCm_nn : 0 ≤ Cm := by rw [hCm]; positivity
  set C1 : ℝ := 288 * Real.exp 1 ^ 2 * 25 * Real.exp 1 with hC1
  have hC1_nn : 0 ≤ C1 := by rw [hC1]; positivity
  refine ⟨(C1 * 4 ^ (A c / Real.log 2) * Cm ^ 2 * Cp) * 2 + 1, by positivity, fun K x => ?_⟩
  have hN1 : 1 ≤ x.N := ThinInst.one_le_N hε x
  have hD1 : 1 ≤ x.D := x.hD.1
  have hDR : (0 : ℝ) < (x.D : ℝ) := by exact_mod_cast hD1
  have hNR : (1 : ℝ) ≤ (x.N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (x.N : ℝ) := by linarith
  set m : ℕ := padLevel x.D with hm
  set L : ℕ := levelCount c x.D with hL
  set Kg : ℕ := goodSetCount c x.D with hKg
  set Kk : ℕ := blockCount c x.D with hKk
  set N0 : ℕ := blockSize c x.D with hN0
  have hmpos : 0 < m := by rw [hm]; exact padLevel_pos x.D
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hLge : c * (m : ℝ) ≤ (L : ℝ) := by
    rw [hL, hm, levelCount]
    exact Nat.le_ceil _
  have hLlt : (L : ℝ) < c * (m : ℝ) + 1 := by
    rw [hL, hm, levelCount]
    exact Nat.ceil_lt_add_one (by positivity)
  have hmL : m + 1 ≤ L := by
    have h2 : (2 * (m : ℝ)) < (L : ℝ) := by nlinarith [hLge, hmR, hc2]
    have h2nat : 2 * m < L := by exact_mod_cast h2
    omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by nlinarith
  have hp0 : 0 < (m : ℝ) / (L : ℝ) := by positivity
  have hpq : (m : ℝ) / (L : ℝ) ≤ 1 / c := by
    rw [div_le_div_iff₀ hLpos hc0]
    nlinarith
  have hp1 : (m : ℝ) / (L : ℝ) < 1 := by
    have : (1 : ℝ) / c < 1 := by rw [div_lt_one hc0]; linarith
    linarith
  -- entropy lower bound for the binomial coefficient
  have hchoose := choose_ge_entropy L m (by omega) hmL
  have hH_eq : Real.binEntropy ((m : ℝ) / (L : ℝ)) = H ((m : ℝ) / L) :=
    (H_eq_binEntropy hp0 hp1).symm
  have hchoose' : (Kk : ℝ) ≥
      Real.sqrt (2 * π * L) /
          (Real.exp 1 ^ 2 * Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ))) *
        Real.exp ((L : ℝ) * H ((m : ℝ) / L)) := by
    rw [hKk, hL, hm]
    rw [← hH_eq]
    exact hchoose
  -- entropy comparison
  have hentropyH : c * (m : ℝ) * H (1 / c) - 1 ≤ (L : ℝ) * H ((m : ℝ) / L) := by
    have h1 := level_entropy_bound c hc2 m L hmpos hLge hLlt
    rw [← H_eq_binEntropy (by positivity : (0 : ℝ) < 1 / c)
        (by rw [div_lt_one hc0]; linarith), ← H_eq_binEntropy hp0 hp1] at h1
    exact h1
  -- block size lower bound
  have hN0low : (4 : ℝ) ^ ((c - 1) * (m : ℝ)) ≤ (N0 : ℝ) := by
    rw [hN0, blockSize]
    push_cast
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
    have hcast : ((L - m : ℕ) : ℝ) = (L : ℝ) - (m : ℝ) := by
      push_cast [Nat.cast_sub (by omega : m ≤ L)]
      ring
    rw [hcast]
    nlinarith
  have hN0pos : (0 : ℝ) < (N0 : ℝ) := by
    rw [hN0, blockSize]; positivity
  -- power of 25
  have h25 : (25 : ℝ) ^ L ≤ 25 * (25 : ℝ) ^ (c * (m : ℝ)) := by
    rw [← Real.rpow_natCast]
    calc (25 : ℝ) ^ ((L : ℕ) : ℝ) ≤ (25 : ℝ) ^ (c * (m : ℝ) + 1) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 25)
          linarith
      _ = 25 * (25 : ℝ) ^ (c * (m : ℝ)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 25), Real.rpow_one]
          ring
  -- numerator/block-size estimate
  have hexp_le : Real.exp (-((L : ℝ) * H ((m : ℝ) / L))) ≤
      Real.exp 1 * Real.exp (-(c * (m : ℝ) * H (1 / c))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hnum : (25 : ℝ) ^ L * Real.exp (-((L : ℝ) * H ((m : ℝ) / L))) / (N0 : ℝ) ≤
      25 * Real.exp 1 * Real.exp (2 * (m : ℝ) * A c) := by
    have hstep : (25 : ℝ) ^ L * Real.exp (-((L : ℝ) * H ((m : ℝ) / L))) ≤
        (25 * (25 : ℝ) ^ (c * (m : ℝ))) *
          (Real.exp 1 * Real.exp (-(c * (m : ℝ) * H (1 / c)))) := by
      apply mul_le_mul h25 hexp_le (by positivity) (by positivity)
    have hdiv : (25 : ℝ) ^ L * Real.exp (-((L : ℝ) * H ((m : ℝ) / L))) / (N0 : ℝ) ≤
        ((25 * (25 : ℝ) ^ (c * (m : ℝ))) *
          (Real.exp 1 * Real.exp (-(c * (m : ℝ) * H (1 / c))))) /
          (4 : ℝ) ^ ((c - 1) * (m : ℝ)) := by
      gcongr
    have hrhs : ((25 * (25 : ℝ) ^ (c * (m : ℝ))) *
          (Real.exp 1 * Real.exp (-(c * (m : ℝ) * H (1 / c))))) /
          (4 : ℝ) ^ ((c - 1) * (m : ℝ)) =
        25 * Real.exp 1 * Real.exp (2 * (m : ℝ) * A c) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 25),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      have e1 : Real.exp (Real.log 25 * (c * (m : ℝ))) *
          (Real.exp 1 * Real.exp (-(c * (m : ℝ) * H (1 / c)))) /
          Real.exp (Real.log 4 * ((c - 1) * (m : ℝ))) =
          Real.exp (Real.log 25 * (c * (m : ℝ)) + 1 + -(c * (m : ℝ) * H (1 / c)) -
            Real.log 4 * ((c - 1) * (m : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
        ring_nf
      rw [show 25 * Real.exp (Real.log 25 * (c * (m : ℝ))) *
          (Real.exp 1 * Real.exp (-(c * (m : ℝ) * H (1 / c)))) /
          Real.exp (Real.log 4 * ((c - 1) * (m : ℝ))) =
          25 * (Real.exp (Real.log 25 * (c * (m : ℝ))) *
          (Real.exp 1 * Real.exp (-(c * (m : ℝ) * H (1 / c)))) /
          Real.exp (Real.log 4 * ((c - 1) * (m : ℝ)))) by ring]
      rw [e1]
      rw [show 25 * Real.exp (Real.log 25 * (c * (m : ℝ)) + 1 + -(c * (m : ℝ) * H (1 / c)) -
            Real.log 4 * ((c - 1) * (m : ℝ))) =
          25 * (Real.exp 1 * Real.exp (Real.log 25 * (c * (m : ℝ)) + -(c * (m : ℝ) * H (1 / c)) -
            Real.log 4 * ((c - 1) * (m : ℝ)))) by
        rw [← Real.exp_add]; ring_nf]
      rw [show 25 * (Real.exp 1 * Real.exp (Real.log 25 * (c * (m : ℝ)) + -(c * (m : ℝ) * H (1 / c)) -
            Real.log 4 * ((c - 1) * (m : ℝ)))) =
          25 * Real.exp 1 * Real.exp (Real.log 25 * (c * (m : ℝ)) + -(c * (m : ℝ) * H (1 / c)) -
            Real.log 4 * ((c - 1) * (m : ℝ))) by ring]
      congr 2
      unfold A
      rw [show Real.log 25 = 2 * Real.log 5 by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]
        norm_num]
      rw [Real.log_four_eq]
      ring
    rw [hrhs] at hdiv
    exact hdiv
  -- inverse of Kk
  have hRpos : 0 < Real.sqrt (2 * π * L) /
      (Real.exp 1 ^ 2 * Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ))) *
        Real.exp ((L : ℝ) * H ((m : ℝ) / L)) := by
    have h1 : 0 < Real.sqrt (2 * π * (L : ℝ)) := by
      apply Real.sqrt_pos.mpr
      nlinarith [Real.pi_pos]
    have h2 : 0 < Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ)) := by
      apply Real.sqrt_pos.mpr
      have : (0:ℝ) < ((L - m : ℕ) : ℝ) := by
        have : 0 < L - m := by omega
        exact_mod_cast this
      positivity
    exact mul_pos (div_pos h1 (by positivity)) (Real.exp_pos _)
  have hinv : 1 / (Kk : ℝ) ≤
      Real.exp 1 ^ 2 * Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ)) /
        (Real.sqrt (2 * π * L) * Real.exp ((L : ℝ) * H ((m : ℝ) / L))) := by
    have h := one_div_le_one_div_of_le hRpos hchoose'
    calc 1 / (Kk : ℝ) ≤ 1 / (Real.sqrt (2 * π * L) /
        (Real.exp 1 ^ 2 * Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ))) *
          Real.exp ((L : ℝ) * H ((m : ℝ) / L))) := h
      _ = Real.exp 1 ^ 2 * Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ)) /
        (Real.sqrt (2 * π * L) * Real.exp ((L : ℝ) * H ((m : ℝ) / L))) := by
          field_simp
  -- combine: 25^L / (Kg * N0)
  have hKgpos : 0 < (Kg : ℝ) := by
    have : 0 < Kg := by
      rw [hKg, goodSetCount]
      exact lt_of_lt_of_le (by norm_num : 0 < 1) (le_max_left _ _)
    exact_mod_cast this
  have hKkpos : 0 < (Kk : ℝ) := by
    have : 0 < Kk := by
      rw [hKk, blockCount]
      exact Nat.choose_pos (by omega)
    exact_mod_cast this
  have hKle : (Kk : ℝ) ≤ 288 * (Kg : ℝ) := by
    rw [hKk, hKg]
    exact blockCount_le_goodSetCount c x.D
  have hterm1 : (25 : ℝ) ^ L / ((Kg : ℝ) * (N0 : ℝ)) ≤
      288 * ((25 : ℝ) ^ L / ((Kk : ℝ) * (N0 : ℝ))) := by
    have h25pos : (0 : ℝ) < (25 : ℝ) ^ L := by positivity
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Kg : ℝ) * (N0 : ℝ))]
    have h2 : 288 * ((25 : ℝ) ^ L / ((Kk : ℝ) * (N0 : ℝ))) * ((Kg : ℝ) * (N0 : ℝ)) =
        288 * (25 : ℝ) ^ L * ((Kg : ℝ) / (Kk : ℝ)) := by
      field_simp
    rw [h2]
    have h3 : (1 : ℝ) ≤ 288 * ((Kg : ℝ) / (Kk : ℝ)) := by
      rw [show 288 * ((Kg : ℝ) / (Kk : ℝ)) = 288 * (Kg : ℝ) / (Kk : ℝ) by ring]
      rw [le_div_iff₀ hKkpos]
      linarith
    nlinarith [h3, h25pos]
  have hterm2 : (25 : ℝ) ^ L / ((Kk : ℝ) * (N0 : ℝ)) ≤
      Real.exp 1 ^ 2 * Real.sqrt (m : ℝ) * (25 * Real.exp 1 * Real.exp (2 * (m : ℝ) * A c)) := by
    have h1 : (25 : ℝ) ^ L / ((Kk : ℝ) * (N0 : ℝ)) =
        (25 : ℝ) ^ L * Real.exp (-((L : ℝ) * H ((m : ℝ) / L))) / (N0 : ℝ) * (1 / (Kk : ℝ)) *
          Real.exp ((L : ℝ) * H ((m : ℝ) / L)) := by
      field_simp
      rw [← Real.exp_add]
      simp
    rw [h1]
    have hsqrt_le : Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ)) /
        Real.sqrt (2 * π * L) ≤ Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt (2 * π * L))]
      have h1a : Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ)) ≤
          Real.sqrt (m : ℝ) * Real.sqrt (L : ℝ) := by
        have h1b : ((L - m : ℕ) : ℝ) ≤ (L : ℝ) := by
          have hcast : ((L - m : ℕ) : ℝ) = (L : ℝ) - (m : ℝ) := by
            push_cast [Nat.cast_sub (by omega : m ≤ L)]
            ring
          rw [hcast]; linarith [hmR]
        calc Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ)) ≤ Real.sqrt ((m : ℝ) * (L : ℝ)) := by
              apply Real.sqrt_le_sqrt
              nlinarith [hmR]
          _ = Real.sqrt (m : ℝ) * Real.sqrt (L : ℝ) :=
              Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ)) _
      have h3 : Real.sqrt (2 * π * L) = Real.sqrt (2 * π) * Real.sqrt (L : ℝ) := by
        rw [show (2 * π * (L : ℝ)) = (2 * π) * (L : ℝ) by ring]
        exact Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) _
      have h4 : (1 : ℝ) ≤ Real.sqrt (2 * π) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        apply Real.sqrt_le_sqrt
        nlinarith [Real.pi_gt_three]
      rw [h3]
      have hm_nn : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
      have hL_nn : 0 ≤ Real.sqrt (L : ℝ) := Real.sqrt_nonneg _
      have h5 : Real.sqrt (m : ℝ) * Real.sqrt (L : ℝ) ≤
          Real.sqrt (m : ℝ) * (Real.sqrt (2 * π) * Real.sqrt (L : ℝ)) := by
        have h6 : Real.sqrt (m : ℝ) * 1 ≤ Real.sqrt (m : ℝ) * Real.sqrt (2 * π) :=
          mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg (m : ℝ))
        nlinarith [h6, hL_nn]
      linarith [h1a, h5]
    have hAC : (25 : ℝ) ^ L * Real.exp (-((L : ℝ) * H ((m : ℝ) / L))) / (N0 : ℝ) *
        (1 / (Kk : ℝ)) ≤
        (25 * Real.exp 1 * Real.exp (2 * (m : ℝ) * A c)) *
          (Real.exp 1 ^ 2 * Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ)) /
            (Real.sqrt (2 * π * L) * Real.exp ((L : ℝ) * H ((m : ℝ) / L)))) := by
      exact mul_le_mul hnum hinv (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hAC (Real.exp_pos ((L : ℝ) * H ((m : ℝ) / L))).le
    have hB : (25 * Real.exp 1 * Real.exp (2 * (m : ℝ) * A c)) *
          (Real.exp 1 ^ 2 * Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ)) /
            (Real.sqrt (2 * π * L) * Real.exp ((L : ℝ) * H ((m : ℝ) / L)))) *
          Real.exp ((L : ℝ) * H ((m : ℝ) / L)) =
        (25 * Real.exp 1 * Real.exp (2 * (m : ℝ) * A c)) * Real.exp 1 ^ 2 *
          (Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ)) / Real.sqrt (2 * π * L)) := by
      field_simp
    rw [hB] at h2
    have hC : (25 * Real.exp 1 * Real.exp (2 * (m : ℝ) * A c)) * Real.exp 1 ^ 2 *
          (Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ)) / Real.sqrt (2 * π * L)) ≤
        (25 * Real.exp 1 * Real.exp (2 * (m : ℝ) * A c)) * Real.exp 1 ^ 2 * Real.sqrt (m : ℝ) := by
      apply mul_le_mul_of_nonneg_left hsqrt_le
      positivity
    calc (25 : ℝ) ^ L * Real.exp (-((L : ℝ) * H ((m : ℝ) / L))) / (N0 : ℝ) *
          (1 / (Kk : ℝ)) * Real.exp ((L : ℝ) * H ((m : ℝ) / L))
        ≤ (25 * Real.exp 1 * Real.exp (2 * (m : ℝ) * A c)) * Real.exp 1 ^ 2 *
            (Real.sqrt ((m : ℝ) * ((L - m : ℕ) : ℝ)) / Real.sqrt (2 * π * L)) := h2
      _ ≤ (25 * Real.exp 1 * Real.exp (2 * (m : ℝ) * A c)) * Real.exp 1 ^ 2 * Real.sqrt (m : ℝ) := hC
      _ = Real.exp 1 ^ 2 * Real.sqrt (m : ℝ) * (25 * Real.exp 1 * Real.exp (2 * (m : ℝ) * A c)) := by ring
  have hterm : (25 : ℝ) ^ L / ((Kg : ℝ) * (N0 : ℝ)) ≤
      C1 * Real.sqrt (m : ℝ) * Real.exp (2 * (m : ℝ) * A c) := by
    have h2' : 288 * ((25 : ℝ) ^ L / ((Kk : ℝ) * (N0 : ℝ))) ≤
        288 * (Real.exp 1 ^ 2 * Real.sqrt (m : ℝ) *
          (25 * Real.exp 1 * Real.exp (2 * (m : ℝ) * A c))) :=
      mul_le_mul_of_nonneg_left hterm2 (by norm_num)
    have h3' := le_trans hterm1 h2'
    rw [hC1]
    calc (25 : ℝ) ^ L / ((Kg : ℝ) * (N0 : ℝ))
        ≤ 288 * (Real.exp 1 ^ 2 * Real.sqrt (m : ℝ) *
            (25 * Real.exp 1 * Real.exp (2 * (m : ℝ) * A c))) := h3'
      _ = 288 * Real.exp 1 ^ 2 * 25 * Real.exp 1 * Real.sqrt (m : ℝ) *
            Real.exp (2 * (m : ℝ) * A c) := by ring
  -- encodingOps
  have henc : encodingOps c x.N x.D ≤
      C1 * (m : ℝ) ^ 2 * (x.N : ℝ) * Real.exp (2 * (m : ℝ) * A c) := by
    unfold encodingOps
    rw [← hm, ← hL, ← hKg, ← hN0]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
    have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith [hm1]
    have hsqrt_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have hsq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hmR.le
      have hnn : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
      have hs1 : 1 ≤ Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hm1
      have hstep : Real.sqrt (m : ℝ) * 1 ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_left hs1 hnn
      rw [mul_one] at hstep
      calc Real.sqrt (m : ℝ) ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := hstep
        _ = (Real.sqrt (m : ℝ)) ^ 2 := by ring
        _ = (m : ℝ) := hsq
    have h1 : (m : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      calc (m : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_le_m hmR.le
        _ = (m : ℝ) ^ 2 := by ring
    have h2 : (m : ℝ) * (25 : ℝ) ^ L / ((Kg : ℝ) * (N0 : ℝ)) ≤
        (m : ℝ) * (C1 * Real.sqrt (m : ℝ) * Real.exp (2 * (m : ℝ) * A c)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hterm hmR.le
    calc (m : ℝ) * 25 ^ L * (x.N : ℝ) / ((Kg : ℝ) * (N0 : ℝ))
        = (m : ℝ) * (25 : ℝ) ^ L / ((Kg : ℝ) * (N0 : ℝ)) * (x.N : ℝ) := by ring
      _ ≤ ((m : ℝ) * (C1 * Real.sqrt (m : ℝ) * Real.exp (2 * (m : ℝ) * A c))) *
            (x.N : ℝ) := by
          apply mul_le_mul_of_nonneg_right h2 (le_of_lt hNpos)
      _ = C1 * ((m : ℝ) * Real.sqrt (m : ℝ)) * (x.N : ℝ) *
            Real.exp (2 * (m : ℝ) * A c) := by ring
      _ ≤ C1 * (m : ℝ) ^ 2 * (x.N : ℝ) * Real.exp (2 * (m : ℝ) * A c) := by
          have h3 : 0 ≤ C1 * (x.N : ℝ) * Real.exp (2 * (m : ℝ) * A c) := by positivity
          nlinarith [h1, h3]
  -- absorb the polynomial factor and the D-power
  have hm_le : (m : ℝ) ≤ Cm * (Real.log (x.D : ℝ) + 1) := by
    rw [hm, hCm]
    exact padLevel_le_log_one x.D hD1
  have hlog2lt : Real.log 2 < 1 := by
    have h := Real.log_two_lt_d9
    linarith
  have hfac : 1 ≤ A c / Real.log 2 + γ := by
    have h1 : 1 < A c / Real.log 2 := by
      rw [lt_div_iff₀ hlog2]
      linarith
    linarith
  have hε1 : ε ≤ 1 := by
    have hmul : ε * 1 ≤ ε * (A c / Real.log 2 + γ) :=
      mul_le_mul_of_nonneg_left hfac hε.le
    linarith [hmul, hδ]
  have hlogD_le : Real.log (x.D : ℝ) ≤ Real.log (x.N : ℝ) := by
    apply Real.log_le_log hDR
    calc (x.D : ℝ) ≤ (x.N : ℝ) ^ ε := x.hD.2
      _ ≤ (x.N : ℝ) ^ (1 : ℝ) := by
          exact Real.rpow_le_rpow_of_exponent_le hNR hε1
      _ = (x.N : ℝ) := Real.rpow_one _
  have hm2 : (m : ℝ) ^ 2 ≤ Cm ^ 2 * (Real.log (x.N : ℝ) + 1) ^ 2 := by
    have h1 : (0 : ℝ) ≤ Real.log (x.D : ℝ) + 1 := by
      have h0 : 0 ≤ Real.log (x.D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
      linarith
    have h2 : (0 : ℝ) ≤ Cm := hCm_nn
    have h4 : Real.log (x.D : ℝ) + 1 ≤ Real.log (x.N : ℝ) + 1 := by linarith
    have h3 : (m : ℝ) ≤ Cm * (Real.log (x.N : ℝ) + 1) := by
      calc (m : ℝ) ≤ Cm * (Real.log (x.D : ℝ) + 1) := hm_le
        _ ≤ Cm * (Real.log (x.N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left h4 h2
    have h5 : (0 : ℝ) ≤ Cm * (Real.log (x.N : ℝ) + 1) := by
      have h0 : 0 ≤ Real.log (x.N : ℝ) := Real.log_nonneg hNR
      have : 0 ≤ Real.log (x.N : ℝ) + 1 := by linarith
      exact mul_nonneg h2 this
    have h6 := mul_self_le_mul_self hmR.le h3
    calc (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) := by ring
      _ ≤ (Cm * (Real.log (x.N : ℝ) + 1)) * (Cm * (Real.log (x.N : ℝ) + 1)) := h6
      _ = Cm ^ 2 * (Real.log (x.N : ℝ) + 1) ^ 2 := by ring
  have hpol2 : (m : ℝ) ^ 2 ≤ Cm ^ 2 * Cp * (x.N : ℝ) ^ (δv / 2) := by
    have h1 := hCp x.N hN1
    calc (m : ℝ) ^ 2 ≤ Cm ^ 2 * (Real.log (x.N : ℝ) + 1) ^ 2 := hm2
      _ ≤ Cm ^ 2 * (Cp * (x.N : ℝ) ^ (δv / 2)) := by
          apply mul_le_mul_of_nonneg_left h1 (sq_nonneg Cm)
      _ = Cm ^ 2 * Cp * (x.N : ℝ) ^ (δv / 2) := by ring
  have hexp2 : Real.exp (2 * (m : ℝ) * A c) ≤
      4 ^ (A c / Real.log 2) * (x.D : ℝ) ^ (A c / Real.log 2) := by
    have h1 : Real.exp (2 * (m : ℝ) * A c) = (4 : ℝ) ^ ((m : ℝ) * (A c / Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.log_four_eq]
      congr 1
      field_simp
    rw [h1, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4m_nat : (4 : ℝ) ^ m ≤ 4 * (x.D : ℝ) := by
      rcases eq_or_lt_of_le hD1 with h | h
      · rw [← h] at hm ⊢
        have hpad : padLevel 1 = 1 := by unfold padLevel; norm_num
        rw [hm, hpad]; norm_num
      · have hlt := pow_padLevel_sub_one_lt x.D (by omega)
        have hsplit : (4 : ℝ) ^ m = 4 * 4 ^ (m - 1) := by
          nth_rewrite 1 [show m = (m - 1) + 1 by omega]
          rw [pow_succ]
          ring
        rw [hsplit]
        have hltR : (4 : ℝ) ^ (m - 1) < (x.D : ℝ) := by
          rw [hm]; exact_mod_cast hlt
        nlinarith
    have h4m : (4 : ℝ) ^ (m : ℝ) ≤ 4 * (x.D : ℝ) := by
      rwa [Real.rpow_natCast]
    have h2 : ((4 : ℝ) ^ (m : ℝ)) ^ (A c / Real.log 2) ≤
        (4 * (x.D : ℝ)) ^ (A c / Real.log 2) := by
      exact Real.rpow_le_rpow (by positivity) h4m (by positivity)
    calc ((4 : ℝ) ^ (m : ℝ)) ^ (A c / Real.log 2) ≤ (4 * (x.D : ℝ)) ^ (A c / Real.log 2) := h2
      _ = 4 ^ (A c / Real.log 2) * (x.D : ℝ) ^ (A c / Real.log 2) :=
          Real.mul_rpow (by norm_num) (le_of_lt hDR)
  have hDpow : (x.D : ℝ) ^ (A c / Real.log 2) ≤ (x.N : ℝ) ^ (1 - δv) / (x.D : ℝ) ^ γ := by
    have h1 : (x.D : ℝ) ^ (A c / Real.log 2 + γ) =
        (x.D : ℝ) ^ (A c / Real.log 2) * (x.D : ℝ) ^ γ :=
      Real.rpow_add hDR _ _
    have h2 : (x.D : ℝ) ^ (A c / Real.log 2 + γ) ≤
        (x.N : ℝ) ^ (ε * (A c / Real.log 2 + γ)) := by
      calc (x.D : ℝ) ^ (A c / Real.log 2 + γ) ≤
            ((x.N : ℝ) ^ ε) ^ (A c / Real.log 2 + γ) :=
            Real.rpow_le_rpow (le_of_lt hDR) x.hD.2 (by positivity)
        _ = (x.N : ℝ) ^ (ε * (A c / Real.log 2 + γ)) := by
            rw [← Real.rpow_mul (le_of_lt hNpos)]
    have h3 : ε * (A c / Real.log 2 + γ) = 1 - δv := by rw [hδv]; ring
    rw [h3] at h2
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (x.D : ℝ) ^ γ)]
    calc (x.D : ℝ) ^ (A c / Real.log 2) * (x.D : ℝ) ^ γ
        = (x.D : ℝ) ^ (A c / Real.log 2 + γ) := h1.symm
      _ ≤ (x.N : ℝ) ^ (1 - δv) := h2
  set Cbig : ℝ := C1 * 4 ^ (A c / Real.log 2) * Cm ^ 2 * Cp with hCbig
  have hCbig_nn : 0 ≤ Cbig := by rw [hCbig]; positivity
  have hpow : (x.N : ℝ) ^ (δv / 2) * (x.N : ℝ) * (x.N : ℝ) ^ (1 - δv) =
      (x.N : ℝ) ^ (2 - δv / 2) := by
    have hx1 : (x.N : ℝ) = (x.N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    nth_rewrite 2 [hx1]
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1
    ring
  have hfinal : encodingOps c x.N x.D ≤ Cbig * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := by
    calc encodingOps c x.N x.D ≤
          C1 * (m : ℝ) ^ 2 * (x.N : ℝ) * Real.exp (2 * (m : ℝ) * A c) := henc
      _ ≤ C1 * (Cm ^ 2 * Cp * (x.N : ℝ) ^ (δv / 2)) * (x.N : ℝ) *
            (4 ^ (A c / Real.log 2) * (x.D : ℝ) ^ (A c / Real.log 2)) := by
          calc C1 * (m : ℝ) ^ 2 * (x.N : ℝ) * Real.exp (2 * (m : ℝ) * A c)
              = C1 * (x.N : ℝ) * ((m : ℝ) ^ 2 * Real.exp (2 * (m : ℝ) * A c)) := by ring
            _ ≤ C1 * (x.N : ℝ) * ((Cm ^ 2 * Cp * (x.N : ℝ) ^ (δv / 2)) *
                  (4 ^ (A c / Real.log 2) * (x.D : ℝ) ^ (A c / Real.log 2))) := by
                apply mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul hpol2 hexp2 (by positivity) (by positivity)
            _ = C1 * (Cm ^ 2 * Cp * (x.N : ℝ) ^ (δv / 2)) * (x.N : ℝ) *
                  (4 ^ (A c / Real.log 2) * (x.D : ℝ) ^ (A c / Real.log 2)) := by ring
      _ = Cbig * ((x.N : ℝ) ^ (δv / 2) * (x.N : ℝ) * (x.D : ℝ) ^ (A c / Real.log 2)) := by
          rw [hCbig]; ring
      _ ≤ Cbig * ((x.N : ℝ) ^ (δv / 2) * (x.N : ℝ) *
            ((x.N : ℝ) ^ (1 - δv) / (x.D : ℝ) ^ γ)) := by
          apply mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hDpow (by positivity)
      _ = Cbig * ((x.N : ℝ) ^ (δv / 2) * (x.N : ℝ) * (x.N : ℝ) ^ (1 - δv)) /
            (x.D : ℝ) ^ γ := by ring
      _ = Cbig * (x.N : ℝ) ^ (2 - δv / 2) / (x.D : ℝ) ^ γ := by rw [hpow]
      _ ≤ Cbig * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := by
          rw [mul_div_assoc]
          have h1 : (0 : ℝ) < (x.D : ℝ) ^ γ := by positivity
          have h2 : (x.N : ℝ) ^ (2 - δv / 2) ≤ (x.N : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
          calc Cbig * ((x.N : ℝ) ^ (2 - δv / 2) / (x.D : ℝ) ^ γ)
              ≤ Cbig * ((x.N : ℝ) ^ (2 : ℝ) / (x.D : ℝ) ^ γ) := by
                apply mul_le_mul_of_nonneg_left ?_ hCbig_nn
                exact div_le_div_of_nonneg_right h2 h1.le
            _ = Cbig * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := by rw [Real.rpow_two]
  have hT : (0 : ℝ) ≤ (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ := by positivity
  have hkey : Cbig * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) ≤
      (Cbig * 2 + 1) * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) := by
    have hCT : 0 ≤ Cbig * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := mul_nonneg hCbig_nn hT
    nlinarith [hT, hCT, hCbig_nn]
  calc encodingOps c x.N x.D ≤ Cbig * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := hfinal
    _ ≤ (Cbig * 2 + 1) * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) := hkey



set_option maxHeartbeats 1000000

lemma setupOps_bound (ε c γ : ℝ) (hε : 0 < ε) (hc2 : 2 < c) (hγ : 0 < γ)
    (hγ4 : γ < 1 / 4) (hAlog : Real.log 2 < A c)
    (hδ : 0 < 1 - ε * (A c / Real.log 2 + γ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (x : ThinInst ε K),
      setupOps c x.N x.D x.pairs.length ≤ C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA0 : 0 < A c := by linarith
  have hεS : ε * (A c / Real.log 2 + γ) < 1 := by linarith
  have hε1 : ε ≤ 1 := by
    have hfac : 1 ≤ A c / Real.log 2 + γ := by
      have h1 : 1 < A c / Real.log 2 := by
        rw [lt_div_iff₀ hlog2]
        linarith
      linarith
    have hmul : ε * 1 ≤ ε * (A c / Real.log 2 + γ) :=
      mul_le_mul_of_nonneg_left hfac hε.le
    linarith
  -- constants
  set Cm : ℝ := 3 / (2 * Real.log 2) with hCm
  have hCm_nn : 0 ≤ Cm := by rw [hCm]; positivity
  set δv : ℝ := 1 - ε * (A c / Real.log 2 + γ) with hδv
  have hδvpos : 0 < δv := by rw [hδv]; linarith
  obtain ⟨Cp1, hCp1_nn, hCp1⟩ := exists_polylog_bound 4 (δ := δv / 2) (by linarith)
  obtain ⟨Cp2, hCp2_nn, hCp2⟩ := exists_polylog_bound 1 (δ := 2 - γ) (by linarith)
  obtain ⟨Cp3, hCp3_nn, hCp3⟩ := exists_polylog_bound 2 (δ := (1 / 2 - γ) / 2) (by linarith)
  set K1 : ℝ := (c + 1) ^ 4 * Cm ^ 4 * Cp1 with hK1
  have hK1_nn : 0 ≤ K1 := by rw [hK1]; positivity
  set K2 : ℝ := (c + 1) * Cm * Cp2 with hK2
  have hK2_nn : 0 ≤ K2 := by rw [hK2]; positivity
  set K3 : ℝ := ((c + 1) * Cm) ^ 2 * Cp3 with hK3
  have hK3_nn : 0 ≤ K3 := by rw [hK3]; positivity
  refine ⟨K1 + K2 + K3 + 1, by positivity, fun K x => ?_⟩
  have hN1 : 1 ≤ x.N := ThinInst.one_le_N hε x
  have hD1 : 1 ≤ x.D := x.hD.1
  have hDR : (0 : ℝ) < (x.D : ℝ) := by exact_mod_cast hD1
  have hNR : (1 : ℝ) ≤ (x.N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (x.N : ℝ) := by linarith
  set m : ℕ := padLevel x.D with hm
  set L : ℕ := levelCount c x.D with hL
  set N0 : ℕ := blockSize c x.D with hN0
  have hmpos : 0 < m := by rw [hm]; exact padLevel_pos x.D
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
  have hLge : c * (m : ℝ) ≤ (L : ℝ) := by
    rw [hL, hm, levelCount]
    exact Nat.le_ceil _
  have hLlt : (L : ℝ) < c * (m : ℝ) + 1 := by
    rw [hL, hm, levelCount]
    exact Nat.ceil_lt_add_one (by positivity)
  have hm_le : (m : ℝ) ≤ Cm * (Real.log (x.D : ℝ) + 1) := by
    rw [hm, hCm]
    exact padLevel_le_log_one x.D hD1
  have hL_le : (L : ℝ) ≤ (c + 1) * (m : ℝ) := by nlinarith [hLlt, hm1]
  have hlogD_le : Real.log (x.D : ℝ) ≤ Real.log (x.N : ℝ) := by
    apply Real.log_le_log hDR
    calc (x.D : ℝ) ≤ (x.N : ℝ) ^ ε := x.hD.2
      _ ≤ (x.N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNR hε1
      _ = (x.N : ℝ) := Real.rpow_one _
  have hm_le_N : (m : ℝ) ≤ Cm * (Real.log (x.N : ℝ) + 1) := by
    have h1 : Cm * (Real.log (x.D : ℝ) + 1) ≤ Cm * (Real.log (x.N : ℝ) + 1) := by
      apply mul_le_mul_of_nonneg_left _ hCm_nn
      linarith
    linarith
  have hL_le_N : (L : ℝ) ≤ (c + 1) * Cm * (Real.log (x.N : ℝ) + 1) := by
    nlinarith [hL_le, hm_le_N]
  -- Term 1: N * L^4
  have hT1 : (x.N : ℝ) * (L : ℝ) ^ 4 ≤ K1 * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := by
    have hL4 : (L : ℝ) ^ 4 ≤ ((c + 1) * Cm * (Real.log (x.N : ℝ) + 1)) ^ 4 := by
      apply pow_le_pow_left₀ (by linarith) hL_le_N 4
    have hpoly := hCp1 x.N hN1
    have h1 : (x.N : ℝ) * (L : ℝ) ^ 4 ≤
        (x.N : ℝ) * ((c + 1) * Cm * (Real.log (x.N : ℝ) + 1)) ^ 4 := by
      exact mul_le_mul_of_nonneg_left hL4 (by positivity)
    have h2 : ((c + 1) * Cm * (Real.log (x.N : ℝ) + 1)) ^ 4 =
        (c + 1) ^ 4 * Cm ^ 4 * (Real.log (x.N : ℝ) + 1) ^ 4 := by ring
    have h3 : (x.N : ℝ) * ((c + 1) ^ 4 * Cm ^ 4 * (Real.log (x.N : ℝ) + 1) ^ 4) ≤
        (x.N : ℝ) * ((c + 1) ^ 4 * Cm ^ 4 * (Cp1 * (x.N : ℝ) ^ (δv / 2))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hpoly (by positivity)
    have h4 : (x.N : ℝ) * ((c + 1) ^ 4 * Cm ^ 4 * (Cp1 * (x.N : ℝ) ^ (δv / 2))) =
        K1 * ((x.N : ℝ) ^ (1 + δv / 2)) := by
      rw [hK1]
      have hx1 : (x.N : ℝ) * (x.N : ℝ) ^ (δv / 2) = (x.N : ℝ) ^ (1 + δv / 2) := by
        nth_rewrite 1 [← Real.rpow_one (x.N : ℝ)]
        rw [← Real.rpow_add hNpos]
      calc (x.N : ℝ) * ((c + 1) ^ 4 * Cm ^ 4 * (Cp1 * (x.N : ℝ) ^ (δv / 2)))
          = (c + 1) ^ 4 * Cm ^ 4 * Cp1 * ((x.N : ℝ) * (x.N : ℝ) ^ (δv / 2)) := by ring
        _ = (c + 1) ^ 4 * Cm ^ 4 * Cp1 * (x.N : ℝ) ^ (1 + δv / 2) := by rw [hx1]
    have hexp_le : 1 + δv / 2 ≤ 2 - ε * γ := by
      rw [hδv]
      have h1 : 0 ≤ ε * (A c / Real.log 2 - γ) := by
        apply mul_nonneg hε.le
        have h2 : 1 ≤ A c / Real.log 2 := by
          rw [le_div_iff₀ hlog2]
          linarith
        linarith
      nlinarith
    have hDγ : (x.D : ℝ) ^ γ ≤ (x.N : ℝ) ^ (ε * γ) := by
      calc (x.D : ℝ) ^ γ ≤ ((x.N : ℝ) ^ ε) ^ γ :=
            Real.rpow_le_rpow hDR.le x.hD.2 hγ.le
        _ = (x.N : ℝ) ^ (ε * γ) := by rw [Real.rpow_mul hNpos.le]
    have hdiv : (x.N : ℝ) ^ 2 / (x.N : ℝ) ^ (ε * γ) ≤
        (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ := by
      apply div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos hDR γ) hDγ
    calc (x.N : ℝ) * (L : ℝ) ^ 4
        ≤ (x.N : ℝ) * ((c + 1) * Cm * (Real.log (x.N : ℝ) + 1)) ^ 4 := h1
      _ = (x.N : ℝ) * ((c + 1) ^ 4 * Cm ^ 4 * (Real.log (x.N : ℝ) + 1) ^ 4) := by rw [h2]
      _ ≤ (x.N : ℝ) * ((c + 1) ^ 4 * Cm ^ 4 * (Cp1 * (x.N : ℝ) ^ (δv / 2))) := h3
      _ = K1 * ((x.N : ℝ) ^ (1 + δv / 2)) := h4
      _ ≤ K1 * ((x.N : ℝ) ^ (2 - ε * γ)) := by
          apply mul_le_mul_of_nonneg_left _ hK1_nn
          exact Real.rpow_le_rpow_of_exponent_le hNR hexp_le
      _ = K1 * ((x.N : ℝ) ^ 2 / (x.N : ℝ) ^ (ε * γ)) := by
          rw [Real.rpow_sub hNpos, Real.rpow_two]
      _ ≤ K1 * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := by
          exact mul_le_mul_of_nonneg_left hdiv hK1_nn
  -- Term 2: L * N^2 / N0^2
  have hN0_ge_D : (x.D : ℝ) ≤ (N0 : ℝ) := by
    have hD4 : x.D ≤ 4 ^ m := by rw [hm]; exact le_pow_padLevel x.D
    have h2m : 2 * m < L := by
      have h2mR : (2 : ℝ) * (m : ℝ) < (L : ℝ) := by nlinarith [hLge, hmR, hc2]
      exact_mod_cast h2mR
    have h4L : 4 ^ m ≤ N0 := by
      rw [hN0, blockSize]
      apply Nat.pow_le_pow_right (by norm_num : 0 < 4)
      omega
    exact_mod_cast le_trans hD4 h4L
  have hN0sq : (x.D : ℝ) ^ 2 ≤ (N0 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hN0_ge_D 2
  have hL_le_D : (L : ℝ) ≤ (c + 1) * Cm * Cp2 * (x.D : ℝ) ^ (2 - γ) := by
    have h1 : (L : ℝ) ≤ (c + 1) * Cm * (Real.log (x.D : ℝ) + 1) := by
      nlinarith [hL_le, hm_le]
    have h2 := hCp2 x.D hD1
    have h3 : (c + 1) * Cm * (Real.log (x.D : ℝ) + 1) ≤
        (c + 1) * Cm * (Cp2 * (x.D : ℝ) ^ (2 - γ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using h2
    calc (L : ℝ) ≤ (c + 1) * Cm * (Real.log (x.D : ℝ) + 1) := h1
      _ ≤ (c + 1) * Cm * (Cp2 * (x.D : ℝ) ^ (2 - γ)) := h3
      _ = (c + 1) * Cm * Cp2 * (x.D : ℝ) ^ (2 - γ) := by ring
  have hT2 : (L : ℝ) * (x.N : ℝ) ^ 2 / (N0 : ℝ) ^ 2 ≤
      K2 * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := by
    have hstep1 : (L : ℝ) * (x.N : ℝ) ^ 2 / (N0 : ℝ) ^ 2 ≤
        (L : ℝ) * (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) hN0sq
    have hstep2 : (L : ℝ) * (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ 2 ≤
        ((c + 1) * Cm * Cp2 * (x.D : ℝ) ^ (2 - γ)) * (x.N : ℝ) ^ 2 /
          (x.D : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hL_le_D (by positivity)
    have hstep3 : ((c + 1) * Cm * Cp2 * (x.D : ℝ) ^ (2 - γ)) * (x.N : ℝ) ^ 2 /
          (x.D : ℝ) ^ 2 = K2 * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := by
      rw [hK2]
      have hsub : (x.D : ℝ) ^ (2 - γ) = (x.D : ℝ) ^ 2 / (x.D : ℝ) ^ γ := by
        rw [Real.rpow_sub hDR, Real.rpow_two]
      rw [hsub]
      field_simp
    calc (L : ℝ) * (x.N : ℝ) ^ 2 / (N0 : ℝ) ^ 2
        ≤ (L : ℝ) * (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ 2 := hstep1
      _ ≤ ((c + 1) * Cm * Cp2 * (x.D : ℝ) ^ (2 - γ)) * (x.N : ℝ) ^ 2 /
            (x.D : ℝ) ^ 2 := hstep2
      _ = K2 * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := hstep3
  -- Term 3: L^2 * pairs
  have hL2_le_D : (L : ℝ) ^ 2 ≤
      ((c + 1) * Cm) ^ 2 * Cp3 * (x.D : ℝ) ^ ((1 / 2 - γ) / 2) := by
    have h1 : (L : ℝ) ≤ (c + 1) * Cm * (Real.log (x.D : ℝ) + 1) := by
      nlinarith [hL_le, hm_le]
    have h2 := hCp3 x.D hD1
    have h3 : ((c + 1) * Cm * (Real.log (x.D : ℝ) + 1)) ^ 2 ≤
        ((c + 1) * Cm) ^ 2 * (Cp3 * (x.D : ℝ) ^ ((1 / 2 - γ) / 2)) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left h2 (by positivity)
    calc (L : ℝ) ^ 2 ≤ ((c + 1) * Cm * (Real.log (x.D : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
      _ ≤ ((c + 1) * Cm) ^ 2 * (Cp3 * (x.D : ℝ) ^ ((1 / 2 - γ) / 2)) := h3
      _ = ((c + 1) * Cm) ^ 2 * Cp3 * (x.D : ℝ) ^ ((1 / 2 - γ) / 2) := by ring
  have hpairs : (x.pairs.length : ℝ) ≤ (x.N : ℝ) ^ 2 / Real.sqrt (x.D : ℝ) := x.hP.2
  have hT3 : (L : ℝ) ^ 2 * (x.pairs.length : ℝ) ≤
      K3 * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := by
    have hstep1 : (L : ℝ) ^ 2 * (x.pairs.length : ℝ) ≤
        (L : ℝ) ^ 2 * ((x.N : ℝ) ^ 2 / Real.sqrt (x.D : ℝ)) :=
      mul_le_mul_of_nonneg_left hpairs (by positivity)
    have hsqrt : Real.sqrt (x.D : ℝ) = (x.D : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hstep2 : (L : ℝ) ^ 2 * ((x.N : ℝ) ^ 2 / Real.sqrt (x.D : ℝ)) ≤
        (((c + 1) * Cm) ^ 2 * Cp3 * (x.D : ℝ) ^ ((1 / 2 - γ) / 2)) *
          ((x.N : ℝ) ^ 2 / Real.sqrt (x.D : ℝ)) :=
      mul_le_mul_of_nonneg_right hL2_le_D (by positivity)
    have hratio : (x.D : ℝ) ^ ((1 / 2 - γ) / 2) / (x.D : ℝ) ^ (1 / 2 : ℝ) =
        1 / (x.D : ℝ) ^ ((1 / 2 + γ) / 2) := by
      rw [← Real.rpow_sub hDR]
      rw [show (1 / 2 - γ) / 2 - 1 / 2 = -((1 / 2 + γ) / 2) by ring]
      rw [Real.rpow_neg hDR.le]
      ring
    have hstep3 : (((c + 1) * Cm) ^ 2 * Cp3 * (x.D : ℝ) ^ ((1 / 2 - γ) / 2)) *
          ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ (1 / 2 : ℝ)) =
        K3 * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ ((1 / 2 + γ) / 2)) := by
      rw [hK3]
      calc ((c + 1) * Cm) ^ 2 * Cp3 * (x.D : ℝ) ^ ((1 / 2 - γ) / 2) *
            ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ (1 / 2 : ℝ))
          = ((c + 1) * Cm) ^ 2 * Cp3 * (x.N : ℝ) ^ 2 *
              ((x.D : ℝ) ^ ((1 / 2 - γ) / 2) / (x.D : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = ((c + 1) * Cm) ^ 2 * Cp3 * (x.N : ℝ) ^ 2 *
              (1 / (x.D : ℝ) ^ ((1 / 2 + γ) / 2)) := by rw [hratio]
        _ = ((c + 1) * Cm) ^ 2 * Cp3 * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ ((1 / 2 + γ) / 2)) := by
            ring
    have hstep4 : (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ ((1 / 2 + γ) / 2) ≤
        (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ := by
      apply div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hDR γ)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD1) (by linarith)
    calc (L : ℝ) ^ 2 * (x.pairs.length : ℝ)
        ≤ (L : ℝ) ^ 2 * ((x.N : ℝ) ^ 2 / Real.sqrt (x.D : ℝ)) := hstep1
      _ ≤ (((c + 1) * Cm) ^ 2 * Cp3 * (x.D : ℝ) ^ ((1 / 2 - γ) / 2)) *
            ((x.N : ℝ) ^ 2 / Real.sqrt (x.D : ℝ)) := hstep2
      _ = (((c + 1) * Cm) ^ 2 * Cp3 * (x.D : ℝ) ^ ((1 / 2 - γ) / 2)) *
            ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ (1 / 2 : ℝ)) := by rw [hsqrt]
      _ = K3 * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ ((1 / 2 + γ) / 2)) := hstep3
      _ ≤ K3 * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) :=
          mul_le_mul_of_nonneg_left hstep4 hK3_nn
  -- combine
  have hsum : setupOps c x.N x.D x.pairs.length ≤
      (K1 + K2 + K3) * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := by
    unfold setupOps
    rw [← hL, ← hN0]
    linarith
  have hT : (0 : ℝ) ≤ (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ := by positivity
  have hK123 : 0 ≤ K1 + K2 + K3 := by positivity
  calc setupOps c x.N x.D x.pairs.length
      ≤ (K1 + K2 + K3) * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := hsum
    _ ≤ (K1 + K2 + K3 + 1) * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) := by
        nlinarith [hT, hK123]



theorem encoding_solution (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (x : ThinInst ε K),
      encodingOps c x.N x.D + setupOps c x.N x.D x.pairs.length ≤
        C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc2 : 2 < c := two_lt_of_b_neg hc hy0 hy1 hb
  have hAlog : Real.log 2 < A c := A_gt_log_two hc
  have hγ4 : γ < 1 / 4 := gamma_lt_quarter hy0 hy1 hf hb hγg
  have hδ : 0 < 1 - ε * (A c / Real.log 2 + γ) := by
    have h1 : ε * (A c + γ * Real.log 2) < Real.log 2 := by
      calc ε * (A c + γ * Real.log 2) < ε * (Real.log 2 / ε) :=
            mul_lt_mul_of_pos_left hγε hε
        _ = Real.log 2 := by field_simp
    have h2 : ε * (A c / Real.log 2 + γ) =
        ε * (A c + γ * Real.log 2) / Real.log 2 := by
      field_simp
    have h3 : ε * (A c + γ * Real.log 2) / Real.log 2 < 1 := by
      rw [div_lt_one hlog2]
      exact h1
    rw [h2]
    linarith
  obtain ⟨C1, hC1nn, hC1⟩ := encodingOps_bound ε c γ hε hc2 hγ hAlog hδ
  obtain ⟨C2, hC2nn, hC2⟩ := setupOps_bound ε c γ hε hc2 hγ hγ4 hAlog hδ
  refine ⟨C1 + C2, by positivity, fun K x => ?_⟩
  have h1 := hC1 K x
  have h2 := hC2 K x
  have hT : (0 : ℝ) ≤ (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ := by positivity
  linarith

end
end OpenProblems.QEDM032

open OpenProblems.QEDM032

/-- QED-M032: the band-encoding and setup bound for the offline thin-product algorithm. -/
theorem solution (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (x : ThinInst ε K),
      encodingOps c x.N x.D + setupOps c x.N x.D x.pairs.length ≤
        C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) :=
  encoding_solution ε c y γ hε hc hy0 hy1 hf hb hγ hγg hγε
