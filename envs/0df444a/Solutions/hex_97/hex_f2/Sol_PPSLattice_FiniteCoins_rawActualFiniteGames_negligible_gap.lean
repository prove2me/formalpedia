-- Prove2me | solution 1 for PPSLattice.FiniteCoins.rawActualFiniteGames_negligible_gap
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T01:03:06.500838+00:00
-- url     : https://prove2.me/submissions/0778fbc3-4ae0-4a9d-a068-8d3414eb0c2d

import Definitions.hex_e6.hex_e7.Def_PPSLattice_TotalFiniteConstruction46
import Definitions.hex_40.hex_b3.Def_PPSLattice_RawCipherRecode
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_92.hex_4a.Def_PPSLattice_ppsGame
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_d3.hex_79.Thm_PPSLattice_FiniteCoins_construction46FiniteSkEnc_eventApprox
import Theorems.hex_5b.hex_94.Thm_PPSLattice_FiniteCoins_pmf_acceptance_coins_modulo_le
open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false


open QAlgorithms.Complexity

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice

@[simp] theorem decBin_encBin_checked (n : ℕ) : decBin (encBin n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · have hb (hn : n = 0) : b = true := by
        cases b <;> simp_all
      change decBin (Nat.bit b n).bits = _
      rw [Nat.bits_append_bit n b hb]
      change Nat.bit b (decBin (encBin n)) = _
      rw [ih]
end PPSLattice

open QAlgorithms.Complexity
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace BeyondDS

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2*w.length+2 := by
  have doubled (xs : Str) :
      (xs.flatMap fun b => [b,b]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  simp [selfDelim,doubled]

/-- Each tuple field contributes twice its length and a two-bit separator. -/
theorem tup_length_eq (fields : List Str) :
    (tup fields).length = 2 * ((fields.map List.length).sum + fields.length) := by
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    change (selfDelim w ++ tup ws).length =
      2 * ((w.length :: ws.map List.length).sum + (w :: ws).length)
    simp only [List.length_append,selfDelim_length,ih,List.sum_cons,List.length_cons]
    omega

end BeyondDS

namespace BeyondDS

private theorem length_of_mem_untupAux_le (cur w f : Str) (h : f ∈ untupAux cur w) :
    f.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [untupAux] at h
    | cons c rest =>
      rw [untupAux] at h
      split at h
      · have hrec := length_of_mem_untupAux_le (b :: cur) rest f h
        simp only [List.length_cons] at hrec ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hrec := length_of_mem_untupAux_le [] rest f hm
            simp only [List.length_nil, List.length_cons] at hrec ⊢
            omega
        · have hrec := length_of_mem_untupAux_le cur rest f h
          simp only [List.length_cons] at hrec ⊢
          omega
termination_by w.length

theorem untup_field_length_le (w : Str) (k : ℕ) : ((untup w).getD k []).length ≤ w.length := by
  by_cases h : k < (untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil, Nat.zero_add] using
      length_of_mem_untupAux_le [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

end BeyondDS

namespace PPSLattice

private theorem decBin_lt_two_pow_length (w : Str) : decBin w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change Nat.bit b (decBin w) < 2^(w.length + 1)
    rw [pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

private theorem clog_le_encBin_length (x : ℕ) : Nat.clog 2 x ≤ (encBin x).length := by
  apply Nat.clog_le_of_le_pow
  simpa only [decBin_encBin_checked] using (decBin_lt_two_pow_length (encBin x)).le

private theorem encBin_length_le_of_lt_pow (x width : ℕ) (h : x < 2 ^ width) :
    (encBin x).length ≤ width := by
  induction x using Nat.binaryRec' generalizing width with
  | zero => simp [encBin]
  | bit b x hb ih =>
    cases width with
    | zero =>
      have hz : x = 0 := by
        rw [Nat.bit_val] at h
        omega
      have he : b = true := hb hz
      subst x
      subst b
      norm_num [Nat.bit] at h
    | succ width =>
      have hx : x < 2 ^ width := by
        rw [Nat.bit_val, pow_succ] at h
        omega
      have hlen := ih width hx
      change (Nat.bit b x).bits.length ≤ _
      rw [Nat.bits_append_bit x b hb, List.length_cons]
      exact Nat.succ_le_succ hlen

private theorem adversary_supported_population_size (A : RestrictedDec.Adversary)
    (lam : ℕ) (r : Str × Str) (hr : r ∈ (A.activate lam [] (BeyondDS.tup [])).support) :
    (encBin (decBin ((BeyondDS.untup r.2).getD 0 []))).length ≤ A.p.eval lam := by
  have hm : r.2.length ≤ A.p.eval lam := by
    rw [RestrictedDec.Adversary.activate,PMF.support_map] at hr
    obtain ⟨coins,_,rfl⟩ := hr
    simp only [List.length_take]
    exact min_le_left _ _
  have hl := BeyondDS.untup_field_length_le r.2 0
  exact (encBin_length_le_of_lt_pow _ _ (decBin_lt_two_pow_length _)).trans (hl.trans hm)

/-- The number of field coordinates in the Figure 1 output is bounded by
one polynomial on every population that a given adversary can choose. -/
theorem pps_field_and_dimension_polynomial (P : Params) (c : ℕ) (hP : P.Valid c)
    (A : RestrictedDec.Adversary) :
    ∃ p : Polynomial ℕ, ∀ lam r, r ∈ (A.activate lam [] (BeyondDS.tup [])).support →
      let N := decBin ((BeyondDS.untup r.2).getD 0 [])
      1 ≤ N → Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam ≤ p.eval lam ∧
        P.n lam N ≤ p.eval lam ∧ P.m lam N ≤ p.eval lam := by
  obtain ⟨expN,hNum⟩ := hP.2.1
  let code (a : ℕ × ℕ) := BeyondDS.tup [encNat a.1,encBin a.2]
  let base (a : ℕ × ℕ) := a.1+(encBin a.2).length+3
  have hQ : PolyTimeOn code (fun a => encBin (P.q a.1 a.2)) := hP.2.2.1 P.q (by simp)
  have hbase (a : ℕ × ℕ) : 2 ≤ base a := by dsimp [base]; omega
  have hCode (a : ℕ × ℕ) : (code a).length ≤ (base a)^2 := by
    have he : (code a).length = 2*base a := by
      unfold code base
      rw [BeyondDS.tup_length_eq]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
        List.length_nil,add_zero,encNat,List.length_append,List.length_replicate]
      omega
    rw [he,pow_two]
    exact Nat.mul_le_mul_right _ (hbase a)
  obtain ⟨expQ,hMod⟩ := hQ.outputLength_le_pow_of_inputLength_le_pow base 2 hbase hCode
  let exp := expN+expQ+1
  let polynomial := (X + A.p + C 3 : Polynomial ℕ)^(exp+2)
  refine ⟨polynomial, ?_⟩
  intro lam r hr
  dsimp only
  let N := decBin ((BeyondDS.untup r.2).getD 0 [])
  intro hN
  let b := lam + A.p.eval lam + 3
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hEnc : (encBin N).length ≤ A.p.eval lam := adversary_supported_population_size A lam r hr
  have hClog := (clog_le_encBin_length N).trans hEnc
  have hL : lam ≤ b := by dsimp [b]; omega
  have hC : Nat.clog 2 N ≤ b := by dsimp [b]; omega
  have hBase : base (lam,N) ≤ b := by dsimp [base,b]; omega
  have hq : Nat.clog 2 (P.q lam N) ≤ b^expQ :=
    ((clog_le_encBin_length _).trans (hMod (lam,N))).trans (Nat.pow_le_pow_left hBase _)
  have hn : P.n lam N ≤ b^expN :=
    (hNum lam N hN).1.trans (Nat.pow_le_pow_left (by dsimp [b]; omega) _)
  have hFirst : Nat.clog 2 N * P.m lam N ≤ b^exp := by
    calc
      _ ≤ b * (b^expN * b^expQ) := Nat.mul_le_mul hC (Nat.mul_le_mul hn hq)
      _ = _ := by dsimp [exp]; rw [pow_succ,pow_add,mul_comm]
  have hSecond : P.n lam N * lam ≤ b^exp := by
    refine (Nat.mul_le_mul hn hL).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega)
  have hThird : lam ≤ b^exp := hL.trans (by
    conv_lhs => rw [← pow_one b]
    exact Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega))
  have hThree : 3 ≤ b^2 := by calc
    3 ≤ 2^2 := by decide
    _ ≤ b^2 := Nat.pow_le_pow_left hb _
  simp only [polynomial,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  change Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam ≤ b^(exp+2) ∧
    P.n lam N ≤ b^(exp+2) ∧ P.m lam N ≤ b^(exp+2)
  constructor
  · calc
      _ ≤ b^exp + b^exp + b^exp := Nat.add_le_add (Nat.add_le_add hFirst hSecond) hThird
      _ = b^exp * 3 := by ring
      _ ≤ b^exp * b^2 := Nat.mul_le_mul_left _ hThree
      _ = _ := (pow_add _ _ _).symm
  · constructor
    · exact hn.trans (Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega))
    · refine (Nat.mul_le_mul hn hq).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega)

theorem pps_output_field_count_polynomial (P : Params) (c : ℕ) (hP : P.Valid c)
    (A : RestrictedDec.Adversary) :
    ∃ p : Polynomial ℕ, ∀ lam r, r ∈ (A.activate lam [] (BeyondDS.tup [])).support →
      let N := decBin ((BeyondDS.untup r.2).getD 0 [])
      1 ≤ N → Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam ≤ p.eval lam := by
  obtain ⟨p,h⟩ := pps_field_and_dimension_polynomial P c hP A
  exact ⟨p,fun lam r hr hN => (h lam r hr hN).1⟩

end PPSLattice

open Filter Asymptotics
open scoped Topology
set_option autoImplicit false

namespace PPSLattice

theorem polynomial_eval_le_monomial (p : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range 1]
  simp only [one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by simpa [Finset.mem_range] using hi))

/-- Polynomially many trials of a probability at most `2⁻λ` incur negligible loss. -/
theorem polynomial_times_inverse_pow_two_negligible (p : Polynomial ℕ) :
    NoisyOWMPC.Negligible (fun lam => ((p.eval lam : ℕ) : ℝ) * ((2 : ℝ) ^ lam)⁻¹) := by
  refine ⟨fun _ => by positivity, ?_⟩
  intro c hc
  let d := p.natDegree
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLittle := isLittleO_rpow_exp_pos_mul_atTop ((d : ℝ) + c) hlog
  have hScaled := hLittle.const_mul_left ((p.eval 1 : ℕ) : ℝ)
  have he := hScaled.eventuallyLE.filter_mono tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨max N 1, fun lam hlam => ?_⟩
  have hl1 : 1 ≤ lam := le_trans (le_max_right _ _) hlam
  have hlpos : (0 : ℝ) < lam := by exact_mod_cast (Nat.zero_lt_of_lt hl1)
  have hExp : Real.exp (Real.log 2 * (lam : ℝ)) = (2 : ℝ) ^ lam := by
    simpa only [Real.rpow_natCast] using (Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)
      (lam : ℝ)).symm
  have h := hN lam (le_trans (le_max_left _ _) hlam)
  change ‖((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ ((d : ℝ) + c)‖ ≤
    ‖Real.exp (Real.log 2 * (lam : ℝ))‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    hExp, Real.rpow_add hlpos, Real.rpow_natCast, ← mul_assoc] at h
  have hPower : 0 < (lam : ℝ) ^ c := Real.rpow_pos_of_pos hlpos c
  have hTwo : 0 < (2 : ℝ) ^ lam := by positivity
  rw [Real.rpow_neg hlpos.le, ← one_div]
  apply (le_div_iff₀ hPower).mpr
  change (((p.eval lam : ℕ) : ℝ) * ((2 : ℝ)^lam)⁻¹) * (lam : ℝ)^c ≤ 1
  rw [mul_right_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hTwo).mpr
  have hp : ((p.eval lam : ℕ) : ℝ) ≤ ((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ d := by
    exact_mod_cast polynomial_eval_le_monomial p lam hl1
  simpa using (mul_le_mul_of_nonneg_right hp hPower.le).trans h

/-- The valid-parameter guard estimate is negligible uniformly over an adaptively
chosen nonzero population size. -/
theorem validParams_guard_rate_negligible (P : Params) (c : ℕ) (hP : P.Valid c)
    (population : ℕ → ℕ) (hPop : ∀ l, 1 ≤ population l) :
    NoisyOWMPC.Negligible (fun lam =>
      (lam : ℝ) * (4 * P.B lam (population lam) + 2) / P.q lam (population lam)) := by
  refine ⟨fun _ => by positivity, ?_⟩
  intro exponent hexp
  let k := ⌈exponent⌉₊
  have hk : exponent ≤ (k : ℝ) := Nat.le_ceil exponent
  obtain ⟨N,hN⟩ := hP.2.2.2.2 k
  refine ⟨max N 1, fun lam hlam => ?_⟩
  have h1 : 1 ≤ lam := le_trans (le_max_right _ _) hlam
  have h1R : (1 : ℝ) ≤ lam := by exact_mod_cast h1
  have hpos : (0 : ℝ) < lam := by linarith
  have hq : (0 : ℝ) < P.q lam (population lam) := by
    exact_mod_cast (hP.1 lam (population lam) (hPop lam)).1.pos
  have hp : (0 : ℝ) < (lam : ℝ) ^ exponent := Real.rpow_pos_of_pos hpos exponent
  have hb := hN lam ((le_max_left _ _).trans hlam) (population lam) (hPop lam)
  have hex : (lam : ℝ) ^ exponent ≤ (lam : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1R hk
  rw [Real.rpow_neg hpos.le, ← one_div]
  apply (le_div_iff₀ hp).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hq).mpr
  rw [one_mul]
  calc
    _ ≤ ((lam : ℝ) * (4 * P.B lam (population lam) + 2)) * (lam : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hex (by positivity)
    _ ≤ _ := by
      calc
        _ = (lam : ℝ)^k * lam * (4 * P.B lam (population lam) + 2) := by ring
        _ ≤ _ := hb

end PPSLattice

open QAlgorithms.Complexity
open scoped ENNReal
namespace PPSLattice
namespace EventApprox

theorem refl {α : Type} (p : PMF α) (ε : ℝ≥0∞) : EventApprox p p ε :=
  fun _ => ⟨le_self_add,le_self_add⟩

theorem symm {α : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε) :
    EventApprox q p ε := fun S => (h S).symm

theorem trans {α : Type} {p q r : PMF α} {ε δ : ℝ≥0∞}
    (h₁ : EventApprox p q ε) (h₂ : EventApprox q r δ) :
    EventApprox p r (ε+δ) := by
  intro S
  constructor
  · calc
      _ ≤ q.toOuterMeasure S+ε := (h₁ S).1
      _ ≤ r.toOuterMeasure S+δ+ε := add_le_add (h₂ S).1 le_rfl
      _ = _ := by ac_rfl
  · calc
      _ ≤ q.toOuterMeasure S+δ := (h₂ S).2
      _ ≤ p.toOuterMeasure S+ε+δ := add_le_add (h₁ S).2 le_rfl
      _ = _ := by rw [add_assoc]

theorem map {α β : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε)
    (f : α → β) : EventApprox (p.map f) (q.map f) ε := by
  intro S
  simpa only [PMF.toOuterMeasure_map_apply] using h (f ⁻¹' S)

private theorem pmf_event_finite {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top S

/-- Convert an absolute error bound on real event probabilities to an additive
bound on the mission's ENNReal-valued events. -/
theorem ofReal_error {α : Type} {p q : PMF α} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ S, |(p.toOuterMeasure S).toReal - (q.toOuterMeasure S).toReal| ≤ ε) :
    EventApprox p q (ENNReal.ofReal ε) := by
  intro S
  have hp := pmf_event_finite p S
  have hq := pmf_event_finite q S
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h S)
  constructor
  · apply (ENNReal.toReal_le_toReal hp (ENNReal.add_ne_top.mpr ⟨hq,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith
  · apply (ENNReal.toReal_le_toReal hq (ENNReal.add_ne_top.mpr ⟨hp,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith

private theorem positive_mass_le {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε) :
    (∑' x, (p x-q x)) ≤ ε := by
  classical
  let A : Set α := {x | q x < p x}
  have he : q.toOuterMeasure A + (∑' x, (p x-q x)) = p.toOuterMeasure A := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    apply tsum_congr
    intro x
    by_cases hx : q x < p x
    · simp [A, hx, add_comm (q x), tsub_add_cancel_of_le hx.le]
    · have hle : p x ≤ q x := le_of_not_gt hx
      simp [A, hx, tsub_eq_zero_of_le hle]
  exact (ENNReal.add_le_add_iff_left (pmf_event_finite q A)).1 (by rw [he]; exact h A)

private theorem bind_input_le {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε)
    (k : α → PMF β) (S : Set β) :
    (p.bind k).toOuterMeasure S ≤ (q.bind k).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, (q x + (p x-q x)) * (k x).toOuterMeasure S := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact le_add_tsub
    _ = (∑' x, q x * (k x).toOuterMeasure S) + (∑' x, (p x-q x) * (k x).toOuterMeasure S) := by
      simp_rw [add_mul, ENNReal.tsum_add]
    _ ≤ _ := by
      refine add_le_add le_rfl ((ENNReal.tsum_le_tsum ?_).trans (positive_mass_le h))
      intro x
      calc
        _ ≤ (p x-q x) * (k x).toOuterMeasure Set.univ := by
          gcongr
          exact Set.subset_univ S
        _ = p x - q x := by
          rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), mul_one]

/-- Applying the same randomized kernel to two laws cannot increase their
additive event error. -/
theorem bind_input {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (k : α → PMF β) :
    EventApprox (p.bind k) (q.bind k) ε :=
  fun S => ⟨bind_input_le (fun T => (h T).1) k S,bind_input_le (fun T => (h T).2) k S⟩

private theorem bind_kernel_le {α β : Type} (p : PMF α) (f g : α → PMF β) (ε : ℝ≥0∞)
    (h : ∀ x S, (f x).toOuterMeasure S ≤ (g x).toOuterMeasure S + ε) (S : Set β) :
    (p.bind f).toOuterMeasure S ≤ (p.bind g).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, p x * ((g x).toOuterMeasure S + ε) := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact h x S
    _ = _ := by simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A uniform error bound on each conditional kernel also bounds the error
after averaging over its initial state. -/
theorem bind_kernel {α β : Type} (p : PMF α) {f g : α → PMF β} {ε : ℝ≥0∞}
    (h : ∀ x, EventApprox (f x) (g x) ε) :
    EventApprox (p.bind f) (p.bind g) ε :=
  fun S => ⟨bind_kernel_le p f g ε (fun x T => (h x T).1) S,
    bind_kernel_le p g f ε (fun x T => (h x T).2) S⟩

/-- Sequential sampling adds the error in the input and the uniform error
of the conditional kernel. -/
theorem bind {α β : Type} {p q : PMF α} {f g : α → PMF β} {ε δ : ℝ≥0∞}
    (hpq : EventApprox p q ε) (hfg : ∀ x, EventApprox (f x) (g x) δ) :
    EventApprox (p.bind f) (q.bind g) (ε+δ) :=
  (hpq.bind_input f).trans (bind_kernel q hfg)

/-- Replacing a scalar distribution with an event approximation incurs at
most a linear loss for the mission's actual independent-vector law. -/
theorem iidVec_bound {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (n : ℕ) :
    EventApprox (PPSLattice.iidVec p n) (PPSLattice.iidVec q n) ((n : ℝ≥0∞)*ε) := by
  induction n with
  | zero => exact refl _ _
  | succ n ih =>
    have htail (a : α) : EventApprox
        ((PPSLattice.iidVec p n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((PPSLattice.iidVec q n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((n : ℝ≥0∞)*ε) :=
      EventApprox.map ih (Fin.cons (α:=fun _ : Fin (n+1) => α) a)
    simpa only [PPSLattice.iidVec, Nat.cast_succ, add_mul, one_mul, add_comm ε]
      using EventApprox.bind h htail
end EventApprox
end PPSLattice


open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- One inverse power of two of additive error, in the event-probability codomain. -/
noncomputable def coinError (lam : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1/(2:ℝ)^lam)

theorem EventApprox.weaken_here {α : Type} {p q : PMF α} {a b : ℝ≥0∞}
    (h : EventApprox p q a) (hε : a ≤ b) : EventApprox p q b :=
  fun S => ⟨(h S).1.trans (add_le_add_right hε _),(h S).2.trans (add_le_add_right hε _)⟩

private theorem boolEventMap {α : Type} (p : PMF α) (S : Set α) [DecidablePred (· ∈ S)] :
    (p.map (fun a => decide (a ∈ S))) true = p.toOuterMeasure S := by
  rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  congr 1
  ext a
  simp

theorem unifOr_range_eq_finMap (d : ℕ) [NeZero d] :
    MinSumClust.unifOr (Finset.range d) 0 =
      (PMF.uniformOfFintype (Fin d)).map Fin.val := by
  classical
  have hd : (Finset.range d).Nonempty := ⟨0,Finset.mem_range.mpr (NeZero.pos d)⟩
  rw [MinSumClust.unifOr,dif_pos hd]
  ext x
  rw [PMF.uniformOfFinset_apply,PMF.map_apply,tsum_fintype]
  by_cases hx : x < d
  · rw [Finset.sum_eq_single (⟨x,hx⟩ : Fin d)]
    · simp [hx,PMF.uniformOfFintype_apply]
    · intro a _ hne
      have hne' : x ≠ a.val := fun e => hne (Fin.ext e.symm)
      simp [hne']
    · simp
  · simp only [Finset.mem_range,hx,if_false]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have he : x ≠ r.val := fun he => hx (he ▸ r.isLt)
    simp [he]

theorem finiteNatural_approx_raw (d lam : ℕ) [NeZero d] :
    EventApprox ((AvgPHETH.uniformDist (Nat.clog 2 d+lam)).map (fun w => decBin w%d))
      (MinSumClust.unifOr (Finset.range d) 0) (coinError lam) := by
  classical
  unfold coinError
  rw [unifOr_range_eq_finMap]
  apply EventApprox.ofReal_error (by positivity)
  intro S
  rw [← boolEventMap _ S,← boolEventMap _ S,PMF.map_comp,PMF.map_comp]
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Function.comp_def,Fin.val_mk]
    using pmf_acceptance_coins_modulo_le d lam (fun a => decide (a.val ∈ S))
end PPSLattice.FiniteCoins

open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace PPSLattice.FiniteCoins

private theorem supportedBindCongr {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [show p a = 0 by simpa [PMF.mem_support_iff] using ha,zero_mul,zero_mul]

/-- Statistical comparison of kernels only needs agreement where the current law can sample. -/
theorem eventApprox_bind_kernel_support {α β : Type} (p : PMF α) {f g : α → PMF β} {ε : ℝ≥0∞}
    (h : ∀ a ∈ p.support, EventApprox (f a) (g a) ε) :
    EventApprox (p.bind f) (p.bind g) ε := by
  classical
  let g' (a : α) := if a ∈ p.support then g a else f a
  have he : p.bind g' = p.bind g := supportedBindCongr _ _ _ (fun a ha => by simp only [g',if_pos ha])
  rw [← he]
  apply EventApprox.bind_kernel
  intro a
  by_cases ha : a ∈ p.support
  · simpa only [g',if_pos ha] using h a ha
  · simpa only [g',if_neg ha] using EventApprox.refl (f a) ε

private theorem eventApprox_bind_support {α β : Type} {p q : PMF α} {f g : α → PMF β}
    {δ ε : ℝ≥0∞} (hpq : EventApprox p q δ) (h : ∀ a ∈ q.support, EventApprox (f a) (g a) ε) :
    EventApprox (p.bind f) (q.bind g) (δ+ε) :=
  (hpq.bind_input f).trans (eventApprox_bind_kernel_support q h)

/-- The continuation compares the sampled encryption law once per activation and leaves key
generation exact. -/
theorem finiteRun_eventApprox (E F : PPS) (A : RestrictedDec.Adversary) (lam N : ℕ)
    (crs msk : Str) (istar : ℕ) (payload : Bool) (ε : ℝ≥0∞)
    (hEnc : ∀ i mu, EventApprox (E.skEnc lam N crs msk i mu) (F.skEnc lam N crs msk i mu) ε)
    (hKey : ∀ S, E.kgen lam N crs msk S = F.kgen lam N crs msk S)
    (fuel : ℕ) (s input : Str) :
    EventApprox (ppsRun E A lam N crs msk istar payload fuel s input)
      (ppsRun F A lam N crs msk istar payload fuel s input) ((fuel:ℝ≥0∞)*ε) := by
  induction fuel generalizing s input with
  | zero => exact EventApprox.refl _ _
  | succ fuel ih =>
    simp only [ppsRun]
    apply EventApprox.bind_kernel
    intro r
    cases hm : decPMove r.2 with
    | query i mu =>
      by_cases hq : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos hq]
        simpa only [Nat.cast_succ,add_mul,one_mul,add_comm ε] using
          (hEnc i mu).bind (ih r.1)
      · simp only [if_neg hq]
        apply EventApprox.weaken_here (ih r.1 [])
        exact mul_le_mul' (by exact_mod_cast Nat.le_succ fuel) le_rfl
    | setS S =>
      by_cases hs : S ⊆ Finset.Icc 1 N ∧ (payload = true ∧ istar ∉ S ∨ payload = false ∧ istar ∈ S)
      · simp only [if_pos hs,hKey]
        exact EventApprox.refl _ _
      · simp only [if_neg hs]
        exact EventApprox.refl _ _
    | guess guess => exact EventApprox.refl _ _

private theorem postSetup_eventApprox (E F : PPS) (A : RestrictedDec.Adversary) (lam N : ℕ)
    (crs : Str) (i : ℕ) (payload challenge : Bool) (fixedState fixedPayload : Str) (ε : ℝ≥0∞)
    (hMaster : E.mskgen lam N crs = F.mskgen lam N crs)
    (hPK : E.pkEnc lam N crs i = F.pkEnc lam N crs i)
    (hSK : ∀ msk j mu, EventApprox (E.skEnc lam N crs msk j mu) (F.skEnc lam N crs msk j mu) ε)
    (hKey : ∀ msk S, E.kgen lam N crs msk S = F.kgen lam N crs msk S) :
    let run (X : PPS) :=
      (X.mskgen lam N crs).bind fun msk =>
      (if challenge then ((if payload then PMF.pure fixedPayload else AvgPHETH.uniformDist lam).bind fun mu =>
        X.skEnc lam N crs msk i mu) else X.pkEnc lam N crs i).bind fun ct =>
          (ppsRun X A lam N crs msk i payload (A.p.eval lam) fixedState
            (BeyondDS.tup [crs,ct])).map fun guess => decide (guess = challenge)
    EventApprox (run E) (run F) (ε+((A.p.eval lam : ℕ) : ℝ≥0∞)*ε) := by
  dsimp only
  rw [hMaster]
  apply EventApprox.bind_kernel
  intro msk
  apply EventApprox.bind
  · cases challenge
    · simpa only [Bool.false_eq_true,if_false,hPK] using EventApprox.refl (F.pkEnc lam N crs i) ε
    · exact EventApprox.bind_kernel _ (fun mu => hSK msk i mu)
  · intro ct
    exact (finiteRun_eventApprox E F A lam N crs msk i payload ε (hSK msk) (hKey msk)
      (A.p.eval lam) fixedState (BeyondDS.tup [crs,ct])).map _

private noncomputable def gameView (raw : Bool) (X : PPS) : PPS := if raw then rawCipherRecode X else X

private theorem finiteCRS_eventApprox (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (hN : 1 ≤ N) :
    EventApprox (construction46FiniteGSetup P lam N) ((construction46 P K sC H F G).gsetup lam N)
      ((↑(P.n lam N*(Nat.clog 2 N*P.m lam N)) : ℝ≥0∞)*coinError lam) := by
  let q := P.q lam N
  let n := P.n lam N
  let d := Nat.clog 2 N*P.m lam N
  let : NeZero q := ⟨(hP.1 lam N hN).1.ne_zero⟩
  have hU : EventApprox
      (((AvgPHETH.uniformDist (Nat.clog 2 q+lam)).map (fun w => decBin w%q)).map (fun z : ℕ => (z : ZMod q)))
      (uniformZq q) (coinError lam) := (finiteNatural_approx_raw q lam).map _
  have hc := (((hU.iidVec_bound d).iidVec_bound n).map Matrix.of).map (encMat q)
  have hN0 : N ≠ 0 := by omega
  change EventApprox (construction46FiniteGSetup P lam N)
    ((construction46 P K sC H F G).gsetup lam N) ((↑(n*d) : ℝ≥0∞)*coinError lam)
  unfold construction46FiniteGSetup
  rw [if_neg hN0]
  simpa only [finiteMatrix,uniformMat,construction46,PMF.map_comp,Function.comp_def,Nat.cast_mul,mul_assoc]
    using hc

/-- Both exact PPS experiments are statistically preserved when the two finite laws replace their
ideal versions, either in the original tuple encoding or after the raw ciphertext re-encoding. -/
theorem actualFiniteGames_negligible_transfer (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (A : RestrictedDec.Adversary)
    (hGuard : ∀ lam N, 1 ≤ lam → 1 ≤ N → 4*P.B lam N+3 < P.q lam N) :
    ∃ p : Polynomial ℕ,
      NoisyOWMPC.Negligible (fun lam => ((p.eval lam : ℕ) : ℝ)*((2 : ℝ)^lam)⁻¹) ∧
      ∀ lam, 1 ≤ lam → ∀ raw payload : Bool,
        EventApprox (ppsGame payload (gameView raw (totalFiniteConstruction46 P K sC H F G)) A lam)
          (ppsGame payload (gameView raw (construction46 P K sC H F G)) A lam)
          ((↑(p.eval lam) : ℝ≥0∞)*coinError lam) := by
  obtain ⟨p,hPcap⟩ := pps_field_and_dimension_polynomial P c hP A
  let err := p*p+(A.p+1)*(11*p)
  refine ⟨err,polynomial_times_inverse_pow_two_negligible err,?_⟩
  intro lam hLam raw payload
  let E := gameView raw (totalFiniteConstruction46 P K sC H F G)
  let I := gameView raw (construction46 P K sC H F G)
  let eC := (↑(p.eval lam*p.eval lam) : ℝ≥0∞)*coinError lam
  let eS := (↑(11*p.eval lam) : ℝ≥0∞)*coinError lam
  have hErr : ((↑(err.eval lam) : ℝ≥0∞)*coinError lam) =
      eC+(eS+((A.p.eval lam : ℕ) : ℝ≥0∞)*eS) := by
    simp only [err,eC,eS,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one]
    push_cast
    ring
  rw [hErr]
  unfold ppsGame
  apply eventApprox_bind_kernel_support
  intro r hr
  let fs := BeyondDS.untup r.2
  let N := decBin (fs.getD 0 [])
  let i := decBin (fs.getD 1 [])
  let mu := fs.getD 2 []
  by_cases hOK : i ∈ Finset.Icc 1 N ∧ (payload = true → mu.length = lam)
  · have hN := (Finset.mem_Icc.1 hOK.1).1.trans (Finset.mem_Icc.1 hOK.1).2
    have hPos : ¬(lam=0 ∨ N=0) := by omega
    have hN0 : N ≠ 0 := by omega
    obtain ⟨hFields,hn,_⟩ := hPcap lam r hr hN
    let n := P.n lam N
    let d := Nat.clog 2 N*P.m lam N
    change n ≤ p.eval lam at hn
    change d+n*lam+lam ≤ p.eval lam at hFields
    have hd : d ≤ p.eval lam := by omega
    have hCS : EventApprox (E.gsetup lam N) (I.gsetup lam N) eC := by
      have hc : EventApprox (E.gsetup lam N) (I.gsetup lam N) ((↑(n*d) : ℝ≥0∞)*coinError lam) := by
        cases raw <;> exact finiteCRS_eventApprox P c hP K sC H F G lam N hN
      exact EventApprox.weaken_here hc (mul_le_mul' (by exact_mod_cast Nat.mul_le_mul hn hd) le_rfl)
    change EventApprox
      (if i ∈ Finset.Icc 1 N ∧ (payload=true → mu.length=lam) then _ else _) 
      (if i ∈ Finset.Icc 1 N ∧ (payload=true → mu.length=lam) then _ else _) _
    simp only [if_pos hOK]
    apply EventApprox.bind_kernel
    intro b
    apply eventApprox_bind_support hCS
    intro crs hc
    have hCrs : crs ∈ ((construction46 P K sC H F G).gsetup lam N).support := by
      cases raw <;> exact hc
    simp only [construction46,PMF.mem_support_map_iff] at hCrs
    obtain ⟨crsMat,_,rfl⟩ := hCrs
    have hMaster : E.mskgen lam N (encMat (P.q lam N) crsMat) = I.mskgen lam N (encMat (P.q lam N) crsMat) := by
      cases raw <;> simp [E,I,gameView,rawCipherRecode,totalFiniteConstruction46,finiteConstruction46,hPos]
    have hPK : E.pkEnc lam N (encMat (P.q lam N) crsMat) i = I.pkEnc lam N (encMat (P.q lam N) crsMat) i := by
      cases raw <;> simp [E,I,gameView,rawCipherRecode,totalFiniteConstruction46,finiteConstruction46,hPos]
    have hKey : ∀ msk S, E.kgen lam N (encMat (P.q lam N) crsMat) msk S =
        I.kgen lam N (encMat (P.q lam N) crsMat) msk S := by
      intro msk S
      cases raw <;> simp [E,I,gameView,rawCipherRecode,totalFiniteConstruction46,construction46FiniteKGen,hN0]
    have hSK msk j msg :
        EventApprox (E.skEnc lam N (encMat (P.q lam N) crsMat) msk j msg)
          (I.skEnc lam N (encMat (P.q lam N) crsMat) msk j msg) eS := by
      have h0 := construction46FiniteSkEnc_eventApprox P c hP K sC H F G lam N hN
        (hGuard lam N hLam hN) crsMat msk j msg
      have hBound : n+10*d+2*n*lam+3*lam ≤ 11*p.eval lam := by
        rw [Nat.mul_assoc]
        omega
      have he := EventApprox.weaken_here h0 (show (↑(n+10*d+2*n*lam+3*lam) : ℝ≥0∞)*coinError lam ≤ eS
        from mul_le_mul' (by exact_mod_cast hBound) le_rfl)
      cases raw
      · exact he
      · exact he.map tupleCipherToRaw
    exact postSetup_eventApprox E I A lam N (encMat (P.q lam N) crsMat) i payload b r.1 mu eS
      hMaster hPK hSK hKey
  · change EventApprox
      (if i ∈ Finset.Icc 1 N ∧ (payload=true → mu.length=lam) then _ else _) 
      (if i ∈ Finset.Icc 1 N ∧ (payload=true → mu.length=lam) then _ else _) _
    simp only [if_neg hOK]
    exact EventApprox.refl _ _

private theorem negligible_add {a b : ℕ → ℝ}
    (ha : NoisyOWMPC.Negligible a) (hb : NoisyOWMPC.Negligible b) :
    NoisyOWMPC.Negligible (fun k => a k + b k) := by
  refine ⟨fun n => add_nonneg (ha.1 n) (hb.1 n), ?_⟩
  intro c hc
  obtain ⟨A,hA⟩ := ha.2 (c+1) (by linarith)
  obtain ⟨B,hB⟩ := hb.2 (c+1) (by linarith)
  refine ⟨max 2 (max A B), ?_⟩
  intro n hn
  have hnA : A ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnB : B ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast ((le_max_left _ _).trans hn : 2 ≤ n)
  have hnR : (0 : ℝ) < n := by linarith
  have hr : (n : ℝ)^(-(c+1)) = (n : ℝ)^(-c) / n := by
    rw [show -(c+1) = -c + (-1 : ℝ) by ring, Real.rpow_add hnR]
    simp [Real.rpow_neg_one, div_eq_mul_inv]
  calc
    a n + b n ≤ (n : ℝ)^(-(c+1)) + (n : ℝ)^(-(c+1)) := add_le_add (hA n hnA) (hB n hnB)
    _ = ((n : ℝ)^(-c) / n) * 2 := by rw [hr]; ring
    _ ≤ ((n : ℝ)^(-c) / n) * n := by
      exact mul_le_mul_of_nonneg_left hn2 (div_nonneg (Real.rpow_nonneg hnR.le _) hnR.le)
    _ = (n : ℝ)^(-c) := div_mul_cancel₀ _ hnR.ne'

private theorem real_abs_le_of_probability_bounds (p q : PMF Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : p true ≤ q true + ENNReal.ofReal ε)
    (h₂ : q true ≤ p true + ENNReal.ofReal ε) :
    |(p true).toReal - (q true).toReal| ≤ ε := by
  have hp := p.apply_ne_top true
  have hq := q.apply_ne_top true
  have h₁' := (ENNReal.toReal_le_toReal hp
    (ENNReal.add_ne_top.mpr ⟨hq, ENNReal.ofReal_ne_top⟩)).2 h₁
  have h₂' := (ENNReal.toReal_le_toReal hq
    (ENNReal.add_ne_top.mpr ⟨hp, ENNReal.ofReal_ne_top⟩)).2 h₂
  rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h₁'
  rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h₂'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The actual raw finite experiment and the raw re-encoding of its ideal experiment
have a negligible real-valued difference in success probability for each challenge flag. -/
theorem rawActualFiniteGames_negligible_gap (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (A : RestrictedDec.Adversary)
    (hGuard : ∀ lam N, 1 ≤ lam → 1 ≤ N → 4*P.B lam N+3 < P.q lam N) (payload : Bool) :
    NoisyOWMPC.Negligible (fun lam =>
      |((ppsGame payload (rawCipherRecode (totalFiniteConstruction46 P K sC H F G)) A lam) true).toReal -
        ((ppsGame payload (rawCipherRecode (construction46 P K sC H F G)) A lam) true).toReal|) := by
  obtain ⟨p,hp,hAp⟩ := actualFiniteGames_negligible_transfer P c hP K sC H F G A hGuard
  refine ⟨fun _ => abs_nonneg _,?_⟩
  intro k hk
  obtain ⟨N,hN⟩ := hp.2 k hk
  refine ⟨max 1 N,?_⟩
  intro lam hlam
  have hL : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hReal : ENNReal.ofReal (((p.eval lam : ℕ) : ℝ)*((2:ℝ)^lam)⁻¹) =
      ((↑(p.eval lam) : ℝ≥0∞)*coinError lam) := by
    unfold coinError
    rw [ENNReal.ofReal_mul (by positivity)]
    simp [one_div]
  have hEvent := hAp lam hL true payload ({true} : Set Bool)
  rw [← hReal,PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_apply_singleton] at hEvent
  exact (real_abs_le_of_probability_bounds _ _ (hp.1 lam) hEvent.1 hEvent.2).trans
    (hN lam ((le_max_right _ _).trans hlam))
end PPSLattice.FiniteCoins

open PPSLattice PPSLattice.FiniteCoins
theorem solution (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (A : RestrictedDec.Adversary)
    (hGuard : ∀ lam N, 1 ≤ lam → 1 ≤ N → 4*P.B lam N+3 < P.q lam N) (payload : Bool) :
    NoisyOWMPC.Negligible (fun lam =>
      |((ppsGame payload (rawCipherRecode (totalFiniteConstruction46 P K sC H F G)) A lam) true).toReal -
        ((ppsGame payload (rawCipherRecode (construction46 P K sC H F G)) A lam) true).toReal|) := by
  exact rawActualFiniteGames_negligible_gap P c hP K sC H F G A hGuard payload
