-- Prove2me | solution 1 for PPSLattice.FiniteCoins.finiteChallengeCircuits_eventApprox
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T01:40:52.423543+00:00
-- url     : https://prove2.me/submissions/cdddb01f-9b3e-44be-b305-0b02ced61bd9

import Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
import Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Theorems.hex_57.hex_46.Thm_PPSLattice_FiniteCoins_finiteSmudging_properties
import Theorems.hex_f7.hex_9d.Thm_PPSLattice_FiniteCoins_finiteGuardTag_properties
import Theorems.hex_5b.hex_94.Thm_PPSLattice_FiniteCoins_pmf_acceptance_coins_modulo_le
open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false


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

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt_approx (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

theorem take_drop_ofFn_blocks {α : Type} {n : ℕ} (w : ℕ) (v : Fin n → List α)
    (hw : ∀ i, (v i).length = w) (i : Fin n) :
    (((List.ofFn v).flatten.drop (i.val*w)).take w) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((v 0 ++ _).drop (0*w)).take w = v 0
      simp only [Nat.zero_mul, List.drop_zero]
      exact List.take_left' (hw 0)
    · change ((v 0 ++ _).drop ((j.val+1)*w)).take w = v j.succ
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (hw 0)]
      exact ih (fun k => v k.succ) (fun k => hw k.succ) j

@[simp] theorem decVec_encVec_checked (q k : ℕ) [NeZero q] (v : Fin k → ZMod q) :
    decVec q (Nat.clog 2 q) k (encVec q v) = v := by
  funext j
  unfold decVec encVec
  rw [take_drop_ofFn_blocks _ _ (by intro i; simp [AvoidPlast.fixedBits])]
  rw [decBin_fixedBits_of_lt_approx _ _ ((ZMod.val_lt (v j)).trans_le (Nat.le_pow_clog (by decide) _))]
  exact ZMod.natCast_zmod_val _

private theorem encMat_as_encVec (q a b : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encMat q A =
      encVec q (fun t : Fin (a*b) => A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  unfold encMat encVec
  conv_rhs =>
    arg 1
    rw [List.ofFn_mul]
  rw [List.flatten_flatten]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have hj : (⟨i.val * b + j.val, by
      calc
        i.val * b + j.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ a*b := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * b + j.val = j.val + b * i.val
    ac_rfl
  simp [hj]

@[simp] theorem decMat_encMat_checked (q a b : ℕ) [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) : decMat q a b (encMat q A) = A := by
  rw [encMat_as_encVec]
  unfold decMat
  rw [decVec_encVec_checked]
  ext i j
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = A i j
  simp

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


set_option autoImplicit false

namespace PPSLattice

open scoped BigOperators

/-- The exact rational Taylor approximation of the exponential. -/


private theorem two_pow_le_factorial_succ (n : ℕ) : 2^n ≤ (n+1).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc
      _ ≤ (n+1).factorial * 2 := Nat.mul_le_mul_right _ ih
      _ ≤ (n+1).factorial * (n+2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := Nat.mul_comm _ _

private theorem rationalTaylor_error (x : ℚ) (r : ℕ) (hx : |(x : ℝ)| ≤ 1) :
    |Real.exp (x : ℝ) - (rationalTaylor x (r+2) : ℝ)| ≤ ((2 : ℝ)⁻¹)^r := by
  let n := r+2
  have hn : 0 < n := by omega
  have h2 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h2
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have hmain := Real.exp_bound hx hn
  have hcast : (rationalTaylor x n : ℝ) =
      ∑ i ∈ Finset.range n, (x : ℝ)^i / (i.factorial : ℝ) := by
    unfold rationalTaylor
    push_cast
    rfl
  rw [hcast]
  refine hmain.trans ?_
  have hb : (↑(n+1) : ℝ) / ((n.factorial : ℝ)*n) ≤ 2 / (n.factorial : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hfac).mpr
    have hn' := mul_le_mul_of_nonneg_right (show (n : ℝ)+1 ≤ 2*n by linarith) hfac.le
    push_cast
    linarith [hn', show 2 * ((n.factorial : ℝ) * n) = (2*n)*(n.factorial : ℝ) by ring]
  have hfac2 : (2 : ℝ)^(r+1) ≤ (n.factorial : ℝ) := by
    exact_mod_cast two_pow_le_factorial_succ (r+1)
  calc
    _ ≤ ((n.succ : ℕ) : ℝ) / ((n.factorial : ℝ)*n) :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hx)
    _ ≤ 2 / (n.factorial : ℝ) := hb
    _ ≤ 2 / (2 : ℝ)^(r+1) := div_le_div_of_nonneg_left (by positivity) (by positivity) hfac2
    _ = ((2 : ℝ)⁻¹)^r := by
      rw [pow_succ, inv_pow]
      field_simp



private theorem ratClamp_cast (x : ℚ) :
    (ratClamp x : ℝ) = max 0 (min 1 (x : ℝ)) := by
  have hc : Monotone (fun y : ℚ => (y : ℝ)) := fun a b h => by change (a : ℝ) ≤ (b : ℝ); exact_mod_cast h
  simp [ratClamp, hc.map_max, hc.map_min]

private theorem clamp_distance {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u - max 0 (min 1 v)| ≤ |u - v| := by
  by_cases h0 : v < 0
  · have h1 : v ≤ 1 := by linarith
    simp only [min_eq_right h1, max_eq_left h0.le, sub_zero,
      abs_of_nonneg hu0, abs_of_nonneg (sub_nonneg.mpr (h0.le.trans hu0))]
    linarith
  · by_cases h1 : 1 < v
    · simp only [min_eq_left h1.le, max_eq_right (by norm_num : (0:ℝ) ≤ 1),
        abs_of_nonpos (sub_nonpos.mpr hu1), abs_of_nonpos (sub_nonpos.mpr (hu1.trans h1.le))]
      linarith
    · simp [min_eq_right (le_of_not_gt h1), max_eq_right (le_of_not_gt h0)]

/-- Evaluate a rational approximation to $\exp(-x)$ by Taylor approximation
on $[-1,0]$, clamping to $[0,1]$, and a positive integer power. The scale
$L$ is a public upper bound on $x$. -/


theorem rationalExpNegative_unit (x : ℚ) (L r : ℕ) :
    0 ≤ rationalExpNegative x L r ∧ rationalExpNegative x L r ≤ 1 := by
  unfold rationalExpNegative
  refine ⟨pow_nonneg (le_max_left _ _) _, pow_le_one₀ (le_max_left _ _) ?_⟩
  exact max_le (by norm_num) (min_le_left _ _)

/-- The rational approximation has the requested absolute dyadic error. -/
theorem rationalExpNegative_error (x : ℚ) (L r : ℕ) (hL : 0 < L)
    (hx0 : 0 ≤ x) (hxL : x ≤ (L : ℚ)) :
    |Real.exp (-(x : ℝ)) - (rationalExpNegative x L r : ℝ)| ≤ ((2 : ℝ)⁻¹)^r := by
  let y := -x / (L : ℚ)
  let a := Real.exp (y : ℝ)
  let b := (ratClamp (rationalTaylor y (r+L+2)) : ℝ)
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hx0R : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hy : (y : ℝ) = -(x : ℝ)/(L : ℝ) := by simp [y]
  have hy0 : (y : ℝ) ≤ 0 := by rw [hy]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hLR.le
  have hy1 : -(1 : ℝ) ≤ (y : ℝ) := by
    rw [hy]
    apply (le_div_iff₀ hLR).mpr
    have hxLR : (x : ℝ) ≤ L := by exact_mod_cast hxL
    linarith
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr hy0
  have hbCast : b = max 0 (min 1 (rationalTaylor y (r+L+2) : ℝ)) := ratClamp_cast _
  have hb0 : 0 ≤ b := hbCast ▸ le_max_left _ _
  have hb1 : b ≤ 1 := hbCast ▸ max_le (by norm_num) (min_le_left _ _)
  have hbase : |a-b| ≤ ((2 : ℝ)⁻¹)^(r+L) := by
    rw [hbCast]
    exact (clamp_distance ha0 ha1).trans (rationalTaylor_error y (r+L) (abs_le.mpr ⟨hy1,by linarith⟩))
  have haPow : Real.exp (-(x : ℝ)) = a^L := by
    dsimp [a]
    rw [← Real.exp_nat_mul, hy]
    congr 1
    field_simp
  have hbPow : (rationalExpNegative x L r : ℝ) = b^L := by
    simp [rationalExpNegative, b, y]
  rw [haPow, hbPow]
  have hmax : max |a| |b| ≤ 1 := by simpa [abs_of_nonneg ha0, abs_of_nonneg hb0] using max_le ha1 hb1
  have hmaxPow : (max |a| |b|)^(L-1) ≤ 1 := pow_le_one₀ ((abs_nonneg a).trans (le_max_left _ _)) hmax
  have hLPow : (L : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hRatio : ((2 : ℝ)⁻¹)^L*(L : ℝ) ≤ 1 := by
    rw [inv_pow, inv_mul_eq_div]
    exact (div_le_one₀ (by positivity)).mpr hLPow
  calc
    _ ≤ |a-b| * (L : ℝ) * (max |a| |b|)^(L-1) := abs_pow_sub_pow_le ..
    _ ≤ |a-b| * (L : ℝ) := mul_le_of_le_one_right (by positivity) hmaxPow
    _ ≤ ((2 : ℝ)⁻¹)^(r+L) * (L : ℝ) := mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = ((2 : ℝ)⁻¹)^r * (((2 : ℝ)⁻¹)^L * L) := by rw [pow_add, mul_assoc]
    _ ≤ ((2 : ℝ)⁻¹)^r := mul_le_of_le_one_right (by positivity) hRatio

end PPSLattice

namespace PPSLattice
private theorem floorMagnitude_nonnegative_spec (x : ℚ) (hx : 0 ≤ x) :
    (floorMagnitude x : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (floorMagnitude x : ℝ)+1 := by
  have hnum : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hden : (0 : ℝ) < x.den := by positivity
  have heq : (x : ℝ) = (x.num.natAbs : ℝ)/(x.den : ℝ) := by
    have hq : x = (x.num.natAbs : ℚ)/(x.den : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum, Rat.num_div_den]
    have hqR := congrArg (fun y : ℚ => (y : ℝ)) hq
    push_cast at hqR
    exact hqR
  rw [heq]
  constructor
  · apply (le_div_iff₀ hden).mpr
    exact_mod_cast Nat.div_mul_le_self x.num.natAbs x.den
  · apply (div_lt_iff₀ hden).mpr
    have hl : x.num.natAbs < (x.num.natAbs / x.den + 1) * x.den := by
      exact (Nat.div_lt_iff_lt_mul (Rat.den_pos _)).1 (by omega)
    exact_mod_cast hl

theorem integerExpNegative_scaled_error (x : ℚ) (L r : ℕ) (hL : 0 < L)
    (hx0 : 0 ≤ x) (hxL : x ≤ (L : ℚ)) :
    |Real.exp (-(x : ℝ)) - (integerExpNegative x L r : ℝ)/(2 : ℝ)^r| ≤
      2 * ((2 : ℝ)⁻¹)^r := by
  let b := rationalExpNegative x L r
  have h0 := (rationalExpNegative_unit x L r).1
  have hp : 0 < (2 : ℝ)^r := by positivity
  obtain ⟨hl, hu⟩ := floorMagnitude_nonnegative_spec ((2 : ℚ)^r * b) (by
    exact mul_nonneg (by positivity) h0)
  change (integerExpNegative x L r : ℝ) ≤ (_ : ℚ) at hl
  change (_ : ℚ) < (integerExpNegative x L r : ℝ) + 1 at hu
  push_cast at hl hu
  have hf1 : (integerExpNegative x L r : ℝ)/(2 : ℝ)^r ≤ (b : ℝ) := by
    apply (div_le_iff₀ hp).mpr
    simpa [mul_comm] using hl
  have hf2 : |(b : ℝ) - (integerExpNegative x L r : ℝ)/(2 : ℝ)^r| ≤ ((2 : ℝ)⁻¹)^r := by
    rw [abs_of_nonneg (sub_nonneg.mpr hf1), inv_pow, ← one_div]
    apply (le_div_iff₀ hp).mpr
    have h := div_mul_cancel₀ (integerExpNegative x L r : ℝ) hp.ne'
    rw [sub_mul, h]
    linarith [show (b : ℝ)*(2 : ℝ)^r < (integerExpNegative x L r : ℝ)+1 by simpa [mul_comm] using hu]
  calc
    _ ≤ |Real.exp (-(x : ℝ)) - (b : ℝ)| +
        |(b : ℝ) - (integerExpNegative x L r : ℝ)/(2 : ℝ)^r| := by
      let t := (integerExpNegative x L r : ℝ)/(2 : ℝ)^r
      have ht : Real.exp (-(x : ℝ)) - t =
        (Real.exp (-(x : ℝ)) - (b : ℝ)) + ((b : ℝ) - t) := by ring
      change |Real.exp (-(x : ℝ)) - t| ≤ |Real.exp (-(x : ℝ)) - (b : ℝ)| + |(b : ℝ) - t|
      rw [ht]
      exact abs_add_le ..
    _ ≤ _ := by
      have h1 := rationalExpNegative_error x L r hL hx0 hxL
      linarith

theorem integerExpNegative_zero (L r : ℕ) :
    integerExpNegative 0 L r = 2^r := by
  have hTaylor : rationalTaylor 0 (r+L+2) = 1 := by
    unfold rationalTaylor
    rw [Finset.sum_eq_single (0 : ℕ)]
    · norm_num
    · intro b _ hb
      simp [zero_pow hb]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr (by omega)))
  have hRat : rationalExpNegative 0 L r = 1 := by
    simp [rationalExpNegative, hTaylor, ratClamp]
  simp [integerExpNegative, floorMagnitude, hRat, ← Nat.cast_pow]

theorem integerExpNegative_le_pow (x : ℚ) (L r : ℕ) : integerExpNegative x L r ≤ 2^r := by
  let y := rationalExpNegative x L r
  have hu := rationalExpNegative_unit x L r
  obtain ⟨hb,ht⟩ := floorMagnitude_nonnegative_spec ((2 : ℚ)^r*y) (by
    exact mul_nonneg (by positivity) hu.1)
  suffices hh : (integerExpNegative x L r : ℝ) ≤ (2 : ℝ)^r by exact_mod_cast hh
  calc
    _ ≤ (((2 : ℚ)^r*y : ℚ) : ℝ) := hb
    _ ≤ (2 : ℝ)^r := by
      push_cast
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show ((y : ℚ) : ℝ) ≤ 1 by exact_mod_cast hu.2)
          (show 0 ≤ (2 : ℝ)^r by positivity)
end PPSLattice

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

/-- Select the interval of cumulative integer weights that contains the ticket.
Tickets beyond the total mass return the list length. -/


theorem weightedChoice_interval (ws : List ℕ) (r i : ℕ) (hi : i < ws.length) :
    weightedChoice ws r = i ↔ (ws.take i).sum ≤ r ∧ r < (ws.take (i+1)).sum := by
  induction ws generalizing r i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => by_cases h : r < w <;> simp [weightedChoice,h]
    | succ i =>
      have hil : i < ws.length := by simp at hi; omega
      by_cases h : r < w
      · simp [weightedChoice, h, List.take_succ_cons, Nat.not_le_of_gt
          (show r < w + (ws.take i).sum by omega)]
      · simp only [weightedChoice,h,if_false,List.take_succ_cons,List.sum_cons]
        rw [show 1 + weightedChoice ws (r-w) = i+1 ↔ weightedChoice ws (r-w) = i by omega, ih _ _ hil]
        omega

private theorem take_succ_sum_eq (ws : List ℕ) (i : ℕ) (hi : i < ws.length) :
    (ws.take (i+1)).sum = (ws.take i).sum + ws[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.sum_append]
  simp

private theorem take_sum_le_total (ws : List ℕ) (n : ℕ) :
    (ws.take n).sum ≤ ws.sum := by
  calc
    _ ≤ (ws.take n).sum + (ws.drop n).sum := by omega
    _ = _ := by rw [← List.sum_append, List.take_append_drop]

/-- Tickets in an output's fiber are in bijection with the locations in its
cumulative interval. -/
def weightedChoice_fiberEquiv (ws : List ℕ) (i : ℕ) (hi : i < ws.length) :
    {r : Fin ws.sum // weightedChoice ws r.val = i} ≃ Fin ws[i] where
  toFun r :=
    ⟨r.val.val - (ws.take i).sum, by
      have hi' := (weightedChoice_interval ws r.val.val i hi).mp r.property
      rw [take_succ_sum_eq ws i hi] at hi'
      omega⟩
  invFun x :=
    let r := (ws.take i).sum + x.val
    have hr : r < (ws.take (i+1)).sum := by
      dsimp [r]
      rw [take_succ_sum_eq ws i hi]
      exact Nat.add_lt_add_left x.isLt _
    ⟨⟨r, hr.trans_le (take_sum_le_total ws _)⟩,
      (weightedChoice_interval ws r i hi).mpr ⟨by dsimp [r]; omega, hr⟩⟩
  left_inv r := by
    apply Subtype.ext
    apply Fin.ext
    have hl := ((weightedChoice_interval ws r.val.val i hi).mp r.property).1
    change (ws.take i).sum + (r.val.val - (ws.take i).sum) = r.val.val
    omega
  right_inv x := by
    apply Fin.ext
    change (ws.take i).sum + x.val - (ws.take i).sum = x.val
    omega

/-- Uniform tickets produce exactly the normalized integer weights. -/
theorem weightedChoice_uniform_apply (ws : List ℕ) [NeZero ws.sum]
    (i : ℕ) (hi : i < ws.length) :
    ((PMF.uniformOfFintype (Fin ws.sum)).map (fun r => weightedChoice ws r.val)).toOuterMeasure {i}
      = (ws[i] : ℝ≥0∞) / (ws.sum : ℝ≥0∞) := by
  classical
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply]
  let E : (↑((fun r : Fin ws.sum => weightedChoice ws r.val) ⁻¹' {i} : Set (Fin ws.sum))) ≃ Fin ws[i] :=
    weightedChoice_fiberEquiv ws i hi
  rw [Fintype.card_congr E, Fintype.card_fin, Fintype.card_fin]

end PPSLattice

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

/-- Deterministic modular reduction of a uniformly chosen finite integer. -/
def residueOfFin {R q : ℕ} (hq : 0 < q) (x : Fin R) : Fin q :=
  ⟨x.val % q, Nat.mod_lt _ hq⟩

private theorem residue_preimage_card_bounds {R q : ℕ} (hq : 0 < q)
    (S : Set (Fin q)) [Fintype S] [Fintype ((residueOfFin (R := R) hq) ⁻¹' S : Set (Fin R))] :
    Fintype.card S * (R / q) ≤ Fintype.card ((residueOfFin (R := R) hq) ⁻¹' S : Set (Fin R)) ∧
      Fintype.card ((residueOfFin (R := R) hq) ⁻¹' S : Set (Fin R)) ≤
        Fintype.card S * (R / q + 1) := by
  classical
  let L : S × Fin (R/q) → ((residueOfFin (R:=R) hq) ⁻¹' S : Set (Fin R)) := fun x =>
    let b := x.2.val
    let r := x.1.val.val
    have hr : r < q := x.1.val.isLt
    have hb : b*q+r < R := by
      calc
        _ < (b+1)*q := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ (R/q)*q := Nat.mul_le_mul_right _ x.2.isLt
        _ ≤ R := Nat.div_mul_le_self _ _
    ⟨⟨b*q+r,hb⟩, by
      change residueOfFin hq ⟨b*q+r,hb⟩ ∈ S
      have hEq : residueOfFin hq ⟨b*q+r,hb⟩ = x.1.val := by
        apply Fin.ext
        change (b*q+r)%q = r
        rw [Nat.mul_comm b q, Nat.mul_add_mod, Nat.mod_eq_of_lt x.1.val.isLt]
      rw [hEq]
      exact x.1.property⟩
  let U : ((residueOfFin (R:=R) hq) ⁻¹' S : Set (Fin R)) → S × Fin (R/q+1) := fun x =>
    (⟨residueOfFin hq x.val, x.property⟩,
      ⟨x.val.val/q, Nat.lt_succ_of_le (Nat.div_le_div_right x.val.isLt.le)⟩)
  have hL : Function.Injective L := by
    intro a b hab
    have hnum :
        a.2.val*q+a.1.val.val = b.2.val*q+b.1.val.val := congrArg (fun x => x.val.val) hab
    apply Prod.ext
    · apply Subtype.ext
      apply Fin.ext
      have he := congrArg (fun x : ℕ => x % q) hnum
      simpa only [Nat.mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt a.1.val.isLt,
        Nat.mod_eq_of_lt b.1.val.isLt] using he
    · apply Fin.ext
      have he := congrArg (fun x : ℕ => x / q) hnum
      simpa only [Nat.mul_comm _ q, Nat.mul_add_div hq, Nat.div_eq_of_lt a.1.val.isLt,
        Nat.div_eq_of_lt b.1.val.isLt, Nat.add_zero] using he
  have hU : Function.Injective U := by
    intro a b hab
    have hm : a.val.val % q = b.val.val % q := congrArg (fun x => x.1.val.val) hab
    have hd : a.val.val / q = b.val.val / q := congrArg (fun x => x.2.val) hab
    apply Subtype.ext
    apply Fin.ext
    rw [← Nat.mod_add_div a.val.val q, ← Nat.mod_add_div b.val.val q, hm, hd]
  constructor
  · have h := Fintype.card_le_of_injective L hL
    simpa only [Fintype.card_prod, Fintype.card_fin] using h
  · have h := Fintype.card_le_of_injective U hU
    simpa only [Fintype.card_prod, Fintype.card_fin] using h

/-- Reducing an integer uniformly sampled below a positive cap $R$ modulo
$q$ changes the probability of any event by at most $q/R$. With $R=2^b$,
this is an explicit finite-coin bound and does not assume a power-of-two modulus. -/
theorem uniform_mod_event_error {R q : ℕ} [NeZero R] [NeZero q] (S : Set (Fin q)) :
    |(((PMF.uniformOfFintype (Fin R)).map
      (residueOfFin (Nat.pos_of_ne_zero (NeZero.ne q)))).toOuterMeasure S).toReal -
      ((PMF.uniformOfFintype (Fin q)).toOuterMeasure S).toReal| ≤ (q : ℝ) / R := by
  classical
  have hR : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let A : Set (Fin R) := (residueOfFin hq) ⁻¹' S
  let a : ℕ := Fintype.card S
  let c : ℕ := Fintype.card A
  let ℓ := R/q
  let u := R%q
  obtain ⟨hl,hu⟩ := residue_preimage_card_bounds (R:=R) hq S
  change a*ℓ ≤ c at hl
  change c ≤ a*(ℓ+1) at hu
  have ha : a ≤ q := by
    have h := Fintype.card_le_of_injective ((↑) : S → Fin q) Subtype.val_injective
    rw [Fintype.card_fin] at h
    exact h
  have hC : (0 : ℝ) < R := by exact_mod_cast hR
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq
  have hu' : (u : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt R hq).le
  have hℓ : (R : ℝ) = (q : ℝ)*ℓ + u := by exact_mod_cast (Nat.div_add_mod R q).symm
  have ha' : (a : ℝ) ≤ q := by exact_mod_cast ha
  have hlow : (a : ℝ) * ℓ ≤ c := by exact_mod_cast hl
  have hhigh : (c : ℝ) ≤ (a : ℝ) * ((ℓ : ℝ)+1) := by exact_mod_cast hu
  have hmulL := mul_le_mul_of_nonneg_right hlow hQ.le
  have hmulU := mul_le_mul_of_nonneg_right hhigh hQ.le
  have haQ := mul_le_mul_of_nonneg_right ha' hQ.le
  have hau := mul_le_mul_of_nonneg_left hu' (by positivity : (0 : ℝ) ≤ a)
  have hau0 : (0 : ℝ) ≤ (a : ℝ)*u := by positivity
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply,
    PMF.toOuterMeasure_uniformOfFintype_apply]
  simp only [Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast]
  change |(c : ℝ) / R - (a : ℝ) / q| ≤ (q : ℝ)/R
  have hnum : |(c : ℝ) * q - (a : ℝ) * R| ≤ (q : ℝ)*q := by
    rw [abs_le, hℓ]
    constructor <;> nlinarith
  have hdiv : (c : ℝ)/R - (a : ℝ)/q = ((c : ℝ)*q - (a : ℝ)*R)/((R : ℝ)*q) := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos (mul_pos hC hQ)]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp)

end PPSLattice

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

theorem weightedChoice_lt_length (ws : List ℕ) (r : ℕ) (hr : r < ws.sum) :
    weightedChoice ws r < ws.length := by
  induction ws generalizing r with
  | nil => simp at hr
  | cons w ws ih =>
    rw [List.sum_cons] at hr
    by_cases h : r < w
    · simp [weightedChoice,h]
    · have h' := ih (r-w) (by omega)
      simp only [weightedChoice, h, if_false, List.length_cons]
      omega

/-- The weighted output for a ticket strictly below the total mass. -/
def weightedOutput (ws : List ℕ) (r : Fin ws.sum) : Fin ws.length :=
  ⟨weightedChoice ws r.val, weightedChoice_lt_length ws r.val r.isLt⟩

private theorem weightedOutput_apply (ws : List ℕ) [NeZero ws.sum] (i : Fin ws.length) :
    ((PMF.uniformOfFintype (Fin ws.sum)).map (weightedOutput ws)) i =
      (ws[i.val] : ℝ≥0∞)/(ws.sum : ℝ≥0∞) := by
  have hK :
      (weightedOutput ws) ⁻¹' {i} =
        (fun r : Fin ws.sum => weightedChoice ws r.val) ⁻¹' ({i.val} : Set ℕ) := by
    ext r
    simp [weightedOutput, Fin.ext_iff]
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    hK, ← PMF.toOuterMeasure_map_apply]
  exact weightedChoice_uniform_apply ws i.val i.isLt

/-- With a uniform ticket in range, an event has its normalized sum of weights. -/
theorem weightedOutput_event (ws : List ℕ) [NeZero ws.sum] (S : Finset (Fin ws.length)) :
    (((PMF.uniformOfFintype (Fin ws.sum)).map (weightedOutput ws)).toOuterMeasure (S : Set (Fin ws.length))).toReal =
      (∑ i ∈ S, (ws[i.val] : ℝ))/(ws.sum : ℝ) := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator_apply, Finset.mem_coe]
  simp_rw [weightedOutput_apply]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.natCast_ne_top _)]
  simp

/-- A uniform finite random seed can be used for the weighted sampler by a
single modular reduction, adding at most total weight divided by seed count
to the error of any event. -/
theorem weightedOutput_seed_error {R : ℕ} [NeZero R] (ws : List ℕ) [NeZero ws.sum]
    (S : Finset (Fin ws.length)) :
    |(((PMF.uniformOfFintype (Fin R)).map
      ((weightedOutput ws) ∘ (residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne ws.sum))))).toOuterMeasure
        (S : Set (Fin ws.length))).toReal -
      (∑ i ∈ S, (ws[i.val] : ℝ))/(ws.sum : ℝ)| ≤ (ws.sum : ℝ)/R := by
  rw [← weightedOutput_event ws S, ← PMF.map_comp, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply (p := PMF.uniformOfFintype (Fin ws.sum))]
  exact uniform_mod_event_error ((weightedOutput ws) ⁻¹' (S : Set (Fin ws.length)))

end PPSLattice

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem pmf_mass_univ {α : Type} (p : PMF α) :
    p.toOuterMeasure Set.univ = 1 :=
  (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)

private theorem pmf_mass_le_one {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≤ 1 := by
  calc
    _ ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ S)
    _ = 1 := pmf_mass_univ p

private theorem pmf_mass_split {α : Type} (p : PMF α) (S U : Set α) :
    p.toOuterMeasure S = p.toOuterMeasure (S ∩ U) + p.toOuterMeasure (S ∩ Uᶜ) := by
  classical
  simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  apply tsum_congr
  intro a
  by_cases hS : a ∈ S <;> by_cases hU : a ∈ U <;> simp [Set.indicator, hS, hU]

theorem pmf_filter_event {α : Type} (p : PMF α) (S U : Set α)
    (h : ∃ a ∈ U, a ∈ p.support) :
    (p.filter U h).toOuterMeasure S = p.toOuterMeasure (S∩U) / p.toOuterMeasure U := by
  classical
  simp only [PMF.toOuterMeasure_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  by_cases hS : a ∈ S <;> by_cases hU : a ∈ U <;> simp [PMF.filter_apply, Set.indicator, hS, hU]

/-- Conditioning a discrete distribution on a nonempty-in-support event changes
every event's probability by at most the probability of the excluded set. -/
theorem pmf_filter_event_error {α : Type} (p : PMF α) (S U : Set α)
    (h : ∃ a ∈ U, a ∈ p.support) :
    |(p.toOuterMeasure S).toReal - ((p.filter U h).toOuterMeasure S).toReal| ≤
      (p.toOuterMeasure Uᶜ).toReal := by
  let a := (p.toOuterMeasure (S∩U)).toReal
  let b := (p.toOuterMeasure (S∩Uᶜ)).toReal
  let t := (p.toOuterMeasure Uᶜ).toReal
  let z := (p.toOuterMeasure U).toReal
  have hz : 0 < z := by
    obtain ⟨u,hu,hp⟩ := h
    have hp' : 0 < p u := pos_iff_ne_zero.2 hp
    have hl : p u ≤ p.toOuterMeasure U := by
      rw [PMF.toOuterMeasure_apply]
      simpa [Set.indicator_of_mem hu] using ENNReal.le_tsum (f := U.indicator p) u
    exact ENNReal.toReal_pos (ne_of_gt (hp'.trans_le hl))
      (ne_of_lt ((pmf_mass_le_one p U).trans_lt ENNReal.one_lt_top))
  have hz1 : z ≤ 1 := by
    exact (ENNReal.toReal_le_toReal (by
      exact ne_of_lt ((pmf_mass_le_one p U).trans_lt ENNReal.one_lt_top)) (by simp)).2
      (pmf_mass_le_one p U)
  have hfin (T : Set α) : p.toOuterMeasure T ≠ ⊤ :=
    ne_of_lt ((pmf_mass_le_one p T).trans_lt ENNReal.one_lt_top)
  have hsum : (p.toOuterMeasure S).toReal = a+b := by
    rw [pmf_mass_split p S U, ENNReal.toReal_add (hfin _) (hfin _)]
  have hzT : z+t = 1 := by
    have hu := pmf_mass_split p Set.univ U
    simp only [Set.univ_inter] at hu
    have huR := congrArg ENNReal.toReal hu
    rw [ENNReal.toReal_add (hfin _) (hfin _)] at huR
    simpa only [pmf_mass_univ, ENNReal.toReal_one] using huR.symm
  have haZ : a ≤ z :=
    (ENNReal.toReal_le_toReal (hfin _) (hfin _)).2 (p.toOuterMeasure.mono Set.inter_subset_right)
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hbT : b ≤ t :=
    (ENNReal.toReal_le_toReal (hfin _) (hfin _)).2 (p.toOuterMeasure.mono Set.inter_subset_right)
  have hcond : ((p.filter U h).toOuterMeasure S).toReal = a/z := by
    rw [pmf_filter_event p S U h, ENNReal.toReal_div]
  rw [hsum, hcond, abs_le]
  have hq1 : a/z ≤ 1 := (div_le_one₀ hz).2 haZ
  have hq0 : 0 ≤ a/z := div_nonneg ha0 hz.le
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hqa : a/z - a = (a/z)*t := by
    have h := div_mul_cancel₀ a hz.ne'
    calc
      _ = (a/z)-(a/z)*z := by rw [h]
      _ = (a/z)*(1-z) := by ring
      _ = _ := by rw [show 1-z=t by linarith]
  have hd0 : 0 ≤ a/z-a := hqa.symm ▸ mul_nonneg hq0 ht0
  have hdT : a/z-a ≤ t := hqa.symm ▸ mul_le_of_le_one_left ht0 hq1
  constructor <;> linarith

end PPSLattice

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem gaussW_le_dyadic_tail (σ : ℝ) (hσ : 0 < σ) (z : ℤ)
    (h : 2 * σ^2 ≤ (z.natAbs : ℝ)) :
    gaussW σ z ≤ ((2 : ℝ)⁻¹)^z.natAbs := by
  have h_abs : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hden : 0 < 2 * σ^2 := by positivity
  have hfrac : (z.natAbs : ℝ) ≤ (z : ℝ)^2 / (2 * σ^2) := by
    apply (le_div_iff₀ hden).mpr
    calc
      _ ≤ (z.natAbs : ℝ) * (z.natAbs : ℝ) :=
        mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ z.natAbs by positivity)
      _ = (z : ℝ)^2 := by rw [← pow_two, h_abs, sq_abs]
  calc
    gaussW σ z ≤ Real.exp (-(z.natAbs : ℝ)) := by
      unfold gaussW
      apply Real.exp_le_exp.mpr
      exact (by simpa only [neg_div] using neg_le_neg hfrac)
    _ = (Real.exp (-1)) ^ z.natAbs := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ ((2 : ℝ)⁻¹)^z.natAbs := by
      rw [Real.exp_neg]
      exact pow_le_pow_left₀ (by positivity)
        ((inv_le_inv₀ (by positivity) (by positivity)).mpr Real.exp_one_gt_two.le) _

private theorem summable_dyadic_nat_tail (T : ℕ) :
    Summable (fun n : ℕ => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0) := by
  have hf : (fun n : ℕ => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0) =
      {n : ℕ | T ≤ n}.indicator (fun n => ((2 : ℝ)⁻¹)^n) := by
    funext n
    by_cases hn : T ≤ n <;> simp [Set.indicator, hn]
  rw [hf]
  exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).indicator _

private theorem sum_dyadic_int_tail (T : ℕ) (hT : 0 < T) :
    (∑' z : ℤ, if T ≤ z.natAbs then ((2 : ℝ)⁻¹)^z.natAbs else 0) =
      4 * ((2 : ℝ)⁻¹)^T := by
  let f : ℕ → ℝ := fun n => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0
  have hS : Summable f := summable_dyadic_nat_tail T
  have h0 : f 0 = 0 := by simp [f, hT.not_ge]
  have hZ : Summable (fun z : ℤ => f z.natAbs) := by
    apply Summable.of_nat_of_neg
    · simpa using hS
    · simpa using hS
  change (∑' z : ℤ, f z.natAbs) = _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun z => by simp) hZ]
  simp only [Int.natAbs_zero, Int.natAbs_natCast, h0, zero_add]
  rw [tsum_pnat_eq_tsum_of_eq_zero h0, show (∑' n : ℕ, f n) = 2 * ((2 : ℝ)⁻¹)^T from
    tsum_geometric_inv_two_ge T]
  ring

/-- A polynomial cutoff suffices for the exact discrete Gaussian used by
the mission. At any integer threshold $T\ge 2\sigma^2$, the mass of
$|z|\ge T$ is bounded by $4\cdot 2^{-T}$. -/
theorem discrete_gaussian_dyadic_tail (σ : ℝ) (hσ : 0 < σ)
    (T : ℕ) (hT : 2*σ^2 ≤ (T : ℝ)) :
    (dGauss σ).toOuterMeasure {z | T ≤ z.natAbs} ≤
      ENNReal.ofReal (4 * ((2 : ℝ)⁻¹)^T) := by
  classical
  have hT' : 0 < T := by
    by_contra h
    have ht : T = 0 := by omega
    have hpos : 0 < 2 * σ^2 := by positivity
    simp [ht] at hT
    linarith
  let f : ℤ → ℝ := fun z => if T ≤ z.natAbs then ((2 : ℝ)⁻¹)^z.natAbs else 0
  have hfN : Summable (fun n : ℕ => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0) :=
    summable_dyadic_nat_tail T
  have hfZ : Summable f := by
    apply Summable.of_nat_of_neg
    · simpa [f] using hfN
    · simpa [f] using hfN
  have hf0 : ∀ z, 0 ≤ f z := by intro z; unfold f; split <;> positivity
  have hz1 : (1 : ℝ≥0∞) ≤ ∑' z : ℤ, ENNReal.ofReal (gaussW σ z) := by
    have h0 := ENNReal.le_tsum (f := fun z : ℤ => ENNReal.ofReal (gaussW σ z)) 0
    simpa [gaussW] using h0
  have hdinv : (∑' z : ℤ, ENNReal.ofReal (gaussW σ z))⁻¹ ≤ 1 := by
    simpa using ENNReal.inv_le_inv.mpr hz1
  rw [PMF.toOuterMeasure_apply]
  calc
    _ ≤ ∑' z : ℤ, ENNReal.ofReal (f z) := by
      apply ENNReal.tsum_le_tsum
      intro z
      by_cases htz : T ≤ z.natAbs
      · rw [Set.indicator_of_mem (show z ∈ {z : ℤ | T ≤ z.natAbs} from htz)]
        simp only [dGauss, dif_pos hσ, PMF.normalize_apply, f, if_pos htz]
        calc
          _ ≤ ENNReal.ofReal (gaussW σ z) * 1 := by gcongr
          _ ≤ _ := by
            rw [mul_one]
            exact ENNReal.ofReal_le_ofReal
              (gaussW_le_dyadic_tail σ hσ z (hT.trans (by exact_mod_cast htz)))
      · simp [Set.indicator, htz, f]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hfZ]
      exact congrArg ENNReal.ofReal (sum_dyadic_int_tail T hT')

end PPSLattice

set_option autoImplicit false

namespace PPSLattice

open scoped BigOperators

private theorem abs_sum_weights_sub_le {α : Type} (S : Finset α) (w v : α → ℝ) (δ : ℝ)
    (h : ∀ i ∈ S, |w i-v i| ≤ δ) :
    |(∑ i ∈ S, w i) - (∑ i ∈ S, v i)| ≤ (S.card : ℝ) * δ := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, |w i-v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, δ := Finset.sum_le_sum h
    _ = _ := by simp

/-- Perturbing every weight by at most δ perturbs every event probability by
at most twice the alphabet size times δ, when both weight sums are at least one. -/
theorem normalized_weights_event_error {α : Type} (K S : Finset α) (hS : S ⊆ K)
    (w v : α → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hv : ∀ i ∈ K, 0 ≤ v i)
    (hW : 1 ≤ ∑ i ∈ K, w i) (hV : 1 ≤ ∑ i ∈ K, v i)
    (h : ∀ i ∈ K, |w i-v i| ≤ δ) :
    |(∑ i ∈ S, w i) / (∑ i ∈ K, w i) - (∑ i ∈ S, v i) / (∑ i ∈ K, v i)| ≤
      2 * (K.card : ℝ) * δ := by
  let A := ∑ i ∈ K, w i
  let B := ∑ i ∈ K, v i
  let a := ∑ i ∈ S, w i
  let b := ∑ i ∈ S, v i
  let C := (K.card : ℝ)*δ
  change 1 ≤ A at hW
  change 1 ≤ B at hV
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have hC : 0 ≤ C := by positivity
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i hi => hv i (hS hi)
  have hbB : b ≤ B := Finset.sum_le_sum_of_subset_of_nonneg hS (fun i hi _ => hv i hi)
  have hab : |a-b| ≤ C :=
    (abs_sum_weights_sub_le S w v δ (fun x hx => h x (hS hx))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS) hδ)
  have hBA : |B-A| ≤ C := by
    rw [abs_sub_comm]
    exact abs_sum_weights_sub_le K w v δ h
  have heq : a/A-b/B = (a-b)/A + (b/B)*((B-A)/A) := by field_simp; ring
  have ht : b/B ≤ 1 := (div_le_one₀ hB).mpr hbB
  have ht' : 0 ≤ b/B := div_nonneg hb0 hB.le
  change |a/A-b/B| ≤ 2 * (K.card : ℝ) * δ
  rw [heq]
  calc
    _ ≤ |(a-b)/A| + |(b/B)*((B-A)/A)| := abs_add_le ..
    _ ≤ C + C := by
      apply add_le_add
      · rw [abs_div, abs_of_pos hA]
        exact (div_le_div_of_nonneg_right hab hA.le).trans (div_le_self hC hW)
      · rw [abs_mul, abs_of_nonneg ht', abs_div, abs_of_pos hA]
        refine (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hA.le) ht).trans ?_
        exact (div_le_div_of_nonneg_right hBA hA.le).trans (div_le_self hC hW)
    _ = _ := by dsimp [C]; ring

end PPSLattice

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

private theorem gauss_point_toReal (σ : ℝ) (hσ : 0 < σ) (z : ℤ) :
    (dGauss σ z).toReal = gaussW σ z / (∑' x : ℤ, gaussW σ x) := by
  have hn : ∀ z, 0 ≤ gaussW σ z := fun _ => (Real.exp_pos _).le
  have hsum : 0 ≤ ∑' x : ℤ, gaussW σ x := tsum_nonneg hn
  simp only [dGauss, dif_pos hσ, PMF.normalize_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← ENNReal.ofReal_tsum_of_nonneg hn (gaussW_summable σ hσ),
    ENNReal.toReal_ofReal (hn _), ENNReal.toReal_ofReal hsum, div_eq_mul_inv]

private theorem pmf_event_range_sum {ι α : Type} [Fintype ι] (p : PMF α)
    (e : ι → α) (he : Function.Injective e) (S : Set α) [DecidablePred (fun i => e i ∈ S)] :
    (p.toOuterMeasure (S ∩ Set.range e)).toReal =
      ∑ i ∈ Finset.univ.filter (fun i : ι => e i ∈ S), (p (e i)).toReal := by
  classical
  let g : α → ℝ≥0∞ := (S ∩ Set.range e).indicator p
  have hg : Function.support g ⊆ Set.range e := by
    intro x hx
    by_contra h
    exact hx (by simp [g, h])
  rw [PMF.toOuterMeasure_apply, ← he.tsum_eq hg, tsum_fintype]
  rw [ENNReal.toReal_sum]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : e i ∈ S <;> simp [g, h]
  · intro i _
    by_cases h : e i ∈ S <;> simp [g, h, PMF.apply_ne_top]

private theorem gauss_filtered_event_weights {ι : Type} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) (e : ι → ℤ) (he : Function.Injective e)
    (S : Set ℤ) [DecidablePred (fun i => e i ∈ S)]
    (hU : ∃ z ∈ Set.range e, z ∈ (dGauss σ).support) :
    (((dGauss σ).filter (Set.range e) hU).toOuterMeasure S).toReal =
      (∑ i ∈ Finset.univ.filter (fun i : ι => e i ∈ S), gaussW σ (e i)) /
        (∑ i : ι, gaussW σ (e i)) := by
  rw [pmf_filter_event, ENNReal.toReal_div, pmf_event_range_sum (dGauss σ) e he S]
  have hu := pmf_event_range_sum (dGauss σ) e he Set.univ
  simp at hu
  rw [hu]
  simp_rw [gauss_point_toReal σ hσ, ← Finset.sum_div]
  have hsum : 0 < ∑' x : ℤ, gaussW σ x :=
    (gaussW_summable σ hσ).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  rw [div_div_div_cancel_right₀ hsum.ne']

/-- Quantitative finite-coin realization of a scalar discrete Gaussian from a
bounded alphabet and dyadically rounded integer weights. The three terms cover
Gaussian tails, normalization of the rounded weights, and the uniform ticket
generated from finitely many fair coins. -/
theorem discreteGaussian_finite_seed_event_error {R : ℕ} [NeZero R] (σ : ℝ) (hσ : 0 < σ)
    (T : ℕ) (hT : 2*σ^2 ≤ (T : ℝ))
    (ws : List ℕ) [NeZero ws.sum] (e : Fin ws.length → ℤ)
    (he : Function.Injective e) (hRange : Set.range e = {z : ℤ | z.natAbs ≤ T})
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 ≤ δ) (hSum : C ≤ (ws.sum : ℝ))
    (hApprox : ∀ i : Fin ws.length, |gaussW σ (e i) - (ws[i.val] : ℝ)/C| ≤ δ)
    (S : Set ℤ) :
    |(((PMF.uniformOfFintype (Fin R)).map
        (e ∘ weightedOutput ws ∘ residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne ws.sum)))).toOuterMeasure S).toReal -
      ((dGauss σ).toOuterMeasure S).toReal| ≤
        (ws.sum : ℝ)/R + 2 * (ws.length : ℝ) * δ + 4 * ((2 : ℝ)⁻¹)^T := by
  classical
  let U := Set.range e
  have hzU : (0 : ℤ) ∈ U := by simp [U, hRange]
  have hU : ∃ z ∈ U, z ∈ (dGauss σ).support := by
    refine ⟨0, hzU, ?_⟩
    have hr := gauss_point_toReal σ hσ 0
    have hsum : 0 < ∑' x : ℤ, gaussW σ x :=
      (gaussW_summable σ hσ).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
    have hr' : 0 < (dGauss σ 0).toReal := by
      rw [hr]
      exact div_pos (Real.exp_pos _) hsum
    exact (PMF.mem_support_iff _ _).2 (fun h => by rw [h, ENNReal.toReal_zero] at hr'; exact (lt_irrefl _) hr')
  let A : Finset (Fin ws.length) := Finset.univ.filter (fun i => e i ∈ S)
  have hseed := weightedOutput_seed_error (R:=R) ws A
  have hS : (A : Set (Fin ws.length)) = e ⁻¹' S := by ext i; simp [A]
  rw [hS] at hseed
  rw [show e ∘ weightedOutput ws ∘ residueOfFin (Nat.pos_of_ne_zero (NeZero.ne ws.sum)) =
      e ∘ (weightedOutput ws ∘ residueOfFin (Nat.pos_of_ne_zero (NeZero.ne ws.sum))) by rfl,
    ← PMF.map_comp, PMF.toOuterMeasure_map_apply]
  have hfiltered := gauss_filtered_event_weights σ hσ e he S hU
  have hweightsSum : (∑ i : Fin ws.length, (ws[i.val] : ℝ)) = (ws.sum : ℝ) := by
    have hh := List.sum_ofFn (f := fun i : Fin ws.length => ws[i.val])
    rw [List.ofFn_getElem] at hh
    exact_mod_cast hh.symm
  have hw0 : 1 ≤ ∑ i : Fin ws.length, gaussW σ (e i) := by
    obtain ⟨i0,hi0⟩ := hzU
    have h0 : gaussW σ (e i0) = 1 := by simp [hi0,gaussW]
    rw [← h0]
    exact Finset.single_le_sum (f := fun i : Fin ws.length => gaussW σ (e i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i0)
  have hw1 : 1 ≤ ∑ i : Fin ws.length, (ws[i.val] : ℝ)/C := by
    rw [← Finset.sum_div, hweightsSum]
    exact (le_div_iff₀ hC).2 (by simpa using hSum)
  have hweights := normalized_weights_event_error Finset.univ A (Finset.subset_univ A)
    (fun i => gaussW σ (e i)) (fun i => (ws[i.val] : ℝ)/C) δ hδ
      (fun i _ => div_nonneg (by positivity) hC.le) hw0 hw1 (fun i _ => hApprox i)
  rw [← Finset.sum_div, ← Finset.sum_div, hweightsSum,
    div_div_div_cancel_right₀ hC.ne'] at hweights
  change |(∑ i ∈ A, gaussW σ (e i)) / (∑ i, gaussW σ (e i)) -
    (∑ i ∈ A, (ws[i.val] : ℝ))/(ws.sum : ℝ)| ≤ _ at hweights
  have hGE := pmf_filter_event_error (dGauss σ) S U hU
  have hTail := discrete_gaussian_dyadic_tail σ hσ T hT
  have hIncl : Uᶜ ⊆ {z : ℤ | T ≤ z.natAbs} := by
    intro z hz
    have hz' : ¬ z.natAbs ≤ T := by simpa [U,hRange] using hz
    exact (lt_of_not_ge hz').le
  have hvalTail := (dGauss σ).toOuterMeasure.mono hIncl
  have hTotalTail : ((dGauss σ).toOuterMeasure Uᶜ).toReal ≤ 4 * ((2 : ℝ)⁻¹)^T := by
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hvalTail.trans hTail)
  rw [hfiltered] at hGE
  rw [Finset.card_univ, Fintype.card_fin] at hweights
  let P := (((PMF.uniformOfFintype (Fin R)).map
    ((weightedOutput ws) ∘ (residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne ws.sum))))).toOuterMeasure
      (e ⁻¹' S)).toReal
  let W := (∑ i ∈ A, (ws[i.val] : ℝ))/(ws.sum : ℝ)
  let G := (∑ i ∈ A, gaussW σ (e i)) / (∑ i, gaussW σ (e i))
  let O := ((dGauss σ).toOuterMeasure S).toReal
  change |P-W| ≤ (ws.sum : ℝ)/R at hseed
  change |G-W| ≤ 2 * (ws.length : ℝ) * δ at hweights
  change |O-G| ≤ ((dGauss σ).toOuterMeasure Uᶜ).toReal at hGE
  change |P-O| ≤ _
  have h1 := abs_sub_le P W O
  have h2 := abs_sub_le W G O
  rw [abs_sub_comm W G, abs_sub_comm G O] at h2
  linarith

end PPSLattice

namespace PPSLattice
private theorem map_apply_at_of_injective {α β : Type} (f : α → β) (p : PMF α)
    (h : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (h he).symm)

theorem map_uniformOfFintype_equiv {α β : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [map_apply_at_of_injective _ _ e.injective,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]
end PPSLattice

open OAI.MetricKMedian.Binary
namespace PPSLattice
theorem wordValue_testBit (xs : List Bool) (i : ℕ) :
    (Word.value xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    have hvalue : Word.value (b :: xs) = Nat.bit b (Word.value xs) := by
      rw [Word.value_cons, Nat.bit_val]
      omega
    rw [hvalue]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_bit_succ, ih]
end PPSLattice

open OAI.MetricKMedian.Binary
namespace PPSLattice
open scoped ENNReal BigOperators
private theorem gaussianWeights_len (σ T r : ℕ) : (gaussianWeights σ T r).length = 2*T+1 := by
  simp [gaussianWeights]

private theorem gaussianWeights_mid (σ T r : ℕ) :
    (gaussianWeights σ T r)[T]'(by rw [gaussianWeights_len]; omega) = 2^r := by
  simp [gaussianWeights, gaussianMagnitude, integerExpNegative_zero]

private theorem gaussianWeights_sum_ge (σ T r : ℕ) : 2^r ≤ (gaussianWeights σ T r).sum := by
  let ws := gaussianWeights σ T r
  have hws := gaussianWeights_len σ T r
  let i : Fin ws.length := ⟨T, by change T < (gaussianWeights σ T r).length; rw [hws]; omega⟩
  have hi : ws[i.val] = 2^r := gaussianWeights_mid σ T r
  change 2^r ≤ ws.sum
  rw [← hi]
  have hf := List.sum_ofFn (f := fun j : Fin ws.length => ws[j.val])
  rw [List.ofFn_getElem] at hf
  rw [hf]
  exact Finset.single_le_sum (f := fun j : Fin ws.length => ws[j.val])
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem gaussianIndex_range (σ T r : ℕ) :
    Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) =
      {z | z.natAbs ≤ T} := by
  have hf := gaussianWeights_len σ T r
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val < 2*T+1 := i.isLt.trans_eq hf
    change ((i.val : ℤ)-T).natAbs ≤ T
    have h : |(i.val : ℤ)-T| ≤ (T : ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    exact_mod_cast (show ((((i.val : ℤ)-T).natAbs : ℕ) : ℤ) ≤ (T : ℤ) by
      rw [Int.natCast_natAbs]; exact h)
  · intro hz
    have hz' : |z| ≤ (T : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hz
    obtain ⟨hlo,hhi⟩ := abs_le.mp hz'
    have hi : (z+T).toNat < (gaussianWeights σ T r).length := by rw [hf]; omega
    refine ⟨⟨(z+T).toNat, hi⟩, ?_⟩
    change ((z+T).toNat : ℤ)-(T : ℤ) = z
    omega

/-- Explicit scalar Gaussian sampler guarantee: each output event differs from
the exact mission Gaussian by at most the sum of the ticket, rounding and tail
errors. The seed count can be any positive power of two. -/
theorem scalarGaussianOffset_event_error {R : ℕ} [NeZero R]
    (σ T r : ℕ) (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) (S : Set ℤ) :
    |(((PMF.uniformOfFintype (Fin R)).map
        (fun seed => (scalarGaussianOffset σ T r seed.val : ℤ)-T)).toOuterMeasure S).toReal -
      ((dGauss (σ : ℝ)).toOuterMeasure S).toReal| ≤
        ((gaussianWeights σ T r).sum : ℝ)/R + 4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r +
          4*((2 : ℝ)⁻¹)^T := by
  let ws := gaussianWeights σ T r
  let e : Fin ws.length → ℤ := fun i => (i.val : ℤ)-T
  have hw : 2^r ≤ ws.sum := gaussianWeights_sum_ge σ T r
  let : NeZero ws.sum := ⟨by
    have hpos : 0 < 2^r := by positivity
    omega⟩
  have he : Function.Injective e := by
    intro x y h
    apply Fin.ext
    change (x.val : ℤ)-T = (y.val : ℤ)-T at h
    omega
  have hs : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hTR : 2*(σ : ℝ)^2 ≤ (T : ℝ) := by exact_mod_cast hT
  have hC : (0 : ℝ) < 2^r := by positivity
  have hApp (i : Fin ws.length) :
      |gaussW (σ : ℝ) (e i) - (ws[i.val] : ℝ)/(2 : ℝ)^r| ≤ 2 * ((2 : ℝ)⁻¹)^r := by
    let x := gaussianMagnitude σ T i.val
    have hReal : (x : ℝ) = ((e i : ℤ) : ℝ)^2 / (2*(σ : ℝ)^2) := by
      norm_num [x, gaussianMagnitude, e]
    have h0 : 0 ≤ x := by
      unfold x gaussianMagnitude
      positivity
    have hDom : (e i).natAbs ≤ T := by
      have h := Set.mem_range_self (f := e) i
      change e i ∈ Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) at h
      simpa [gaussianIndex_range] using h
    have hDomR : |((e i : ℤ) : ℝ)| ≤ (T : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hDom
    have hLT : (x : ℝ) ≤ ((T^2+1 : ℕ) : ℝ) := by
      rw [hReal]
      have hσ' : (0 : ℝ) < σ := by linarith
      have hden : 1 ≤ 2*(σ : ℝ)^2 := by nlinarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hDomR 2
      rw [sq_abs] at hsq
      exact (div_le_self (sq_nonneg _) hden).trans (by push_cast; linarith)
    have hx : x ≤ ((T^2+1 : ℕ) : ℚ) := by exact_mod_cast hLT
    have hweight : ws[i.val] = integerExpNegative x (T^2+1) r := by
      simp [ws, gaussianWeights, x]
    rw [hweight]
    unfold gaussW
    rw [show -(((e i : ℤ) : ℝ)^2) / (2*(σ : ℝ)^2) = -(x : ℝ) by rw [hReal]; ring]
    exact integerExpNegative_scaled_error x (T^2+1) r (by omega) h0 hx
  have hCore := discreteGaussian_finite_seed_event_error (R:=R) (σ : ℝ) (by linarith)
    T hTR ws e he (gaussianIndex_range σ T r) ((2 : ℝ)^r) (2 * ((2 : ℝ)⁻¹)^r)
    hC (by positivity) (by exact_mod_cast hw) hApp S
  change |(((PMF.uniformOfFintype (Fin R)).map
    (fun seed => (scalarGaussianOffset σ T r seed.val : ℤ)-T)).toOuterMeasure S).toReal -
    ((dGauss (σ : ℝ)).toOuterMeasure S).toReal| ≤ _ at hCore
  refine hCore.trans_eq ?_
  change ((gaussianWeights σ T r).sum : ℝ)/R + 2*((gaussianWeights σ T r).length : ℝ)*
    (2*((2 : ℝ)⁻¹)^r) + 4*((2 : ℝ)⁻¹)^T = _
  rw [gaussianWeights_len]
  push_cast
  ring

private theorem wordValue_lt_pow (w : List Bool) : Word.value w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;>
      simp only [Word.value_cons, Bool.toNat_false, Bool.toNat_true, List.length_cons, pow_succ] <;>
      omega

private def wordSeedToFin (b : ℕ) (x : Fin b → Bool) : Fin (2^b) :=
  ⟨Word.value (List.ofFn x), by simpa using wordValue_lt_pow (List.ofFn x)⟩

noncomputable def wordSeedEquiv (b : ℕ) : (Fin b → Bool) ≃ Fin (2^b) :=
  Equiv.ofBijective (wordSeedToFin b) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      intro x y h
      have hval : Word.value (List.ofFn x) = Word.value (List.ofFn y) := congrArg Fin.val h
      funext i
      have hi := congrArg (fun q : ℕ => q.testBit i.val) hval
      simpa [wordValue_testBit,i.isLt] using hi,
    by simp⟩

/-- The finite-seed Gaussian error for the mission's exact distribution of b
independent fair bits. The implementation is the one verified above. -/
theorem scalarGaussianOffset_uniformDist_error
    (σ T r b : ℕ) (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) (S : Set ℤ) :
    |(((AvgPHETH.uniformDist b).map
        (fun bits => (scalarGaussianOffset σ T r (Word.value bits) : ℤ)-T)).toOuterMeasure S).toReal -
      ((dGauss (σ : ℝ)).toOuterMeasure S).toReal| ≤
        ((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^b +
          4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T := by
  let : NeZero (2^b) := ⟨by positivity⟩
  let f : Fin (2^b) → ℤ := fun seed => (scalarGaussianOffset σ T r seed.val : ℤ)-T
  have hUniform := map_uniformOfFintype_equiv (wordSeedEquiv b)
  have hmap : (AvgPHETH.uniformDist b).map
      (fun bits => (scalarGaussianOffset σ T r (Word.value bits) : ℤ)-T) =
        (PMF.uniformOfFintype (Fin (2^b))).map f := by
    unfold AvgPHETH.uniformDist
    rw [PMF.map_comp, ← hUniform, PMF.map_comp]
    rfl
  rw [hmap]
  simpa [f] using scalarGaussianOffset_event_error (R:=2^b) σ T r hσ hT S

theorem gaussianWeights_sum_le (σ T r : ℕ) :
    (gaussianWeights σ T r).sum ≤ (2*T+1)*2^r := by
  have h : ∀ l : List ℕ, (∀ k ∈ l, k ≤ 2^r) → l.sum ≤ l.length*2^r := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := hl a (List.mem_cons_self ..)
      have hs := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      omega
  rw [← gaussianWeights_len σ T r]
  apply h
  intro k hk
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  exact integerExpNegative_le_pow _ _ _

/-- Every ticket gives an integer within the selected finite Gaussian alphabet. -/
theorem scalarGaussianOffset_short (σ T r ticket : ℕ) :
    ((scalarGaussianOffset σ T r ticket : ℤ) - (T : ℤ)).natAbs ≤ T := by
  have hp : 0 < (gaussianWeights σ T r).sum :=
    (by positivity : 0 < (2 : ℕ)^r).trans_le (gaussianWeights_sum_ge σ T r)
  have hlt : scalarGaussianOffset σ T r ticket < (gaussianWeights σ T r).length :=
    weightedChoice_lt_length _ _ (Nat.mod_lt _ hp)
  have hh : (scalarGaussianOffset σ T r ticket : ℤ) - (T : ℤ) ∈
      Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) :=
    ⟨⟨_, hlt⟩,rfl⟩
  rwa [gaussianIndex_range] at hh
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

theorem finiteSmudging_approx (m chi lam : ℕ) :
    EventApprox (finiteSmudging m chi lam) (unifInt ⌊Real.sqrt m * (chi : ℝ)⌋₊) (coinError lam) := by
  classical
  unfold coinError
  apply EventApprox.ofReal_error (by positivity)
  intro S
  rw [← boolEventMap _ S,← boolEventMap _ S]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    ((finiteSmudging_properties.2 m chi lam).2.2 (fun z => decide (z ∈ S)))

private theorem exponential_room (T lam : ℕ) :
    (2*T+1 : ℝ) * 2^lam ≤ 2^(4*(lam+T+1)) := by
  have h01 : 2*T+1 ≤ 2^(T+2) := by
    rw [show T+2 = (T+1)+1 by omega,pow_succ]
    have hh : T+1 ≤ 2^(T+1) := Nat.lt_two_pow_self.le
    omega
  have h02 : (2^lam : ℕ)*(2*T+1) ≤ 2^(4*(lam+T+1)) := by
    calc
      _ ≤ 2^lam*2^(T+2) := Nat.mul_le_mul_left _ h01
      _ = 2^(lam+(T+2)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h : (2^lam : ℝ)*(2*T+1) ≤ 2^(4*(lam+T+1)) := by exact_mod_cast h02
  simpa only [mul_comm] using h

theorem gaussianDyadicError_le (σ T lam : ℕ) (hT : lam ≤ T) :
    let r := 4*(lam+T+1)
    ((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^(2*r+lam) +
      4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T ≤ 9*(1/(2:ℝ)^lam) := by
  let r := 4*(lam+T+1)
  have hRoom : (2*T+1 : ℝ)*2^lam ≤ 2^r := exponential_room T lam
  have hRoom' : (2*T+1 : ℝ)/(2:ℝ)^r ≤ 1/(2:ℝ)^lam := by
    exact (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)^r)
      (by positivity : 0 < (2:ℝ)^lam)).mpr (by simpa using hRoom)
  have hS : ((gaussianWeights σ T r).sum : ℝ) ≤ (2*T+1)*(2:ℝ)^r := by
    exact_mod_cast gaussianWeights_sum_le σ T r
  have hS' : ((gaussianWeights σ T r).sum : ℝ)/(2:ℝ)^(2*r+lam) ≤ 1/(2:ℝ)^lam := by
    apply (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)^(2*r+lam))
      (by positivity : 0 < (2:ℝ)^lam)).mpr
    simp only [one_mul,pow_add,show 2*r = r+r by omega]
    calc
      _ ≤ ((2*T+1)*(2:ℝ)^r)*(2:ℝ)^lam := mul_le_mul_of_nonneg_right hS (by positivity)
      _ = (2:ℝ)^r * ((2*T+1)*(2:ℝ)^lam) := by ac_rfl
      _ ≤ (2:ℝ)^r*(2:ℝ)^r := mul_le_mul_of_nonneg_left hRoom (by positivity)
      _ ≤ (2:ℝ)^r*(2:ℝ)^r*(2:ℝ)^lam := le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hP : (2:ℝ)^lam ≤ (2:ℝ)^T := pow_le_pow_right₀ (by norm_num) hT
  have hTail : 1/(2:ℝ)^T ≤ 1/(2:ℝ)^lam :=
    one_div_le_one_div_of_le (by positivity) hP
  change ((gaussianWeights σ T r).sum : ℝ)/(2:ℝ)^(2*r+lam) + _ + _ ≤ _
  rw [inv_pow,inv_pow,← one_div,← one_div]
  have hScaled :
      4*(2*(T : ℝ)+1) * (1/(2:ℝ)^r) ≤ 4*(1/(2:ℝ)^lam) := by
    simpa only [div_eq_mul_inv,one_mul,mul_assoc] using
      mul_le_mul_of_nonneg_left hRoom' (by norm_num : (0:ℝ) ≤ 4)
  linarith

theorem finiteGaussian_approx (σ T lam : ℕ) (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) (hLam : lam ≤ T) :
    let r := 4*(lam+T+1)
    EventApprox (finiteGaussian σ T r (2*r+lam)) (dGauss (σ:ℝ)) (9*coinError lam) := by
  let r := 4*(lam+T+1)
  have e := EventApprox.ofReal_error (by positivity) (scalarGaussianOffset_uniformDist_error σ T r (2*r+lam) hσ hT)
  apply EventApprox.weaken_here e
  unfold coinError
  have hN : ENNReal.ofReal (9:ℝ) = 9 := by norm_num
  rw [← hN,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9)]
  exact ENNReal.ofReal_le_ofReal (gaussianDyadicError_le σ T lam hLam)

end PPSLattice.FiniteCoins

namespace PPSLattice.FiniteCoins
private theorem finiteGuardTag_approx {q B lam : ℕ} (h : 4*B+3 < q) :
    EventApprox (finiteGuardTag q B lam) (tgLaw q B) (ENNReal.ofReal (1/(2^lam : ℕ))) := by
  classical
  apply EventApprox.ofReal_error (by positivity)
  intro S
  rw [← boolEventMap _ S,← boolEventMap _ S]
  exact (finiteGuardTag_properties.2 q B lam h).2 (fun z => decide (z ∈ S))
end PPSLattice.FiniteCoins


namespace PPSLattice.FiniteCoins
theorem assembleHardwiredWords_eq_figCode (lam N n q m : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N*m)) (ZMod q)) (i : ℕ) (mu msk : Str)
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N*m) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q) (r : List ℕ) :
    assembleHardwiredWords (skEncInputCode (lam,N,encMat q A,msk,i,mu))
      (BeyondDS.tup [encNat n,encBin q])
      (BeyondDS.tup
        [BeyondDS.tup [BeyondDS.tup [encVec q s,encVec q e],BeyondDS.tup [encMat q P,encVec q et]],
          BeyondDS.tup [encVec q tg,BeyondDS.tup (r.map encBin)]]) =
      figCode lam N n q A s e P et tg i mu r := by
  simp [assembleHardwiredWords,skEncInputCode,figCode]

/-- Combining the independent field samplers and writing the full hardwired word costs only
one polynomial tape. All fields use the original Figure 1 encodings. -/

theorem hardwireRandomWords_eq_chain (secret error projection smudge tags padding : PMF Str) :
    hardwireRandomWords secret error projection smudge tags padding =
      secret.bind (fun s => error.bind fun e => projection.bind fun Pm => smudge.bind fun et =>
        tags.bind fun tg => padding.map fun r =>
          BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [s,e],BeyondDS.tup [Pm,et]],BeyondDS.tup [tg,r]]) := by
  simp only [hardwireRandomWords,pairLaw,PMF.bind_bind,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]

theorem map_iidVec_source {α β : Type} (p : PMF α) (f : α → β) (n : ℕ) :
    (iidVec p n).map (fun v j => f (v j)) = iidVec (p.map f) n := by
  induction n with
  | zero =>
    simp only [iidVec,PMF.pure_map]
    congr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [iidVec,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
    apply congrArg (fun g => p.bind g)
    funext a
    rw [← ih,PMF.map_comp]
    apply congrArg (fun g => (iidVec p n).map g)
    funext v i
    exact Fin.cases rfl (fun _ => rfl) i

/-- Sequential presentation of the six independent Figure 1 draws and their exact original
hardwire serialization. -/
noncomputable def typedHardwireLaw (a : SkEncInput) (n q d lam : ℕ)
    (secret : PMF (Fin n → ZMod q)) (error : PMF (Fin d → ZMod q))
    (projection : PMF (Matrix (Fin n) (Fin lam) (ZMod q)))
    (smudge tags : PMF (Fin lam → ZMod q)) (padding : PMF (Fin (d+n*lam+lam) → ℕ)) : PMF Str :=
  secret.bind fun s => error.bind fun e => projection.bind fun Pm => smudge.bind fun et =>
    tags.bind fun tg => padding.map fun r =>
      assembleHardwiredWords (skEncInputCode a) (BeyondDS.tup [encNat n,encBin q])
        (BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [encVec q s,encVec q e],
          BeyondDS.tup [encMat q Pm,encVec q et]],BeyondDS.tup [encVec q tg,BeyondDS.tup ((List.ofFn r).map encBin)]])

noncomputable def finiteNatural (d lam : ℕ) : PMF ℕ :=
  (AvgPHETH.uniformDist (Nat.clog 2 d+lam)).map fun w => decBin w % d

theorem preparedHardwireLaw_eq_typed (prep : SkEncInput → PreparedSkEnc) (a : SkEncInput)
    (hQ : (prep a).q ≠ 0) :
    let p := prep a
    preparedHardwireLaw prep a =
      typedHardwireLaw a p.n p.q p.width p.lam
        (iidVec ((finiteNatural p.q p.lam).map (fun z : ℕ => (z : ZMod p.q))) p.n)
        (iidVec ((finiteGaussian p.chi p.cutoff p.precision p.tickets).map (fun z : ℤ => (z : ZMod p.q))) p.width)
        (finiteMatrix p.q p.lam p.n p.lam)
        (iidVec ((finiteSmudging p.m p.chit p.lam).map (fun z : ℤ => (z : ZMod p.q))) p.lam)
        (iidVec (finiteGuardTag p.q p.B p.lam) p.lam)
        (iidVec (finiteNatural p.paddingRange p.lam) (p.width+p.n*p.lam+p.lam)) := by
  let p := prep a
  have hh : preparedHardwireLaw prep a = preparedHardwireLaw (fun _ => p) a := rfl
  dsimp only
  rw [hh]
  change p.q ≠ 0 at hQ
  dsimp only [p] at *
  generalize hp : prep a = pa at *
  change preparedHardwireLaw (fun _ => pa) a =
    typedHardwireLaw a pa.n pa.q pa.width pa.lam
      (iidVec ((finiteNatural pa.q pa.lam).map (fun z : ℕ => (z : ZMod pa.q))) pa.n)
      (iidVec ((finiteGaussian pa.chi pa.cutoff pa.precision pa.tickets).map (fun z : ℤ => (z : ZMod pa.q))) pa.width)
      (finiteMatrix pa.q pa.lam pa.n pa.lam)
      (iidVec ((finiteSmudging pa.m pa.chit pa.lam).map (fun z : ℤ => (z : ZMod pa.q))) pa.lam)
      (iidVec (finiteGuardTag pa.q pa.B pa.lam) pa.lam)
      (iidVec (finiteNatural pa.paddingRange pa.lam) (pa.width+pa.n*pa.lam+pa.lam))
  obtain ⟨lam,q,n,m,d,chi,chit,B,T,r,b,R⟩ := pa
  have hQ' : q ≠ 0 := hQ
  let : NeZero q := ⟨hQ'⟩
  have hS : (finiteSecret (lam,q)).map (fun z : ℤ => (z : ZMod q)) =
      (finiteNatural q lam).map (fun z : ℕ => (z : ZMod q)) := by
    unfold finiteSecret finiteNatural
    rw [PMF.map_comp,PMF.map_comp]
    congr 1
    funext w
    exact Int.cast_natCast _
  have hT : (tagInt (lam,q,B)).map (fun z : ℤ => (z : ZMod q)) = finiteGuardTag q B lam := by
    unfold tagInt
    rw [PMF.map_comp]
    calc
      _ = (finiteGuardTag q B lam).map id := by
        congr 1
        funext z
        exact (Int.cast_natCast z.val).trans (ZMod.natCast_zmod_val z)
      _ = _ := PMF.map_id _
  have hR : sampleLaw (lam,R) = (finiteNatural R lam).map encBin := by
    simp only [sampleLaw,finiteNatural,PMF.map_comp,Function.comp_def]
  have hEnc {ι : Type} (law : ι → PMF ℤ) (input : ι) (k : ℕ) :
      encodedResidues law (input,k,q) =
        (iidVec ((law input).map (fun z : ℤ => (z : ZMod q))) k).map (encVec q) := by
    unfold encodedResidues
    rw [← map_iidVec_source,PMF.map_comp]
    rfl
  unfold preparedHardwireLaw
  dsimp only [SecretInput,ErrorInput,ProjectionInput,SmudgeInput,TagInput,PaddingInput]
  rw [hardwireRandomWords_eq_chain,hEnc,hEnc,hEnc,hEnc,hS,hT,hR,← map_iidVec_source]
  simp only [typedHardwireLaw,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def,List.map_ofFn]
  simp only [← map_iidVec_source (finiteNatural R lam) encBin,PMF.map_comp,Function.comp_def]
end PPSLattice.FiniteCoins

open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PPSLattice.FiniteCoins

private theorem typedHardwire_approx (a : SkEncInput) (n q d lam : ℕ)
    (s₁ s₂ : PMF (Fin n → ZMod q)) (e₁ e₂ : PMF (Fin d → ZMod q))
    (P₁ P₂ : PMF (Matrix (Fin n) (Fin lam) (ZMod q)))
    (et₁ et₂ tg₁ tg₂ : PMF (Fin lam → ZMod q)) (r₁ r₂ : PMF (Fin (d+n*lam+lam) → ℕ))
    (εS εE εP εT εG εR : ℝ≥0∞)
    (hS : EventApprox s₁ s₂ εS) (hE : EventApprox e₁ e₂ εE) (hP : EventApprox P₁ P₂ εP)
    (hT : EventApprox et₁ et₂ εT) (hG : EventApprox tg₁ tg₂ εG) (hR : EventApprox r₁ r₂ εR) :
    EventApprox (typedHardwireLaw a n q d lam s₁ e₁ P₁ et₁ tg₁ r₁)
      (typedHardwireLaw a n q d lam s₂ e₂ P₂ et₂ tg₂ r₂) (εS+(εE+(εP+(εT+(εG+εR))))) := by
  unfold typedHardwireLaw
  exact hS.bind fun _ => hE.bind fun _ => hP.bind fun _ => hT.bind fun _ =>
    hG.bind fun _ => hR.map _

private theorem idealSkEnc_eq_typed (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N)))
    (msk : Str) (i : ℕ) (mu : Str) [NeZero (P.q lam N)] :
    let q := P.q lam N
    let n := P.n lam N
    let m := P.m lam N
    let d := Nat.clog 2 N*m
    let R := 2^(Nat.clog 2 q+lam)/q
    let a : SkEncInput := (lam,N,encMat q A,msk,i,mu)
    (construction46 P K sC H F G).skEnc lam N (encMat q A) msk i mu =
      construction46SkEncFromHardwire K F G (fun _ =>
        typedHardwireLaw a n q d lam (iidVec (uniformZq q) n) (iidVec (dGaussZq q (P.chi lam N)) d)
          (uniformMat q n lam)
          (iidVec ((unifInt ⌊Real.sqrt m * (P.chit lam N : ℝ)⌋₊).map (fun z : ℤ => (z : ZMod q))) lam)
          (iidVec (tgLaw q (P.B lam N)) lam)
          (iidVec (MinSumClust.unifOr (Finset.range R) 0) (d+n*lam+lam))) a := by
  simp only [construction46SkEncFromHardwire,typedHardwireLaw,construction46,
    PMF.bind_bind,PMF.bind_map,Function.comp_def,decMat_encMat_checked,assembleHardwiredWords_eq_figCode]

/-- The ideal Figure 1 sampling law before compilation or garbling, retaining the actual
hardwired code. -/
noncomputable def idealFigureCodeLaw (P : Params) (lam N : ℕ)
    (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N)))
    (i : ℕ) (mu : Str) : PMF Str :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let d := Nat.clog 2 N*m
  let R := 2^(Nat.clog 2 q+lam)/q
  (iidVec (uniformZq q) n).bind fun s =>
    (iidVec (dGaussZq q (P.chi lam N)) d).bind fun e =>
      (uniformMat q n lam).bind fun Pm =>
        (iidVec ((unifInt ⌊Real.sqrt m * (P.chit lam N : ℝ)⌋₊).map (fun z : ℤ => (z : ZMod q))) lam).bind fun et =>
          (iidVec (tgLaw q (P.B lam N)) lam).bind fun tg =>
            (iidVec (MinSumClust.unifOr (Finset.range R) 0) (d+n*lam+lam)).map fun r =>
              figCode lam N n q A s e Pm et tg i mu (List.ofFn r)

/-- The same finite encryption error holds before compilation, which allows an external
garbling oracle to supply the circuit garbling. -/
theorem construction46FiniteHardwire_eventApprox (P : Params) (c : ℕ) (hP : P.Valid c)
    (lam N : ℕ) (hN : 1 ≤ N) (hGuard : 4*P.B lam N+3 < P.q lam N)
    (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N)))
    (msk : Str) (i : ℕ) (mu : Str) :
    let n := P.n lam N
    let d := Nat.clog 2 N*P.m lam N
    EventApprox (preparedHardwireLaw (sourcePreparedSkEnc P) (lam,N,encMat (P.q lam N) A,msk,i,mu))
      (idealFigureCodeLaw P lam N A i mu)
      ((↑(n+10*d+2*n*lam+3*lam) : ℝ≥0∞)*coinError lam) := by
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let d := Nat.clog 2 N*m
  let χ := P.chi lam N
  let χt := P.chit lam N
  let B := P.B lam N
  let R := 2^(Nat.clog 2 q+lam)/q
  let T := 2*χ^2+lam
  let r := 4*(lam+T+1)
  let w := 2*r+lam
  let a : SkEncInput := (lam,N,encMat q A,msk,i,mu)
  let p : PreparedSkEnc := ⟨lam,q,n,m,d,χ,χt,B,T,r,w,R⟩
  obtain ⟨hq,hn,hχ⟩ := hP.1 lam N hN
  let : NeZero q := ⟨hq.ne_zero⟩
  have hR : 0 < R := Nat.div_pos
    ((Nat.le_pow_clog (by decide : 1 < 2) q).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)))
    hq.pos
  let : NeZero R := ⟨Nat.ne_of_gt hR⟩
  have hPrep : sourcePreparedSkEnc P a = p := by
    simp only [sourcePreparedSkEnc,a,if_neg (by omega : N ≠ 0)]
    rfl
  have hFinite := preparedHardwireLaw_eq_typed (sourcePreparedSkEnc P) a
    (show (sourcePreparedSkEnc P a).q ≠ 0 by rw [hPrep]; exact hq.ne_zero)
  change preparedHardwireLaw (sourcePreparedSkEnc P) a = _ at hFinite
  rw [hPrep] at hFinite
  have hU : EventApprox ((finiteNatural q lam).map (fun z : ℕ => (z : ZMod q))) (uniformZq q) (coinError lam) :=
    (finiteNatural_approx_raw q lam).map _
  have hE : EventApprox ((finiteGaussian χ T r w).map (fun z : ℤ => (z : ZMod q)))
      (dGaussZq q χ) (9*coinError lam) := by
    exact (finiteGaussian_approx χ T lam (show 1 ≤ χ from hχ) (by dsimp [T]; omega) (by dsimp [T]; omega)).map _
  have hMat : EventApprox (finiteMatrix q lam n lam) (uniformMat q n lam)
      ((n:ℝ≥0∞)*((lam:ℝ≥0∞)*coinError lam)) := by
    simpa only [finiteMatrix,finiteNatural,PMF.map_comp,Function.comp_def,uniformMat]
      using ((hU.iidVec_bound lam).iidVec_bound n).map Matrix.of
  have hSm := ((finiteSmudging_approx m χt lam).map (fun z : ℤ => (z : ZMod q))).iidVec_bound lam
  have hTag : EventApprox (finiteGuardTag q B lam) (tgLaw q B) (coinError lam) := by
    simpa [coinError] using (finiteGuardTag_approx (q:=q) (B:=B) (lam:=lam) hGuard)
  have hPad : EventApprox (finiteNatural R lam) (MinSumClust.unifOr (Finset.range R) 0) (coinError lam) :=
    finiteNatural_approx_raw R lam
  have hWord := typedHardwire_approx a n q d lam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hU.iidVec_bound n) (hE.iidVec_bound d) hMat hSm (hTag.iidVec_bound lam) (hPad.iidVec_bound (d+n*lam+lam))
  have hSum : (n:ℝ≥0∞)*coinError lam+((d:ℝ≥0∞)*(9*coinError lam)+
      ((n:ℝ≥0∞)*((lam:ℝ≥0∞)*coinError lam)+((lam:ℝ≥0∞)*coinError lam+
        ((lam:ℝ≥0∞)*coinError lam+((d+n*lam+lam:ℕ):ℝ≥0∞)*coinError lam)))) =
      ((↑(n+10*d+2*n*lam+3*lam) : ℝ≥0∞)*coinError lam) := by
    push_cast
    ring
  change EventApprox (preparedHardwireLaw (sourcePreparedSkEnc P) a) _ _
  rw [hFinite,← hSum]
  have hIdeal : typedHardwireLaw a n q d lam
      (iidVec (uniformZq q) n) (iidVec (dGaussZq q χ) d) (uniformMat q n lam)
      (iidVec ((unifInt ⌊Real.sqrt m * (χt : ℝ)⌋₊).map (fun z : ℤ => (z : ZMod q))) lam)
      (iidVec (tgLaw q B) lam) (iidVec (MinSumClust.unifOr (Finset.range R) 0) (d+n*lam+lam)) =
      idealFigureCodeLaw P lam N A i mu := by
    unfold typedHardwireLaw idealFigureCodeLaw
    change (iidVec (uniformZq q) n).bind _ = (iidVec (uniformZq q) n).bind _
    apply congrArg (PMF.bind (iidVec (uniformZq q) n))
    funext s
    apply congrArg (PMF.bind (iidVec (dGaussZq q χ) d))
    funext e
    apply congrArg (PMF.bind (uniformMat q n lam))
    funext Pm
    apply congrArg (PMF.bind (iidVec ((unifInt ⌊Real.sqrt m * (χt : ℝ)⌋₊).map (fun z : ℤ => (z : ZMod q))) lam))
    funext et
    apply congrArg (PMF.bind (iidVec (tgLaw q B) lam))
    funext tg
    apply congrArg (fun f => (iidVec (MinSumClust.unifOr (Finset.range R) 0) (d+n*lam+lam)).map f)
    funext r
    exact assembleHardwiredWords_eq_figCode lam N n q m A i mu msk s e Pm et tg (List.ofFn r)
  rw [← hIdeal]
  exact hWord



noncomputable def finiteFixedChallengeCircuit (P : Params) (K : Str → RestrictedDec.Circuit)
    (a : SkEncInput) : PMF RestrictedDec.Circuit :=
  (preparedHardwireLaw (sourcePreparedSkEnc P) a).map K

noncomputable def finiteChallengeCircuits (P : Params) (K : Str → RestrictedDec.Circuit)
    (lam N i : ℕ) (crs : Str) (muLaw : PMF Str) : PMF RestrictedDec.Circuit :=
  muLaw.bind fun mu => finiteFixedChallengeCircuit P K (lam,N,crs,[],i,mu)

private theorem proveFiniteCircuitLawGap (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (lam N i : ℕ) (hN : 1 ≤ N) (hGuard : 4*P.B lam N+3 < P.q lam N)
    (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N))) (muLaw : PMF Str) :
    let n := P.n lam N
    let d := Nat.clog 2 N*P.m lam N
    EventApprox (finiteChallengeCircuits P K lam N i (encMat (P.q lam N) A) muLaw)
      (ppsChallengeCircuits P K lam N i (encMat (P.q lam N) A) muLaw)
      ((↑(n+10*d+2*n*lam+3*lam) : ℝ≥0∞)*coinError lam) := by
  let : NeZero (P.q lam N) := ⟨(hP.1 lam N hN).1.ne_zero⟩
  unfold finiteChallengeCircuits ppsChallengeCircuits
  simp only [decMat_encMat_checked]
  apply EventApprox.bind_kernel
  intro mu
  have h := (construction46FiniteHardwire_eventApprox P c hP lam N hN hGuard A [] i mu).map K
  simpa only [finiteFixedChallengeCircuit,idealFigureCodeLaw,PMF.map_bind,PMF.map_comp,Function.comp_def] using h


end PPSLattice.FiniteCoins

open PPSLattice PPSLattice.FiniteCoins

theorem solution (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (lam N i : ℕ) (hN : 1 ≤ N) (hGuard : 4*P.B lam N+3 < P.q lam N)
    (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N))) (muLaw : PMF Str) :
    EventApprox
      (muLaw.bind (fun mu => (preparedHardwireLaw (sourcePreparedSkEnc P)
        (lam,N,encMat (P.q lam N) A,[],i,mu)).map K))
      (ppsChallengeCircuits P K lam N i (encMat (P.q lam N) A) muLaw)
      ((↑(P.n lam N + 10*(Nat.clog 2 N*P.m lam N) + 2*P.n lam N*lam + 3*lam) : ℝ≥0∞)*
        ENNReal.ofReal (1/(2:ℝ)^lam)) := by
  exact proveFiniteCircuitLawGap P c hP K lam N i hN hGuard A muLaw
