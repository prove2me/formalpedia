-- Prove2me | solution 1 for CausalFailureRank.sprt_bound
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T14:24:15.207254+00:00
-- url     : https://prove2.me/submissions/1e0d1fb6-9311-45d4-993b-2a154debcc83

import Definitions.hex_80.hex_2c.Def_CausalFailureRank_coefficient
import Definitions.hex_64.hex_27.Def_CausalFailureRank_tapeLaw
import Definitions.hex_4e.hex_13.Def_CausalFailureRank_J
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem pointMass_real_pos (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    0 < (I.P i x y).toReal := by
  exact ENNReal.toReal_pos (I.P_support i x y) ((I.P i x).apply_ne_top y)

theorem pointMass_real_sum (I : Instance N q) (i : Fin N) (x : Bool) :
    (∑ y, (I.P i x y).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun y _ => (I.P i x).apply_ne_top y)]
  have E : (∑ y : I.α i, I.P i x y) = 1 := by
    calc
      _ = ∑' y : I.α i, I.P i x y := (tsum_fintype (f := fun y : I.α i => I.P i x y)).symm
      _ = 1 := (I.P i x).tsum_coe
  rw [E, ENNReal.toReal_one]

theorem KL_positive (I : Instance N q) (i : Fin N) (x : Bool) : 0 < D I i x := by
  let p (y : I.α i) := (I.P i x y).toReal
  let r (y : I.α i) := (I.P i (!x) y).toReal
  have hp (y) : 0 < p y := pointMass_real_pos I i x y
  have hr (y) : 0 < r y := pointMass_real_pos I i (!x) y
  have hdiv (y) : 0 < r y / p y := div_pos (hr y) (hp y)
  have pdiff : ∃ y, r y ≠ p y := by
    by_contra h
    push_neg at h
    have H : I.P i (!x) = I.P i x := by
      ext y
      exact (ENNReal.toReal_eq_toReal_iff' ((I.P i (!x)).apply_ne_top y) ((I.P i x).apply_ne_top y)).mp (h y)
    cases x
    · exact I.P_ne i H.symm
    · exact I.P_ne i H
  obtain ⟨y,hy⟩ := pdiff
  have hd : r y / p y ≠ 1 := by
    intro he
    exact hy (by linarith [(div_eq_iff (hp y).ne').1 he])
  have hs : (∑ y, p y * Real.log (r y/p y)) < ∑ y, (r y-p y) := by
    apply Finset.sum_lt_sum
    · intro z hz
      have E := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hdiv z)) (hp z).le
      simpa only [mul_sub,mul_one,mul_div_cancel₀ _ (hp z).ne'] using E
    · refine ⟨y,Finset.mem_univ _,?_⟩
      have E := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (hdiv y) hd) (hp y)
      simpa only [mul_sub,mul_one,mul_div_cancel₀ _ (hp y).ne'] using E
  have h0 : (∑ y, (r y - p y)) = 0 := by
    rw [Finset.sum_sub_distrib,pointMass_real_sum I i (!x),pointMass_real_sum I i x,sub_self]
  rw [h0] at hs
  unfold D
  change 0 < ∑ y, p y * Real.log (p y/r y)
  simp_rw [show ∀ z, p z/r z = (r z/p z)⁻¹ from fun z => by field_simp, Real.log_inv,mul_neg,Finset.sum_neg_distrib]
  linarith

noncomputable def boolPrior (I : Instance N q) (i : Fin N) (x : Bool) : ℝ :=
  if x then I.prior i else 1-I.prior i

noncomputable def historyMass (I : Instance N q) (i : Fin N) (x : Bool)
    (ys : List (I.α i)) : ℝ :=
  boolPrior I i x * (ys.map fun y => (I.P i x y).toReal).prod

theorem boolPrior_pos (I : Instance N q) (i : Fin N) (x : Bool) : 0 < boolPrior I i x := by
  cases x <;> simp [boolPrior, I.prior_pos i, I.prior_lt_one i, sub_pos]

theorem historyMass_pos (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) :
    0 < historyMass I i x ys := by
  unfold historyMass
  apply mul_pos (boolPrior_pos I i x)
  induction ys with
  | nil => simp
  | cons y ys ih => simpa only [List.map_cons,List.prod_cons] using mul_pos (pointMass_real_pos I i x y) ih

theorem posterior_of_masses (I : Instance N q) (i : Fin N) (ys : List (I.α i)) :
    posterior I i ys = historyMass I i true ys/(historyMass I i true ys + historyMass I i false ys) := by
  rfl

theorem one_sub_posterior (I : Instance N q) (i : Fin N) (ys : List (I.α i)) :
    1 - posterior I i ys = historyMass I i false ys/(historyMass I i true ys + historyMass I i false ys) := by
  rw [posterior_of_masses]
  have h := add_pos (historyMass_pos I i true ys) (historyMass_pos I i false ys)
  field_simp [h.ne']
  ring

noncomputable def logOdds (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) : ℝ :=
  Real.log (historyMass I i x ys / historyMass I i (!x) ys)

noncomputable def logIncrement (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) : ℝ :=
  Real.log ((I.P i x y).toReal / (I.P i (!x) y).toReal)

theorem historyMass_append_singleton (I : Instance N q) (i : Fin N) (x : Bool)
    (ys : List (I.α i)) (y : I.α i) :
    historyMass I i x (ys ++ [y]) = historyMass I i x ys * (I.P i x y).toReal := by
  simp [historyMass,List.prod_append,mul_assoc]

theorem logOdds_step (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) (y : I.α i) :
    logOdds I i x (ys ++ [y]) = logOdds I i x ys + logIncrement I i x y := by
  unfold logOdds logIncrement
  rw [historyMass_append_singleton,historyMass_append_singleton,mul_div_mul_comm,
    Real.log_mul (div_pos (historyMass_pos I i x ys) (historyMass_pos I i (!x) ys)).ne'
      (div_pos (pointMass_real_pos I i x y) (pointMass_real_pos I i (!x) y)).ne']

theorem logOdds_alive_le (I : Instance N q) (i : Fin N) (x : Bool) (p : ℝ) (hp : 0 < p)
    (ys : List (I.α i)) (h : sprtRule I i p ys = none) :
    logOdds I i x ys ≤ Real.log (1/p) := by
  classical
  have hn : p < min (posterior I i ys) (1-posterior I i ys) := by
    unfold sprtRule at h
    split at h
    · contradiction
    · exact lt_of_not_ge (by assumption)
  rw [lt_min_iff,one_sub_posterior,posterior_of_masses] at hn
  let a := historyMass I i x ys
  let b := historyMass I i (!x) ys
  have ha : 0 < a := historyMass_pos I i x ys
  have hb : 0 < b := historyMass_pos I i (!x) ys
  have hb' : p < b/(a+b) := by
    cases x
    · simpa [a,b,add_comm] using hn.1
    · simpa [a,b] using hn.2
  have C : p*(a+b) < b := (lt_div_iff₀ (add_pos ha hb)).mp hb'
  have A : p*a ≤ b := by nlinarith [mul_pos hp hb]
  apply Real.log_le_log (div_pos ha hb)
  exact (div_le_div_iff₀ hb hp).2 (by simpa [mul_comm] using A)

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

noncomputable def clippedDuration {α : Type} (rule : List α → Option Bool)
    (tape : ℕ → α) (n : ℕ) : ℕ :=
  if h : ∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome then Nat.find h else n

theorem clipped_le {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) :
    clippedDuration rule tape n ≤ n := by
  unfold clippedDuration
  split
  next h => exact (Nat.find_spec h).1
  · exact le_rfl

theorem clipped_before {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n k : ℕ)
    (hk : k < clippedDuration rule tape n) : rule (tapePrefix tape k) = none := by
  have H : k ≤ n := hk.le.trans (clipped_le rule tape n)
  by_contra hn
  have hn' : (rule (tapePrefix tape k)).isSome := Option.isSome_iff_ne_none.mpr hn
  unfold clippedDuration at hk
  split at hk
  next h => exact Nat.find_min h hk ⟨H,hn'⟩
  next h => exact h ⟨k,H,hn'⟩

theorem clipped_eq_min {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) :
    (clippedDuration rule tape n : ℕ∞) = min (stopTime rule tape) n := by
  classical
  by_cases H : ∃ k, (rule (tapePrefix tape k)).isSome
  · rw [stopTime,dif_pos H]
    by_cases M : Nat.find H ≤ n
    · have h : ∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome := ⟨_,M,Nat.find_spec H⟩
      rw [clippedDuration,dif_pos h,min_eq_left (by exact_mod_cast M)]
      congr 1
      exact le_antisymm (Nat.find_min' h ⟨M,Nat.find_spec H⟩) (Nat.find_min' H (Nat.find_spec h).2)
    · have h : ¬∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome := by
        rintro ⟨k,hk,hS⟩
        exact M ((Nat.find_min' H hS).trans hk)
      rw [clippedDuration,dif_neg h,min_eq_right (by exact_mod_cast (not_le.mp M).le)]
  · have h : ¬∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome := fun ⟨k,_,Hk⟩ => H ⟨k,Hk⟩
    rw [clippedDuration,dif_neg h,stopTime,dif_neg H,min_eq_right le_top]

theorem tapePrefix_step {α : Type} (tape : ℕ → α) (k : ℕ) :
    tapePrefix tape (k+1) = tapePrefix tape k ++ [tape k] := by
  simp [tapePrefix,List.range_succ,List.map_append]

theorem logOdds_prefix_walk (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (k : ℕ) :
    logOdds I i x (tapePrefix tape k) =
      logOdds I i x [] + ∑ j ∈ Finset.range k, logIncrement I i x (tape j) := by
  induction k with
  | zero => simp [tapePrefix]
  | succ k ih =>
    rw [tapePrefix_step,logOdds_step,ih,Finset.sum_range_succ,add_assoc]

noncomputable def maxIncrement (I : Instance N q) (i : Fin N) : ℝ :=
  ∑ x : Bool, ∑ y : I.α i, |logIncrement I i x y|

theorem maxIncrement_nonneg (I : Instance N q) (i : Fin N) : 0 ≤ maxIncrement I i := by
  unfold maxIncrement
  positivity

theorem increment_le_max (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    logIncrement I i x y ≤ maxIncrement I i := by
  unfold maxIncrement
  refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun z : I.α i =>
    |logIncrement I i x z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans ?_)
  exact Finset.single_le_sum (f := fun b : Bool => ∑ y : I.α i, |logIncrement I i b y|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)

theorem stopped_walk_le (I : Instance N q) (i : Fin N) (x : Bool) (p : ℝ) (hp : 0 < p)
    (hP : p ≤ 1) (tape : ℕ → I.α i) (n : ℕ) :
    (∑ j ∈ Finset.range (clippedDuration (sprtRule I i p) tape n),
      logIncrement I i x (tape j)) ≤ Real.log (1/p) + (maxIncrement I i + |logOdds I i x []|) := by
  generalize he : clippedDuration (sprtRule I i p) tape n = t
  cases t with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    have hlog := Real.log_nonneg ((le_div_iff₀ hp).2 (by simpa using hP))
    linarith [maxIncrement_nonneg I i,abs_nonneg (logOdds I i x [])]
  | succ k =>
    have H := clipped_before (sprtRule I i p) tape n k (by rw [he]; omega)
    have C := logOdds_alive_le I i x p hp (tapePrefix tape k) H
    rw [logOdds_prefix_walk I i x tape k] at C
    have B := increment_le_max I i x (tape k)
    rw [Finset.sum_range_succ]
    linarith [neg_abs_le (logOdds I i x [])]

end CausalFailureRank
end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

def prefixFiber {α : Type} (tape : ℕ → α) (n : ℕ) : Set (ℕ → α) :=
  {ω | tapePrefix ω n = tapePrefix tape n}

theorem prefixFiber_pi {α : Type} (tape : ℕ → α) (n : ℕ) :
    prefixFiber tape n = (↑(Finset.range n) : Set ℕ).pi (fun j => {tape j}) := by
  ext ω
  simp [prefixFiber,tapePrefix,List.map_inj_left]

theorem prefixFiber_meas {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (tape : ℕ → α) (n : ℕ) : MeasurableSet (prefixFiber tape n) := by
  rw [prefixFiber_pi]
  exact MeasurableSet.pi (Finset.finite_toSet _).countable (fun _ _ => measurableSet_singleton _)

theorem iid_prefixFiber (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (n : ℕ) :
    iidLaw I i x (prefixFiber tape n) = ∏ j ∈ Finset.range n, I.P i x (tape j) := by
  unfold iidLaw
  rw [prefixFiber_pi,Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton (tape j))]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem tapePrefix_prod {α β : Type} [CommMonoid β] (tape : ℕ → α) (f : α → β) (n : ℕ) :
    ((tapePrefix tape n).map f).prod = ∏ j ∈ Finset.range n, f (tape j) := by
  induction n with
  | zero => simp [tapePrefix]
  | succ k ih => rw [tapePrefix_step,List.map_append,List.prod_append,ih,Finset.prod_range_succ]; simp

theorem iid_prefixFiber_real (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (n : ℕ) :
    (iidLaw I i x (prefixFiber tape n)).toReal =
      ((tapePrefix tape n).map fun y => (I.P i x y).toReal).prod := by
  rw [iid_prefixFiber, ENNReal.toReal_prod,tapePrefix_prod]

theorem stage_prefix_atom (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (n : ℕ) :
    (stageLaw I i) (({x} : Set Bool) ×ˢ prefixFiber tape n) =
      ENNReal.ofReal (historyMass I i x (tapePrefix tape n)) := by
  have E := iid_prefixFiber_real I i x tape n
  have ht : iidLaw I i x (prefixFiber tape n) ≠ ⊤ := measure_ne_top _ _
  rw [stageLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.prod_prod,Measure.prod_prod]
  rw [historyMass,← E,ENNReal.ofReal_mul (boolPrior_pos I i x).le,ENNReal.ofReal_toReal ht]
  cases x <;> simp [boolPrior]

theorem iid_coordinate_map (I : Instance N q) (i : Fin N) (x : Bool) (j : ℕ) :
    (iidLaw I i x).map (fun tape => tape j) = (I.P i x).toMeasure := by
  unfold iidLaw
  exact Measure.infinitePi_map_eval _ j

theorem iid_coordinates_indep (I : Instance N q) (i : Fin N) (x : Bool) :
    iIndepFun (fun (j : ℕ) (tape : ℕ → I.α i) => tape j) (iidLaw I i x) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => measurable_pi_apply _)).mpr
  rw [show (fun (ω : ℕ → I.α i) j => ω j) = id by rfl, Measure.map_id]
  simp_rw [iid_coordinate_map]
  rfl

theorem clipped_least_guard {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n k : ℕ) :
    k < clippedDuration rule tape n ↔ k < n ∧ ∀ j ≤ k, rule (tapePrefix tape j) = none := by
  constructor
  · intro h
    exact ⟨h.trans_le (clipped_le rule tape n),fun j hj => clipped_before rule tape n j (hj.trans_lt h)⟩
  · rintro ⟨h,hj⟩
    unfold clippedDuration
    split
    next H =>
      by_contra hn
      have hh := Nat.find_spec H
      simp only [hj _ (Nat.le_of_not_gt hn),Option.isSome_none,Bool.false_eq_true] at hh
      exact hh.2
    next H => exact h

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem sprt_wrong_mass_le (I : Instance N q) (i : Fin N) (p : ℝ) (ys : List (I.α i))
    (x : Bool) (hc : sprtRule I i p ys = some x) :
    historyMass I i (!x) ys ≤ p*(historyMass I i true ys + historyMass I i false ys) := by
  let a := historyMass I i true ys
  let b := historyMass I i false ys
  have H : 0 < a+b := add_pos (historyMass_pos I i true ys) (historyMass_pos I i false ys)
  unfold sprtRule at hc
  split at hc
  next ok =>
    injection hc with h
    have e₁ : posterior I i ys = a/(a+b) := posterior_of_masses I i ys
    have e₂ : 1 - posterior I i ys = b/(a+b) := one_sub_posterior I i ys
    cases x
    · have hp : posterior I i ys < 1/2 := lt_of_not_ge (of_decide_eq_false h)
      have HH : posterior I i ys ≤ 1 - posterior I i ys := by linarith
      rw [min_eq_left HH,e₁] at ok
      exact (div_le_iff₀ H).mp ok
    · have hp : (1/2 : ℝ) ≤ posterior I i ys := of_decide_eq_true h
      have HH : 1-posterior I i ys ≤ posterior I i ys := by linarith
      rw [min_eq_right HH,e₂] at ok
      exact (div_le_iff₀ H).mp ok
  next hn => contradiction

theorem sprt_wrong_atom_le (I : Instance N q) (i : Fin N) (p : ℝ) (hp : 0 ≤ p)
    (tape : ℕ → I.α i) (n : ℕ) (x : Bool) (hc : sprtRule I i p (tapePrefix tape n) = some x) :
    (stageLaw I i) (({!x} : Set Bool) ×ˢ prefixFiber tape n) ≤
      ENNReal.ofReal p * ((stageLaw I i) (({true} : Set Bool) ×ˢ prefixFiber tape n) +
        (stageLaw I i) (({false} : Set Bool) ×ˢ prefixFiber tape n)) := by
  rw [stage_prefix_atom,stage_prefix_atom,stage_prefix_atom,
    ← ENNReal.ofReal_add (historyMass_pos I i true _).le (historyMass_pos I i false _).le,
    ← ENNReal.ofReal_mul hp]
  exact ENNReal.ofReal_le_ofReal (sprt_wrong_mass_le I i p _ x hc)

theorem identicalPrefix_before {α : Type} (u v : ℕ → α) (m n : ℕ) (hle : m ≤ n)
    (h : tapePrefix u n = tapePrefix v n) : tapePrefix u m = tapePrefix v m := by
  unfold tapePrefix at *
  rw [List.map_inj_left] at h ⊢
  intro j hj
  exact h j (List.mem_range.mpr ((List.mem_range.mp hj).trans_le hle))

theorem first_stop_prefix_decision {α : Type} (rule : List α → Option Bool)
    (tape t : ℕ → α) (n : ℕ) (x : Bool) (h : rule (tapePrefix tape n) = some x)
    (hbefore : ∀ j < n, rule (tapePrefix tape j) = none) (hp : t ∈ prefixFiber tape n) :
    decisionOf rule t = some x := by
  have hcur : rule (tapePrefix t n) = some x := hp ▸ h
  have H : ∃ k, (rule (tapePrefix t k)).isSome := ⟨n,by simp [hcur]⟩
  have hfind : Nat.find H = n := by
    refine le_antisymm (Nat.find_min' H (by simp [hcur])) ?_
    by_contra ht
    have hl := Nat.find_spec H
    have HB := identicalPrefix_before t tape (Nat.find H) n (Nat.le_of_not_ge ht) hp
    rw [HB,hbefore _ (Nat.lt_of_not_ge ht)] at hl
    simp at hl
  rw [decisionOf,dif_pos H,hfind,hcur]

end CausalFailureRank
end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

noncomputable def sampleFlag {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (k : ℕ) : ℝ :=
  if ∀ j ≤ k, rule (tapePrefix tape j) = none then 1 else 0

def extendFin {α : Type} {k : ℕ} (a : α) (x : Fin k → α) (j : ℕ) : α :=
  if h : j < k then x ⟨j,h⟩ else a

theorem sampleFlag_local {α : Type} (rule : List α → Option Bool) (x y : ℕ → α) (k : ℕ)
    (h : ∀ j < k, x j = y j) : sampleFlag rule x k = sampleFlag rule y k := by
  have E (j : ℕ) (hj : j ≤ k) : tapePrefix x j = tapePrefix y j := by
    exact List.map_inj_left.mpr fun t ht => h t ((List.mem_range.mp ht).trans_le hj)
  unfold sampleFlag
  congr 1
  exact propext (forall_congr' fun j => forall_congr' fun hj => by rw [E j hj])

theorem sampleFlag_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (k : ℕ) :
    Measurable fun tape : ℕ → α => sampleFlag rule tape k := by
  let F (z : Fin k → α) := sampleFlag rule (extendFin a z) k
  have mF : Measurable F := measurable_of_countable _
  have E : (fun tape : ℕ → α => sampleFlag rule tape k) = F ∘ (fun tape (j : Fin k) => tape j) := by
    funext tape
    apply sampleFlag_local
    intro j hj
    simp [extendFin,hj]
  rw [E]
  exact mF.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

theorem sampleFlag_indep {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (g : α → ℝ) (k : ℕ) (μ : Measure (ℕ → α))
    (hind : iIndepFun (fun (t : ℕ) (ω : ℕ → α) => ω t) μ) :
    IndepFun (fun tape : ℕ → α => sampleFlag rule tape k) (fun tape : ℕ → α => g (tape k)) μ := by
  let A := Finset.range k
  let B : Finset ℕ := {k}
  have HH : Disjoint A B := by simp [A,B]
  let f (z : A → α) (t : Fin k) := z ⟨t,Finset.mem_range.mpr t.isLt⟩
  let G (z : B → α) := z ⟨k,Finset.mem_singleton_self k⟩
  have hf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hg : Measurable G := measurable_pi_apply _
  let Y (z : Fin k → α) := sampleFlag rule (extendFin a z) k
  have mY : Measurable Y := measurable_of_countable _
  have hG : Measurable g := measurable_of_countable _
  have H := ((hind.indepFun_finset A B HH (fun _ => measurable_pi_apply _)).comp hf hg).comp mY hG
  have E : (fun tape : ℕ → α => sampleFlag rule tape k) = Y ∘ (fun tape (j : Fin k) => tape j) := by
    funext tape
    apply sampleFlag_local
    intro j hj
    simp [extendFin,hj]
  rw [E]
  exact H

theorem sampleFlag_sum {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ)
    (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, sampleFlag rule tape k * g k) =
      ∑ k ∈ Finset.range (clippedDuration rule tape n), g k := by
  let m := clippedDuration rule tape n
  have hm := clipped_le rule tape n
  calc
    _ = ∑ k ∈ Finset.range n, if k < m then g k else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mem_range.mp hk
      have H : k < m ↔ ∀ j ≤ k, rule (tapePrefix tape j) = none :=
        (clipped_least_guard rule tape n k).trans (and_iff_right h)
      by_cases hK : k < m <;> simp [sampleFlag,← H,hK]
    _ = ∑ k ∈ Finset.range m, if k < m then g k else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr hm)
      intro k _ h
      rw [if_neg (by simpa only [Finset.mem_range] using h)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k h
      rw [if_pos (Finset.mem_range.mp h)]

theorem logIncrement_abs_le (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    |logIncrement I i x y| ≤ maxIncrement I i := by
  unfold maxIncrement
  refine (Finset.single_le_sum (f := fun z : I.α i =>
    |logIncrement I i x z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans ?_
  exact Finset.single_le_sum (f := fun b : Bool => ∑ y : I.α i, |logIncrement I i b y|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)

theorem iid_increment_mean (I : Instance N q) (i : Fin N) (x : Bool) (k : ℕ) :
    (∫ tape, logIncrement I i x (tape k) ∂iidLaw I i x) = D I i x := by
  rw [← integral_map (measurable_pi_apply k).aemeasurable
    (measurable_of_countable (logIncrement I i x)).aestronglyMeasurable, iid_coordinate_map]
  rw [integral_fintype .of_finite]
  unfold D
  congr with y
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

end CausalFailureRank
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem iid_wald_clipped (I : Instance N q) (i : Fin N) (x : Bool) (p : ℝ) (n : ℕ) :
    (∫ tape, ∑ k ∈ Finset.range (clippedDuration (sprtRule I i p) tape n),
      logIncrement I i x (tape k) ∂iidLaw I i x) =
    (∫ tape, (clippedDuration (sprtRule I i p) tape n : ℝ) ∂iidLaw I i x) * D I i x := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let rule := sprtRule I i p
  let μ := iidLaw I i x
  let F (k : ℕ) (tape : ℕ → I.α i) := sampleFlag rule tape k
  let G (k : ℕ) (tape : ℕ → I.α i) := logIncrement I i x (tape k)
  have fM : ∀ k, Measurable (F k) := sampleFlag_meas a rule
  have gM (k : ℕ) : Measurable (G k) := (measurable_of_countable (logIncrement I i x)).comp (measurable_pi_apply k)
  have fB (k : ℕ) (tape : ℕ → I.α i) : ‖F k tape‖ ≤ 1 := by
    unfold F sampleFlag
    split <;> norm_num
  have fI (k : ℕ) : Integrable (F k) μ := (integrable_const (1 : ℝ)).mono'
    (fM k).aestronglyMeasurable (Eventually.of_forall fun tape => by simpa using fB k tape)
  have fgI (k : ℕ) : Integrable (fun tape => F k tape * G k tape) μ := by
    apply (integrable_const (maxIncrement I i)).mono' ((fM k).mul (gM k)).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖F k tape * G k tape‖ ≤ maxIncrement I i
    rw [norm_mul,Real.norm_eq_abs (G k tape)]
    exact (mul_le_mul_of_nonneg_right (fB k tape) (abs_nonneg _)).trans (by
      simpa [G] using logIncrement_abs_le I i x (tape k))
  have E1 (tape : ℕ → I.α i) :
      (∑ k ∈ Finset.range (clippedDuration rule tape n), logIncrement I i x (tape k)) =
        ∑ k ∈ Finset.range n, F k tape * G k tape :=
    (sampleFlag_sum rule tape n (fun k => logIncrement I i x (tape k))).symm
  have E2 (tape : ℕ → I.α i) : (clippedDuration rule tape n : ℝ) = ∑ k ∈ Finset.range n, F k tape := by
    have H := (sampleFlag_sum rule tape n (fun _ => 1)).symm
    simpa [F] using H
  change (∫ tape, ∑ k ∈ Finset.range (clippedDuration rule tape n), logIncrement I i x (tape k) ∂μ) =
    (∫ tape, (clippedDuration rule tape n : ℝ) ∂μ) * D I i x
  simp_rw [E1,E2]
  rw [integral_finset_sum _ (fun k _ => fgI k),integral_finset_sum _ (fun k _ => fI k),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have H := sampleFlag_indep a rule (logIncrement I i x) k μ (iid_coordinates_indep I i x)
  rw [H.integral_fun_mul_eq_mul_integral (fM k).aestronglyMeasurable (gM k).aestronglyMeasurable]
  rw [iid_increment_mean]

theorem iid_clipped_real_cost (I : Instance N q) (i : Fin N) (x : Bool)
    (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) (n : ℕ) :
    (∫ tape, (clippedDuration (sprtRule I i p) tape n : ℝ) ∂iidLaw I i x) ≤
      (Real.log (1/p) + (maxIncrement I i + ∑ b : Bool, |logOdds I i b []|)) / D I i x := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let μ := iidLaw I i x
  let rule := sprtRule I i p
  let F (k : ℕ) (tape : ℕ → I.α i) := sampleFlag rule tape k
  let G (k : ℕ) (tape : ℕ → I.α i) := logIncrement I i x (tape k)
  have fgI (k : ℕ) : Integrable (fun tape => F k tape * G k tape) μ := by
    have fM : Measurable (F k) := sampleFlag_meas a rule k
    have gM : Measurable (G k) := (measurable_of_countable (logIncrement I i x)).comp (measurable_pi_apply k)
    apply (integrable_const (maxIncrement I i)).mono' (fM.mul gM).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖F k tape * G k tape‖ ≤ maxIncrement I i
    rw [norm_mul,Real.norm_eq_abs (G k tape)]
    have fB : ‖F k tape‖ ≤ 1 := by unfold F sampleFlag; split <;> norm_num
    exact (mul_le_mul_of_nonneg_right fB (abs_nonneg _)).trans (by
      simpa [G] using logIncrement_abs_le I i x (tape k))
  let C := Real.log (1/p) + (maxIncrement I i + ∑ b : Bool, |logOdds I i b []|)
  have hC : ∀ tape, (∑ k ∈ Finset.range (clippedDuration rule tape n), G k tape) ≤ C := by
    intro tape
    have H := stopped_walk_le I i x p hp hP tape n
    have B : |logOdds I i x []| ≤ ∑ b : Bool, |logOdds I i b []| :=
      Finset.single_le_sum (f := fun b : Bool => |logOdds I i b []|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    exact H.trans (add_le_add_right (add_le_add_right B _) _)
  have EI : Integrable (fun tape => ∑ k ∈ Finset.range (clippedDuration rule tape n), G k tape) μ := by
    simp_rw [← sampleFlag_sum rule _ n]
    exact integrable_finset_sum _ (fun k _ => fgI k)
  have Hb := integral_mono_ae EI (integrable_const C) (Eventually.of_forall hC)
  rw [iid_wald_clipped I i x p n] at Hb
  apply (le_div_iff₀ (KL_positive I i x)).2
  simpa only [integral_const,probReal_univ,one_smul] using Hb

end CausalFailureRank
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem clipped_real_repr {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) :
    (clippedDuration rule tape n : ℝ) = ∑ k ∈ Finset.range n, sampleFlag rule tape k := by
  simpa using (sampleFlag_sum rule tape n (fun _ => 1)).symm

theorem clipped_real_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (n : ℕ) :
    Measurable fun tape : ℕ → α => (clippedDuration rule tape n : ℝ) := by
  simp_rw [clipped_real_repr]
  exact Finset.measurable_fun_sum _ (fun j _ => sampleFlag_meas a rule j)

theorem clipped_nat_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (n : ℕ) :
    Measurable fun tape : ℕ → α => (clippedDuration rule tape n : ENNReal) := by
  simp_rw [← ENNReal.ofReal_natCast]
  exact (clipped_real_meas a rule n).ennreal_ofReal

theorem clipped_ennreal_sup {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) :
    (⨆ n, (clippedDuration rule tape n : ENNReal)) = (stopTime rule tape : ENNReal) := by
  by_cases H : ∃ k, (rule (tapePrefix tape k)).isSome
  · have E : stopTime rule tape = (Nat.find H : ℕ∞) := by rw [stopTime,dif_pos H]
    rw [E,ENat.toENNReal_coe]
    apply le_antisymm
    · apply iSup_le
      intro n
      have hh := (clipped_eq_min rule tape n).le.trans (min_le_left _ _)
      rw [E] at hh
      exact_mod_cast hh
    · have hh := clipped_eq_min rule tape (Nat.find H)
      rw [E,min_self] at hh
      have J : clippedDuration rule tape (Nat.find H) = Nat.find H := by exact_mod_cast hh
      rw [← J]
      exact le_iSup (fun n => (clippedDuration rule tape n : ENNReal)) _
  · have E : stopTime rule tape = ⊤ := by rw [stopTime,dif_neg H]
    have J (n : ℕ) : clippedDuration rule tape n = n := by
      unfold clippedDuration
      split
      next h => exact (H ⟨Nat.find h,(Nat.find_spec h).2⟩).elim
      next h => rfl
    simp_rw [J,E,ENNReal.iSup_natCast,ENat.toENNReal_top]

theorem sprt_stop_meas (I : Instance N q) (i : Fin N) (p : ℝ) :
    Measurable fun tape => (stopTime (sprtRule I i p) tape : ENNReal) := by
  obtain ⟨a,_⟩ := (I.P i true).support_nonempty
  simp_rw [← clipped_ennreal_sup (sprtRule I i p)]
  exact Measurable.iSup fun n => clipped_nat_meas a (sprtRule I i p) n

theorem iid_stop_expectation (I : Instance N q) (i : Fin N) (x : Bool)
    (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    (∫⁻ tape, (stopTime (sprtRule I i p) tape : ENNReal) ∂iidLaw I i x) ≤
      ENNReal.ofReal ((Real.log (1/p) + (maxIncrement I i + ∑ b : Bool, |logOdds I i b []|)) / D I i x) := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let rule := sprtRule I i p
  let μ := iidLaw I i x
  have monot : Monotone (fun n tape => (clippedDuration rule tape n : ENNReal)) := by
    intro m n h tape
    have H : (clippedDuration rule tape m : ℕ∞) ≤ (clippedDuration rule tape n : ℕ∞) := by
      rw [clipped_eq_min,clipped_eq_min]
      exact min_le_min le_rfl (by exact_mod_cast h)
    change (clippedDuration rule tape m : ENNReal) ≤ (clippedDuration rule tape n : ENNReal)
    exact_mod_cast H
  have hm := clipped_nat_meas a rule
  change (∫⁻ tape, (stopTime rule tape : ENNReal) ∂μ) ≤ _
  simp_rw [← clipped_ennreal_sup rule]
  rw [lintegral_iSup hm monot]
  apply iSup_le
  intro n
  have int : Integrable (fun tape => (clippedDuration rule tape n : ℝ)) μ := by
    apply (integrable_const (n:ℝ)).mono' (clipped_real_meas a rule n).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖(clippedDuration rule tape n : ℝ)‖ ≤ (n:ℝ)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact
      (show (clippedDuration rule tape n : ℝ) ≤ n by exact_mod_cast clipped_le rule tape n)
  simp_rw [← ENNReal.ofReal_natCast]
  rw [← ofReal_integral_eq_lintegral_ofReal int
      (Eventually.of_forall fun _ => Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (iid_clipped_real_cost I i x p hp hP n)

theorem iid_never_stop_zero (I : Instance N q) (i : Fin N) (x : Bool)
    (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    iidLaw I i x {tape | stopTime (sprtRule I i p) tape = ⊤} = 0 := by
  have h := iid_stop_expectation I i x p hp hP
  simpa only [ENat.toENNReal_eq_top] using
    measure_eq_top_of_lintegral_ne_top (sprt_stop_meas I i p).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank

def FirstStopWitness {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) (x : Bool) : Prop :=
  rule (tapePrefix tape n) = some x ∧ ∀ j < n, rule (tapePrefix tape j) = none

def StopWords {α : Type} (rule : List α → Option Bool) :=
  {ys : List α // ∃ (tape : ℕ → α) (x : Bool),
    tapePrefix tape ys.length = ys ∧ FirstStopWitness rule tape ys.length x}

noncomputable def StopWords.rep {α : Type} {rule : List α → Option Bool}
    (ys : StopWords rule) : ℕ → α :=
  Classical.choose ys.property

noncomputable def StopWords.winner {α : Type} {rule : List α → Option Bool}
    (ys : StopWords rule) : Bool :=
  Classical.choose (Classical.choose_spec ys.property)

theorem StopWords.rep_spec {α : Type} {rule : List α → Option Bool}
    (ys : StopWords rule) :
    tapePrefix ys.rep ys.val.length = ys.val ∧ FirstStopWitness rule ys.rep ys.val.length ys.winner :=
  Classical.choose_spec (Classical.choose_spec ys.property)

theorem stopWitness_same_time {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    {m n : ℕ} {a b : Bool} (h : FirstStopWitness rule tape m a) (h' : FirstStopWitness rule tape n b) :
    m = n := by
  apply le_antisymm
  · by_contra hb
    have H := h.2 n (Nat.lt_of_not_ge hb)
    rw [h'.1] at H
    contradiction
  · by_contra hb
    have H := h'.2 m (Nat.lt_of_not_ge hb)
    rw [h.1] at H
    contradiction

theorem words_fiber_pairwise {α : Type} (rule : List α → Option Bool) :
    Pairwise (fun a b : StopWords rule => Disjoint (prefixFiber a.rep a.val.length)
      (prefixFiber b.rep b.val.length)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro tape ha hb
  have E : tapePrefix tape a.val.length = a.val := ha.trans a.rep_spec.1
  have E' : tapePrefix tape b.val.length = b.val := hb.trans b.rep_spec.1
  have HA : FirstStopWitness rule tape a.val.length a.winner := by
    refine ⟨?_,fun j hj => ?_⟩
    · change rule (tapePrefix tape a.val.length) = some a.winner
      rw [show tapePrefix tape a.val.length = tapePrefix a.rep a.val.length from ha]
      exact a.rep_spec.2.1
    · rw [identicalPrefix_before tape a.rep j a.val.length hj.le ha]
      exact a.rep_spec.2.2 j hj
  have HB : FirstStopWitness rule tape b.val.length b.winner := by
    refine ⟨?_,fun j hj => ?_⟩
    · change rule (tapePrefix tape b.val.length) = some b.winner
      rw [show tapePrefix tape b.val.length = tapePrefix b.rep b.val.length from hb]
      exact b.rep_spec.2.1
    · rw [identicalPrefix_before tape b.rep j b.val.length hj.le hb]
      exact b.rep_spec.2.2 j hj
  have H := stopWitness_same_time rule tape HA HB
  exact hab (Subtype.ext (E.symm.trans ((congrArg (tapePrefix tape) H).trans E')))

theorem leaf_of_finite_stop {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    (hs : stopTime rule tape ≠ ⊤) :
    ∃ ys : StopWords rule, tape ∈ prefixFiber ys.rep ys.val.length := by
  have H : ∃ k, (rule (tapePrefix tape k)).isSome := by
    by_contra hn
    exact hs (by rw [stopTime,dif_neg hn])
  let n := Nat.find H
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (Nat.find_spec H)
  have he : (tapePrefix tape n).length = n := by simp [tapePrefix]
  have hw : FirstStopWitness rule tape n x := by
    refine ⟨hx,fun j hj => ?_⟩
    exact not_not.mp (Option.isSome_iff_ne_none.not.mp (Nat.find_min H hj))
  have e : ∃ (t : ℕ → α) (b : Bool), tapePrefix t (tapePrefix tape n).length = tapePrefix tape n ∧
      FirstStopWitness rule t (tapePrefix tape n).length b := ⟨tape,x,by rw [he]; exact ⟨rfl,hw⟩⟩
  let ys : StopWords rule := ⟨_,e⟩
  refine ⟨ys,?_⟩
  change tapePrefix tape (tapePrefix tape n).length = tapePrefix ys.rep ys.val.length
  rw [ys.rep_spec.1,he]
end CausalFailureRank
end

section
open MeasureTheory Set Function
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem stage_never_stop_zero (I : Instance N q) (i : Fin N) (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    stageLaw I i {w | stopTime (sprtRule I i p) w.2 = ⊤} = 0 := by
  let S : Set (ℕ → I.α i) := {w | stopTime (sprtRule I i p) w = ⊤}
  have SM : MeasurableSet S := by
    change MeasurableSet {w | stopTime (sprtRule I i p) w = ⊤}
    simp_rw [← ENat.toENNReal_eq_top]
    exact (sprt_stop_meas I i p) (measurableSet_singleton _)
  have E : {w | stopTime (sprtRule I i p) w.2 = ⊤} = (Set.univ : Set Bool) ×ˢ S := by
    ext w
    simp [S]
  rw [E,stageLaw,Measure.add_apply]
  simp [Measure.smul_apply,Measure.prod_prod,S,iid_never_stop_zero I i _ p hp hP]

theorem stage_atom_mass_split (I : Instance N q) (i : Fin N) (S : Set (ℕ → I.α i))
    (hS : MeasurableSet S) :
    stageLaw I i ((Set.univ : Set Bool) ×ˢ S) =
      stageLaw I i (({true} : Set Bool) ×ˢ S) + stageLaw I i (({false} : Set Bool) ×ˢ S) := by
  have E : ((Set.univ : Set Bool) ×ˢ S) = (({true} : Set Bool) ×ˢ S) ∪ (({false} : Set Bool) ×ˢ S) := by
    ext w
    rcases w with ⟨b,w⟩
    cases b <;> simp
  rw [E]
  apply measure_union
  · exact Set.disjoint_left.mpr (fun w h h' => by
      have A : w.1 = true := h.1
      have B : w.1 = false := h'.1
      simp [A] at B)
  · exact (measurableSet_singleton _).prod hS

theorem sprt_bayes_error (I : Instance N q) (i : Fin N) (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    stageLaw I i {w | decisionOf (sprtRule I i p) w.2 ≠ some w.1} ≤ ENNReal.ofReal p := by
  let rule := sprtRule I i p
  letI : Countable (StopWords rule) := by unfold StopWords; infer_instance
  let μ := stageLaw I i
  let A (ys : StopWords rule) := (Set.univ : Set Bool) ×ˢ prefixFiber ys.rep ys.val.length
  let B (ys : StopWords rule) := ({!ys.winner} : Set Bool) ×ˢ prefixFiber ys.rep ys.val.length
  let S : Set (Bool × (ℕ → I.α i)) := {w | stopTime rule w.2 = ⊤}
  have hA (ys : StopWords rule) : MeasurableSet (A ys) :=
    MeasurableSet.univ.prod (prefixFiber_meas ys.rep ys.val.length)
  have hB (ys : StopWords rule) : MeasurableSet (B ys) :=
    (measurableSet_singleton _).prod (prefixFiber_meas ys.rep ys.val.length)
  have dA : Pairwise (Disjoint on A) := by
    intro a b hab
    exact Set.disjoint_left.mpr (fun w ha hb => Set.disjoint_left.mp (words_fiber_pairwise rule hab) ha.2 hb.2)
  have dB : Pairwise (Disjoint on B) := by
    intro a b hab
    exact Set.disjoint_left.mpr (fun w ha hb => Set.disjoint_left.mp (words_fiber_pairwise rule hab) ha.2 hb.2)
  have C : {w | decisionOf rule w.2 ≠ some w.1} ⊆ S ∪ ⋃ ys, B ys := by
    intro w h
    by_cases ht : stopTime rule w.2 = ⊤
    · exact Or.inl ht
    · obtain ⟨ys,hys⟩ := leaf_of_finite_stop rule w.2 ht
      have E := first_stop_prefix_decision rule ys.rep w.2 ys.val.length ys.winner
        ys.rep_spec.2.1 ys.rep_spec.2.2 hys
      have N : w.1 ≠ ys.winner := by intro he; exact h (E.trans (congrArg some he).symm)
      have J : w.1 = !ys.winner := by
        revert N
        cases hw : w.1 <;> cases hx : ys.winner <;> decide
      exact Or.inr (mem_iUnion.mpr ⟨ys,⟨J,hys⟩⟩)
  have W (ys : StopWords rule) : μ (B ys) ≤ ENNReal.ofReal p * μ (A ys) := by
    change μ (B ys) ≤ ENNReal.ofReal p * μ ((Set.univ : Set Bool) ×ˢ prefixFiber ys.rep ys.val.length)
    rw [stage_atom_mass_split I i _ (prefixFiber_meas ys.rep ys.val.length)]
    exact sprt_wrong_atom_le I i p hp.le ys.rep ys.val.length ys.winner ys.rep_spec.2.1
  refine (measure_mono C).trans ((measure_union_le _ _).trans ?_)
  rw [stage_never_stop_zero I i p hp hP,zero_add,measure_iUnion dB hB]
  calc
    _ ≤ ∑' ys, ENNReal.ofReal p * μ (A ys) := ENNReal.tsum_le_tsum W
    _ = ENNReal.ofReal p * μ (⋃ ys, A ys) := by rw [measure_iUnion dA hA,ENNReal.tsum_mul_left]
    _ ≤ _ := by
      have H : μ (⋃ ys, A ys) ≤ 1 := (measure_mono (subset_univ _)).trans (by simp [μ])
      simpa only [mul_one] using mul_le_mul_right H (ENNReal.ofReal p)

end CausalFailureRank
end

section
open MeasureTheory CausalFailureRank
open scoped ENNReal BigOperators
set_option autoImplicit false
variable {N q : ℕ}
theorem solution (I : Instance N q) (i : Fin N) :
    ∃ K : ℝ, ∀ p : ℝ, 0 < p → p ≤ 1 →
      stageLaw I i {x | decisionOf (sprtRule I i p) x.2 ≠ some x.1} ≤ ENNReal.ofReal p ∧
      ∀ x : Bool,
        ∫⁻ tape, ENNReal.ofReal (I.c i) * ((stopTime (sprtRule I i p) tape : ℕ∞) : ENNReal)
            ∂(iidLaw I i x) ≤
          ENNReal.ofReal (I.c i / D I i x * (Real.log (1 / p) + K)) := by
  let K := maxIncrement I i + ∑ b : Bool, |logOdds I i b []|
  refine ⟨K,fun p hp hP => ⟨sprt_bayes_error I i p hp hP,?_⟩⟩
  intro x
  rw [lintegral_const_mul _ (sprt_stop_meas I i p)]
  refine (mul_le_mul_right (iid_stop_expectation I i x p hp hP) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (I.c_pos i).le]
  congr 1
  ring
end
