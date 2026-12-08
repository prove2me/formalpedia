-- Prove2me | solution 1 for PhysReaudit.change_of_measure
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T11:30:25.795614+00:00
-- url     : https://prove2.me/submissions/51a80c4e-8f2a-433d-851d-e39e7e44fc21

import Definitions.hex_71.hex_40.Def_LimitedPriceChanges_LowerBound_KL
import Definitions.hex_1b.hex_cb.Def_PhysReaudit_mu
import Definitions.hex_cc.hex_cb.Def_PhysReaudit_Delta
import Definitions.hex_21.hex_f0.Def_PhysReaudit_Rule
import Definitions.hex_1c.hex_43.Def_PhysReaudit_run
import Definitions.hex_22.hex_52.Def_PhysReaudit_lawQ
import Definitions.hex_6e.hex_40.Def_PhysReaudit_IsSound
import Definitions.hex_a2.hex_e1.Def_PhysReaudit_V
import Definitions.hex_e5.hex_58.Def_PhysReaudit_fullTraversalRule
import Definitions.hex_dc.hex_21.Def_PhysReaudit_sprtS
import Definitions.hex_1b.hex_a5.Def_PhysReaudit_sprtRule
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory Filter Topology
open LimitedPriceChanges.LowerBound (klBer)
set_option autoImplicit false

section
namespace SequentialAudit

/-- Probability of crossing a wealth threshold by a finite horizon,
under independent Bernoulli observations. A crossing is absorbing. -/
noncomputable def hit (q u v L : ℝ) : ℕ → ℝ → ℝ
  | 0, w => if L ≤ w then 1 else 0
  | n+1, w => if L ≤ w then 1 else
      q * hit q u v L n (w*u) + (1-q) * hit q u v L n (w*v)

theorem hit_le_wealth (q u v L : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hL : 0 < L) (hm : q*u+(1-q)*v ≤ 1) (n : ℕ) (w : ℝ)
    (hw : 0 ≤ w) :
    hit q u v L n w ≤ w/L := by
  induction n generalizing w with
  | zero =>
    by_cases h : L ≤ w
    · simp [hit,h]
      exact (le_div_iff₀ hL).mpr (by simpa using h)
    · simpa [hit,h] using div_nonneg hw hL.le
  | succ n ih =>
    by_cases h : L ≤ w
    · simp [hit,h]
      exact (le_div_iff₀ hL).mpr (by simpa using h)
    · simp only [hit,h,if_false]
      calc
        _ ≤ q*((w*u)/L)+(1-q)*((w*v)/L) := add_le_add
          (mul_le_mul_of_nonneg_left (ih _ (mul_nonneg hw hu)) hq)
          (mul_le_mul_of_nonneg_left (ih _ (mul_nonneg hw hv)) (sub_nonneg.mpr hq'))
        _ = w*(q*u+(1-q)*v)/L := by ring
        _ ≤ w/L := div_le_div_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_left hm hw) hL.le

theorem bad_likelihood_mean (q p t : ℝ) (hp : 0 < p) (hpt : p < t) (ht : t < 1)
    (hqt : t ≤ q) :
    q*(p/t)+(1-q)*((1-p)/(1-t)) ≤ 1 := by
  have ht0 : 0 < t := hp.trans hpt
  have ht1 : 0 < 1-t := sub_pos.mpr ht
  have D : 0 < t*(1-t) := mul_pos ht0 ht1
  apply (mul_le_mul_iff_left₀ D).mp
  have hdiv :
      (q*(p/t)+(1-q)*((1-p)/(1-t)))*(t*(1-t)) =
        t*(1-t) + (q-t)*(p-t) := by
    field_simp
    <;> ring
  rw [hdiv]
  have F := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hqt) (sub_nonpos.mpr hpt.le)
  linarith

theorem good_inverse_mean (q p t : ℝ) (hp : 0 < p) (hpt : p < t) (ht : t < 1)
    (hqp : q ≤ p) :
    q*(t/p)+(1-q)*((1-t)/(1-p)) ≤ 1 := by
  have hp1 : 0 < 1-p := sub_pos.mpr (hpt.trans ht)
  have D : 0 < p*(1-p) := mul_pos hp hp1
  apply (mul_le_mul_iff_left₀ D).mp
  have hdiv :
      (q*(t/p)+(1-q)*((1-t)/(1-p)))*(p*(1-p)) =
        p*(1-p) + (q-p)*(t-p) := by
    field_simp
    <;> ring
  rw [hdiv]
  have F := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hqp) (sub_nonneg.mpr hpt.le)
  linarith

/-- Finite-horizon false crossing (the acceptance side of the test). -/
theorem false_accept_le (q p t δ : ℝ) (hp : 0 < p) (hpt : p < t) (ht : t < 1)
    (hqt : t ≤ q) (hq : q ≤ 1) (hδ : 0 < δ) (n : ℕ) :
    hit q (p/t) ((1-p)/(1-t)) (1/δ) n 1 ≤ δ := by
  have A := hit_le_wealth q (p/t) ((1-p)/(1-t)) (1/δ)
    ((hp.trans hpt).le.trans hqt) hq (div_nonneg hp.le (hp.trans hpt).le)
    (div_nonneg (by linarith) (by linarith)) (by positivity)
    (bad_likelihood_mean q p t hp hpt ht hqt) n 1 (by norm_num)
  simpa using A

/-- Finite-horizon false crossing (the rejection side of the test). -/
theorem false_reject_le (q p t δ : ℝ) (hp : 0 < p) (hpt : p < t) (ht : t < 1)
    (hq : 0 ≤ q) (hqp : q ≤ p) (hδ : 0 < δ) (n : ℕ) :
    hit q (t/p) ((1-t)/(1-p)) (1/δ) n 1 ≤ δ := by
  have A := hit_le_wealth q (t/p) ((1-t)/(1-p)) (1/δ)
    hq (hqp.trans (hpt.trans ht).le) (div_nonneg (hp.trans hpt).le hp.le)
    (div_nonneg (by linarith) (by linarith)) (by positivity)
    (good_inverse_mean q p t hp hpt ht hqp) n 1 (by norm_num)
  simpa using A

/-- The expected log increment is minimized over good parameters at
the boundary p. Algebraic form of the drift comparison; no optional
stopping or integrability assumption is hidden in this lemma. -/
theorem good_log_drift (q p t : ℝ) (hp : 0 < p) (hpt : p < t) (ht : t < 1)
    (hqp : q ≤ p) :
    p*Real.log (p/t)+(1-p)*Real.log ((1-p)/(1-t)) ≤
      q*Real.log (p/t)+(1-q)*Real.log ((1-p)/(1-t)) := by
  have ha : Real.log (p/t) ≤ 0 := Real.log_nonpos (div_nonneg hp.le (hp.trans hpt).le)
    ((div_le_iff₀ (hp.trans hpt)).mpr (by simpa using hpt.le))
  have hb : 0 ≤ Real.log ((1-p)/(1-t)) := Real.log_nonneg
    ((le_div_iff₀ (sub_pos.mpr ht)).mpr (by linarith))
  nlinarith only [mul_nonneg (sub_nonneg.mpr hqp) (sub_nonneg.mpr (ha.trans hb))]

/-- At every state still inside the thresholds, a sufficiently long
block of the same symbol crosses. The length does not depend on the
current state. This handles the zero-drift parameter separately. -/
theorem block_crosses (A inc : ℝ) (hinc : 0 < inc) :
    ∃ n : ℕ, ∀ w : ℝ, -A ≤ w → A ≤ w+(n:ℝ)*inc := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2*A/inc)
  have H : 2*A < (n:ℝ)*inc := (div_lt_iff₀ hinc).mp hn
  exact ⟨n,fun w hw => by linarith⟩

theorem hit_nonneg (q u v L : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) (w : ℝ) :
    0 ≤ hit q u v L n w := by
  induction n generalizing w with
  | zero =>
    simp only [hit]
    split <;> norm_num
  | succ n ih =>
    simp only [hit]
    split
    · norm_num
    · exact add_nonneg (mul_nonneg hq (ih _)) (mul_nonneg (sub_nonneg.mpr hq') (ih _))

theorem hit_mono_step (q u v L : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) (w : ℝ) :
    hit q u v L n w ≤ hit q u v L (n+1) w := by
  induction n generalizing w with
  | zero =>
    by_cases h : L ≤ w
    · simp [hit,h]
    · rw [show hit q u v L 0 w = 0 by simp [hit,h]]
      exact hit_nonneg q u v L hq hq' 1 w
  | succ n ih =>
    by_cases h : L ≤ w
    · simp only [hit,h,if_true,le_refl]
    · simp only [hit,h,if_false]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) hq)
        (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hq'))

theorem false_accept_sup_le (q p t δ : ℝ) (hp : 0 < p) (hpt : p < t) (ht : t < 1)
    (hqt : t ≤ q) (hq : q ≤ 1) (hδ : 0 < δ) :
    (⨆ n, hit q (p/t) ((1-p)/(1-t)) (1/δ) n 1) ≤ δ :=
  ciSup_le (fun n => false_accept_le q p t δ hp hpt ht hqt hq hδ n)

theorem false_reject_sup_le (q p t δ : ℝ) (hp : 0 < p) (hpt : p < t) (ht : t < 1)
    (hq : 0 ≤ q) (hqp : q ≤ p) (hδ : 0 < δ) :
    (⨆ n, hit q (t/p) ((1-t)/(1-p)) (1/δ) n 1) ≤ δ :=
  ciSup_le (fun n => false_reject_le q p t δ hp hpt ht hq hqp hδ n)

end SequentialAudit
end

section

open MeasureTheory
namespace PhysReaudit

/-- History and target tape give exactly the same statistics, for
arbitrary predictable rules, including aborts. -/
def TargetHistory (tape : ℕ → Bool) (c : Cfg) : Prop :=
  (targets c.hist).length = c.tgtUsed ∧
  ∀ f : Bool → ℝ, ((targets c.hist).map f).sum =
    ∑ i ∈ Finset.range c.tgtUsed, f (tape i)

theorem TargetHistory.init (y : ℕ → Bool) : TargetHistory y Cfg.init := by
  simp [TargetHistory,Cfg.init,targets]

theorem TargetHistory.step (d : ℕ) (x y : ℕ → Bool) (a : Action) (c : Cfg)
    (hc : TargetHistory y c) : TargetHistory y (step d x y a c) := by
  cases hH : c.halted with
  | some b => simpa [PhysReaudit.step,hH] using hc
  | none =>
    cases a with
    | accept => simpa [PhysReaudit.step,hH,TargetHistory] using hc
    | stop => simpa [PhysReaudit.step,hH,TargetHistory] using hc
    | setup => simpa [PhysReaudit.step,hH,TargetHistory,targets] using hc
    | attempt =>
      cases hP : c.pos with
      | none => simpa [PhysReaudit.step,hH,hP,TargetHistory,targets] using hc
      | some n =>
        by_cases h : n < d
        · simpa [PhysReaudit.step,hH,hP,h,TargetHistory,targets] using hc
        · obtain ⟨hl,hs⟩ := hc
          simp [PhysReaudit.step,hH,hP,h,TargetHistory,targets,hl,Finset.sum_range_succ,hs,add_comm]

theorem targetHistory_run {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ)
    (ω : Omega W) (n : ℕ) : TargetHistory ω.2.2 (run R d ω n) := by
  induction n with
  | zero => exact TargetHistory.init _
  | succ n ih => exact TargetHistory.step _ _ _ _ _ ih

theorem sprtStop_true_upper {p t δ : ℝ} {ys : List Bool}
    (h : sprtStop p t δ ys = some true) :
    ys ≠ [] ∧ Real.log (1/δ) ≤ (ys.map (sprtIncr p t)).sum := by
  by_cases hn : ys=[]
  · simp [sprtStop,hn] at h
  · by_cases H : Real.log (1/δ) ≤ (ys.map (sprtIncr p t)).sum
    · exact ⟨hn,H⟩
    · unfold sprtStop at h
      rw [if_neg hn,if_neg H] at h
      split at h <;> contradiction

theorem sprtStop_false_lower {p t δ : ℝ} {ys : List Bool}
    (h : sprtStop p t δ ys = some false) :
    ys ≠ [] ∧ (ys.map (sprtIncr p t)).sum ≤ -Real.log (1/δ) := by
  unfold sprtStop at h
  split at h <;> try contradiction
  rename_i hn
  split at h <;> try contradiction
  split at h
  · rename_i hL
    exact ⟨hn,hL⟩
  · contradiction

/-- When a previously live run halts, the action must be a true/false
decision; the setup and tape transitions never halt spontaneously. -/
theorem step_halt_decision {d : ℕ} {x y : ℕ → Bool} {a : Action} {c : Cfg} {b : Bool}
    (hc : c.halted = none) (h : (step d x y a c).halted = some b) :
    a = (if b then Action.accept else Action.stop) := by
  cases b <;> cases a <;> simp [step,hc] at h ⊢
  all_goals cases hp : c.pos with
  | none => simp [hp] at h
  | some i => by_cases hi : i < d <;> simp [hp,hi] at h

theorem decision_from_full {W : Type} [MeasurableSpace W] (f : List Bool → Option Bool)
    (w : W) (h : List Obs) (b : Bool)
    (H : (fullTraversalRule W f).decide w h = (if b then Action.accept else Action.stop)) :
    f (targets h)=some b := by
  unfold fullTraversalRule at H
  cases b <;> cases E : f (targets h) with
  | none => simp only [E, Bool.false_eq_true, if_false, if_true] at H
            split at H <;> contradiction
  | some v => cases v <;> simp_all

theorem sprt_run_halt_crossing {W : Type} [MeasurableSpace W] (d : ℕ) (ω : Omega W)
    (p t δ : ℝ) (n : ℕ) (b : Bool)
    (H : (run (sprtRule W p t δ) d ω n).halted = some b) :
    ∃ k : ℕ, 0 < k ∧
      (if b then Real.log (1/δ) ≤ sprtS p t ω.2.2 k
       else sprtS p t ω.2.2 k ≤ -Real.log (1/δ)) := by
  induction n with
  | zero => simp [run,Cfg.init] at H
  | succ n ih =>
    let R := sprtRule W p t δ
    let c := run R d ω n
    change (step d ω.2.1 ω.2.2 (R.decide ω.1 c.hist) c).halted=some b at H
    cases E : c.halted with
    | some z =>
      have F : c.halted=some b := by simpa [step,E] using H
      exact ih F
    | none =>
      have A := step_halt_decision E H
      have B := decision_from_full (sprtStop p t δ) ω.1 c.hist b A
      obtain ⟨hl,hs⟩ := targetHistory_run R d ω n
      change (targets c.hist).length = c.tgtUsed at hl
      change ∀ f : Bool → ℝ, ((targets c.hist).map f).sum =
        ∑ i ∈ Finset.range c.tgtUsed, f (ω.2.2 i) at hs
      cases b with
      | true =>
        obtain ⟨hn, hu⟩ := sprtStop_true_upper B
        exact ⟨c.tgtUsed,hl ▸ List.length_pos_iff.mpr hn,by
          simp only [if_true,sprtS]; rwa [hs] at hu⟩
      | false =>
        obtain ⟨hn, hd⟩ := sprtStop_false_lower B
        exact ⟨c.tgtUsed,hl ▸ List.length_pos_iff.mpr hn,by
          simp only [Bool.false_eq_true,if_false,sprtS]; rwa [hs] at hd⟩

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal
namespace PhysReaudit

theorem bern_true_mass {q : ℝ} : bern q {true} = ENNReal.ofReal q := by
  simp [bern,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]

theorem bern_false_mass {q : ℝ} : bern q {false} = ENNReal.ofReal (1-q) := by
  simp [bern,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]

theorem bern_probability {q : ℝ} (h : q ∈ Set.Icc (0:ℝ) 1) : IsProbabilityMeasure (bern q) := by
  constructor
  simp [bern,Measure.add_apply,Measure.smul_apply,←ENNReal.ofReal_add h.1 (sub_nonneg.mpr h.2)]

noncomputable def iidFin (q : ℝ) (n : ℕ) : Measure (Fin n → Bool) := Measure.pi fun _ => bern q

theorem iidFin_probability {q : ℝ} (h : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    IsProbabilityMeasure (iidFin q n) := by
  letI : IsProbabilityMeasure (bern q) := bern_probability h
  unfold iidFin
  infer_instance

/-- Split the product at the first Bernoulli observation. -/
theorem iidFin_split {q : ℝ} (h : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    MeasurePreserving (fun f : Fin (n+1) → Bool => (f 0, fun j : Fin n => f j.succ))
      (iidFin q (n+1)) ((bern q).prod (iidFin q n)) := by
  letI : IsProbabilityMeasure (bern q) := bern_probability h
  have H := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => Bool)
    (fun _ => bern q) (0 : Fin (n+1))
  change MeasurePreserving (⇑(Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm) _ _
  simpa [iidFin, MeasurableEquiv.piFinSuccAbove, Fin.succAbove_zero] using H

/-- For a fixed finite tape, has a path crossed level L yet? -/
def FinHit (u v L : ℝ) : (n : ℕ) → ℝ → (Fin n → Bool) → Prop
  | 0, w, _ => L ≤ w
  | n+1, w, x => L ≤ w ∨
      FinHit u v L n (w*(if x 0 then u else v)) (fun j => x j.succ)

theorem finHit_measurable (u v L : ℝ) (n : ℕ) (w : ℝ) :
    MeasurableSet {x : Fin n → Bool | FinHit u v L n w x} :=
  (to_countable _).measurableSet

theorem iidFin_hit {q : ℝ} (h : q ∈ Set.Icc (0:ℝ) 1) (u v L : ℝ) (n : ℕ) (w : ℝ) :
    iidFin q n {x | FinHit u v L n w x} =
      ENNReal.ofReal (SequentialAudit.hit q u v L n w) := by
  induction n generalizing w with
  | zero =>
    letI := iidFin_probability h 0
    by_cases hw : L ≤ w <;> simp [FinHit,SequentialAudit.hit, hw]
  | succ n ih =>
    letI := iidFin_probability h (n+1)
    letI := iidFin_probability h n
    by_cases hw : L ≤ w
    · simp [FinHit,SequentialAudit.hit,hw]
    · let A : Set (Bool × (Fin n → Bool)) :=
        ({true} ×ˢ {x | FinHit u v L n (w*u) x}) ∪
        ({false} ×ˢ {x | FinHit u v L n (w*v) x})
      have ha₁ : MeasurableSet ({true} ×ˢ {x | FinHit u v L n (w*u) x}) :=
        (measurableSet_singleton _).prod (finHit_measurable _ _ _ _ _)
      have ha₂ : MeasurableSet ({false} ×ˢ {x | FinHit u v L n (w*v) x}) :=
        (measurableSet_singleton _).prod (finHit_measurable _ _ _ _ _)
      have ha : MeasurableSet A := ha₁.union ha₂
      have hd : Disjoint ({true} ×ˢ {x | FinHit u v L n (w*u) x})
          ({false} ×ˢ {x | FinHit u v L n (w*v) x}) := by
        rw [Set.disjoint_left]
        rintro ⟨b,tape⟩ h1 h2
        simp only [Set.mem_prod,Set.mem_singleton_iff] at h1 h2
        simp_all
      have E :
          {x : Fin (n+1) → Bool | FinHit u v L (n+1) w x} =
            (fun f : Fin (n+1) → Bool => (f 0, fun j : Fin n => f j.succ)) ⁻¹' A := by
        ext x
        cases e : x 0 <;> simp [A,FinHit,hw,e]
      rw [E, (iidFin_split h n).measure_preimage ha.nullMeasurableSet]
      dsimp only [A]
      rw [measure_union hd ha₂,Measure.prod_prod,Measure.prod_prod,
        bern_true_mass,bern_false_mass,ih,ih]
      simp only [SequentialAudit.hit,hw,if_false]
      rw [ENNReal.ofReal_add, ENNReal.ofReal_mul h.1, ENNReal.ofReal_mul (sub_nonneg.mpr h.2)]
      · exact mul_nonneg h.1 (SequentialAudit.hit_nonneg q u v L h.1 h.2 n _)
      · exact mul_nonneg (sub_nonneg.mpr h.2) (SequentialAudit.hit_nonneg q u v L h.1 h.2 n _)

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace PhysReaudit

def tapeFront (n : ℕ) (y : ℕ → Bool) : Fin n → Bool := fun i => y i

noncomputable def wealth (u v w : ℝ) (y : ℕ → Bool) (n : ℕ) : ℝ :=
  w * ∏ i ∈ Finset.range n, if y i then u else v

theorem wealth_zero (u v w : ℝ) (y : ℕ → Bool) : wealth u v w y 0 = w := by
  simp [wealth]

theorem wealth_succ (u v w : ℝ) (y : ℕ → Bool) (n : ℕ) :
    wealth u v w y (n+1) =
      wealth u v (w*(if y 0 then u else v)) (fun j => y (j+1)) n := by
  rw [wealth, Finset.prod_range_succ']
  simp [wealth,mul_assoc,mul_comm,mul_left_comm]

theorem FinHit_iff (u v L : ℝ) (n : ℕ) (w : ℝ) (y : ℕ → Bool) :
    FinHit u v L n w (tapeFront n y) ↔ ∃ k ≤ n, L ≤ wealth u v w y k := by
  induction n generalizing w y with
  | zero => simp [FinHit,wealth]
  | succ n ih =>
    change L ≤ w ∨ FinHit u v L n (w*(if y 0 then u else v)) (tapeFront n fun j => y (j+1))
      ↔ _
    rw [ih]
    constructor
    · rintro (hw | ⟨k,hk,h⟩)
      · exact ⟨0,Nat.zero_le _,by simpa [wealth]⟩
      · exact ⟨k+1,by omega,by rwa [wealth_succ]⟩
    · rintro ⟨k,hk,h⟩
      cases k with
      | zero => exact Or.inl (by simpa [wealth] using h)
      | succ k => exact Or.inr ⟨k,by omega,by rwa [wealth_succ] at h⟩

noncomputable def iidTape (q : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => bern q

theorem iidTape_probability {q : ℝ} (h : q ∈ Set.Icc (0:ℝ) 1) :
    IsProbabilityMeasure (iidTape q) := by
  letI : IsProbabilityMeasure (bern q) := bern_probability h
  unfold iidTape
  infer_instance

theorem iidTape_map_front {q : ℝ} (h : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Measure.map (tapeFront n) (iidTape q) = iidFin q n := by
  letI : IsProbabilityMeasure (bern q) := bern_probability h
  symm
  unfold iidFin
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (by unfold tapeFront; fun_prop) (MeasurableSet.univ_pi hs)]
  let F : Finset ℕ := Finset.range n
  -- Use the order-preserving identification by value, not arbitrary enumeration.
  let f : (↑F : Type) ≃ Fin n := {
    toFun := fun i => ⟨i,Finset.mem_range.mp i.2⟩
    invFun := fun i => ⟨i,Finset.mem_range.mpr i.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have E : tapeFront n ⁻¹' (Set.pi univ s) =
      (↑F : Set ℕ).pi (fun i => if hi : i<n then s ⟨i,hi⟩ else univ) := by
    ext y
    simp only [Set.mem_preimage,Set.mem_pi,Finset.mem_coe,F,Finset.mem_range,
      Set.mem_univ,forall_const,tapeFront]
    exact ⟨fun H i hi => by simpa [hi] using H ⟨i,hi⟩,
      fun H i => by simpa [i.2] using H i i.2⟩
  rw [E, iidTape,Measure.infinitePi_pi]
  · rw [← Finset.prod_attach]
    exact Fintype.prod_equiv f _ _ (by intro i; simp [f,Finset.mem_range.mp i.2])
  · intro j hj
    have H := Finset.mem_range.mp hj
    simp only [H,dif_pos]
    exact hs _

theorem iidTape_hit_through {q : ℝ} (h : q ∈ Set.Icc (0:ℝ) 1)
    (u v L : ℝ) (n : ℕ) (w : ℝ) :
    iidTape q {y | ∃ k ≤ n, L ≤ wealth u v w y k} =
      ENNReal.ofReal (SequentialAudit.hit q u v L n w) := by
  have E : {y | ∃ k ≤ n, L ≤ wealth u v w y k} =
      tapeFront n ⁻¹' {x | FinHit u v L n w x} := by
    ext y
    exact (FinHit_iff u v L n w y).symm
  have M : Measurable (tapeFront n) :=
    measurable_pi_iff.mpr (fun k => measurable_pi_apply (k:ℕ))
  rw [E, ← Measure.map_apply M (finHit_measurable _ _ _ _ _),iidTape_map_front h,iidFin_hit h]

theorem iidTape_ever_hit_le {q : ℝ} (h : q ∈ Set.Icc (0:ℝ) 1) (u v L δ : ℝ)
    (hb : ∀ n, SequentialAudit.hit q u v L n 1 ≤ δ) :
    iidTape q {y | ∃ k : ℕ, L ≤ wealth u v 1 y k} ≤ ENNReal.ofReal δ := by
  let F (n : ℕ) : Set (ℕ → Bool) := {y | ∃ k ≤ n, L ≤ wealth u v 1 y k}
  have FM : Monotone F := fun _ _ hmn _ ⟨k,hk,hz⟩ => ⟨k,hk.trans hmn,hz⟩
  have E : {y | ∃ k : ℕ, L ≤ wealth u v 1 y k} = ⋃ n, F n := by
    ext y
    constructor
    · rintro ⟨k,hk⟩; exact mem_iUnion.mpr ⟨k,k,le_rfl,hk⟩
    · intro hy; obtain ⟨n,k,hk,hz⟩ := mem_iUnion.mp hy; exact ⟨k,hz⟩
  rw [E,FM.measure_iUnion]
  exact iSup_le (fun n => (iidTape_hit_through h u v L n 1).le.trans (ENNReal.ofReal_le_ofReal (hb n)))

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace PhysReaudit

theorem threshold_chain {a b κ ε : ℝ} {d : ℕ} (ha : 0 < a) (hκ : 0 < κ)
    (hε : 0 < ε) (hεb : ε<b) (hb : b<κ*a^d) :
    0 < q0 a d b κ ε ∧ q0 a d b κ ε < tThr a d b κ ∧ tThr a d b κ < 1 := by
  have H : 0 < κ*a^d := mul_pos hκ (pow_pos ha _)
  exact ⟨div_pos (sub_pos.mpr hεb) H, div_lt_div_of_pos_right (by linarith) H,
    (div_lt_iff₀ H).mpr (by simpa using hb)⟩

theorem not_safe_above {a b κ q : ℝ} {d : ℕ} (ha : 0 < a) (hκ : 0 < κ)
    (h : Delta a d b κ q < 0) : tThr a d b κ < q := by
  have H : 0 < κ*a^d := mul_pos hκ (pow_pos ha _)
  exact (div_lt_iff₀ H).mpr (by unfold Delta at h; nlinarith only [h])

theorem margin_below {a b κ q ε : ℝ} {d : ℕ} (ha : 0 < a) (hκ : 0 < κ)
    (h : ε ≤ Delta a d b κ q) : q ≤ q0 a d b κ ε := by
  have H : 0 < κ*a^d := mul_pos hκ (pow_pos ha _)
  exact (le_div_iff₀ H).mpr (by unfold Delta at h; nlinarith only [h])

theorem exp_sprtS_wealth {p t : ℝ} (hp : 0 < p) (hpt : p<t) (ht : t<1)
    (y : ℕ → Bool) (n : ℕ) :
    Real.exp (sprtS p t y n) = wealth (p/t) ((1-p)/(1-t)) 1 y n := by
  simp only [sprtS,wealth,one_mul,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases E : y i
  · have H : 0 < (1-p)/(1-t) := div_pos (by linarith) (by linarith)
    simp [E,sprtIncr,zPlus,Real.exp_log H]
  · have H : 0 < p/t := div_pos hp (hp.trans hpt)
    simp [E,sprtIncr,zMinus,Real.exp_log H]

theorem exp_neg_sprtS_wealth {p t : ℝ} (hp : 0 < p) (hpt : p<t) (ht : t<1)
    (y : ℕ → Bool) (n : ℕ) :
    Real.exp (-sprtS p t y n) = wealth (t/p) ((1-t)/(1-p)) 1 y n := by
  rw [Real.exp_neg,exp_sprtS_wealth hp hpt ht]
  simp only [wealth,one_mul,←Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases y i <;> simp [inv_div]

theorem upperTape_error {q p t δ : ℝ} (hp : 0 < p) (hpt : p<t) (ht : t<1)
    (hqt : t ≤ q) (hq : q ≤ 1) (hδ : 0 < δ) :
    iidTape q {y | ∃ k : ℕ, Real.log (1/δ) ≤ sprtS p t y k} ≤ ENNReal.ofReal δ := by
  have E : {y : ℕ → Bool | ∃ k : ℕ, Real.log (1/δ) ≤ sprtS p t y k} =
      {y | ∃ k : ℕ, 1/δ ≤ wealth (p/t) ((1-p)/(1-t)) 1 y k} := by
    ext y
    simp only [Set.mem_setOf_eq,←exp_sprtS_wealth hp hpt ht]
    apply exists_congr
    intro n
    rw [←Real.exp_log (by positivity : 0 < 1/δ),Real.exp_le_exp,Real.log_exp]
  rw [E]
  exact iidTape_ever_hit_le ⟨(hp.trans hpt).le.trans hqt,hq⟩ _ _ _ _
    (SequentialAudit.false_accept_le q p t δ hp hpt ht hqt hq hδ)

theorem lowerTape_error {q p t δ : ℝ} (hp : 0 < p) (hpt : p<t) (ht : t<1)
    (hq : 0 ≤ q) (hqp : q ≤ p) (hδ : 0 < δ) :
    iidTape q {y | ∃ k : ℕ, sprtS p t y k ≤ -Real.log (1/δ)} ≤ ENNReal.ofReal δ := by
  have E : {y : ℕ → Bool | ∃ k : ℕ, sprtS p t y k ≤ -Real.log (1/δ)} =
      {y | ∃ k : ℕ, 1/δ ≤ wealth (t/p) ((1-t)/(1-p)) 1 y k} := by
    ext y
    simp only [Set.mem_setOf_eq,←exp_neg_sprtS_wealth hp hpt ht]
    apply exists_congr
    intro n
    rw [←Real.exp_log (by positivity : 0 < 1/δ),Real.exp_le_exp,Real.log_exp]
    constructor <;> intro H <;> linarith
  rw [E]
  exact iidTape_ever_hit_le ⟨hq,hqp.trans (hpt.trans ht).le⟩ _ _ _ _
    (SequentialAudit.false_reject_le q p t δ hp hpt ht hq hqp hδ)

theorem measurable_sprtS (p t : ℝ) (n : ℕ) : Measurable (fun y : ℕ → Bool => sprtS p t y n) := by
  unfold sprtS
  exact Finset.measurable_sum _ fun i _ =>
    (Measurable.of_discrete : Measurable (sprtIncr p t)).comp (measurable_pi_apply i)

theorem lawQ_targetEvent {W : Type} [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν]
    {a q : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (A : Set (ℕ → Bool)) :
    lawQ ν a q {ω | ω.2.2 ∈ A} = iidTape q A := by
  letI : IsProbabilityMeasure (iidTape a) := iidTape_probability ha
  letI : IsProbabilityMeasure (iidTape q) := iidTape_probability hq
  have E : {ω : Omega W | ω.2.2 ∈ A} = univ ×ˢ (univ ×ˢ A) := by ext ω; simp
  rw [E]
  change (ν.prod ((iidTape a).prod (iidTape q))) (univ ×ˢ (univ ×ˢ A)) = _
  rw [Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,one_mul,one_mul]

/-- The soundness clause of the exact reviewed SPRT rule. -/
theorem sprtRule_sound_exact {W : Type} [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν]
    {a b κ ε δ : ℝ} {d : ℕ} (ha : 0 < a) (ha1 : a ≤ 1) (hκ : 0 < κ)
    (hε : 0 < ε) (hεb : ε<b) (hb : b<κ*a^d) (hδ : 0 < δ) :
    IsSound (sprtRule W (q0 a d b κ ε) (tThr a d b κ) δ) ν a d b κ δ := by
  intro q hq hnot
  obtain ⟨hp,hpt,ht⟩ := threshold_chain (d := d) ha hκ hε hεb hb
  have Hq := (not_safe_above ha hκ hnot).le
  let p := q0 a d b κ ε
  let t := tThr a d b κ
  let E : Set (ℕ → Bool) := {y | ∃ k : ℕ, Real.log (1/δ) ≤ sprtS p t y k}
  refine (measure_mono (t := {ω : Omega W | ω.2.2 ∈ E}) ?_).trans ?_
  · rintro ω ⟨n,hn⟩
    obtain ⟨k,_,J⟩ := sprt_run_halt_crossing d ω p t δ n true hn
    exact ⟨k,J⟩
  · rw [lawQ_targetEvent ν ⟨ha.le,ha1⟩ hq]
    exact upperTape_error hp hpt ht Hq hq.2 hδ

end PhysReaudit
end

section

open MeasureTheory
namespace PhysReaudit

theorem episode_step (d : ℕ) (x y : ℕ → Bool) (a : Action) (c : Cfg)
    (H : inEpisode c.hist = c.pos.isSome) :
    inEpisode (step d x y a c).hist = (step d x y a c).pos.isSome := by
  cases hH : c.halted with
  | some z => simpa [step,hH] using H
  | none =>
    cases a with
    | accept => simpa [step,hH] using H
    | stop => simpa [step,hH] using H
    | setup => simp [step,hH,inEpisode]
    | attempt =>
      cases hP : c.pos with
      | none => simp [step,hH,hP,inEpisode]
      | some i =>
        by_cases hi : i<d
        · cases X : x c.navUsed <;> simp [step,hH,hP,hi,inEpisode,X]
        · simp [step,hH,hP,hi,inEpisode]

theorem episode_run {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ)
    (ω : Omega W) (n : ℕ) :
    inEpisode (run R d ω n).hist = (run R d ω n).pos.isSome := by
  induction n with
  | zero => rfl
  | succ n ih => exact episode_step _ _ _ _ _ ih

theorem run_succ_full_if_live {W : Type} [MeasurableSpace W]
    (f : List Bool → Option Bool) (d : ℕ) (ω : Omega W) (n : ℕ)
    (hn : (run (fullTraversalRule W f) d ω (n+1)).halted = none) :
    let c := run (fullTraversalRule W f) d ω n
    run (fullTraversalRule W f) d ω (n+1) =
      step d ω.2.1 ω.2.2 (if c.pos.isSome then .attempt else .setup) c := by
  let c := run (fullTraversalRule W f) d ω n
  have E := episode_run (fullTraversalRule W f) d ω n
  change inEpisode c.hist = c.pos.isSome at E
  change (step d ω.2.1 ω.2.2 ((fullTraversalRule W f).decide ω.1 c.hist) c).halted=none at hn
  change step d ω.2.1 ω.2.2 ((fullTraversalRule W f).decide ω.1 c.hist) c =
    step d ω.2.1 ω.2.2 (if c.pos.isSome then .attempt else .setup) c
  cases hf : f (targets c.hist) with
  | none => simp only [fullTraversalRule,hf,E]
  | some b =>
    cases z : c.halted <;> cases b <;> simp [fullTraversalRule,hf,step,z] at hn

theorem targets_step_le (d : ℕ) (x y : ℕ → Bool) (a : Action) (c : Cfg) :
    c.tgtUsed ≤ (step d x y a c).tgtUsed ∧
    (step d x y a c).tgtUsed ≤ c.tgtUsed+1 := by
  cases hH : c.halted with
  | some z => simp [step,hH]
  | none =>
    cases a <;> simp [step,hH]
    cases hP : c.pos with
    | none => simp [hP]
    | some i => by_cases hi : i<d <;> simp [hP,hi]

theorem navigation_step_le (d : ℕ) (x y : ℕ → Bool) (a : Action) (c : Cfg) :
    c.navUsed ≤ (step d x y a c).navUsed ∧
    (step d x y a c).navUsed ≤ c.navUsed+1 := by
  cases hH : c.halted with
  | some z => simp [step,hH]
  | none =>
    cases a <;> simp [step,hH]
    cases hP : c.pos with
    | none => simp [hP]
    | some i => by_cases hi : i<d <;> simp [hP,hi]

theorem navigation_mono {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ)
    (ω : Omega W) : Monotone (fun n => (run R d ω n).navUsed) :=
  monotone_nat_of_le_succ (fun n => (navigation_step_le _ _ _ _ _).1)

theorem targets_mono {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ)
    (ω : Omega W) : Monotone (fun n => (run R d ω n).tgtUsed) :=
  monotone_nat_of_le_succ (fun n => (targets_step_le _ _ _ _ _).1)

theorem run_none_of_no_stops {W : Type} [MeasurableSpace W] {R : Rule W} {d : ℕ}
    {ω : Omega W} (h : ¬stops R d ω) (n : ℕ) : (run R d ω n).halted=none := by
  by_contra hn
  exact h ⟨n,hn⟩

/-- In a nonhalting full traversal, an active episode either consumes
one tape entry, or a root setup makes it active. -/
theorem full_step_tape_or_setup {W : Type} [MeasurableSpace W] (f : List Bool → Option Bool)
    (d : ℕ) (ω : Omega W) (h : ¬stops (fullTraversalRule W f) d ω) (n : ℕ) :
    let c := run (fullTraversalRule W f) d ω n
    let c' := run (fullTraversalRule W f) d ω (n+1)
    (c.pos = none ∧ c'.pos=some 0) ∨ c.navUsed < c'.navUsed ∨ c.tgtUsed < c'.tgtUsed := by
  let c := run (fullTraversalRule W f) d ω n
  have H := run_none_of_no_stops h n
  change c.halted = none at H
  rw [run_succ_full_if_live f d ω n (run_none_of_no_stops h (n+1))]
  let c' := step d ω.2.1 ω.2.2 (if c.pos.isSome then .attempt else .setup) c
  change (c.pos=none ∧ c'.pos=some 0) ∨ c.navUsed < c'.navUsed ∨ c.tgtUsed<c'.tgtUsed
  cases P : c.pos with
  | none => simp [c',P,step,H]
  | some i => by_cases hi : i<d <;> simp [c',P,step,H,hi]

theorem full_live_two_steps {W : Type} [MeasurableSpace W] (f : List Bool → Option Bool)
    (d : ℕ) (ω : Omega W) (h : ¬stops (fullTraversalRule W f) d ω) (n : ℕ) :
    let R := fullTraversalRule W f
    (run R d ω n).navUsed+(run R d ω n).tgtUsed <
      (run R d ω (n+2)).navUsed+(run R d ω (n+2)).tgtUsed := by
  let R := fullTraversalRule W f
  rcases full_step_tape_or_setup f d ω h n with S | S | S
  · rcases full_step_tape_or_setup f d ω h (n+1) with S' | S' | S'
    · simpa [S.2] using S'.1
    · have N := navigation_mono R d ω (show n ≤ n+1 by omega)
      have T := targets_mono R d ω (show n ≤ n+2 by omega)
      dsimp [R] at N T ⊢
      rw [show n + 1 + 1 = n + 2 by omega] at S'
      omega
    · have N := navigation_mono R d ω (show n ≤ n+2 by omega)
      have T := targets_mono R d ω (show n ≤ n+1 by omega)
      dsimp [R] at N T ⊢
      rw [show n + 1 + 1 = n + 2 by omega] at S'
      omega
  · have N := navigation_mono R d ω (show n+1 ≤ n+2 by omega)
    have T := targets_mono R d ω (show n ≤ n+2 by omega)
    dsimp [R] at N T ⊢
    omega
  · have N := navigation_mono R d ω (show n ≤ n+2 by omega)
    have T := targets_mono R d ω (show n+1 ≤ n+2 by omega)
    dsimp [R] at N T ⊢
    omega

end PhysReaudit
end

section

open MeasureTheory
namespace PhysReaudit

/-- All sufficiently late starts have a later uninterrupted block of
the required length. This is pathwise and may be used for any rule. -/
def NavigationGood (x : ℕ → Bool) (d : ℕ) : Prop :=
  ∀ k : ℕ, ∃ l ≥ k, ∀ i < d, x (l+i)=true

theorem full_active_next_target {W : Type} [MeasurableSpace W] (f : List Bool → Option Bool)
    (d : ℕ) (ω : Omega W) (h : ¬stops (fullTraversalRule W f) d ω)
    (m n i : ℕ) (hp : (run (fullTraversalRule W f) d ω n).pos = some i) (hd : d ≤ i+m)
    (hx : ∀ j < m, ω.2.1 ((run (fullTraversalRule W f) d ω n).navUsed+j)=true) :
    ∃ k ≥ n, (run (fullTraversalRule W f) d ω n).tgtUsed <
      (run (fullTraversalRule W f) d ω k).tgtUsed := by
  induction m generalizing n i with
  | zero =>
    let R := fullTraversalRule W f
    have A := run_succ_full_if_live f d ω n (run_none_of_no_stops h (n+1))
    have Z := run_none_of_no_stops h n
    have H : ¬i<d := by omega
    exact ⟨n+1,by omega,by rw [A]; simp [step,hp,Z,H]⟩
  | succ m ih =>
    let R := fullTraversalRule W f
    have A := run_succ_full_if_live f d ω n (run_none_of_no_stops h (n+1))
    have Z := run_none_of_no_stops h n
    by_cases H : i<d
    · have X : ω.2.1 (run R d ω n).navUsed = true := by simpa using hx 0 (by omega)
      have P : (run R d ω (n+1)).pos = some (i+1) := by
        dsimp [R] at X ⊢
        rw [A]; simp [step,hp,Z,H,X]
      have N : (run R d ω (n+1)).navUsed = (run R d ω n).navUsed+1 := by
        dsimp [R] at X ⊢
        rw [A]; simp [step,hp,Z,H,X]
      have X' : ∀ j < m, ω.2.1 ((run R d ω (n+1)).navUsed+j)=true := by
        intro j hj
        rw [N]
        simpa [Nat.add_assoc,Nat.add_comm 1] using hx (1+j) (by omega)
      obtain ⟨k,hk,hT⟩ := ih (n+1) (i+1) P (by omega) X'
      exact ⟨k,by omega,(targets_mono R d ω (by omega : n≤n+1)).trans_lt hT⟩
    · exact ⟨n+1,by omega,by rw [A]; simp [step,hp,Z,H]⟩

theorem full_next_target_of_block {W : Type} [MeasurableSpace W] (f : List Bool → Option Bool)
    (d : ℕ) (ω : Omega W) (h : ¬stops (fullTraversalRule W f) d ω) (n : ℕ)
    (hx : ∀ i < d, ω.2.1 ((run (fullTraversalRule W f) d ω n).navUsed+i)=true) :
    ∃ k ≥ n, (run (fullTraversalRule W f) d ω n).tgtUsed <
      (run (fullTraversalRule W f) d ω k).tgtUsed := by
  let R := fullTraversalRule W f
  cases P : (run R d ω n).pos with
  | some i => exact full_active_next_target f d ω h d n i P (by omega) hx
  | none =>
    have A := run_succ_full_if_live f d ω n (run_none_of_no_stops h (n+1))
    have Z := run_none_of_no_stops h n
    have N : run R d ω (n+1) = {run R d ω n with
        hist := Obs.started :: (run R d ω n).hist, pos := some 0} := by
      dsimp [R] at P ⊢
      rw [A]; simp [step,P,Z]
    obtain ⟨k,hk,hT⟩ := full_active_next_target f d ω h d (n+1) 0
      (by change (run R d ω (n+1)).pos = _; rw [N]) (by omega)
      (by intro j hj; change ω.2.1 ((run R d ω (n+1)).navUsed+j)=true; rw [N]; exact hx j hj)
    exact ⟨k,by omega,(targets_mono R d ω (by omega : n≤n+1)).trans_lt hT⟩

theorem full_live_combined_ge {W : Type} [MeasurableSpace W] (f : List Bool → Option Bool)
    (d : ℕ) (ω : Omega W) (h : ¬stops (fullTraversalRule W f) d ω) (n : ℕ) :
    n ≤ (run (fullTraversalRule W f) d ω (2*n)).navUsed+
      (run (fullTraversalRule W f) d ω (2*n)).tgtUsed := by
  induction n with
  | zero => omega
  | succ n ih =>
    have H := full_live_two_steps f d ω h (2*n)
    rw [show 2*(n+1)=2*n+2 by omega]
    omega

/-- Any counter starting at zero and increasing by at most one visits
each integer below any reached value. -/
theorem counter_hits (c : ℕ → ℕ) (hz : c 0=0) (hs : ∀ n, c (n+1) ≤ c n+1)
    (k n : ℕ) (hn : k ≤ c n) : ∃ t, c t=k := by
  induction n with
  | zero => exact ⟨0,by omega⟩
  | succ n ih =>
    by_cases hk : k ≤ c n
    · exact ih hk
    · exact ⟨n+1,by have B := hs n; omega⟩

/-- On good navigation tapes a nonhalting full traversal cannot run
forever without consuming arbitrarily many target observations. -/
theorem full_live_unbounded_target {W : Type} [MeasurableSpace W] (f : List Bool → Option Bool)
    (d : ℕ) (ω : Omega W) (h : ¬stops (fullTraversalRule W f) d ω)
    (hg : NavigationGood ω.2.1 d) (m : ℕ) :
    ∃ n, (run (fullTraversalRule W f) d ω n).tgtUsed = m := by
  let R := fullTraversalRule W f
  let c (n : ℕ) := (run R d ω n).tgtUsed
  have B : ∀ n, c (n+1) ≤ c n+1 := fun n => (targets_step_le _ _ _ _ _).2
  by_contra hn
  have hlt : ∀ n, c n < m := fun n =>
    lt_of_not_ge (fun H => hn (counter_hits c rfl B m n H))
  have Bound : ∃ j, ∀ n, c n ≤ c j := by
    have hfin : (Set.range c).Finite :=
      (Set.finite_le_nat m).subset (by rintro _ ⟨n,rfl⟩; exact (hlt n).le)
    obtain ⟨v,hv,hmax⟩ := hfin.exists_maximal ⟨c 0,⟨0,rfl⟩⟩
    obtain ⟨j,rfl⟩ := hv
    exact ⟨j,fun n => le_of_not_gt (fun H => hmax ⟨n,rfl⟩ H.le |>.not_gt H)⟩
  obtain ⟨j,hj⟩ := Bound
  obtain ⟨l,hl,hblock⟩ := hg (run R d ω j).navUsed
  have hnHigh := full_live_combined_ge f d ω h (l+m)
  change l+m ≤ (run R d ω (2*(l+m))).navUsed+c (2*(l+m)) at hnHigh
  have hcHigh := hlt (2*(l+m))
  have hNav : l ≤ (run R d ω (2*(l+m))).navUsed := by omega
  obtain ⟨n,hn⟩ := counter_hits (fun n => (run R d ω n).navUsed) rfl
    (fun n => (navigation_step_le _ _ _ _ _).2) l _ hNav
  let k := max j n
  have K : (run R d ω k).navUsed=l := by
    rcases le_total j n with H | H
    · simpa [k,max_eq_right H] using hn
    · have I := navigation_mono R d ω H
      change (run R d ω n).navUsed ≤ (run R d ω j).navUsed at I
      simp only [k,max_eq_left H]
      omega
  obtain ⟨z,hz,hz'⟩ := full_next_target_of_block f d ω h k
    (by intro i hi; change ω.2.1 ((run R d ω k).navUsed+i)=true; rw [K]; exact hblock i hi)
  have hc : c j ≤ c k := targets_mono R d ω (le_max_left _ _)
  have hcz : c z ≤ c j := hj z
  change c k<c z at hz'
  omega

end PhysReaudit
end

section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace PhysReaudit

def tapeBlocks (k d : ℕ) (y : ℕ → Bool) (j : ℕ) (i : Fin d) : Bool := y (k+j*d+i)

theorem block_index_inj (k d : ℕ) :
    Function.Injective (fun p : ℕ × Fin d => k+p.1*d+(p.2:ℕ)) := by
  rintro ⟨j,i⟩ ⟨j',i'⟩ H
  dsimp only at H
  have cmp (a b : ℕ) (u v : Fin d) (hab : a<b) :
      a*d+(u:ℕ)< b*d+(v:ℕ) := by
    calc
      _ < a*d+d := Nat.add_lt_add_left u.isLt _
      _ = (a+1)*d := by rw [Nat.add_mul,one_mul]
      _ ≤ b*d := Nat.mul_le_mul_right d (by omega)
      _ ≤ _ := Nat.le_add_right _ _
  have E : j=j' := by
    rcases lt_trichotomy j j' with h|h|h
    · have C := cmp j j' i i' h; omega
    · exact h
    · have C := cmp j' j i' i h; omega
  subst j'
  have I : i=i' := Fin.ext (by omega)
  simp [I]

theorem measurable_tapeBlocks (k d : ℕ) : Measurable (tapeBlocks k d) :=
  measurable_pi_iff.mpr (fun j => measurable_pi_iff.mpr (fun i => measurable_pi_apply (k+j*d+i)))

theorem tapeBlocks_map {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) (k d : ℕ) :
    Measure.map (tapeBlocks k d) (iidTape q) =
      Measure.infinitePi (fun _ : ℕ => iidFin q d) := by
  letI : IsProbabilityMeasure (bern q) := bern_probability h
  let idx : ℕ × Fin d → ℕ := fun p => k+p.1*d+p.2
  let g : (ℕ → Bool) → (ℕ × Fin d → Bool) := fun y i => y (idx i)
  let c : (ℕ × Fin d → Bool) ≃ᵐ (ℕ → Fin d → Bool) := MeasurableEquiv.curry ℕ (Fin d) Bool
  change Measure.map (c ∘ g) _ = _
  have M : Measurable g := measurable_pi_iff.mpr (fun i => measurable_pi_apply _)
  rw [←Measure.map_map c.measurable M, iidTape,
    Measure.map_infinitePi_infinitePi_of_inj (block_index_inj k d)]
  convert Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin d) => bern q) using 1
  simp [iidFin,Measure.infinitePi_eq_pi]

/-- At every offset there is almost surely a complete block of identical
bits if that bit has positive mass. Blocks are truly disjoint, not an
independence claim about overlapping windows. -/
theorem ae_has_block {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) (k d : ℕ) (b : Bool)
    (hb : 0 < bern q {b}) :
    ∀ᵐ y ∂iidTape q, ∃ j : ℕ, ∀ i : Fin d, tapeBlocks k d y j i=b := by
  letI : IsProbabilityMeasure (bern q) := bern_probability h
  haveI : IsProbabilityMeasure (iidFin q d) := iidFin_probability h d
  let P := Measure.infinitePi (fun _ : ℕ => iidFin q d)
  let A : Set (Fin d → Bool) := {fun _ => b}
  have ma : MeasurableSet A := measurableSet_singleton _
  have mA : iidFin q d A = (bern q {b})^d := by
    simp [A,iidFin,Measure.pi_singleton]
  have hA : 0 < iidFin q d A := mA ▸ pos_iff_ne_zero.mpr (ENNReal.pow_ne_zero (ne_of_gt hb) _)
  have hA1 : iidFin q d A ≤ 1 := prob_le_one
  have hB : iidFin q d Aᶜ < 1 := by
    rw [measure_compl ma (measure_ne_top (iidFin q d) A), measure_univ]
    exact ENNReal.sub_lt_self (by norm_num) (by norm_num) (ne_of_gt hA)
  let E : Set (ℕ → Fin d → Bool) := {z | ∀ j, z j ∉ A}
  have mE : MeasurableSet E := by
    change MeasurableSet {z : ℕ → Fin d → Bool | ∀ j : ℕ, z j ∈ Aᶜ}
    rw [show {z : ℕ → Fin d → Bool | ∀ j : ℕ, z j ∈ Aᶜ} =
      ⋂ j : ℕ, (fun z : ℕ → Fin d → Bool => z j) ⁻¹' Aᶜ by ext; simp]
    exact MeasurableSet.iInter (fun j => (measurable_pi_apply j) ma.compl)
  have bd (n : ℕ) : P E ≤ (iidFin q d Aᶜ)^n := by
    have H : E ⊆ (↑(Finset.range n) : Set ℕ).pi (fun _ => Aᶜ) := by
      exact fun _ hx _ _ => hx _
    refine (measure_mono H).trans_eq ?_
    unfold P
    rw [Measure.infinitePi_pi (fun _ : ℕ => iidFin q d) (fun _ _ => ma.compl)]
    simp
  have z : P E = 0 := by
    apply le_antisymm _ (zero_le)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hB) bd
  rw [ae_iff]
  have S : {y : ℕ → Bool | ¬ (∃ j : ℕ, ∀ i : Fin d, tapeBlocks k d y j i=b)} =
      tapeBlocks k d ⁻¹' E := by
    ext y
    simp [E,A,funext_iff]
  rw [S,←Measure.map_apply (measurable_tapeBlocks _ _) mE,tapeBlocks_map h]
  exact z

theorem ae_arbitrarily_late_block {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) (d : ℕ) (b : Bool)
    (hb : 0 < bern q {b}) :
    ∀ᵐ y ∂iidTape q, ∀ k : ℕ, ∃ l ≥ k, ∀ i < d, y (l+i)=b := by
  have H : ∀ᵐ y ∂iidTape q, ∀ k : ℕ, ∃ j : ℕ, ∀ i : Fin d, tapeBlocks k d y j i=b :=
    ae_all_iff.mpr (fun k => ae_has_block h k d b hb)
  filter_upwards [H] with y Hy k
  obtain ⟨j,hj⟩ := Hy k
  exact ⟨k+j*d,Nat.le_add_right _ _,fun i hi => hj ⟨i,hi⟩⟩

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal
namespace PhysReaudit

private def actionCode : Action → ℕ
  | .setup => 0
  | .attempt => 1
  | .accept => 2
  | .stop => 3

private def obsCode : Obs → ℕ
  | .started => 0
  | .nav false => 1
  | .nav true => 2
  | .target false => 3
  | .target true => 4

instance : Countable Action :=
  Function.Injective.countable (f := actionCode) (by intro a b; cases a <;> cases b <;> simp [actionCode])
instance : Countable Obs :=
  Function.Injective.countable (f := obsCode) (by
    intro a b
    cases a <;> cases b <;> simp only [obsCode] <;>
      (repeat' first | (split <;> try simp_all) | (simp_all only [Obs.nav.injEq,Obs.target.injEq])) <;> simp)

instance : MeasurableSingletonClass Action := ⟨fun _ => trivial⟩
instance : MeasurableSpace Cfg := ⊤
instance : DiscreteMeasurableSpace Cfg := ⟨fun _ => trivial⟩

private def cfgCode (c : Cfg) : List Obs × Option ℕ × ℕ × ℕ × Option Bool :=
  (c.hist,c.pos,c.navUsed,c.tgtUsed,c.halted)

instance : Countable Cfg :=
  Function.Injective.countable (f := cfgCode) (by
    intro a b; cases a; cases b; simp [cfgCode])

theorem measurable_step_tapes (d : ℕ) (a : Action) (c : Cfg) :
    Measurable (fun z : (ℕ → Bool) × (ℕ → Bool) => step d z.1 z.2 a c) := by
  cases hH : c.halted with
  | some _ => simp [step,hH,measurable_const]
  | none =>
    cases a <;> simp [step,hH,measurable_const]
    cases hP : c.pos with
    | none => exact measurable_const
    | some i =>
      by_cases hi : i<d
      · simp only [hi,if_true]
        have M : Measurable (fun z : (ℕ → Bool) × (ℕ → Bool) => z.1 c.navUsed) :=
          (measurable_pi_apply c.navUsed).comp measurable_fst
        exact ((Measurable.of_discrete : Measurable (fun b : Bool =>
          Cfg.mk (Obs.nav b :: c.hist) (if b then some (i+1) else none)
            (c.navUsed+1) c.tgtUsed none)).comp M)
      · simp only [hi,if_false]
        have M : Measurable (fun z : (ℕ → Bool) × (ℕ → Bool) => z.2 c.tgtUsed) :=
          (measurable_pi_apply c.tgtUsed).comp measurable_snd
        exact ((Measurable.of_discrete : Measurable (fun b : Bool =>
          Cfg.mk (Obs.target b :: c.hist) none c.navUsed (c.tgtUsed+1) none)).comp M)

theorem measurable_run {W : Type} [MeasurableSpace W] (R : Rule W) (d n : ℕ) :
    Measurable (fun ω : Omega W => run R d ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let F (z : W × Cfg) := R.decide z.1 z.2.hist
    have FM : Measurable F := measurable_from_prod_countable_left (fun c => R.measurable_decide c.hist)
    let G (z : ((ℕ → Bool) × (ℕ → Bool)) × (Action × Cfg)) :=
      step d z.1.1 z.1.2 z.2.1 z.2.2
    have GM : Measurable G :=
      measurable_from_prod_countable_left (fun ac => measurable_step_tapes d ac.1 ac.2)
    exact GM.comp (measurable_snd.prodMk ((FM.comp (measurable_fst.prodMk ih)).prodMk ih))

theorem measurableSet_accepts {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ) :
    MeasurableSet {ω : Omega W | accepts R d ω} := by
  rw [show {ω : Omega W | accepts R d ω} =
    ⋃ n : ℕ, (fun ω => run R d ω n) ⁻¹' {c | c.halted=some true} by ext; simp [accepts]]
  exact MeasurableSet.iUnion (fun n => (measurable_run R d n) (by trivial))

theorem measurableSet_haltsWith {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ) (b : Bool) :
    MeasurableSet {ω : Omega W | ∃ n, (run R d ω n).halted = some b} := by
  rw [show {ω : Omega W | ∃ n, (run R d ω n).halted = some b} =
    ⋃ n : ℕ, (fun ω => run R d ω n) ⁻¹' {c | c.halted=some b} by ext; simp]
  exact MeasurableSet.iUnion (fun n => (measurable_run R d n) (by trivial))

theorem measurableSet_stops {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ) :
    MeasurableSet {ω : Omega W | stops R d ω} := by
  rw [show {ω : Omega W | stops R d ω} =
    ⋃ n : ℕ, (fun ω => run R d ω n) ⁻¹' {c | c.halted≠none} by ext; simp [stops]]
  exact MeasurableSet.iUnion (fun n => (measurable_run R d n) (by trivial))

theorem measurable_costENNReal {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ) :
    Measurable (fun ω : Omega W => (cost R d ω : ENNReal)) := by
  simp only [cost, ENat.toENNReal_iSup, ENat.toENNReal_coe]
  exact Measurable.iSup fun n => (Measurable.of_discrete : Measurable (fun c : Cfg =>
    (c.hist.length:ENNReal))).comp (measurable_run R d n)

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace PhysReaudit

theorem sprtS_add (p t : ℝ) (y : ℕ → Bool) (k n : ℕ) :
    sprtS p t y (k+n) = sprtS p t y k +
      ∑ i ∈ Finset.range n, sprtIncr p t (y (k+i)) := by
  simp [sprtS,Finset.sum_range_add]

theorem sprtS_same_block (p t : ℝ) (y : ℕ → Bool) (k n : ℕ) (b : Bool)
    (H : ∀ i<n, y (k+i)=b) :
    sprtS p t y (k+n) = sprtS p t y k + (n:ℝ)*sprtIncr p t b := by
  rw [sprtS_add]
  congr 1
  trans ∑ _ ∈ Finset.range n, sprtIncr p t b
  · exact Finset.sum_congr rfl fun i hi => by rw [H i (Finset.mem_range.mp hi)]
  · simp [nsmul_eq_mul]

theorem sprtIncr_false_pos {p t : ℝ} (hpt : p<t) (ht : t<1) : 0 < sprtIncr p t false := by
  simp only [sprtIncr,Bool.false_eq_true,if_false,zPlus]
  exact Real.log_pos ((lt_div_iff₀ (by linarith : 0<1-t)).mpr (by linarith))

theorem sprtIncr_true_neg {p t : ℝ} (hp : 0 < p) (hpt : p<t) :
    sprtIncr p t true < 0 := by
  simp only [sprtIncr,if_true,zMinus]
  exact Real.log_neg (div_pos hp (hp.trans hpt))
    ((div_lt_iff₀ (hp.trans hpt)).mpr (by simpa using hpt))

def Crossed (p t δ : ℝ) (y : ℕ → Bool) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (Real.log (1/δ) ≤ sprtS p t y n ∨ sprtS p t y n ≤ -Real.log (1/δ))

theorem ae_sprt_crossed {q p t δ : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hp : 0 < p)
    (hpt : p<t) (ht : t<1) (hδ : 0<δ) (hδ1 : δ<1) :
    ∀ᵐ y ∂iidTape q, Crossed p t δ y := by
  let A := Real.log (1/δ)
  have Ap : 0 < A := Real.log_pos ((lt_div_iff₀ hδ).mpr (by simpa using hδ1))
  have interior {y : ℕ → Bool} (h : ¬ Crossed p t δ y) (k : ℕ) :
      -A < sprtS p t y k ∧ sprtS p t y k < A := by
    cases k with
    | zero => simpa [sprtS] using And.intro (neg_lt_zero.mpr Ap) Ap
    | succ k =>
      constructor
      · apply lt_of_not_ge
        intro F
        exact h ⟨k+1,by omega,Or.inr F⟩
      · apply lt_of_not_ge
        intro F
        exact h ⟨k+1,by omega,Or.inl F⟩
  by_cases hq1 : q=1
  · have hb : 0 < bern q {true} := by rw [bern_true_mass]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hz : 0 < -sprtIncr p t true := neg_pos.mpr (sprtIncr_true_neg hp hpt)
    let B := -sprtIncr p t true
    obtain ⟨m,hm⟩ := exists_nat_gt (2*A/B)
    have hm' : 2*A < (m:ℝ)*B := (div_lt_iff₀ hz).mp hm
    have mp : 0 < m := by
      by_contra hn
      have E : m=0 := by omega
      simp only [E,Nat.cast_zero,zero_mul] at hm'
      linarith
    filter_upwards [ae_arbitrarily_late_block hq m true hb] with y H
    by_contra hc
    obtain ⟨k,_,hk⟩ := H 0
    have J := sprtS_same_block p t y k m true hk
    have Hk := interior hc k
    have Hm := interior hc (k+m)
    change 2*A < (m:ℝ)*(-sprtIncr p t true) at hm'
    linarith only [J,Hk.2,Hm.1,hm']
  · have hq' := lt_of_le_of_ne hq.2 hq1
    have hb : 0 < bern q {false} := by
      rw [bern_false_mass]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hq')
    have hz := sprtIncr_false_pos hpt ht
    obtain ⟨m,hm⟩ := exists_nat_gt (2*A/sprtIncr p t false)
    have hm' : 2*A < (m:ℝ)*sprtIncr p t false := (div_lt_iff₀ hz).mp hm
    filter_upwards [ae_arbitrarily_late_block hq m false hb] with y H
    by_contra hc
    obtain ⟨k,_,hk⟩ := H 0
    have J := sprtS_same_block p t y k m false hk
    have Hk := interior hc k
    have Hm := interior hc (k+m)
    linarith only [J,Hk.1,Hm.2,hm']

theorem lawQ_navEvent {W : Type} [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν]
    {a q : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (A : Set (ℕ → Bool)) :
    lawQ ν a q {ω | ω.2.1 ∈ A} = iidTape a A := by
  letI : IsProbabilityMeasure (iidTape a) := iidTape_probability ha
  letI : IsProbabilityMeasure (iidTape q) := iidTape_probability hq
  have E : {ω : Omega W | ω.2.1 ∈ A} = univ ×ˢ (A ×ˢ univ) := by ext ω; simp
  rw [E]
  change (ν.prod ((iidTape a).prod (iidTape q))) (univ ×ˢ (A ×ˢ univ)) = _
  rw [Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,one_mul,mul_one]

theorem full_run_continue {W : Type} [MeasurableSpace W] (f : List Bool → Option Bool)
    (d : ℕ) (ω : Omega W) (h : ¬stops (fullTraversalRule W f) d ω) (n : ℕ) :
    f (targets (run (fullTraversalRule W f) d ω n).hist) = none := by
  let c := run (fullTraversalRule W f) d ω n
  have H := run_none_of_no_stops h (n+1)
  have N := run_none_of_no_stops h n
  change c.halted = none at N
  change (step d ω.2.1 ω.2.2 ((fullTraversalRule W f).decide ω.1 c.hist) c).halted=none at H
  cases E : f (targets c.hist) with
  | none => rfl
  | some b => cases b <;> simp [step,fullTraversalRule,E,N] at H

theorem sprt_stops_of_crossed {W : Type} [MeasurableSpace W] (d : ℕ) (ω : Omega W)
    (p t δ : ℝ) (hnav : NavigationGood ω.2.1 d) (hc : Crossed p t δ ω.2.2) :
    stops (sprtRule W p t δ) d ω := by
  by_contra hn
  obtain ⟨k,hk,hcross⟩ := hc
  let f := sprtStop p t δ
  obtain ⟨n,hN⟩ := full_live_unbounded_target f d ω hn hnav k
  let c := run (fullTraversalRule W f) d ω n
  have H := full_run_continue f d ω hn n
  have T := targetHistory_run (fullTraversalRule W f) d ω n
  change c.tgtUsed=k at hN
  change f (targets c.hist)=none at H
  obtain ⟨L,S⟩ := T
  have L' : targets c.hist ≠ [] := by
    intro E
    change (targets c.hist).length=c.tgtUsed at L
    rw [E,hN] at L
    simp at L
    omega
  have S' : ((targets c.hist).map (sprtIncr p t)).sum = sprtS p t ω.2.2 k := by
    have F := S (sprtIncr p t)
    change ((targets c.hist).map _).sum = ∑ i ∈ Finset.range c.tgtUsed, _ at F
    rwa [hN] at F
  unfold f sprtStop at H
  rw [if_neg L',S'] at H
  rcases hcross with X | X
  · rw [if_pos X] at H; contradiction
  · by_cases X' : Real.log (1/δ) ≤ sprtS p t ω.2.2 k
    · rw [if_pos X'] at H; contradiction
    · rw [if_neg X',if_pos X] at H; contradiction

theorem sprtRule_terminates_exact {W : Type} [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν]
    {a q p t δ : ℝ} (d : ℕ) (ha : 0<a) (ha1 : a≤1) (hq : q ∈ Icc (0:ℝ) 1)
    (hp : 0<p) (hpt : p<t) (ht : t<1) (hδ : 0<δ) (hδ1 : δ<1) :
    ∀ᵐ ω ∂lawQ ν a q, stops (sprtRule W p t δ) d ω := by
  have haI : a ∈ Icc (0:ℝ) 1 := ⟨ha.le,ha1⟩
  have hb : 0 < bern a {true} := by rw [bern_true_mass]; exact ENNReal.ofReal_pos.mpr ha
  have N : ∀ᵐ ω ∂lawQ ν a q, NavigationGood ω.2.1 d := by
    rw [ae_iff]
    change lawQ ν a q {ω | ω.2.1 ∈ {x | ¬ NavigationGood x d}} = 0
    rw [lawQ_navEvent ν haI hq]
    simpa only [ae_iff,NavigationGood] using ae_arbitrarily_late_block haI d true hb
  have C : ∀ᵐ ω ∂lawQ ν a q, Crossed p t δ ω.2.2 := by
    rw [ae_iff]
    change lawQ ν a q {ω | ω.2.2 ∈ {y | ¬ Crossed p t δ y}} = 0
    rw [lawQ_targetEvent ν haI hq]
    simpa only [ae_iff] using ae_sprt_crossed hq hp hpt ht hδ hδ1
  filter_upwards [N,C] with ω hn hc
  exact sprt_stops_of_crossed d ω p t δ hn hc

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal
namespace PhysReaudit

theorem lawQ_probability_exact {W : Type} [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν]
    {a q : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    IsProbabilityMeasure (lawQ ν a q) := by
  letI : IsProbabilityMeasure (iidTape a) := iidTape_probability ha
  letI : IsProbabilityMeasure (iidTape q) := iidTape_probability hq
  change IsProbabilityMeasure (ν.prod ((iidTape a).prod (iidTape q)))
  infer_instance

/-- Under the exact tape law the named SPRT accepts every good
parameter with at least the required probability. -/
theorem sprtRule_complete_exact {W : Type} [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν]
    {a b κ ε δ : ℝ} {d : ℕ} (ha : 0 < a) (ha1 : a ≤ 1) (hκ : 0 < κ)
    (hε : 0 < ε) (hεb : ε<b) (hb : b<κ*a^d) (hδ : 0 < δ) (hδ1 : δ<1) :
    IsComplete (sprtRule W (q0 a d b κ ε) (tThr a d b κ) δ) ν a d b κ ε δ := by
  intro q hq hgood
  obtain ⟨hp,hpt,ht⟩ := threshold_chain (d := d) ha hκ hε hεb hb
  have Hq := margin_below ha hκ hgood
  let p := q0 a d b κ ε
  let t := tThr a d b κ
  let R := sprtRule W p t δ
  let P := lawQ ν a q
  let G : Set (Omega W) := {ω | accepts R d ω}
  let E : Set (ℕ → Bool) := {y | ∃ k : ℕ, sprtS p t y k ≤ -Real.log (1/δ)}
  letI : IsProbabilityMeasure P := lawQ_probability_exact ν ⟨ha.le,ha1⟩ hq
  have HH := sprtRule_terminates_exact ν d ha ha1 hq hp hpt ht hδ hδ1
  have M : P Gᶜ ≤ P {ω | ω.2.2 ∈ E} := by
    apply measure_mono_ae
    filter_upwards [HH] with ω Hω Hno
    obtain ⟨n,hn⟩ := Hω
    cases C : (run R d ω n).halted with
    | none => exact (hn C).elim
    | some v =>
      cases v with
      | true => exact (Hno ⟨n,C⟩).elim
      | false =>
        obtain ⟨k,_,H⟩ := sprt_run_halt_crossing d ω p t δ n false C
        exact ⟨k,H⟩
  have B : P Gᶜ ≤ ENNReal.ofReal δ := M.trans (by
    change lawQ ν a q {ω | ω.2.2 ∈ E} ≤ _
    rw [lawQ_targetEvent ν ⟨ha.le,ha1⟩ hq]
    exact lowerTape_error hp hpt ht hq.1 Hq hδ)
  have S : P G + P Gᶜ = 1 := (measure_add_measure_compl
    (measurableSet_accepts R d)).trans measure_univ
  have Z : 1 ≤ P G+ENNReal.ofReal δ := S.ge.trans (add_le_add_right B _)
  rw [ENNReal.ofReal_sub 1 hδ.le,ENNReal.ofReal_one]
  exact tsub_le_iff_right.mpr Z

end PhysReaudit
end

section

open MeasureTheory
open scoped BigOperators
namespace PhysReaudit

noncomputable def geom (a : ℝ) (r : ℕ) : ℝ := ∑ j ∈ Finset.range r, a ^ j

noncomputable def incrementCost (a : ℝ) (d : ℕ) : ℝ :=
  1+(1-a)*(mu a d-1)

noncomputable def activeCost (a : ℝ) (d r : ℕ) : ℝ :=
  1+incrementCost a d * geom a r

noncomputable def remainingCost (a : ℝ) (d : ℕ) (p : Option ℕ) : ℝ :=
  match p with
  | none => mu a d
  | some i => activeCost a d (d-i)

theorem geom_range_succ (a : ℝ) (n : ℕ) : geom a (n+1)=1+a*geom a n := by
  rw [geom,Finset.sum_range_succ']
  simp [geom,pow_succ',Finset.mul_sum,add_comm]

theorem geom_identity (a : ℝ) (n : ℕ) : (1-a)*geom a n = 1-a^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom_range_succ,pow_succ']
    calc
      _ = (1-a)+a*((1-a)*geom a n) := by ring
      _ = _ := by rw [ih]; ring

theorem mu_times_reach {a : ℝ} (ha : 0<a) (d : ℕ) :
    mu a d*a^d=1+geom a (d+1) := by
  unfold mu geom
  exact div_mul_cancel₀ _ (ne_of_gt (pow_pos ha _))

theorem mu_ge_one {a : ℝ} (ha : 0<a) (ha1 : a≤1) (d : ℕ) : 1 ≤ mu a d := by
  have P : 0 < a^d := pow_pos ha d
  have H := mu_times_reach ha d
  have G : 0 ≤ geom a (d+1) := Finset.sum_nonneg fun i _ => pow_nonneg ha.le i
  have Q : a^d ≤ 1 := pow_le_one₀ ha.le ha1
  apply (mul_le_mul_iff_left₀ P).mp
  rw [one_mul,H]
  linarith

theorem activeCost_mono {a : ℝ} (ha : 0<a) (ha1 : a≤1) (d : ℕ) :
    Monotone (activeCost a d) := by
  apply monotone_nat_of_le_succ
  intro n
  have H : 0 ≤ incrementCost a d := by
    exact add_nonneg one_pos.le (mul_nonneg (sub_nonneg.mpr ha1)
      (sub_nonneg.mpr (mu_ge_one ha ha1 d)))
  have G : geom a n ≤ geom a (n+1) := by
    rw [geom,geom,Finset.sum_range_succ]; linarith [pow_nonneg ha.le n]
  exact add_le_add_right (mul_le_mul_of_nonneg_left G H) _

theorem activeCost_root {a : ℝ} (ha : 0<a) (d : ℕ) : activeCost a d d = mu a d-1 := by
  have F := geom_identity a d
  have H := mu_times_reach ha d
  have K : geom a (d+1)=geom a d+a^d := by simp [geom,Finset.sum_range_succ]
  calc
    activeCost a d d = 1+geom a d+(mu a d-1)*((1-a)*geom a d) := by
      unfold activeCost incrementCost; ring
    _ = _ := by rw [K] at H; rw [F]; nlinarith only [H]

theorem activeCost_zero (a : ℝ) (d : ℕ) : activeCost a d 0 = 1 := by
  simp [activeCost,geom]

theorem remainingCost_bounds {a : ℝ} (ha : 0<a) (ha1 : a≤1) (d : ℕ) (o : Option ℕ) :
    1 ≤ remainingCost a d o ∧ remainingCost a d o ≤ mu a d := by
  cases o with
  | none => exact ⟨mu_ge_one ha ha1 d,le_rfl⟩
  | some i =>
    have M := activeCost_mono ha ha1 d
    constructor
    · simpa [activeCost_zero,remainingCost] using M (Nat.zero_le (d-i))
    · have h := M (Nat.sub_le d i)
      rw [activeCost_root ha] at h
      exact h.trans (by linarith)

theorem activeCost_rec (a : ℝ) (d r : ℕ) :
    activeCost a d (r+1) = 1+a*activeCost a d r+(1-a)*mu a d := by
  simp only [activeCost,geom_range_succ,incrementCost]
  ring

theorem remaining_navigation {a : ℝ} {d i : ℕ} (hi : i<d) :
    remainingCost a d (some i) =
      1+a*remainingCost a d (some (i+1))+(1-a)*remainingCost a d none := by
  simp only [remainingCost]
  rw [show d-i=(d-(i+1))+1 by omega,activeCost_rec]

theorem remaining_target {a : ℝ} {d i : ℕ} (hi : d ≤ i) :
    remainingCost a d (some i) = 1 := by
  simp [remainingCost,Nat.sub_eq_zero_of_le hi,activeCost_zero]

theorem remaining_root {a : ℝ} (ha : 0<a) (d : ℕ) :
    1+remainingCost a d (some 0)=remainingCost a d none := by
  simp [remainingCost,activeCost_root ha]

theorem remaining_setup_ge {a : ℝ} (ha : 0<a) (ha1 : a≤1) (d : ℕ) (o : Option ℕ) :
    remainingCost a d o ≤ 1+remainingCost a d (some 0) := by
  rw [remaining_root ha]
  exact (remainingCost_bounds ha ha1 d o).2

/-- Expected one-step compensated cost given the current state and
the action. The exact conditional-law bridge is separate. -/
noncomputable def compensatedOneStep (a q : ℝ) (d : ℕ) (c : Cfg) (s : Action) : ℝ :=
  let rem := remainingCost a d
  let change (z : Cfg) :=
    ((z.hist.length:ℝ)-(c.hist.length:ℝ))-
      mu a d*((z.tgtUsed:ℝ)-(c.tgtUsed:ℝ))+rem z.pos-rem c.pos
  let evaluate (x y : Bool) := change (step d (fun _ => x) (fun _ => y) s c)
  a*(q*evaluate true true+(1-q)*evaluate true false)+
    (1-a)*(q*evaluate false true+(1-q)*evaluate false false)

theorem compensatedOneStep_cases {a : ℝ} (ha : 0<a) (q : ℝ) (d : ℕ) (c : Cfg) (s : Action) :
    compensatedOneStep a q d c s =
      match c.halted,s with
      | none,.setup => mu a d-remainingCost a d c.pos
      | _,_ => 0 := by
  cases H : c.halted with
  | some b => simp [compensatedOneStep,step,H]
  | none =>
    cases s with
    | accept => simp [compensatedOneStep,step,H]
    | stop => simp [compensatedOneStep,step,H]
    | setup =>
      have A := remaining_root ha d
      simp only [remainingCost,Nat.sub_zero] at A
      simp [compensatedOneStep,step,H,Nat.cast_succ,remainingCost]
      linear_combination A
    | attempt =>
      cases E : c.pos with
      | none =>
        have A := remaining_root ha d
        simp only [remainingCost,Nat.sub_zero] at A
        simp [compensatedOneStep,step,H,E,Nat.cast_succ,remainingCost]
        linear_combination A
      | some i =>
        by_cases I : i<d
        · have A := remaining_navigation (a := a) I
          simp [compensatedOneStep,step,H,E,I,Nat.cast_succ]
          linear_combination -A
        · have A := remaining_target (a := a) (not_lt.mp I)
          simp [compensatedOneStep,step,H,E,I,Nat.cast_succ,remainingCost] at A ⊢
          linear_combination -A

theorem compensatedOneStep_nonnegative {a : ℝ} (ha : 0<a) (ha1 : a≤1)
    (q : ℝ) (d : ℕ) (c : Cfg) (s : Action) :
    0 ≤ compensatedOneStep a q d c s := by
  rw [compensatedOneStep_cases ha]
  cases c.halted <;> cases s <;> simp
  exact (remainingCost_bounds ha ha1 d c.pos).2

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal
namespace PhysReaudit

theorem step_eq_of_consumed (d : ℕ) (x y x' y' : ℕ → Bool) (a : Action) (c : Cfg)
    (hx : ∀ i < (step d x y a c).navUsed, x i=x' i)
    (hy : ∀ i < (step d x y a c).tgtUsed, y i=y' i) :
    step d x y a c = step d x' y' a c := by
  cases H : c.halted with
  | some z => simp [step,H]
  | none =>
    cases a <;> simp only [step,H]
    all_goals try rfl
    cases P : c.pos with
    | none => simp [P]
    | some i =>
      by_cases I : i<d
      · simp only [step,H,P,I,if_true] at hx ⊢
        rw [hx c.navUsed (Nat.lt_succ_self _)]
      · simp only [step,H,P,I,if_false] at hy ⊢
        rw [hy c.tgtUsed (Nat.lt_succ_self _)]

/-- A run depends only on the entries it actually consumes, even when
the index of the next unused entry is random. -/
theorem run_eq_of_consumed {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ)
    (w : W) (x y x' y' : ℕ → Bool) (n : ℕ)
    (hx : ∀ i < (run R d (w,x,y) n).navUsed, x i=x' i)
    (hy : ∀ i < (run R d (w,x,y) n).tgtUsed, y i=y' i) :
    run R d (w,x,y) n = run R d (w,x',y') n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have H := ih
      (fun i hi => hx i (hi.trans_le (navigation_mono R d (w,x,y) (Nat.le_succ n))))
      (fun i hi => hy i (hi.trans_le (targets_mono R d (w,x,y) (Nat.le_succ n))))
    simp only [run]
    rw [←H]
    exact step_eq_of_consumed _ _ _ _ _ _ _ hx hy

def extendTape (n : ℕ) (x : Fin n → Bool) (i : ℕ) : Bool :=
  if hi : i<n then x ⟨i,hi⟩ else false

theorem measurable_extendTape (n : ℕ) : Measurable (extendTape n) :=
  Measurable.of_discrete

theorem extendTape_front (x : ℕ → Bool) {n i : ℕ} (hi : i<n) :
    extendTape n (tapeFront n x) i = x i := by
  simp [extendTape,tapeFront,hi]

theorem state_eq_iff_truncated {W : Type} [MeasurableSpace W] (R : Rule W) (d n : ℕ)
    (w : W) (x y : ℕ → Bool) (c : Cfg) :
    run R d (w,x,y) n=c ↔
      run R d (w,extendTape c.navUsed (tapeFront c.navUsed x),
        extendTape c.tgtUsed (tapeFront c.tgtUsed y)) n=c := by
  constructor <;> intro H
  · rw [←H]
    apply (run_eq_of_consumed R d w x y _ _ n ?_ ?_).symm
    · exact fun i hi => (extendTape_front x hi).symm
    · exact fun i hi => (extendTape_front y hi).symm
  · let x' := extendTape c.navUsed (tapeFront c.navUsed x)
    let y' := extendTape c.tgtUsed (tapeFront c.tgtUsed y)
    change run R d (w,x',y') n=c at H
    exact (run_eq_of_consumed R d w x' y' x y n
      (fun i hi => extendTape_front x (H ▸ hi))
      (fun i hi => extendTape_front y (H ▸ hi))).symm.trans H

theorem iidFin_split_last {q : ℝ} (h : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    MeasurePreserving (fun f : Fin (n+1) → Bool => (f (Fin.last n), fun j : Fin n => f j.castSucc))
      (iidFin q (n+1)) ((bern q).prod (iidFin q n)) := by
  letI : IsProbabilityMeasure (bern q) := bern_probability h
  have H := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => Bool)
    (fun _ => bern q) (Fin.last n)
  have E : (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Bool) (Fin.last n))) =
      (fun f : Fin (n+1) → Bool => (f (Fin.last n), fun j : Fin n => f j.castSucc)) := by
    funext x
    simp [MeasurableEquiv.piFinSuccAbove] <;> rfl
  rwa [E] at H

def nextAndFront (n : ℕ) (y : ℕ → Bool) : Bool × (Fin n → Bool) :=
  (y n,tapeFront n y)

theorem measurable_nextAndFront (n : ℕ) : Measurable (nextAndFront n) :=
  (measurable_pi_apply n).prodMk (measurable_pi_iff.mpr (fun k => measurable_pi_apply (k:ℕ)))

theorem iidTape_map_nextFront {q : ℝ} (h : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Measure.map (nextAndFront n) (iidTape q) = (bern q).prod (iidFin q n) := by
  let f (z : Fin (n+1) → Bool) := (z (Fin.last n),fun i : Fin n => z i.castSucc)
  have M : Measurable f := (iidFin_split_last h n).measurable
  have N : Measurable (tapeFront (n+1)) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (i:ℕ))
  change Measure.map (f ∘ tapeFront (n+1)) _ = _
  rw [←Measure.map_map M N,iidTape_map_front h,(iidFin_split_last h n).map_eq]

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal
namespace PhysReaudit

theorem prodMap_measurePreserving {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {μ : Measure A} {ν : Measure C}
    [SFinite μ] [SFinite ν] {μ' : Measure B} {ν' : Measure D}
    {f : A → B} {g : C → D} (hf : MeasurePreserving f μ μ') (hg : MeasurePreserving g ν ν') :
    MeasurePreserving (Prod.map f g) (μ.prod ν) (μ'.prod ν') :=
  ⟨hf.measurable.prodMap hg.measurable,
    by rw [←hf.map_eq,←hg.map_eq,Measure.map_prod_map _ _ hf.measurable hg.measurable]⟩

def shuffleFinite {A B C D : Type} (z : (A × B) × (C × D)) : (B × D) × (A × C) :=
  ((z.1.2,z.2.2),(z.1.1,z.2.1))

theorem shuffle_product_finite {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    [Countable A] [Countable B] [Countable C] [Countable D]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    [MeasurableSingletonClass C] [MeasurableSingletonClass D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (σ : Measure D) :
    MeasurePreserving shuffleFinite ((μ.prod ν).prod (ρ.prod σ))
      ((ν.prod σ).prod (μ.prod ρ)) := by
  have H : Measurable (@shuffleFinite A B C D) := Measurable.of_discrete
  refine ⟨H,Measure.ext_of_singleton ?_⟩
  rintro ⟨⟨b,d⟩,⟨a,c⟩⟩
  rw [Measure.map_apply H (measurableSet_singleton _)]
  have E : shuffleFinite ⁻¹' ({((b,d),(a,c))} : Set ((B × D) × (A × C))) =
      {((a,b),(c,d))} := by
    ext x; rcases x with ⟨⟨a',b'⟩,⟨c',d'⟩⟩
    simp [shuffleFinite,and_assoc,and_comm,and_left_comm]
  rw [E]
  simp only [←Set.singleton_prod_singleton,Measure.prod_prod]
  ac_rfl

abbrev ReadHistory (W : Type) (m n : ℕ) := W × ((Fin m → Bool) × (Fin n → Bool))

def splitAudit (W : Type) (m n : ℕ) (ω : Omega W) : ReadHistory W m n × (Bool × Bool) :=
  ((ω.1,tapeFront m ω.2.1,tapeFront n ω.2.2),(ω.2.1 m,ω.2.2 n))

theorem splitAudit_preserving {W : Type} [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν]
    {a q : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (m n : ℕ) :
    MeasurePreserving (splitAudit W m n) (lawQ ν a q)
      ((ν.prod ((iidFin a m).prod (iidFin q n))).prod ((bern a).prod (bern q))) := by
  letI : IsProbabilityMeasure (iidTape a) := iidTape_probability ha
  letI : IsProbabilityMeasure (iidTape q) := iidTape_probability hq
  letI : IsProbabilityMeasure (bern a) := bern_probability ha
  letI : IsProbabilityMeasure (bern q) := bern_probability hq
  letI : IsProbabilityMeasure (iidFin a m) := iidFin_probability ha m
  letI : IsProbabilityMeasure (iidFin q n) := iidFin_probability hq n
  letI Id : MeasurePreserving (@id W) ν ν := MeasurePreserving.id ν
  have F : MeasurePreserving (nextAndFront m) (iidTape a) ((bern a).prod (iidFin a m)) :=
    ⟨measurable_nextAndFront _,iidTape_map_nextFront ha _⟩
  have G : MeasurePreserving (nextAndFront n) (iidTape q) ((bern q).prod (iidFin q n)) :=
    ⟨measurable_nextAndFront _,iidTape_map_nextFront hq _⟩
  have M := prodMap_measurePreserving Id (prodMap_measurePreserving F G)
  have S := prodMap_measurePreserving Id
    (shuffle_product_finite (bern a) (iidFin a m) (bern q) (iidFin q n))
  have A := (measurePreserving_prodAssoc ν ((iidFin a m).prod (iidFin q n))
    ((bern a).prod (bern q))).symm
  exact A.comp (S.comp M)

theorem measurable_state_action_set {W : Type} [MeasurableSpace W] (R : Rule W) (d n : ℕ)
    (c : Cfg) (s : Action) :
    MeasurableSet {w : ReadHistory W c.navUsed c.tgtUsed |
      run R d (w.1,extendTape c.navUsed w.2.1,extendTape c.tgtUsed w.2.2) n=c ∧
        R.decide w.1 c.hist=s} := by
  letI : MeasurableSpace Cfg := ⊤
  let F : ReadHistory W c.navUsed c.tgtUsed → Omega W := fun w =>
    (w.1,extendTape c.navUsed w.2.1,extendTape c.tgtUsed w.2.2)
  have FM : Measurable F := measurable_fst.prodMk
    (((measurable_extendTape _).comp measurable_snd.fst).prodMk
      ((measurable_extendTape _).comp measurable_snd.snd))
  have S : MeasurableSet {w : ReadHistory W c.navUsed c.tgtUsed | R.decide w.1 c.hist=s} :=
    ((R.measurable_decide c.hist).comp measurable_fst) (by trivial : MeasurableSet {s})
  exact (((measurable_run R d n).comp FM) (by trivial : MeasurableSet {c})).inter S

/-- At each exact state and action, the first unused entries of both
tapes retain their original probabilities, even though their indices
are determined by the consumed observations. -/
theorem state_action_fresh_bits {W : Type} [MeasurableSpace W] (R : Rule W)
    (ν : Measure W) [IsProbabilityMeasure ν] {a q : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (d n : ℕ) (c : Cfg) (s : Action) (u v : Bool) :
    lawQ ν a q {ω | run R d ω n=c ∧ R.decide ω.1 c.hist=s ∧
      ω.2.1 c.navUsed=u ∧ ω.2.2 c.tgtUsed=v} =
    lawQ ν a q {ω | run R d ω n=c ∧ R.decide ω.1 c.hist=s} *
      (bern a {u} * bern q {v}) := by
  let A : Set (ReadHistory W c.navUsed c.tgtUsed) := {w |
    run R d (w.1,extendTape c.navUsed w.2.1,extendTape c.tgtUsed w.2.2) n=c ∧
      R.decide w.1 c.hist=s}
  let F := splitAudit W c.navUsed c.tgtUsed
  have H := splitAudit_preserving ν ha hq c.navUsed c.tgtUsed
  have AM : MeasurableSet A := measurable_state_action_set R d n c s
  have E : {ω : Omega W | run R d ω n=c ∧ R.decide ω.1 c.hist=s ∧
      ω.2.1 c.navUsed=u ∧ ω.2.2 c.tgtUsed=v} = F ⁻¹' (A ×ˢ {(u,v)}) := by
    ext ω
    rcases ω with ⟨w,x,y⟩
    simp [F,splitAudit,A,state_eq_iff_truncated R d n w x y c,and_assoc]
  have E' : {ω : Omega W | run R d ω n=c ∧ R.decide ω.1 c.hist=s} =
      F ⁻¹' (A ×ˢ (univ : Set (Bool × Bool))) := by
    ext ω
    rcases ω with ⟨w,x,y⟩
    simp [F,splitAudit,A,state_eq_iff_truncated R d n w x y c]
  rw [E,E', H.measure_preimage (AM.prod (measurableSet_singleton _)).nullMeasurableSet,
    H.measure_preimage (AM.prod MeasurableSet.univ).nullMeasurableSet]
  simp only [←Set.singleton_prod_singleton,Measure.prod_prod]
  letI : IsProbabilityMeasure (bern a) := bern_probability ha
  letI : IsProbabilityMeasure (bern q) := bern_probability hq
  simp

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal
namespace PhysReaudit

def stateAction {W : Type} [MeasurableSpace W] (R : Rule W) (d n : ℕ)
    (ω : Omega W) : Cfg × Action :=
  let c := run R d ω n
  (c,R.decide ω.1 c.hist)

theorem measurable_stateAction {W : Type} [MeasurableSpace W] (R : Rule W) (d n : ℕ) :
    Measurable (stateAction R d n) := by
  let F (z : W × Cfg) := R.decide z.1 z.2.hist
  have FM : Measurable F := measurable_from_prod_countable_left (fun c => R.measurable_decide c.hist)
  exact (measurable_run R d n).prodMk (FM.comp (measurable_fst.prodMk (measurable_run R d n)))

def stateWithBits {W : Type} [MeasurableSpace W] (R : Rule W) (d n : ℕ)
    (ω : Omega W) : (Cfg × Action) × (Bool × Bool) :=
  let s := stateAction R d n ω
  (s,(ω.2.1 s.1.navUsed,ω.2.2 s.1.tgtUsed))

theorem measurable_stateWithBits {W : Type} [MeasurableSpace W] (R : Rule W) (d n : ℕ) :
    Measurable (stateWithBits R d n) := by
  let G (z : ((ℕ → Bool) × (ℕ → Bool)) × Cfg) :=
    (z.1.1 z.2.navUsed,z.1.2 z.2.tgtUsed)
  have GM : Measurable G := measurable_from_prod_countable_left fun c =>
    ((measurable_pi_apply c.navUsed).comp measurable_fst).prodMk
      ((measurable_pi_apply c.tgtUsed).comp measurable_snd)
  exact (measurable_stateAction R d n).prodMk (GM.comp (measurable_snd.prodMk (measurable_run R d n)))

theorem law_stateWithBits {W : Type} [MeasurableSpace W] (R : Rule W)
    (ν : Measure W) [IsProbabilityMeasure ν] {a q : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (d n : ℕ) :
    Measure.map (stateWithBits R d n) (lawQ ν a q) =
      (Measure.map (stateAction R d n) (lawQ ν a q)).prod ((bern a).prod (bern q)) := by
  apply Measure.ext_of_singleton
  rintro ⟨⟨c,s⟩,⟨u,v⟩⟩
  rw [Measure.map_apply (measurable_stateWithBits R d n) (measurableSet_singleton _)]
  conv_rhs => rw [←Set.singleton_prod_singleton,Measure.prod_prod,
    ←Set.singleton_prod_singleton (a := u) (b := v),Measure.prod_prod,
    Measure.map_apply (measurable_stateAction R d n) (measurableSet_singleton _)]
  have E : stateAction R d n ⁻¹' ({(c,s)} : Set (Cfg × Action)) =
      {ω | run R d ω n=c ∧ R.decide ω.1 c.hist=s} := by
    ext ω
    simp [stateAction]
    intro h
    rw [h]
  have E' : stateWithBits R d n ⁻¹' ({((c,s),(u,v))} : Set ((Cfg × Action) × (Bool × Bool))) =
      {ω | run R d ω n=c ∧ R.decide ω.1 c.hist=s ∧
        ω.2.1 c.navUsed=u ∧ ω.2.2 c.tgtUsed=v} := by
    ext ω
    simp [stateWithBits,stateAction]
    constructor
    · rintro ⟨⟨h,i⟩,X,Y⟩; exact ⟨h,by simpa [h] using i,by simpa [h] using X,by simpa [h] using Y⟩
    · rintro ⟨h,i,X,Y⟩; exact ⟨⟨h,by simpa [h] using i⟩,by simpa [h] using X,by simpa [h] using Y⟩
  rw [E,E']
  exact state_action_fresh_bits R ν ha hq d n c s u v

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal
namespace PhysReaudit

theorem integral_bern_exact {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) (f : Bool → ℝ) :
    (∫ x, f x ∂bern q) = q*f true+(1-q)*f false := by
  letI : IsFiniteMeasure (ENNReal.ofReal q • Measure.dirac true : Measure Bool) := by
    constructor; simp [Measure.smul_apply,ENNReal.ofReal_lt_top]
  letI : IsFiniteMeasure (ENNReal.ofReal (1-q) • Measure.dirac false : Measure Bool) := by
    constructor; simp [Measure.smul_apply,ENNReal.ofReal_lt_top]
  rw [bern,integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal h.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h.2)]

theorem hist_length_step_le (d : ℕ) (x y : ℕ → Bool) (a : Action) (c : Cfg) :
    c.hist.length ≤ (step d x y a c).hist.length ∧
    (step d x y a c).hist.length ≤ c.hist.length+1 := by
  cases hH : c.halted with
  | some z => simp [step,hH]
  | none =>
    cases a <;> simp [step,hH]
    cases hP : c.pos with
    | none => simp
    | some i => by_cases hi : i<d <;> simp [hi]

noncomputable def costScore (a : ℝ) (d : ℕ) (c : Cfg) : ℝ :=
  (c.hist.length:ℝ)-mu a d*(c.tgtUsed:ℝ)+remainingCost a d c.pos

noncomputable def deltaBits (a : ℝ) (d : ℕ) (z : (Cfg × Action) × (Bool × Bool)) : ℝ :=
  costScore a d (step d (fun _ => z.2.1) (fun _ => z.2.2) z.1.2 z.1.1) -
    costScore a d z.1.1

theorem deltaBits_norm_le {a : ℝ} (ha : 0<a) (ha1 : a≤1) (d : ℕ)
    (z : (Cfg × Action) × (Bool × Bool)) :
    ‖deltaBits a d z‖ ≤ 1+2*mu a d := by
  let c := z.1.1
  let s := step d (fun _ => z.2.1) (fun _ => z.2.2) z.1.2 c
  obtain ⟨hl,hh⟩ := hist_length_step_le d (fun _ => z.2.1) (fun _ => z.2.2) z.1.2 c
  obtain ⟨tl,th⟩ := targets_step_le d (fun _ => z.2.1) (fun _ => z.2.2) z.1.2 c
  have HL : (c.hist.length:ℝ) ≤ s.hist.length := by exact_mod_cast hl
  have HH : (s.hist.length:ℝ) ≤ c.hist.length+1 := by exact_mod_cast hh
  have TL : (c.tgtUsed:ℝ) ≤ s.tgtUsed := by exact_mod_cast tl
  have TH : (s.tgtUsed:ℝ) ≤ c.tgtUsed+1 := by exact_mod_cast th
  have hc := remainingCost_bounds ha ha1 d c.pos
  have hs := remainingCost_bounds ha ha1 d s.pos
  have m : 0 ≤ mu a d := zero_le_one.trans (mu_ge_one ha ha1 d)
  have L := mul_le_mul_of_nonneg_left TL m
  have U := mul_le_mul_of_nonneg_left TH m
  change |costScore a d s - costScore a d c| ≤ _
  rw [abs_le]
  unfold costScore
  constructor <;> linarith only [HL,HH,L,U,hc.1,hc.2,hs.1,hs.2,m]

theorem integrable_bounded_real {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (F : Measurable f) (C : ℝ) (H : ∀ x, ‖f x‖≤C) : Integrable f μ :=
  (integrable_const C).mono' F.aestronglyMeasurable (ae_of_all _ H)

theorem integral_deltaBits {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a q : ℝ} (ha : 0<a) (ha1 : a≤1) (hq : q ∈ Icc (0:ℝ) 1)
    (d n : ℕ) :
    (∫ ω, deltaBits a d (stateWithBits R d n ω) ∂lawQ ν a q) =
      ∫ ω, compensatedOneStep a q d (stateAction R d n ω).1 (stateAction R d n ω).2
        ∂lawQ ν a q := by
  let P := lawQ ν a q
  letI : IsProbabilityMeasure P := lawQ_probability_exact ν ⟨ha.le,ha1⟩ hq
  let Q := Measure.map (stateAction R d n) P
  letI : IsProbabilityMeasure Q  := Measure.isProbabilityMeasure_map (measurable_stateAction _ _ _).aemeasurable
  letI : IsProbabilityMeasure (bern a) := bern_probability ⟨ha.le,ha1⟩
  letI : IsProbabilityMeasure (bern q) := bern_probability hq
  have F : Measurable (deltaBits a d) := Measurable.of_discrete
  have K : Measurable (fun z : Cfg×Action => compensatedOneStep a q d z.1 z.2) :=
    Measurable.of_discrete
  change (∫ ω, deltaBits a d (stateWithBits R d n ω) ∂P) =
    ∫ ω, (fun z : Cfg×Action => compensatedOneStep a q d z.1 z.2) (stateAction R d n ω) ∂P
  rw [←integral_map (measurable_stateWithBits R d n).aemeasurable F.aestronglyMeasurable,
    ←integral_map (measurable_stateAction R d n).aemeasurable K.aestronglyMeasurable]
  change ∫ z, deltaBits a d z ∂Measure.map (stateWithBits R d n) (lawQ ν a q) = _
  rw [law_stateWithBits R ν ⟨ha.le,ha1⟩ hq]
  change ∫ z, deltaBits a d z ∂Q.prod ((bern a).prod (bern q)) = _
  rw [integral_prod _ (integrable_bounded_real _ F _ (deltaBits_norm_le ha ha1 d))]
  apply integral_congr_ae
  filter_upwards with z
  rw [integral_prod (fun b => deltaBits a d (z,b)) Integrable.of_finite,
    integral_bern_exact ⟨ha.le,ha1⟩]
  simp_rw [integral_bern_exact hq]
  unfold deltaBits costScore compensatedOneStep
  ring

theorem step_actual_score {W : Type} [MeasurableSpace W] (R : Rule W)
    (a : ℝ) (d n : ℕ) (ω : Omega W) :
    costScore a d (run R d ω (n+1)) - costScore a d (run R d ω n) =
      deltaBits a d (stateWithBits R d n ω) := by
  have A : run R d ω (n+1) =
      step d (fun _ => ω.2.1 (run R d ω n).navUsed) (fun _ => ω.2.2 (run R d ω n).tgtUsed)
        (R.decide ω.1 (run R d ω n).hist) (run R d ω n) := by
    let c := run R d ω n
    change step d ω.2.1 ω.2.2 (R.decide ω.1 c.hist) c =
      step d (fun _ => ω.2.1 c.navUsed) (fun _ => ω.2.2 c.tgtUsed) (R.decide ω.1 c.hist) c
    cases H : c.halted with
    | some _ => simp [step,H]
    | none =>
      cases E : R.decide ω.1 c.hist <;> simp [step,H]
  simp only [deltaBits,stateWithBits,stateAction]
  rw [A]

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal
namespace PhysReaudit

theorem hist_mono {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ) (ω : Omega W) :
    Monotone (fun n => (run R d ω n).hist.length) :=
  monotone_nat_of_le_succ (fun _ => (hist_length_step_le _ _ _ _ _).1)

theorem hist_le_time {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ) (ω : Omega W) (n : ℕ) :
    (run R d ω n).hist.length ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (hist_length_step_le _ _ _ _ _).2.trans (Nat.add_le_add_right ih 1)

theorem targets_le_time {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ) (ω : Omega W) (n : ℕ) :
    (run R d ω n).tgtUsed ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (targets_step_le _ _ _ _ _).2.trans (Nat.add_le_add_right ih 1)

abbrev costAt {W : Type} [MeasurableSpace W] (R : Rule W) (d n : ℕ) (ω : Omega W) : ℝ :=
  (run R d ω n).hist.length

abbrev countAt {W : Type} [MeasurableSpace W] (R : Rule W) (d n : ℕ) (ω : Omega W) : ℝ :=
  (run R d ω n).tgtUsed

theorem integrable_costAt {W : Type} [MeasurableSpace W] (P : Measure (Omega W))
    [IsFiniteMeasure P] (R : Rule W) (d n : ℕ) : Integrable (costAt R d n) P :=
  integrable_bounded_real P ((Measurable.of_discrete : Measurable (fun c : Cfg =>
    (c.hist.length:ℝ))).comp (measurable_run R d n)) n
    (fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact_mod_cast hist_le_time R d ω n)

theorem integrable_countAt {W : Type} [MeasurableSpace W] (P : Measure (Omega W))
    [IsFiniteMeasure P] (R : Rule W) (d n : ℕ) : Integrable (countAt R d n) P :=
  integrable_bounded_real P ((Measurable.of_discrete : Measurable (fun c : Cfg =>
    (c.tgtUsed:ℝ))).comp (measurable_run R d n)) n
    (fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact_mod_cast targets_le_time R d ω n)

theorem integrable_remaining {W : Type} [MeasurableSpace W] (P : Measure (Omega W))
    [IsFiniteMeasure P] (R : Rule W) {a : ℝ} (ha : 0<a) (ha1 : a≤1) (d n : ℕ) :
    Integrable (fun ω => remainingCost a d (run R d ω n).pos) P :=
  integrable_bounded_real P ((Measurable.of_discrete : Measurable (fun c : Cfg =>
    remainingCost a d c.pos)).comp (measurable_run R d n)) _
    (fun ω => by
      obtain ⟨hl,hh⟩ := remainingCost_bounds ha ha1 d (run R d ω n).pos
      rwa [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hl)])

theorem integrable_costScore {W : Type} [MeasurableSpace W] (P : Measure (Omega W))
    [IsFiniteMeasure P] (R : Rule W) {a : ℝ} (ha : 0<a) (ha1 : a≤1) (d n : ℕ) :
    Integrable (fun ω => costScore a d (run R d ω n)) P :=
  ((integrable_costAt P R d n).sub ((integrable_countAt P R d n).const_mul _)).add
    (integrable_remaining P R ha ha1 d n)

theorem integral_costScore_expand {W : Type} [MeasurableSpace W] (P : Measure (Omega W))
    [IsFiniteMeasure P] (R : Rule W) {a : ℝ} (ha : 0<a) (ha1 : a≤1) (d n : ℕ) :
    (∫ ω, costScore a d (run R d ω n) ∂P) =
      (∫ ω, costAt R d n ω ∂P) - mu a d*(∫ ω, countAt R d n ω ∂P) +
      (∫ ω, remainingCost a d (run R d ω n).pos ∂P) := by
  let L : Omega W → ℝ := costAt R d n
  let T (ω : Omega W) := mu a d*countAt R d n ω
  let G (ω : Omega W) := remainingCost a d (run R d ω n).pos
  have LI : Integrable L P := integrable_costAt P R d n
  have TI : Integrable T P := (integrable_countAt P R d n).const_mul _
  have GI : Integrable G P := integrable_remaining P R ha ha1 d n
  change (∫ ω, (L-T) ω+G ω ∂P) = _
  rw [integral_add (LI.sub TI) GI]
  simp only [Pi.sub_apply]
  rw [integral_sub LI TI]
  simp [L,T,G,integral_const_mul]

theorem expected_costScore_step {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a q : ℝ} (ha : 0<a) (ha1 : a≤1) (hq : q ∈ Icc (0:ℝ) 1) (d n : ℕ) :
    (∫ ω, costScore a d (run R d ω (n+1)) ∂lawQ ν a q) -
      (∫ ω, costScore a d (run R d ω n) ∂lawQ ν a q) =
      ∫ ω, compensatedOneStep a q d (stateAction R d n ω).1 (stateAction R d n ω).2
        ∂lawQ ν a q := by
  letI : IsProbabilityMeasure (lawQ ν a q) := lawQ_probability_exact ν ⟨ha.le,ha1⟩ hq
  rw [←integral_sub (integrable_costScore _ R ha ha1 d (n+1)) (integrable_costScore _ R ha ha1 d n)]
  simp_rw [step_actual_score]
  exact integral_deltaBits R ν ha ha1 hq d n

theorem expected_score_ge {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a q : ℝ} (ha : 0<a) (ha1 : a≤1) (hq : q ∈ Icc (0:ℝ) 1) (d n : ℕ) :
    mu a d ≤ ∫ ω, costScore a d (run R d ω n) ∂lawQ ν a q := by
  letI : IsProbabilityMeasure (lawQ ν a q) := lawQ_probability_exact ν ⟨ha.le,ha1⟩ hq
  induction n with
  | zero => simp [run,Cfg.init,costScore,remainingCost]
  | succ n ih =>
    have H := expected_costScore_step R ν ha ha1 hq d n
    have B : 0 ≤ ∫ ω, compensatedOneStep a q d (stateAction R d n ω).1 (stateAction R d n ω).2
        ∂lawQ ν a q := integral_nonneg (fun _ => compensatedOneStep_nonnegative ha ha1 _ _ _ _)
    linarith

theorem expected_finite_cost_ge {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a q : ℝ} (ha : 0<a) (ha1 : a≤1) (hq : q ∈ Icc (0:ℝ) 1) (d n : ℕ) :
    mu a d*(∫ ω, countAt R d n ω ∂lawQ ν a q) ≤ ∫ ω, costAt R d n ω ∂lawQ ν a q := by
  letI : IsProbabilityMeasure (lawQ ν a q) := lawQ_probability_exact ν ⟨ha.le,ha1⟩ hq
  have H := expected_score_ge R ν ha ha1 hq d n
  rw [integral_costScore_expand _ R ha ha1 d n] at H
  have J : (∫ ω, remainingCost a d (run R d ω n).pos ∂lawQ ν a q) ≤ mu a d := by
    calc
      _ ≤ ∫ _ : Omega W, mu a d ∂lawQ ν a q :=
        integral_mono (integrable_remaining _ R ha ha1 d n) (integrable_const _) (fun ω =>
          (remainingCost_bounds ha ha1 d (run R d ω n).pos).2)
      _ = _ := by simp
  linarith

theorem expected_cost_ge_targets {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a q : ℝ} (ha : 0<a) (ha1 : a≤1) (hq : q ∈ Icc (0:ℝ) 1) (d : ℕ) :
    ENNReal.ofReal (mu a d)*expTargets R ν a d q ≤ expCost R ν a d q := by
  let P := lawQ ν a q
  letI : IsProbabilityMeasure P := lawQ_probability_exact ν ⟨ha.le,ha1⟩ hq
  let F (n : ℕ) (ω : Omega W) : ENNReal := (run R d ω n).hist.length
  let G (n : ℕ) (ω : Omega W) : ENNReal := (run R d ω n).tgtUsed
  have MF (n : ℕ) : Measurable (F n) := (Measurable.of_discrete : Measurable (fun c : Cfg =>
    (c.hist.length:ENNReal))).comp (measurable_run R d n)
  have MG (n : ℕ) : Measurable (G n) := (Measurable.of_discrete : Measurable (fun c : Cfg =>
    (c.tgtUsed:ENNReal))).comp (measurable_run R d n)
  have FM : Monotone F := by
    intro u v h ω; change ((run R d ω u).hist.length:ENNReal) ≤ ((run R d ω v).hist.length:ENNReal)
    exact_mod_cast hist_mono R d ω h
  have GM : Monotone G := by
    intro u v h ω; change ((run R d ω u).tgtUsed:ENNReal) ≤ ((run R d ω v).tgtUsed:ENNReal)
    exact_mod_cast targets_mono R d ω h
  have C : expCost R ν a d q = ⨆ n, ∫⁻ ω, F n ω ∂P := by
    unfold expCost cost
    simp only [ENat.toENNReal_iSup, ENat.toENNReal_coe]
    exact lintegral_iSup MF FM
  have T : expTargets R ν a d q = ⨆ n, ∫⁻ ω, G n ω ∂P := by
    unfold expTargets targetCount
    simp only [ENat.toENNReal_iSup, ENat.toENNReal_coe]
    exact lintegral_iSup MG GM
  rw [C,T,ENNReal.mul_iSup]
  refine iSup_le fun n => (?_ : ENNReal.ofReal (mu a d) * (∫⁻ ω, G n ω ∂P) ≤
    ∫⁻ ω, F n ω ∂P).trans (le_iSup (fun k => ∫⁻ ω, F k ω ∂P) n)
  have A := ENNReal.ofReal_le_ofReal (expected_finite_cost_ge R ν ha ha1 hq d n)
  rw [ENNReal.ofReal_mul (zero_le_one.trans (mu_ge_one ha ha1 d)),
    ofReal_integral_eq_lintegral_ofReal (integrable_countAt P R d n) (ae_of_all _ fun _ => by positivity),
    ofReal_integral_eq_lintegral_ofReal (integrable_costAt P R d n) (ae_of_all _ fun _ => by positivity)] at A
  simpa [P,F,G] using A

end PhysReaudit
end

section

open MeasureTheory
namespace PhysReaudit

theorem full_active_continue {W : Type} [MeasurableSpace W] (f : List Bool → Option Bool)
    (d n : ℕ) (ω : Omega W) :
    let c := run (fullTraversalRule W f) d ω n
    c.pos.isSome=true → f (targets c.hist)=none := by
  induction n with
  | zero => simp [run,Cfg.init]
  | succ n ih =>
    let c := run (fullTraversalRule W f) d ω n
    change c.pos.isSome=true → f (targets c.hist)=none at ih
    have H := episode_run (fullTraversalRule W f) d ω n
    change inEpisode c.hist=c.pos.isSome at H
    let c' := step d ω.2.1 ω.2.2 ((fullTraversalRule W f).decide ω.1 c.hist) c
    change c'.pos.isSome=true → f (targets c'.hist)=none
    cases C : c.halted with
    | some b => simpa [c',step,C] using ih
    | none =>
      cases E : f (targets c.hist) with
      | some b => cases b <;> simpa [c',step,C,fullTraversalRule,E] using ih
      | none =>
        cases P : c.pos with
        | none =>
          simp [c',step,C,fullTraversalRule,E,H,P,targets]
        | some i =>
          by_cases I : i<d
          · cases N : ω.2.1 c.navUsed <;>
              simp [c',step,C,fullTraversalRule,E,H,P,I,N,targets]
          · simp [c',step,C,fullTraversalRule,E,H,P,I]

theorem full_halt_pos_none {W : Type} [MeasurableSpace W] (f : List Bool → Option Bool)
    (d n : ℕ) (ω : Omega W) :
    let c := run (fullTraversalRule W f) d ω n
    c.halted≠none → c.pos=none := by
  induction n with
  | zero => simp [run,Cfg.init]
  | succ n ih =>
    let c := run (fullTraversalRule W f) d ω n
    change c.halted≠none → c.pos=none at ih
    have H := episode_run (fullTraversalRule W f) d ω n
    change inEpisode c.hist=c.pos.isSome at H
    have A := full_active_continue f d n ω
    change c.pos.isSome=true → f (targets c.hist)=none at A
    let c' := step d ω.2.1 ω.2.2 ((fullTraversalRule W f).decide ω.1 c.hist) c
    change c'.halted≠none → c'.pos=none
    cases C : c.halted with
    | some b => simpa [c',step,C] using ih
    | none =>
      cases E : f (targets c.hist) with
      | some b =>
        have P : c.pos=none := by
          cases P : c.pos with
          | none => rfl
          | some i => have J := A (by simp [P]); rw [E] at J; contradiction
        cases b <;> simp [c',step,C,fullTraversalRule,E,P]
      | none =>
        cases P : c.pos with
        | none => simp [c',step,C,fullTraversalRule,E,H,P]
        | some i =>
          by_cases I : i<d <;> simp [c',step,C,fullTraversalRule,E,H,P,I]

theorem after_halt_const {W : Type} [MeasurableSpace W] (R : Rule W) (d n : ℕ) (ω : Omega W)
    (h : (run R d ω n).halted ≠ none) (j : ℕ) :
    run R d ω (n+j)=run R d ω n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n+(j+1)=(n+j)+1 by omega,run,ih]
    cases H : (run R d ω n).halted <;> simp [step,H] at h ⊢

end PhysReaudit
end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace PhysReaudit

theorem full_cost_comp_zero {W : Type} [MeasurableSpace W] (f : List Bool → Option Bool)
    {a : ℝ} (ha : 0<a) (q : ℝ) (d n : ℕ) (ω : Omega W) :
    let R := fullTraversalRule W f
    compensatedOneStep a q d (stateAction R d n ω).1 (stateAction R d n ω).2 = 0 := by
  let R := fullTraversalRule W f
  let c := run R d ω n
  change compensatedOneStep a q d c (R.decide ω.1 c.hist)=0
  rw [compensatedOneStep_cases ha]
  cases H : c.halted with
  | some _ => rfl
  | none =>
    have E := episode_run R d ω n
    change inEpisode c.hist=c.pos.isSome at E
    cases C : f (targets c.hist) with
    | some v => cases v <;> simp [R,fullTraversalRule,C]
    | none => cases P : c.pos <;> simp [R,fullTraversalRule,C,E,P,remainingCost]

theorem expected_score_full {W : Type} [MeasurableSpace W] (f : List Bool → Option Bool)
    (ν : Measure W) [IsProbabilityMeasure ν] {a q : ℝ}
    (ha : 0<a) (ha1 : a≤1) (hq : q ∈ Icc (0:ℝ) 1) (d n : ℕ) :
    (∫ ω, costScore a d (run (fullTraversalRule W f) d ω n) ∂lawQ ν a q) = mu a d := by
  letI : IsProbabilityMeasure (lawQ ν a q) := lawQ_probability_exact ν ⟨ha.le,ha1⟩ hq
  induction n with
  | zero => simp [run,Cfg.init,costScore,remainingCost]
  | succ n ih =>
    have H := expected_costScore_step (fullTraversalRule W f) ν ha ha1 hq d n
    rw [ih] at H
    simp_rw [full_cost_comp_zero f ha q d n] at H
    simpa using sub_eq_zero.mp (H.trans (integral_zero (Omega W) ℝ))

theorem expected_cost_full_exact {W : Type} [MeasurableSpace W] (f : List Bool → Option Bool)
    (ν : Measure W) [IsProbabilityMeasure ν] {a q : ℝ}
    (ha : 0<a) (ha1 : a≤1) (hq : q ∈ Icc (0:ℝ) 1) (d : ℕ)
    (hs : ∀ᵐ ω ∂lawQ ν a q, stops (fullTraversalRule W f) d ω) :
    expCost (fullTraversalRule W f) ν a d q =
      ENNReal.ofReal (mu a d)*expTargets (fullTraversalRule W f) ν a d q := by
  let R := fullTraversalRule W f
  let P := lawQ ν a q
  letI : IsProbabilityMeasure P := lawQ_probability_exact ν ⟨ha.le,ha1⟩ hq
  let μ := mu a d
  let C (n : ℕ) := ∫⁻ ω, ((run R d ω n).hist.length : ENNReal) ∂P
  let T (n : ℕ) := ∫⁻ ω, ((run R d ω n).tgtUsed : ENNReal) ∂P
  let Wm (n : ℕ) (ω : Omega W) := remainingCost a d (run R d ω n).pos
  let V (n : ℕ) := ENNReal.ofReal (∫ ω, Wm n ω ∂P)
  have μnn : 0≤μ := zero_le_one.trans (mu_ge_one ha ha1 d)
  have X (n : ℕ) : C n + V n = ENNReal.ofReal μ * T n + ENNReal.ofReal μ := by
    have H := expected_score_full f ν ha ha1 hq d n
    rw [integral_costScore_expand P R ha ha1 d n] at H
    change (∫ ω, costAt R d n ω ∂P) - μ*(∫ ω, countAt R d n ω ∂P) +
      (∫ ω, Wm n ω ∂P) = μ at H
    have Q : (∫ ω, costAt R d n ω ∂P) + (∫ ω, Wm n ω ∂P) =
        μ*(∫ ω, countAt R d n ω ∂P)+μ := by linarith
    have Cnn : 0 ≤ ∫ ω, costAt R d n ω ∂P := integral_nonneg (fun _ => by positivity)
    have Tnn : 0 ≤ ∫ ω, countAt R d n ω ∂P := integral_nonneg (fun _ => by positivity)
    have Vnn : 0 ≤ ∫ ω, Wm n ω ∂P := integral_nonneg (fun ω =>
      zero_le_one.trans (remainingCost_bounds ha ha1 d (run R d ω n).pos).1)
    have EQ := congrArg ENNReal.ofReal Q
    rw [ENNReal.ofReal_add Cnn Vnn,ENNReal.ofReal_add (mul_nonneg μnn Tnn) μnn,
      ENNReal.ofReal_mul μnn,
      ofReal_integral_eq_lintegral_ofReal (integrable_costAt P R d n) (ae_of_all _ fun _ => by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrable_countAt P R d n) (ae_of_all _ fun _ => by positivity)] at EQ
    simpa [C,T,V] using EQ
  have HC : expCost R ν a d q = ⨆ n, C n := by
    unfold expCost cost C
    simp only [ENat.toENNReal_iSup,ENat.toENNReal_coe]
    exact lintegral_iSup (fun n => (Measurable.of_discrete : Measurable (fun c : Cfg =>
      (c.hist.length:ENNReal))).comp (measurable_run R d n)) (by
      intro i j h ω
      change ((run R d ω i).hist.length:ENNReal) ≤ ((run R d ω j).hist.length:ENNReal)
      exact_mod_cast hist_mono R d ω h)
  have HT : expTargets R ν a d q = ⨆ n, T n := by
    unfold expTargets targetCount T
    simp only [ENat.toENNReal_iSup,ENat.toENNReal_coe]
    exact lintegral_iSup (fun n => (Measurable.of_discrete : Measurable (fun c : Cfg =>
      (c.tgtUsed:ENNReal))).comp (measurable_run R d n)) (by
      intro i j h ω
      change ((run R d ω i).tgtUsed:ENNReal) ≤ ((run R d ω j).tgtUsed:ENNReal)
      exact_mod_cast targets_mono R d ω h)
  have LC : Tendsto C atTop (𝓝 (expCost R ν a d q)) := by
    rw [HC]
    exact tendsto_atTop_iSup (fun i j h => lintegral_mono fun ω => by
      change ((run R d ω i).hist.length:ENNReal) ≤ _
      change ((run R d ω i).hist.length:ENNReal) ≤ ((run R d ω j).hist.length:ENNReal)
      exact_mod_cast hist_mono R d ω h)
  have LT : Tendsto T atTop (𝓝 (expTargets R ν a d q)) := by
    rw [HT]
    exact tendsto_atTop_iSup (fun i j h => lintegral_mono fun ω => by
      change ((run R d ω i).tgtUsed:ENNReal) ≤ _
      change ((run R d ω i).tgtUsed:ENNReal) ≤ ((run R d ω j).tgtUsed:ENNReal)
      exact_mod_cast targets_mono R d ω h)
  have Rlim : Tendsto (fun n => ∫ ω, Wm n ω ∂P) atTop (𝓝 μ) := by
    convert tendsto_integral_of_dominated_convergence (μ := P) (F := Wm) (f := fun _ => μ)
      (fun _ => μ) (fun n => (integrable_remaining P R ha ha1 d n).aestronglyMeasurable)
      (integrable_const μ) (fun n => ae_of_all _ (fun ω => by
        obtain ⟨h₁,h₂⟩ := remainingCost_bounds ha ha1 d (run R d ω n).pos
        simpa [Wm,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h₁)] using h₂)) ?_ using 1
    · simp
    · filter_upwards [hs] with ω ⟨n,hn⟩
      have HP := full_halt_pos_none f d n ω hn
      have H : ∀ᶠ j : ℕ in atTop, Wm j ω=μ := by
        refine eventually_atTop.mpr ⟨n,fun j hj => ?_⟩
        obtain ⟨k,rfl⟩ : ∃ k, j=n+k := ⟨j-n,by omega⟩
        unfold Wm
        rw [after_halt_const R d n ω hn k,HP]
        rfl
      exact tendsto_const_nhds.congr' (H.mono (fun _ x => x.symm))
  have LV : Tendsto V atTop (𝓝 (ENNReal.ofReal μ)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp Rlim
  have LCT := LC.add LV
  have LTT : Tendsto (fun n => ENNReal.ofReal μ*T n+ENNReal.ofReal μ) atTop
      (𝓝 (ENNReal.ofReal μ*expTargets R ν a d q+ENNReal.ofReal μ)) :=
    (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal μ) LT (Or.inr ENNReal.ofReal_ne_top)).add
      tendsto_const_nhds
  have LTT' : Tendsto (fun n => C n+V n) atTop
      (𝓝 (ENNReal.ofReal μ*expTargets R ν a d q+ENNReal.ofReal μ)) :=
    LTT.congr (fun n => (X n).symm)
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (tendsto_nhds_unique LCT LTT')

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal
namespace PhysReaudit

/-- Average a bounded function of the exact state/action and the next
two tape entries. This factors only because the consumed-prefix map
was proved for arbitrary rules and random tape indices. -/
theorem integral_fresh_average {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a q : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (d n : ℕ) (g : (Cfg × Action) × (Bool × Bool) → ℝ)
    (C : ℝ) (hg : ∀ z, ‖g z‖≤C) :
    (∫ ω, g (stateWithBits R d n ω) ∂lawQ ν a q) =
      ∫ ω, (fun z : Cfg × Action =>
        a*(q*g (z,true,true)+(1-q)*g (z,true,false))+
        (1-a)*(q*g (z,false,true)+(1-q)*g (z,false,false)))
          (stateAction R d n ω) ∂lawQ ν a q := by
  let P := lawQ ν a q
  letI : IsProbabilityMeasure P := lawQ_probability_exact ν ha hq
  let Q := Measure.map (stateAction R d n) P
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map (measurable_stateAction _ _ _).aemeasurable
  letI : IsProbabilityMeasure (bern a) := bern_probability ha
  letI : IsProbabilityMeasure (bern q) := bern_probability hq
  have F : Measurable g := Measurable.of_discrete
  set avg : Cfg × Action → ℝ := fun z =>
    a*(q*g (z,true,true)+(1-q)*g (z,true,false))+
    (1-a)*(q*g (z,false,true)+(1-q)*g (z,false,false))
  have K : Measurable avg := Measurable.of_discrete
  change (∫ ω, g (stateWithBits R d n ω) ∂P) =
    ∫ ω, avg (stateAction R d n ω) ∂P
  rw [←integral_map (measurable_stateWithBits R d n).aemeasurable F.aestronglyMeasurable,
    ←integral_map (measurable_stateAction R d n).aemeasurable K.aestronglyMeasurable]
  change ∫ z, g z ∂Measure.map (stateWithBits R d n) (lawQ ν a q) = _
  rw [law_stateWithBits R ν ha hq]
  change ∫ z, g z ∂Q.prod ((bern a).prod (bern q)) = _
  rw [integral_prod _ (integrable_bounded_real _ F _ hg)]
  apply integral_congr_ae
  filter_upwards with z
  rw [integral_prod (fun b => g (z,b)) Integrable.of_finite,integral_bern_exact ha]
  simp_rw [integral_bern_exact hq]
  rfl

/-- The expected log increment of one target observation. -/
noncomputable def logDrift (p t q : ℝ) : ℝ :=
  q*sprtIncr p t true+(1-q)*sprtIncr p t false

noncomputable def observedLog (p t : ℝ) (c : Cfg) : ℝ := ((targets c.hist).map (sprtIncr p t)).sum

noncomputable def logScore (p t q : ℝ) (c : Cfg) : ℝ :=
  observedLog p t c-logDrift p t q*(c.tgtUsed:ℝ)

def readsTarget (d : ℕ) (c : Cfg) (s : Action) : Prop :=
  c.halted=none ∧ s=.attempt ∧ ∃ i, c.pos=some i ∧ d ≤ i

noncomputable def centeredLogStep (p t q : ℝ) (d : ℕ)
    (z : (Cfg × Action) × (Bool × Bool)) : ℝ := by
  classical
  exact if readsTarget d z.1.1 z.1.2 then sprtIncr p t z.2.2-logDrift p t q else 0

theorem logScore_step (p t q : ℝ) (d : ℕ) (x y : ℕ → Bool) (s : Action) (c : Cfg) :
    logScore p t q (step d x y s c) - logScore p t q c =
      centeredLogStep p t q d ((c,s),(x c.navUsed,y c.tgtUsed)) := by
  classical
  cases H : c.halted with
  | some _ => simp [centeredLogStep,readsTarget,step,H]
  | none =>
    cases s <;> simp [centeredLogStep,readsTarget,step,H,logScore,observedLog,targets]
    cases P : c.pos with
    | none => simp [targets]
    | some i =>
      by_cases I : i<d
      · simp [I,not_le_of_gt I,targets]
      · simp [I,not_lt.mp I,targets,Nat.cast_succ]; ring

theorem centeredLogStep_bound (p t q : ℝ) (d : ℕ) (z : (Cfg × Action) × (Bool × Bool)) :
    ‖centeredLogStep p t q d z‖ ≤
      |sprtIncr p t true-logDrift p t q|+|sprtIncr p t false-logDrift p t q| := by
  unfold centeredLogStep
  split
  · rw [Real.norm_eq_abs]
    cases z.2.2
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · exact le_add_of_nonneg_right (abs_nonneg _)
  · simpa using add_nonneg (abs_nonneg (sprtIncr p t true-logDrift p t q))
      (abs_nonneg (sprtIncr p t false-logDrift p t q))

theorem integral_centeredLogStep_zero {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a q : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (p t : ℝ) (d n : ℕ) :
    (∫ ω, centeredLogStep p t q d (stateWithBits R d n ω) ∂lawQ ν a q) = 0 := by
  rw [integral_fresh_average R ν ha hq d n _ _ (centeredLogStep_bound p t q d)]
  have H (z : Cfg×Action) : q*centeredLogStep p t q d (z,true,true) +
      (1-q)*centeredLogStep p t q d (z,true,false) = 0 := by
    unfold centeredLogStep
    by_cases C : readsTarget d z.1 z.2
    · simp [C,logDrift]; ring
    · simp [C]
  have J (z : Cfg×Action) : q*centeredLogStep p t q d (z,false,true) +
      (1-q)*centeredLogStep p t q d (z,false,false) = 0 := by
    simpa [centeredLogStep] using H z
  simp [H,J]

theorem integrable_observedLog {W : Type} [MeasurableSpace W] (P : Measure (Omega W))
    [IsFiniteMeasure P] (R : Rule W) (p t : ℝ) (d n : ℕ) :
    Integrable (fun ω => observedLog p t (run R d ω n)) P := by
  have M : Measurable (fun ω => observedLog p t (run R d ω n)) :=
    (Measurable.of_discrete : Measurable (observedLog p t)).comp (measurable_run R d n)
  let C := |sprtIncr p t true|+|sprtIncr p t false|
  have Cn : 0≤C := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have D (v : List Bool) : |(v.map (sprtIncr p t)).sum| ≤ (v.length:ℝ)*C := by
    induction v with
    | nil => simp
    | cons b v ih =>
      have B : |sprtIncr p t b|≤C := by
        cases b
        · exact le_add_of_nonneg_left (abs_nonneg _)
        · exact le_add_of_nonneg_right (abs_nonneg _)
      calc
        _ ≤ |sprtIncr p t b|+|(v.map (sprtIncr p t)).sum| := abs_add_le _ _
        _ ≤ C+(v.length:ℝ)*C := add_le_add B ih
        _ = _ := by simp; ring
  refine integrable_bounded_real P M ((n:ℝ)*C) fun ω => ?_
  have H := targetHistory_run R d ω n
  unfold observedLog
  rw [Real.norm_eq_abs]
  exact (D _).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast H.1.trans_le (targets_le_time R d ω n)) Cn)

theorem expected_observedLog_eq {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a q : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (p t : ℝ) (d n : ℕ) :
    (∫ ω, observedLog p t (run R d ω n) ∂lawQ ν a q) =
      logDrift p t q*(∫ ω, countAt R d n ω ∂lawQ ν a q) := by
  let P := lawQ ν a q
  letI : IsProbabilityMeasure P := lawQ_probability_exact ν ha hq
  let F (k : ℕ) (ω : Omega W) := logScore p t q (run R d ω k)
  have FI (k : ℕ) : Integrable (F k) P :=
    (integrable_observedLog P R p t d k).sub ((integrable_countAt P R d k).const_mul _)
  have H (k : ℕ) : (∫ ω, F k ω ∂P)=0 := by
    induction k with
    | zero => simp [F,logScore,observedLog,run,Cfg.init,targets]
    | succ k ih =>
      have E : (∫ ω, F (k+1) ω-F k ω ∂P) = 0 := by
        have E' (ω : Omega W) : F (k+1) ω-F k ω =
            centeredLogStep p t q d (stateWithBits R d k ω) := by
          simp only [F,run,stateWithBits,stateAction]
          exact logScore_step _ _ _ _ _ _ _ _
        simp_rw [E']
        exact integral_centeredLogStep_zero R ν ha hq p t d k
      rw [integral_sub (FI (k+1)) (FI k),ih,sub_zero] at E
      exact E
  have J := H n
  let g (ω : Omega W) := observedLog p t (run R d ω n)
  let j (ω : Omega W) := logDrift p t q*countAt R d n ω
  change (∫ ω, g ω-j ω ∂P)=0 at J
  rw [integral_sub (integrable_observedLog P R p t d n) ((integrable_countAt P R d n).const_mul _)] at J
  simpa [g,j,integral_const_mul] using sub_eq_zero.mp J

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal Classical
open LimitedPriceChanges.LowerBound (klBer)
namespace PhysReaudit

theorem sprtStop_none_log_lt {p t δ : ℝ} (hA : 0 < Real.log (1/δ)) (ys : List Bool)
    (h : sprtStop p t δ ys = none) :
    (ys.map (sprtIncr p t)).sum < Real.log (1/δ) := by
  by_cases hn : ys=[]
  · simpa [hn] using hA
  · apply lt_of_not_ge
    intro H
    rw [sprtStop,if_neg hn,if_pos H] at h
    contradiction

theorem observedLog_step (p t : ℝ) (d : ℕ) (x y : ℕ→Bool) (s : Action) (c : Cfg) :
    observedLog p t (step d x y s c) = observedLog p t c +
      (if readsTarget d c s then sprtIncr p t (y c.tgtUsed) else 0) := by
  classical
  cases H : c.halted with
  | some _ => simp [readsTarget,step,H]
  | none =>
    cases s <;> simp [readsTarget,step,H,observedLog,targets]
    cases P : c.pos with
    | none => simp [targets]
    | some i =>
      by_cases I : i<d
      · simp [I,not_le_of_gt I,targets]
      · simp [I,not_lt.mp I,targets,add_comm]

theorem sprt_run_log_upper {W : Type} [MeasurableSpace W] {p t δ : ℝ}
    (hp : 0<p) (hpt : p<t) (ht : t<1) (hδ : 0<δ) (hδ1 : δ<1)
    (d n : ℕ) (ω : Omega W) :
    observedLog p t (run (sprtRule W p t δ) d ω n) ≤ Real.log (1/δ)+zPlus p t := by
  have A : 0 < Real.log (1/δ) := Real.log_pos ((lt_div_iff₀ hδ).mpr (by simpa using hδ1))
  have Z : 0 < zPlus p t := sprtIncr_false_pos hpt ht
  classical
  induction n with
  | zero =>
    simp only [run,Cfg.init,observedLog,targets,List.map_nil,List.sum_nil]
    linarith
  | succ n ih =>
    let R := sprtRule W p t δ
    let c := run R d ω n
    let s := R.decide ω.1 c.hist
    change observedLog p t (step d ω.2.1 ω.2.2 s c) ≤ _
    rw [observedLog_step]
    by_cases H : readsTarget d c s
    · have hS : s=.attempt := H.2.1
      have hF : sprtStop p t δ (targets c.hist)=none := by
        cases E : sprtStop p t δ (targets c.hist) with
        | none => rfl
        | some b =>
          have X := hS
          change (fullTraversalRule W (sprtStop p t δ)).decide ω.1 c.hist=.attempt at X
          cases b <;> simp [fullTraversalRule,E] at X
      have J := sprtStop_none_log_lt A _ hF
      have B : sprtIncr p t (ω.2.2 c.tgtUsed) ≤ zPlus p t := by
        cases E : ω.2.2 c.tgtUsed
        · exact le_rfl
        · skip
          exact (sprtIncr_true_neg hp hpt).le.trans Z.le
      rw [if_pos H]
      exact add_le_add J.le B
    · simpa only [if_neg H,add_zero] using ih

theorem kl_positive {p t : ℝ} (hp : 0<p) (hpt : p<t) (ht : t<1) : 0<klBer p t := by
  have hp1 : 0<1-p := by linarith
  have ht1 : 0<1-t := by linarith
  have H : t/p ≠ 1 := by intro H; have J := (div_eq_iff (ne_of_gt hp)).mp H; linarith
  have U := Real.log_lt_sub_one_of_pos (div_pos (hp.trans hpt) hp) H
  have V := Real.log_le_sub_one_of_pos (div_pos ht1 hp1)
  have EU : p*(t/p-1)=t-p := by field_simp <;> ring
  have EV : (1-p)*((1-t)/(1-p)-1)=p-t := by field_simp <;> ring
  have X := mul_lt_mul_of_pos_left U hp
  have Y := mul_le_mul_of_nonneg_left V hp1.le
  rw [EU] at X
  rw [EV] at Y
  have P₁ : Real.log (t/p) = -Real.log (p/t) := by rw [←inv_div p t, Real.log_inv]
  have P₂ : Real.log ((1-t)/(1-p)) = -Real.log ((1-p)/(1-t)) := by
    rw [←inv_div (1-p) (1-t),Real.log_inv]
  rw [P₁] at X
  rw [P₂] at Y
  unfold klBer
  nlinarith only [X,Y]

theorem logDrift_ge_kl {p t q : ℝ} (hp : 0<p) (hpt : p<t) (ht : t<1) (hq : q≤p) :
    klBer p t ≤ logDrift p t q := by
  simpa [logDrift,klBer,sprtIncr,zMinus,zPlus] using SequentialAudit.good_log_drift q p t hp hpt ht hq

theorem sprt_expected_targets_le {W : Type} [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν]
    {a q p t δ : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hp : 0<p) (hpt : p<t) (ht : t<1) (hqp : q≤p) (hδ : 0<δ) (hδ1 : δ<1) (d : ℕ) :
    expTargets (sprtRule W p t δ) ν a d q ≤
      ENNReal.ofReal ((Real.log (1/δ)+zPlus p t)/klBer p t) := by
  let R := sprtRule W p t δ
  let P := lawQ ν a q
  letI : IsProbabilityMeasure P := lawQ_probability_exact ν ha hq
  let D := klBer p t
  let C := Real.log (1/δ)+zPlus p t
  have Dp : 0<D := kl_positive hp hpt ht
  let F (n : ℕ) (ω : Omega W) := ((run R d ω n).tgtUsed:ENNReal)
  have FI (n : ℕ) : Measurable (F n) := (Measurable.of_discrete : Measurable
    (fun c : Cfg => (c.tgtUsed:ENNReal))).comp (measurable_run R d n)
  have FM : Monotone F := by
    intro i j h ω
    have H := targets_mono R d ω h
    change (run R d ω i).tgtUsed ≤ (run R d ω j).tgtUsed at H
    change ((run R d ω i).tgtUsed:ENNReal) ≤ ((run R d ω j).tgtUsed:ENNReal)
    exact_mod_cast H
  unfold expTargets targetCount
  simp only [ENat.toENNReal_iSup, ENat.toENNReal_coe]
  change ∫⁻ ω, (⨆ n, F n ω) ∂P ≤ ENNReal.ofReal (C/D)
  rw [lintegral_iSup FI FM]
  refine iSup_le fun n => ?_
  have HB : (∫ ω, observedLog p t (run R d ω n) ∂P) ≤ C := by
    calc
      _ ≤ ∫ _ : Omega W, C ∂P :=
        integral_mono (integrable_observedLog P R p t d n) (integrable_const C)
          (sprt_run_log_upper hp hpt ht hδ hδ1 d n)
      _ = _ := by simp
  rw [expected_observedLog_eq R ν ha hq p t d n] at HB
  have TN : 0 ≤ ∫ ω, countAt R d n ω ∂P := integral_nonneg (fun _ => by positivity)
  have H : (∫ ω, countAt R d n ω ∂P) ≤ C/D := (le_div_iff₀ Dp).mpr (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (logDrift_ge_kl hp hpt ht hqp) TN).trans HB)
  have E := ENNReal.ofReal_le_ofReal H
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_countAt P R d n)
    (ae_of_all _ fun _ => by positivity)] at E
  simpa [F] using E

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal
open LimitedPriceChanges.LowerBound (klBer)
namespace PhysReaudit

theorem sprt_exact_cost_at_good {W : Type} [MeasurableSpace W] (ν : Measure W)
    [IsProbabilityMeasure ν] {a p t δ q : ℝ} (d : ℕ) (ha : 0<a) (ha1 : a≤1)
    (hp : 0<p) (hpt : p<t) (ht : t<1) (hq : q ∈ Icc (0:ℝ) p) (hδ : 0<δ) (hd1 : δ<1) :
    expCost (sprtRule W p t δ) ν a d q ≤
      ENNReal.ofReal (mu a d*(Real.log (1/δ)+zPlus p t)/klBer p t) := by
  have Hq : q ∈ Icc (0:ℝ) 1 := ⟨hq.1,hq.2.trans (hpt.trans ht).le⟩
  have T := sprtRule_terminates_exact ν d ha ha1 Hq hp hpt ht hδ hd1
  have C := expected_cost_full_exact (sprtStop p t δ) ν ha ha1 Hq d T
  have H := sprt_expected_targets_le ν ⟨ha.le,ha1⟩ Hq hp hpt ht hq.2 hδ hd1 d
  change expCost (sprtRule W p t δ) ν a d q = _ at C
  rw [C, mul_div_assoc, ENNReal.ofReal_mul (zero_le_one.trans (mu_ge_one ha ha1 d))]
  gcongr
  exact H

/-- All constructive clauses of the exact reviewed goal, including
the original worst-good-instance expected physical cost. -/
theorem sprt_constructive_clauses {W : Type} [MeasurableSpace W] (ν : Measure W)
    [IsProbabilityMeasure ν] {a b κ ε δ : ℝ} {d : ℕ}
    (ha : 0<a) (ha1 : a≤1) (hκ : 0<κ) (hε : 0<ε) (hεb : ε<b) (hb : b<κ*a^d)
    (hδ : 0<δ) (hd1 : δ<1) :
    let p := q0 a d b κ ε
    let t := tThr a d b κ
    let R := sprtRule W p t δ
    IsSound R ν a d b κ δ ∧ IsComplete R ν a d b κ ε δ ∧
      (∀ q ∈ Icc (0:ℝ) 1, ∀ᵐ ω ∂lawQ ν a q, stops R d ω) ∧
      ((⨆ q ∈ Icc (0:ℝ) p,expCost R ν a d q) ≤
        ENNReal.ofReal (mu a d*(Real.log (1/δ)+zPlus p t)/klBer p t)) := by
  obtain ⟨hp,hpt,ht⟩ := threshold_chain (d := d) ha hκ hε hεb hb
  refine ⟨sprtRule_sound_exact ν ha ha1 hκ hε hεb hb hδ,
    sprtRule_complete_exact ν ha ha1 hκ hε hεb hb hδ hd1,
    fun q hq => sprtRule_terminates_exact ν d ha ha1 hq hp hpt ht hδ hd1,?_⟩
  exact iSup₂_le fun q hq => sprt_exact_cost_at_good _ d ha ha1 hp hpt ht hq hδ hd1

theorem minimax_upper_exact {W : Type} [MeasurableSpace W] (ν : Measure W)
    [IsProbabilityMeasure ν] {a b κ ε δ : ℝ} {d : ℕ}
    (ha : 0<a) (ha1 : a≤1) (hκ : 0<κ) (hε : 0<ε) (hεb : ε<b) (hb : b<κ*a^d)
    (hδ : 0<δ) (hd1 : δ<1) :
    V ν a d b κ ε δ ≤ ENNReal.ofReal
      (mu a d*(Real.log (1/δ)+zPlus (q0 a d b κ ε) (tThr a d b κ))
        /klBer (q0 a d b κ ε) (tThr a d b κ)) := by
  let ρ : Measure Unit := Measure.dirac ()
  letI : IsProbabilityMeasure ρ := Measure.dirac.isProbabilityMeasure
  let R := sprtRule (W×Unit) (q0 a d b κ ε) (tThr a d b κ) δ
  obtain ⟨hs,hc,_,hbnd⟩ :=
    sprt_constructive_clauses (ν.prod ρ) ha ha1 hκ hε hεb hb hδ hd1
  unfold V
  exact (iInf_le_of_le Unit (iInf_le_of_le (inferInstance : MeasurableSpace Unit)
    (iInf_le_of_le ρ (iInf_le_of_le (inferInstance : IsProbabilityMeasure ρ)
      (iInf_le_of_le R (iInf_le_of_le ⟨hs,hc⟩ le_rfl)))))).trans hbnd

end PhysReaudit
end

section

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace PhysReaudit

def navigations : List Obs → List Bool
  | [] => []
  | .nav b :: h => b :: navigations h
  | _ :: h => navigations h

def TapeMatches (x : ℕ → Bool) (n : ℕ) (xs : List Bool) : Prop :=
  xs.length=n ∧ ∀ i<n, xs[i]?=some (x i)

theorem tapeMatches_append {x : ℕ → Bool} {n : ℕ} {xs : List Bool} (h : TapeMatches x n xs) :
    TapeMatches x (n+1) (xs++[x n]) := by
  obtain ⟨hl,hm⟩ := h
  constructor
  · simp [hl]
  · intro i hi
    by_cases H : i<n
    · rw [List.getElem?_append_left (by omega)]
      exact hm i H
    · have E : i=n := by omega
      subst i
      rw [List.getElem?_append_right (by omega)]
      simp [hl]

def RecordedTapes (x y : ℕ → Bool) (c : Cfg) : Prop :=
  TapeMatches x c.navUsed (navigations c.hist).reverse ∧
  TapeMatches y c.tgtUsed (targets c.hist).reverse

theorem recordedTapes_step (d : ℕ) (x y : ℕ → Bool) (s : Action) (c : Cfg)
    (h : RecordedTapes x y c) :
    RecordedTapes x y (step d x y s c) := by
  cases H : c.halted with
  | some _ => simpa [step,H] using h
  | none =>
    cases s with
    | accept => simpa [RecordedTapes,step,H] using h
    | stop => simpa [RecordedTapes,step,H] using h
    | setup => simpa [RecordedTapes,step,H,navigations,targets] using h
    | attempt =>
      cases P : c.pos with
      | none => simpa [RecordedTapes,step,H,P,navigations,targets] using h
      | some i =>
        by_cases I : i<d
        · exact ⟨by simpa [step,H,P,I,navigations] using tapeMatches_append h.1,
            by simpa [step,H,P,I,targets] using h.2⟩
        · exact ⟨by simpa [step,H,P,I,navigations] using h.1,
            by simpa [step,H,P,I,targets] using tapeMatches_append h.2⟩

theorem run_recordedTapes {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ)
    (w : W) (x y : ℕ → Bool) (n : ℕ) : RecordedTapes x y (run R d (w,x,y) n) := by
  induction n with
  | zero => simp [run,Cfg.init,RecordedTapes,TapeMatches,navigations,targets]
  | succ n ih => exact recordedTapes_step _ _ _ _ _ ih

def navRecord (c : Cfg) (i : ℕ) : Bool := ((navigations c.hist).reverse[i]?).getD false

def tgtRecord (c : Cfg) (i : ℕ) : Bool := ((targets c.hist).reverse[i]?).getD false

theorem tapeMatches_eq_record {x : ℕ → Bool} {n : ℕ} {xs : List Bool} (H : TapeMatches x n xs)
    (i : ℕ) (hi : i<n) : (xs[i]?).getD false=x i := by
  rw [H.2 i hi]
  rfl

/-- Each final state fixes every consumed observation. Under two
different target probabilities the feasible side values and the
navigation-prefix event are *the same*. -/
theorem run_eq_iff_recorded_cylinder {W : Type} [MeasurableSpace W] (R : Rule W) (d n : ℕ)
    (w : W) (x y : ℕ → Bool) (c : Cfg) :
    run R d (w,x,y) n=c ↔
      run R d (w,navRecord c,tgtRecord c) n=c ∧
      tapeFront c.navUsed x = tapeFront c.navUsed (navRecord c) ∧
      tapeFront c.tgtUsed y = tapeFront c.tgtUsed (tgtRecord c) := by
  constructor
  · intro H
    have H' := run_recordedTapes R d w x y n
    rw [H] at H'
    have N : ∀ i<c.navUsed, x i=navRecord c i :=
      fun i hi => (tapeMatches_eq_record H'.1 i hi).symm
    have T : ∀ i<c.tgtUsed, y i=tgtRecord c i :=
      fun i hi => (tapeMatches_eq_record H'.2 i hi).symm
    refine ⟨?_,funext (fun i => N i i.2),funext (fun i => T i i.2)⟩
    exact (run_eq_of_consumed R d w x y _ _ n
      (fun i hi => N i (H ▸ hi)) (fun i hi => T i (H ▸ hi))).symm.trans H
  · rintro ⟨H,N,T⟩
    exact (run_eq_of_consumed R d w (navRecord c) (tgtRecord c) x y n
      (fun i hi => (congrFun N (⟨i,H ▸ hi⟩ : Fin c.navUsed)).symm)
      (fun i hi => (congrFun T (⟨i,H ▸ hi⟩ : Fin c.tgtUsed)).symm)).symm.trans H

theorem law_run_atoms {W : Type} [MeasurableSpace W] (R : Rule W)
    (ν : Measure W) [IsProbabilityMeasure ν] {a q : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (d n : ℕ) (c : Cfg) :
    lawQ ν a q {ω | run R d ω n=c} =
      ν {w | run R d (w,navRecord c,tgtRecord c) n=c} *
        (iidFin a c.navUsed {tapeFront c.navUsed (navRecord c)} *
         iidFin q c.tgtUsed {tapeFront c.tgtUsed (tgtRecord c)}) := by
  letI : IsProbabilityMeasure (iidTape a) := iidTape_probability ha
  letI : IsProbabilityMeasure (iidTape q) := iidTape_probability hq
  have E : {ω : Omega W | run R d ω n=c} =
      {w | run R d (w,navRecord c,tgtRecord c) n=c} ×ˢ
        (((tapeFront c.navUsed) ⁻¹' {tapeFront c.navUsed (navRecord c)}) ×ˢ
         ((tapeFront c.tgtUsed) ⁻¹' {tapeFront c.tgtUsed (tgtRecord c)})) := by
    ext ω
    rcases ω with ⟨w,x,y⟩
    simp [run_eq_iff_recorded_cylinder R d n w x y c]
  rw [E]
  change (ν.prod ((iidTape a).prod (iidTape q))) _ = _
  rw [Measure.prod_prod,Measure.prod_prod]
  have F (m : ℕ) : Measurable (tapeFront m) :=
    measurable_pi_iff.mpr (fun k => measurable_pi_apply (k:ℕ))
  rw [←Measure.map_apply (F _) (measurableSet_singleton _),iidTape_map_front ha,
    ←Measure.map_apply (F _) (measurableSet_singleton _),iidTape_map_front hq]

end PhysReaudit
end

section

open MeasureTheory Set InformationTheory
open scoped ENNReal BigOperators
open LimitedPriceChanges.LowerBound (klBer)
namespace PhysReaudit

theorem bern_atom_likelihood {p t : ℝ} (hp : 0<p) (hpt : p<t) (ht : t<1) (b : Bool) :
    bern p {b} = ENNReal.ofReal (if b then p/t else (1-p)/(1-t)) * bern t {b} := by
  cases b
  · simp only [bern_false_mass, Bool.false_eq_true, if_false]
    rw [←ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
    congr 1
    rw [div_mul_cancel₀ _ (by linarith : 1-t ≠ 0)]
  · simp only [bern_true_mass,if_true]
    rw [←ENNReal.ofReal_mul (div_nonneg hp.le (hp.trans hpt).le)]
    congr 1
    rw [div_mul_cancel₀ _ (ne_of_gt (hp.trans hpt))]

theorem iidFin_ratio {p t : ℝ} (hp : 0<p) (hpt : p<t) (ht : t<1) (y : ℕ → Bool) (n : ℕ) :
    iidFin p n {tapeFront n y} =
      ENNReal.ofReal (Real.exp (sprtS p t y n))*iidFin t n {tapeFront n y} := by
  letI : IsProbabilityMeasure (bern p) := bern_probability ⟨hp.le,(hpt.trans ht).le⟩
  letI : IsProbabilityMeasure (bern t) := bern_probability ⟨(hp.trans hpt).le,ht.le⟩
  simp only [iidFin,Measure.pi_singleton]
  let f (i : ℕ) := if y i then p/t else (1-p)/(1-t)
  have H (i : Fin n) : bern p {tapeFront n y i} = ENNReal.ofReal (f i) * bern t {tapeFront n y i} :=
    bern_atom_likelihood hp hpt ht _
  simp_rw [H,Finset.prod_mul_distrib]
  congr 1
  rw [exp_sprtS_wealth hp hpt ht]
  change ∏ i : Fin n, ENNReal.ofReal (f i) =
    ENNReal.ofReal (1 * ∏ i ∈ Finset.range n, f i)
  rw [one_mul,←Fin.prod_univ_eq_prod_range f,ENNReal.ofReal_prod_of_nonneg]
  intro i _
  unfold f
  split <;> apply div_nonneg <;> linarith

theorem recorded_run_atom_ratio {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a p t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hp : 0<p) (hpt : p<t)
    (ht : t<1) (d n : ℕ) (c : Cfg) :
    lawQ ν a p {ω | run R d ω n=c} =
      ENNReal.ofReal (Real.exp (observedLog p t c))*lawQ ν a t {ω | run R d ω n=c} := by
  rw [law_run_atoms R ν ha ⟨hp.le,(hpt.trans ht).le⟩,
    law_run_atoms R ν ha ⟨(hp.trans hpt).le,ht.le⟩]
  let S : Set W := {w | run R d (w,navRecord c,tgtRecord c) n=c}
  by_cases H : S.Nonempty
  · obtain ⟨w,hw⟩ := H
    change run R d (w,navRecord c,tgtRecord c) n=c at hw
    have X := (targetHistory_run R d (w,navRecord c,tgtRecord c) n).2 (sprtIncr p t)
    rw [hw] at X
    have Y : observedLog p t c=sprtS p t (tgtRecord c) c.tgtUsed := X
    rw [iidFin_ratio hp hpt ht, Y]
    ac_rfl
  · have E : S=∅ := Set.not_nonempty_iff_eq_empty.mp H
    change ν S * _ = _ * (ν S * _)
    simp [E]

theorem recorded_run_withDensity {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a p t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hp : 0<p) (hpt : p<t)
    (ht : t<1) (d n : ℕ) :
    (lawQ ν a p).map (fun ω => run R d ω n) =
      ((lawQ ν a t).map (fun ω => run R d ω n)).withDensity
        (fun c => ENNReal.ofReal (Real.exp (observedLog p t c))) := by
  apply Measure.ext_of_singleton
  intro c
  rw [withDensity_apply _ (measurableSet_singleton c),lintegral_singleton]
  rw [Measure.map_apply (measurable_run R d n) (measurableSet_singleton c),
    Measure.map_apply (measurable_run R d n) (measurableSet_singleton c)]
  exact recorded_run_atom_ratio R ν ha hp hpt ht d n c

theorem kl_of_exp_density {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : X → ℝ)
    (fm : Measurable f) (fi : Integrable f P)
    (h : P=Q.withDensity (fun x => ENNReal.ofReal (Real.exp (f x)))) :
    klDiv P Q = ENNReal.ofReal (∫ x, f x ∂P) := by
  have H : P ≪ Q := h ▸ withDensity_absolutelyContinuous _ _
  have E : P.rnDeriv Q =ᵐ[Q] (fun x => ENNReal.ofReal (Real.exp (f x))) := by
    rw [h]
    exact Measure.rnDeriv_withDensity Q (fm.exp.ennreal_ofReal)
  have J : llr P Q =ᵐ[P] f := by
    filter_upwards [H.ae_le E] with x hx
    simp [llr,hx,ENNReal.toReal_ofReal (Real.exp_pos (f x)).le]
  rw [klDiv_of_ac_of_integrable H ((integrable_congr J).2 fi),integral_congr_ae J]
  simp

theorem recorded_run_kl {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a p t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hp : 0<p) (hpt : p<t)
    (ht : t<1) (d n : ℕ) :
    klDiv ((lawQ ν a p).map (fun ω => run R d ω n)) ((lawQ ν a t).map (fun ω => run R d ω n)) =
      ENNReal.ofReal (klBer p t*(∫ ω, countAt R d n ω ∂lawQ ν a p)) := by
  have hpI : p ∈ Icc (0:ℝ) 1 := ⟨hp.le,(hpt.trans ht).le⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨(hp.trans hpt).le,ht.le⟩
  letI : IsProbabilityMeasure (lawQ ν a p) := lawQ_probability_exact ν ha hpI
  letI : IsProbabilityMeasure (lawQ ν a t) := lawQ_probability_exact ν ha htI
  letI : IsProbabilityMeasure ((lawQ ν a p).map (fun ω => run R d ω n)) :=
    Measure.isProbabilityMeasure_map (measurable_run R d n).aemeasurable
  letI : IsProbabilityMeasure ((lawQ ν a t).map (fun ω => run R d ω n)) :=
    Measure.isProbabilityMeasure_map (measurable_run R d n).aemeasurable
  have M : Measurable (observedLog p t) := Measurable.of_discrete
  have I : Integrable (observedLog p t) ((lawQ ν a p).map (fun ω => run R d ω n)) :=
    (integrable_map_measure M.aestronglyMeasurable (measurable_run R d n).aemeasurable).2
      (integrable_observedLog _ R p t d n)
  rw [kl_of_exp_density _ _ _ M I (recorded_run_withDensity R ν ha hp hpt ht d n),
    integral_map (measurable_run R d n).aemeasurable M.aestronglyMeasurable,
    expected_observedLog_eq R ν ha hpI p t d n]
  simp [logDrift,klBer,sprtIncr,zMinus,zPlus]

end PhysReaudit
end

section

open MeasureTheory Set InformationTheory
open scoped ENNReal
open LimitedPriceChanges.LowerBound (klBer)
namespace PhysReaudit

theorem bern_kl_exact {p t : ℝ} (hp : 0<p) (hp1 : p<1) (ht : 0<t) (ht1 : t<1) :
    klDiv (bern p) (bern t) = ENNReal.ofReal (klBer p t) := by
  let f (b : Bool) := sprtIncr p t b
  letI : IsProbabilityMeasure (bern p) := bern_probability ⟨hp.le,hp1.le⟩
  letI : IsProbabilityMeasure (bern t) := bern_probability ⟨ht.le,ht1.le⟩
  have H : bern p = (bern t).withDensity (fun b => ENNReal.ofReal (Real.exp (f b))) := by
    apply Measure.ext_of_singleton
    intro b
    rw [withDensity_apply _ (measurableSet_singleton _),lintegral_singleton]
    cases b
    · simp [f,sprtIncr,zPlus,Real.exp_log (div_pos (by linarith : 0<1-p) (by linarith : 0<1-t)),
        bern_false_mass]
      rw [←ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
      rw [div_mul_cancel₀ _ (by linarith : 1-t ≠ 0)]
    · simp [f,sprtIncr,zMinus,Real.exp_log (div_pos hp ht),bern_true_mass]
      rw [←ENNReal.ofReal_mul (div_nonneg hp.le ht.le),div_mul_cancel₀ _ ht.ne']
  rw [kl_of_exp_density _ _ _ Measurable.of_discrete Integrable.of_finite H,
    integral_bern_exact ⟨hp.le,hp1.le⟩]
  simp [f,klBer,sprtIncr,zMinus,zPlus]

theorem klBer_deriv_left {p t : ℝ} (hp : 0<p) (hp1 : p<1) (ht : 0<t) (ht1 : t<1) :
    HasDerivAt (fun x => klBer x t)
      (Real.log (p/t)-Real.log ((1-p)/(1-t))) p := by
  have H : HasDerivAt (fun x : ℝ => x) 1 p := hasDerivAt_id p
  have J : HasDerivAt (fun x : ℝ => 1-x) (-1) p := by
    simpa using H.const_sub (1:ℝ)
  have F := H.mul ((H.div_const t).log (div_pos hp ht).ne')
  have G := J.mul ((J.div_const (1-t)).log
    (div_pos (sub_pos.mpr hp1) (sub_pos.mpr ht1)).ne')
  have K : 1*Real.log (p/t)+p*(1/t/(p/t))+
      ((-1)*Real.log ((1-p)/(1-t))+(1-p)*((-1)/(1-t)/((1-p)/(1-t)))) =
        Real.log (p/t)-Real.log ((1-p)/(1-t)) := by
    field_simp [hp.ne',ht.ne',show 1-p ≠ 0 by linarith,show 1-t ≠ 0 by linarith]
    <;> ring
  have I : HasDerivAt (fun x => klBer x t)
      (1*Real.log (p/t)+p*(1/t/(p/t))+
      ((-1)*Real.log ((1-p)/(1-t))+(1-p)*((-1)/(1-t)/((1-p)/(1-t))))) p := by
    rw [show (fun x => klBer x t) = ((fun x : ℝ => x) * (fun x => Real.log (x/t))) +
      ((fun x => 1-x) * (fun x => Real.log ((1-x)/(1-t)))) by rfl]
    exact F.add G
  rw [K] at I
  exact I

theorem klBer_deriv_right {p t : ℝ} (hp : 0<p) (hp1 : p<1) (ht : 0<t) (ht1 : t<1) :
    HasDerivAt (fun x => klBer p x) ((t-p)/(t*(1-t))) t := by
  have H : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have J : HasDerivAt (fun x : ℝ => 1-x) (-1) t := by
    simpa using H.const_sub (1:ℝ)
  have F := (((hasDerivAt_const t p).div H ht.ne').log (div_pos hp ht).ne').const_mul p
  have G := (((hasDerivAt_const t (1-p)).div J (by linarith : 1-t ≠ 0)).log
    (div_pos (sub_pos.mpr hp1) (sub_pos.mpr ht1)).ne').const_mul (1-p)
  have K : p*((0*t-p*1)/t^2/(p/t))+
      (1-p)*((0*(1-t)-(1-p)*(-1))/(1-t)^2/((1-p)/(1-t))) = (t-p)/(t*(1-t)) := by
    field_simp [hp.ne',ht.ne',show 1-p ≠ 0 by linarith,show 1-t ≠ 0 by linarith]
    <;> ring
  have I : HasDerivAt (fun x => klBer p x)
      (p*((0*t-p*1)/t^2/(p/t))+(1-p)*((0*(1-t)-(1-p)*(-1))/(1-t)^2/((1-p)/(1-t)))) t := by
    rw [show (fun x => klBer p x) = (fun x => p*Real.log (p/x)) +
      (fun x => (1-p)*Real.log ((1-p)/(1-x))) by rfl]
    exact F.add G
  rw [K] at I
  exact I

theorem klBer_mono_left {x y t : ℝ} (ht : 0<t) (htx : t<x) (hxy : x≤y) (hy : y<1) :
    klBer x t ≤ klBer y t := by
  have ht1 := htx.trans_le (hxy.trans hy.le)
  have H (z : ℝ) (hz : z ∈ Ioo t 1) :
      HasDerivAt (fun x => klBer x t) (Real.log (z/t)-Real.log ((1-z)/(1-t))) z :=
    klBer_deriv_left (ht.trans hz.1) hz.2 ht ht1
  have M : StrictMonoOn (fun x => klBer x t) (Ioo t 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo t 1)
    · exact fun z hz => (H z hz).continuousAt.continuousWithinAt
    · intro z hz
      have hz' : z ∈ Ioo t 1 := interior_subset hz
      rw [(H z hz').deriv,sub_pos]
      apply Real.log_lt_log (div_pos (by linarith [hz'.2]) (by linarith))
      apply lt_of_lt_of_le ((div_lt_iff₀ (sub_pos.mpr ht1)).mpr (by linarith [hz'.1]) : (1-z)/(1-t)<1)
      exact (le_div_iff₀ ht).mpr (by linarith [hz'.1])
  exact M.monotoneOn ⟨htx,hxy.trans_lt hy⟩ ⟨htx.trans_le hxy,hy⟩ hxy

theorem klBer_anti_right {p x y : ℝ} (hx : 0<x) (hxy : x≤y) (hyp : y<p) (hp : p<1) :
    klBer p y ≤ klBer p x := by
  have hp0 := hx.trans_le (hxy.trans hyp.le)
  have H (z : ℝ) (hz : z ∈ Ioo 0 p) :
      HasDerivAt (fun x => klBer p x) ((z-p)/(z*(1-z))) z :=
    klBer_deriv_right hp0 hp hz.1 (hz.2.trans hp)
  have M : StrictAntiOn (fun x => klBer p x) (Ioo 0 p) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 p)
    · exact fun z hz => (H z hz).continuousAt.continuousWithinAt
    · intro z hz
      have hz' : z ∈ Ioo 0 p := interior_subset hz
      rw [(H z hz').deriv]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hz'.2)
        (mul_pos hz'.1 (sub_pos.mpr (hz'.2.trans hp)))
  exact M.antitoneOn ⟨hx,hxy.trans_lt hyp⟩ ⟨hx.trans_le hxy,hyp⟩ hxy

end PhysReaudit
end

section

open MeasureTheory Set InformationTheory
open scoped ENNReal
open LimitedPriceChanges.LowerBound (klBer)
namespace PhysReaudit

def acceptBit (c : Cfg) : Bool := decide (c.halted=some true)

def acceptAt {W : Type} [MeasurableSpace W] (R : Rule W) (d n : ℕ) : Set (Omega W) :=
  {ω | (run R d ω n).halted = some true}

theorem measurable_acceptAt {W : Type} [MeasurableSpace W] (R : Rule W) (d n : ℕ) :
    MeasurableSet (acceptAt R d n) := by
  change MeasurableSet ((fun ω : Omega W => run R d ω n) ⁻¹' {c | c.halted=some true})
  exact (measurable_run R d n) (by trivial)

theorem acceptAt_mono {W : Type} [MeasurableSpace W] (R : Rule W) (d : ℕ) :
    Monotone (acceptAt R d) := by
  intro i j h ω H
  have E : j=i+(j-i) := by omega
  change (run R d ω j).halted=some true
  rw [E,after_halt_const R d i ω (by rw [show (run R d ω i).halted=some true from H]; decide)]
  exact H

theorem acceptAt_iSup {W : Type} [MeasurableSpace W] (R : Rule W) (P : Measure (Omega W)) (d : ℕ) :
    P {ω | accepts R d ω} = ⨆ n, P (acceptAt R d n) := by
  rw [show {ω : Omega W | accepts R d ω} = ⋃ n, acceptAt R d n by ext; simp [accepts,acceptAt],
    (acceptAt_mono R d).measure_iUnion]

theorem acceptBit_map {W : Type} [MeasurableSpace W] (R : Rule W)
    (P : Measure (Omega W)) [IsProbabilityMeasure P] (d n : ℕ) :
    (P.map (fun ω => run R d ω n)).map acceptBit = bern (P (acceptAt R d n)).toReal := by
  have M : Measurable acceptBit := Measurable.of_discrete
  rw [Measure.map_map M (measurable_run R d n)]
  have F : Measurable (acceptBit ∘ fun ω => run R d ω n) := M.comp (measurable_run _ _ _)
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply F (measurableSet_singleton _)]
  cases b
  · have E : (acceptBit ∘ fun ω => run R d ω n) ⁻¹' {false} = (acceptAt R d n)ᶜ := by
      ext ω; simp [acceptBit,acceptAt]
    rw [E,measure_compl (measurable_acceptAt R d n) (measure_ne_top _ _),measure_univ,
      bern_false_mass,ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have E : (acceptBit ∘ fun ω => run R d ω n) ⁻¹' {true} = acceptAt R d n := by
      ext ω; simp [acceptBit,acceptAt]
    rw [E,bern_true_mass,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem run_laws_equiv {W : Type} [MeasurableSpace W] (R : Rule W)
    (ν : Measure W) [IsProbabilityMeasure ν] {a p t : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hp : 0<p) (hpt : p<t) (ht : t<1) (d n : ℕ) :
    let P := (lawQ ν a p).map (fun ω => run R d ω n)
    let Q := (lawQ ν a t).map (fun ω => run R d ω n)
    P ≪ Q ∧ Q ≪ P := by
  letI : IsProbabilityMeasure (lawQ ν a t) := lawQ_probability_exact ν ha ⟨(hp.trans hpt).le,ht.le⟩
  letI : IsProbabilityMeasure ((lawQ ν a t).map (fun ω => run R d ω n)) :=
    Measure.isProbabilityMeasure_map (measurable_run R d n).aemeasurable
  rw [recorded_run_withDensity R ν ha hp hpt ht d n]
  exact ⟨withDensity_absolutelyContinuous _ _,withDensity_absolutelyContinuous'
    Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun _ => ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))⟩

/-- At every finite decision count the binary acceptance information is
bounded by the expected number of actual target observations. -/
theorem finite_accept_kl_le {W : Type} [MeasurableSpace W] (R : Rule W)
    (ν : Measure W) [IsProbabilityMeasure ν] {a p t : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hp : 0<p) (hpt : p<t) (ht : t<1) (d n : ℕ)
    (hP : 0 < lawQ ν a p (acceptAt R d n)) (hQ : lawQ ν a t (acceptAt R d n) < 1) :
    let P := lawQ ν a p
    let Q := lawQ ν a t
    let x := (P (acceptAt R d n)).toReal
    let y := (Q (acceptAt R d n)).toReal
    0 < x ∧ x<1 ∧ 0<y ∧ y<1 ∧
      ENNReal.ofReal (klBer x y) ≤
        ENNReal.ofReal (klBer p t) * expTargets R ν a d p := by
  let P := lawQ ν a p
  let Q := lawQ ν a t
  letI : IsProbabilityMeasure P := lawQ_probability_exact ν ha ⟨hp.le,(hpt.trans ht).le⟩
  letI : IsProbabilityMeasure Q := lawQ_probability_exact ν ha ⟨(hp.trans hpt).le,ht.le⟩
  let s := acceptAt R d n
  let g (ω : Omega W) := run R d ω n
  let z : Set Cfg := {c | c.halted=some true}
  have Mg : Measurable g := measurable_run R d n
  have mz : MeasurableSet z := by trivial
  have E : g ⁻¹' z = s := rfl
  have Pz : (P.map g) z = P s := by rw [Measure.map_apply Mg mz,E]
  have Qz : (Q.map g) z = Q s := by rw [Measure.map_apply Mg mz,E]
  have Pc : (P.map g) zᶜ = P sᶜ := by rw [Measure.map_apply Mg mz.compl,Set.preimage_compl,E]
  have Qc : (Q.map g) zᶜ = Q sᶜ := by rw [Measure.map_apply Mg mz.compl,Set.preimage_compl,E]
  have ⟨H₁,H₂⟩ := run_laws_equiv R ν ha hp hpt ht d n
  have y0 : 0 < Q s := by
    by_contra hn
    have HZ : Q s=0 := le_antisymm (le_of_not_gt hn) zero_le
    have a := H₁ (s := z) (Qz.trans HZ)
    rw [Pz] at a
    exact (ne_of_gt hP) a
  have x1 : P s < 1 := by
    by_contra hn
    have HZ : P s=1 := le_antisymm prob_le_one (le_of_not_gt hn)
    have Cp : P sᶜ=0 := by
      rw [measure_compl (measurable_acceptAt R d n) (measure_ne_top _ _),measure_univ,HZ,tsub_self]
    have a := H₂ (s := zᶜ) (Pc.trans Cp)
    rw [Qc,measure_compl (measurable_acceptAt R d n) (measure_ne_top _ _),measure_univ] at a
    exact (not_le_of_gt hQ) (tsub_eq_zero_iff_le.mp a)
  have x0r : 0 < (P s).toReal := ENNReal.toReal_pos (ne_of_gt hP) (measure_ne_top _ _)
  have y0r : 0 < (Q s).toReal := ENNReal.toReal_pos (ne_of_gt y0) (measure_ne_top _ _)
  have x1r : (P s).toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.one_ne_top).mpr x1
  have y1r : (Q s).toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal (measure_ne_top Q _) ENNReal.one_ne_top).mpr hQ
  refine ⟨x0r,x1r,y0r,y1r,?_⟩
  have L := klDiv_map_le (μ := P.map g) (ν := Q.map g) (Measurable.of_discrete : Measurable acceptBit)
  change klDiv ((P.map (fun ω => run R d ω n)).map acceptBit)
    ((Q.map (fun ω => run R d ω n)).map acceptBit) ≤ _ at L
  rw [acceptBit_map,acceptBit_map,bern_kl_exact x0r x1r y0r y1r] at L
  have K := recorded_run_kl R ν ha hp hpt ht d n
  change klDiv (P.map g) (Q.map g) = _ at K
  rw [K] at L
  have M : ENNReal.ofReal (∫ ω, countAt R d n ω ∂P) ≤ expTargets R ν a d p := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_countAt P R d n) (ae_of_all _ fun _ => by positivity)]
    unfold expTargets targetCount
    simp only [ENat.toENNReal_iSup, ENat.toENNReal_coe]
    exact lintegral_mono (fun ω => by simpa [countAt] using
      (le_iSup (fun j => ((run R d ω j).tgtUsed:ENNReal)) n))
  have D := kl_positive hp hpt ht
  rw [ENNReal.ofReal_mul D.le] at L
  exact L.trans (mul_le_mul_right M _)

end PhysReaudit
end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open LimitedPriceChanges.LowerBound (klBer)
namespace PhysReaudit

theorem finite_decisions_information_lower {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a p t δ : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hp : 0<p) (hpt : p<t) (ht : t<1)
    (hδ : 0<δ) (hδ2 : δ<1/2) (d : ℕ)
    (hgood : ENNReal.ofReal (1-δ) ≤ lawQ ν a p {ω | accepts R d ω})
    (hbad : lawQ ν a t {ω | accepts R d ω} ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (klBer (1-δ) δ) ≤ ENNReal.ofReal (klBer p t) * expTargets R ν a d p := by
  let P := lawQ ν a p
  let Q := lawQ ν a t
  letI : IsProbabilityMeasure P := lawQ_probability_exact ν ha ⟨hp.le,(hpt.trans ht).le⟩
  letI : IsProbabilityMeasure Q := lawQ_probability_exact ν ha ⟨(hp.trans hpt).le,ht.le⟩
  have E (s : ℝ) (hs : δ<s) (hs1 : s<1-δ) :
      ENNReal.ofReal (klBer s δ) ≤ ENNReal.ofReal (klBer p t) * expTargets R ν a d p := by
    have Hs : ENNReal.ofReal s < ⨆ n, P (acceptAt R d n) := by
      rw [←acceptAt_iSup R P d]
      exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0<1-δ)).mpr hs1).trans_le hgood
    obtain ⟨n,hn⟩ := lt_iSup_iff.mp Hs
    have Hz : 0 < P (acceptAt R d n) :=
      (ENNReal.ofReal_pos.mpr (hδ.trans hs)).trans hn
    have Hbad : Q (acceptAt R d n) ≤ ENNReal.ofReal δ :=
      (measure_mono (show acceptAt R d n ⊆ {ω : Omega W | accepts R d ω} from
        fun _ hx => ⟨n,hx⟩)).trans hbad
    have Hq : Q (acceptAt R d n) < 1 := Hbad.trans_lt (by
      rw [←ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith))
    obtain ⟨x0,x1,y0,y1,K⟩ := finite_accept_kl_le R ν ha hp hpt ht d n Hz Hq
    let x := (P (acceptAt R d n)).toReal
    let y := (Q (acceptAt R d n)).toReal
    have sx : s≤x := by
      have U := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top P _)).mpr hn.le
      simpa [x,ENNReal.toReal_ofReal (hδ.trans hs).le] using U
    have yd : y≤δ := by
      have U := (ENNReal.toReal_le_toReal (measure_ne_top Q _) ENNReal.ofReal_ne_top).mpr Hbad
      simpa [y,ENNReal.toReal_ofReal hδ.le] using U
    have F := (klBer_mono_left hδ hs sx x1).trans (klBer_anti_right y0 yd (hs.trans_le sx) x1)
    exact (ENNReal.ofReal_le_ofReal F).trans K
  have hδ1 : δ<1 := by linarith
  have hbase : 0<1-δ := by linarith
  have hbase1 : 1-δ<1 := by linarith
  have C : ContinuousAt (fun s => ENNReal.ofReal (klBer s δ)) (1-δ) :=
    ENNReal.continuous_ofReal.continuousAt.comp (klBer_deriv_left hbase hbase1 hδ hδ1).continuousAt
  have EV : ∀ᶠ s in 𝓝[<] (1-δ), δ<s ∧ s<1-δ :=
    ((eventually_gt_nhds (by linarith : δ<1-δ)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  exact le_of_tendsto C.continuousWithinAt (EV.mono fun s hs => E s hs.1 hs.2)

theorem good_margin_at_q0 {a b κ ε : ℝ} {d : ℕ} (ha : 0<a) (hκ : 0<κ) :
    Delta a d b κ (q0 a d b κ ε) = ε := by
  have h : κ*a^d ≠ 0 := (mul_pos hκ (pow_pos ha _)).ne'
  unfold Delta q0
  field_simp [h]
  <;> ring

theorem bad_margin_above_threshold {a b κ q : ℝ} {d : ℕ} (ha : 0<a) (hκ : 0<κ)
    (h : tThr a d b κ < q) : Delta a d b κ q < 0 := by
  have H := (div_lt_iff₀ (mul_pos hκ (pow_pos ha d))).mp h
  unfold Delta
  nlinarith only [H]

theorem exact_threshold_information_lower {W : Type} [MeasurableSpace W] (R : Rule W)
    (ν : Measure W) [IsProbabilityMeasure ν] {a b κ ε δ : ℝ} {d : ℕ}
    (ha : 0<a) (ha1 : a≤1) (hκ : 0<κ) (hε : 0<ε) (hεb : ε<b) (hb : b<κ*a^d)
    (hδ : 0<δ) (hδ2 : δ<1/2)
    (hs : IsSound R ν a d b κ δ) (hc : IsComplete R ν a d b κ ε δ) :
    let p := q0 a d b κ ε
    let t := tThr a d b κ
    ENNReal.ofReal (klBer (1-δ) δ) ≤ ENNReal.ofReal (klBer p t) * expTargets R ν a d p := by
  obtain ⟨hp,hpt,ht⟩ := threshold_chain (d := d) ha hκ hε hεb hb
  let p := q0 a d b κ ε
  let t := tThr a d b κ
  change ENNReal.ofReal (klBer (1-δ) δ) ≤ ENNReal.ofReal (klBer p t) * expTargets R ν a d p
  have Hgood : ENNReal.ofReal (1-δ) ≤ lawQ ν a p {ω | accepts R d ω} :=
    hc p ⟨hp.le,(hpt.trans ht).le⟩ (by rw [good_margin_at_q0 ha hκ])
  have E (z : ℝ) (hz : t<z) (hz1 : z<1) :
      ENNReal.ofReal (klBer (1-δ) δ) ≤ ENNReal.ofReal (klBer p z) * expTargets R ν a d p := by
    apply finite_decisions_information_lower R ν ⟨ha.le,ha1⟩ hp (hpt.trans hz) hz1 hδ hδ2 d Hgood
    exact hs z ⟨(hp.trans (hpt.trans hz)).le,hz1.le⟩ (bad_margin_above_threshold ha hκ hz)
  have C : ContinuousAt (fun z => ENNReal.ofReal (klBer p z)) t :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (klBer_deriv_right hp (hpt.trans ht) (hp.trans hpt) ht).continuousAt
  have L : Tendsto (fun z => ENNReal.ofReal (klBer p z)*expTargets R ν a d p) (𝓝[>] t)
      (𝓝 (ENNReal.ofReal (klBer p t)*expTargets R ν a d p)) :=
    ENNReal.Tendsto.mul_const C.continuousWithinAt
      (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (kl_positive hp hpt ht))))
  have EV : ∀ᶠ z in 𝓝[>] t, t<z ∧ z<1 := by
    apply Filter.Eventually.and
    · exact (self_mem_nhdsWithin : Ioi t ∈ 𝓝[>] t)
    · exact (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds
  exact ge_of_tendsto L (EV.mono fun z hz => E z hz.1 hz.2)

theorem every_valid_rule_cost_lower {W : Type} [MeasurableSpace W] (R : Rule W)
    (ν : Measure W) [IsProbabilityMeasure ν] {a b κ ε δ : ℝ} {d : ℕ}
    (ha : 0<a) (ha1 : a≤1) (hκ : 0<κ) (hε : 0<ε) (hεb : ε<b) (hb : b<κ*a^d)
    (hδ : 0<δ) (hδ2 : δ<1/2)
    (hs : IsSound R ν a d b κ δ) (hc : IsComplete R ν a d b κ ε δ) :
    let p := q0 a d b κ ε
    let t := tThr a d b κ
    ENNReal.ofReal (mu a d*klBer (1-δ) δ/klBer p t) ≤ expCost R ν a d p := by
  obtain ⟨hp,hpt,ht⟩ := threshold_chain (d := d) ha hκ hε hεb hb
  let p := q0 a d b κ ε
  let t := tThr a d b κ
  let D := klBer p t
  have Dp : 0<D := kl_positive hp hpt ht
  have K : ENNReal.ofReal (klBer (1-δ) δ) ≤ ENNReal.ofReal D * expTargets R ν a d p :=
    exact_threshold_information_lower R ν ha ha1 hκ hε hεb hb hδ hδ2 hs hc
  have N : ENNReal.ofReal (klBer (1-δ) δ)/ENNReal.ofReal D ≤ expTargets R ν a d p :=
    (ENNReal.div_le_iff' (ne_of_gt (ENNReal.ofReal_pos.mpr Dp)) ENNReal.ofReal_ne_top).mpr K
  have C := expected_cost_ge_targets R ν ha ha1 ⟨hp.le,(hpt.trans ht).le⟩ d
  change ENNReal.ofReal (mu a d*klBer (1-δ) δ/D) ≤ _
  rw [mul_div_assoc,ENNReal.ofReal_mul (zero_le_one.trans (mu_ge_one ha ha1 d)),
    ENNReal.ofReal_div_of_pos Dp]
  exact (mul_le_mul_right N _).trans C

theorem minimax_lower_exact {W : Type} [MeasurableSpace W] (ν : Measure W)
    [IsProbabilityMeasure ν] {a b κ ε δ : ℝ} {d : ℕ}
    (ha : 0<a) (ha1 : a≤1) (hκ : 0<κ) (hε : 0<ε) (hεb : ε<b) (hb : b<κ*a^d)
    (hδ : 0<δ) (hδ2 : δ<1/2) :
    ENNReal.ofReal (mu a d*klBer (1-δ) δ/klBer (q0 a d b κ ε) (tThr a d b κ)) ≤
      V ν a d b κ ε δ := by
  obtain ⟨hp,_,_⟩ := threshold_chain (d := d) ha hκ hε hεb hb
  unfold V
  refine le_iInf fun U => le_iInf fun mU => le_iInf fun ρ => le_iInf fun hρ =>
    le_iInf fun R => le_iInf fun H => ?_
  letI : MeasurableSpace U := mU
  letI : IsProbabilityMeasure ρ := hρ
  exact (every_valid_rule_cost_lower R (ν.prod ρ) ha ha1 hκ hε hεb hb hδ hδ2 H.1 H.2).trans
    (le_iSup₂ (f := fun q (_ : q ∈ Icc (0:ℝ) (q0 a d b κ ε)) => expCost R (ν.prod ρ) a d q)
      (q0 a d b κ ε) ⟨hp.le,le_rfl⟩)

end PhysReaudit
end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open LimitedPriceChanges.LowerBound (klBer)
namespace PhysReaudit

theorem klBer_complement (p t : ℝ) : klBer (1-p) (1-t)=klBer p t := by
  simp [klBer]
  ring

theorem kl_flip_formula {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) :
    klBer (1-δ) δ = (1-2*δ)*(Real.log (1/δ)+Real.log (1-δ)) := by
  unfold klBer
  have E : 1-(1-δ)=δ := by ring
  rw [E, Real.log_div (sub_ne_zero.mpr hδ1.ne') hδ.ne',
    Real.log_div hδ.ne' (sub_ne_zero.mpr hδ1.ne'),
    one_div,Real.log_inv]
  ring

theorem log_inv_tends_to_top : Tendsto (fun δ : ℝ => Real.log (1/δ)) (𝓝[>]0) atTop := by
  simpa only [one_div,Real.log_inv,Function.comp_def] using (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

theorem kl_over_log_limit :
    Tendsto (fun δ : ℝ => klBer (1-δ) δ/Real.log (1/δ)) (𝓝[>]0) (𝓝 1) := by
  have I : Tendsto (fun δ : ℝ => (Real.log (1/δ))⁻¹) (𝓝[>]0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp log_inv_tends_to_top
  have F : Tendsto (fun δ : ℝ => 1-2*δ) (𝓝[>]0) (𝓝 1) := by
    have H : ContinuousAt (fun δ : ℝ => 1-2*δ) 0 :=
      continuousAt_const.sub (continuousAt_id.const_mul _)
    simpa [ContinuousWithinAt] using H.continuousWithinAt (s := Ioi (0:ℝ))
  have J : Tendsto (fun δ : ℝ => Real.log (1-δ)) (𝓝[>]0) (𝓝 0) := by
    have H : ContinuousAt (fun δ : ℝ => Real.log (1-δ)) 0 :=
      (continuousAt_const.sub continuousAt_id).log (by norm_num)
    simpa [ContinuousWithinAt] using H.continuousWithinAt (s := Ioi (0:ℝ))
  have L : Tendsto (fun δ : ℝ => (1-2*δ)*(1+Real.log (1-δ)*(Real.log (1/δ))⁻¹))
      (𝓝[>]0) (𝓝 1) := by
    simpa using F.mul (tendsto_const_nhds (x := (1:ℝ)) |>.add (J.mul I))
  apply L.congr'
  have EV : ∀ᶠ δ : ℝ in 𝓝[>]0, 0<δ ∧ δ<1 := by
    apply Filter.Eventually.and
    · exact (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)
    · exact (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [EV] with δ hd
  rw [kl_flip_formula hd.1 hd.2]
  have H : Real.log (1/δ) ≠ 0 :=
    (Real.log_pos ((lt_div_iff₀ hd.1).mpr (by simpa using hd.2))).ne'
  field_simp [H]
  <;> ring

theorem shifted_log_over_log_limit (c : ℝ) :
    Tendsto (fun δ : ℝ => (Real.log (1/δ)+c)/Real.log (1/δ)) (𝓝[>]0) (𝓝 1) := by
  have I := tendsto_inv_atTop_zero.comp log_inv_tends_to_top
  have L : Tendsto (fun δ : ℝ => 1+c*(Real.log (1/δ))⁻¹) (𝓝[>]0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (I.const_mul c)
  apply L.congr'
  have EV : ∀ᶠ δ : ℝ in 𝓝[>]0, 0<δ ∧ δ<1 := by
    apply Filter.Eventually.and
    · exact (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)
    · exact (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [EV] with δ hd
  have H : Real.log (1/δ) ≠ 0 :=
    (Real.log_pos ((lt_div_iff₀ hd.1).mpr (by simpa using hd.2))).ne'
  field_simp [H]
  <;> ring

theorem minimax_limit_exact {W : Type} [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν]
    {a b κ ε : ℝ} {d : ℕ} (ha : 0<a) (ha1 : a≤1) (hκ : 0<κ)
    (hε : 0<ε) (hεb : ε<b) (hb : b<κ*a^d) :
    let p := q0 a d b κ ε
    let t := tThr a d b κ
    Tendsto (fun δ : ℝ => (V ν a d b κ ε δ).toReal/Real.log (1/δ)) (𝓝[>]0)
      (𝓝 (mu a d/klBer p t)) := by
  obtain ⟨hp,hpt,ht⟩ := threshold_chain (d := d) ha hκ hε hεb hb
  let p := q0 a d b κ ε
  let t := tThr a d b κ
  let D := klBer p t
  let C := mu a d/D
  have Dp : 0<D := kl_positive hp hpt ht
  have MC : 0≤C := div_nonneg (zero_le_one.trans (mu_ge_one ha ha1 d)) Dp.le
  let L (δ : ℝ) := C*(klBer (1-δ) δ / Real.log (1/δ))
  let U (δ : ℝ) := C*((Real.log (1/δ)+zPlus p t) / Real.log (1/δ))
  have LL : Tendsto L (𝓝[>]0) (𝓝 C) := by simpa [L] using kl_over_log_limit.const_mul C
  have UL : Tendsto U (𝓝[>]0) (𝓝 C) := by
    simpa [U] using (shifted_log_over_log_limit (zPlus p t)).const_mul C
  have EV : ∀ᶠ δ : ℝ in 𝓝[>]0, 0<δ ∧ δ<1/2 := by
    apply Filter.Eventually.and
    · exact (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)
    · exact (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds
  have both : ∀ᶠ δ : ℝ in 𝓝[>]0, L δ ≤ (V ν a d b κ ε δ).toReal/Real.log (1/δ) ∧
      (V ν a d b κ ε δ).toReal/Real.log (1/δ) ≤ U δ := by
    filter_upwards [EV] with δ ⟨hδ,hδ2⟩
    have hδ1 : δ<1 := by linarith
    have Lp : 0<Real.log (1/δ) := Real.log_pos ((lt_div_iff₀ hδ).mpr (by simpa using hδ1))
    have Kp : 0<klBer (1-δ) δ := by
      have K := kl_positive hδ (by linarith : δ<1-δ) (by linarith : 1-δ<1)
      rw [show klBer (1-δ) δ = klBer δ (1-δ) by simpa only [sub_sub_cancel] using klBer_complement δ (1-δ)]
      exact K
    have Zp : 0<zPlus p t := sprtIncr_false_pos hpt ht
    have low := minimax_lower_exact ν ha ha1 hκ hε hεb hb hδ hδ2
    have up := minimax_upper_exact ν ha ha1 hκ hε hεb hb hδ hδ1
    have Vf : V ν a d b κ ε δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top up
    have lowR := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top Vf).mpr low
    have upR := (ENNReal.toReal_le_toReal Vf ENNReal.ofReal_ne_top).mpr up
    change (ENNReal.ofReal (mu a d*klBer (1-δ) δ/D)).toReal ≤ _ at lowR
    change _ ≤ (ENNReal.ofReal (mu a d*(Real.log (1/δ)+zPlus p t)/D)).toReal at upR
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (zero_le_one.trans (mu_ge_one ha ha1 d)) Kp.le) Dp.le)]
      at lowR
    rw [ENNReal.toReal_ofReal (div_nonneg
      (mul_nonneg (zero_le_one.trans (mu_ge_one ha ha1 d)) (add_nonneg Lp.le Zp.le)) Dp.le)] at upR
    constructor
    · have E : L δ = mu a d*klBer (1-δ) δ/D/Real.log (1/δ) := by unfold L C; ring
      rw [E]
      exact div_le_div_of_nonneg_right lowR Lp.le
    · have E : U δ = mu a d*(Real.log (1/δ)+zPlus p t)/D/Real.log (1/δ) := by
        unfold U C; ring
      rw [E]
      exact div_le_div_of_nonneg_right upR Lp.le
  exact LL.squeeze' UL (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

end PhysReaudit
end

section

open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal BigOperators
open LimitedPriceChanges.LowerBound (klBer)
namespace PhysReaudit
theorem kl_nonneg_any {p t : ℝ} (hp : 0<p) (hp1 : p<1) (ht0 : 0<t) (ht : t<1) :
    0 ≤ klBer p t := by
  rcases lt_trichotomy p t with h|h|h
  · exact (kl_positive hp h ht).le
  · subst t
    simp [klBer,div_self hp.ne',div_self (sub_pos.mpr hp1).ne']
  · rw [←klBer_complement]
    exact (kl_positive (sub_pos.mpr hp1) (by linarith)
      (by linarith : 1-t<1)).le

theorem exp_sprtS_wealth_any {p t : ℝ} (hp : 0 < p) (hp1 : p<1) (ht0 : 0<t) (ht : t<1)
    (y : ℕ → Bool) (n : ℕ) :
    Real.exp (sprtS p t y n) = wealth (p/t) ((1-p)/(1-t)) 1 y n := by
  simp only [sprtS,wealth,one_mul,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases E : y i
  · have H : 0 < (1-p)/(1-t) := div_pos (by linarith) (by linarith)
    simp [E,sprtIncr,zPlus,Real.exp_log H]
  · have H : 0 < p/t := div_pos hp ht0
    simp [E,sprtIncr,zMinus,Real.exp_log H]

theorem bern_atom_likelihood_any {p t : ℝ} (hp : 0<p) (hp1 : p<1) (ht0 : 0<t) (ht : t<1) (b : Bool) :
    bern p {b} = ENNReal.ofReal (if b then p/t else (1-p)/(1-t)) * bern t {b} := by
  cases b
  · simp only [bern_false_mass, Bool.false_eq_true, if_false]
    rw [←ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
    congr 1
    rw [div_mul_cancel₀ _ (by linarith : 1-t ≠ 0)]
  · simp only [bern_true_mass,if_true]
    rw [←ENNReal.ofReal_mul (div_nonneg hp.le ht0.le)]
    congr 1
    rw [div_mul_cancel₀ _ (ne_of_gt ht0)]

theorem iidFin_ratio_any {p t : ℝ} (hp : 0<p) (hp1 : p<1) (ht0 : 0<t) (ht : t<1) (y : ℕ → Bool) (n : ℕ) :
    iidFin p n {tapeFront n y} =
      ENNReal.ofReal (Real.exp (sprtS p t y n))*iidFin t n {tapeFront n y} := by
  letI : IsProbabilityMeasure (bern p) := bern_probability ⟨hp.le,hp1.le⟩
  letI : IsProbabilityMeasure (bern t) := bern_probability ⟨ht0.le,ht.le⟩
  simp only [iidFin,Measure.pi_singleton]
  let f (i : ℕ) := if y i then p/t else (1-p)/(1-t)
  have H (i : Fin n) : bern p {tapeFront n y i} = ENNReal.ofReal (f i) * bern t {tapeFront n y i} :=
    bern_atom_likelihood_any hp hp1 ht0 ht _
  simp_rw [H,Finset.prod_mul_distrib]
  congr 1
  rw [exp_sprtS_wealth_any hp hp1 ht0 ht]
  change ∏ i : Fin n, ENNReal.ofReal (f i) =
    ENNReal.ofReal (1 * ∏ i ∈ Finset.range n, f i)
  rw [one_mul,←Fin.prod_univ_eq_prod_range f,ENNReal.ofReal_prod_of_nonneg]
  intro i _
  unfold f
  split <;> apply div_nonneg <;> linarith

theorem recorded_run_atom_ratio_any {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a p t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hp : 0<p) (hp1 : p<1) (ht0 : 0<t)
    (ht : t<1) (d n : ℕ) (c : Cfg) :
    lawQ ν a p {ω | run R d ω n=c} =
      ENNReal.ofReal (Real.exp (observedLog p t c))*lawQ ν a t {ω | run R d ω n=c} := by
  rw [law_run_atoms R ν ha ⟨hp.le,hp1.le⟩,
    law_run_atoms R ν ha ⟨ht0.le,ht.le⟩]
  let S : Set W := {w | run R d (w,navRecord c,tgtRecord c) n=c}
  by_cases H : S.Nonempty
  · obtain ⟨w,hw⟩ := H
    change run R d (w,navRecord c,tgtRecord c) n=c at hw
    have X := (targetHistory_run R d (w,navRecord c,tgtRecord c) n).2 (sprtIncr p t)
    rw [hw] at X
    have Y : observedLog p t c=sprtS p t (tgtRecord c) c.tgtUsed := X
    rw [iidFin_ratio_any hp hp1 ht0 ht, Y]
    ac_rfl
  · have E : S=∅ := Set.not_nonempty_iff_eq_empty.mp H
    change ν S * _ = _ * (ν S * _)
    simp [E]

theorem recorded_run_withDensity_any {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a p t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hp : 0<p) (hp1 : p<1) (ht0 : 0<t)
    (ht : t<1) (d n : ℕ) :
    (lawQ ν a p).map (fun ω => run R d ω n) =
      ((lawQ ν a t).map (fun ω => run R d ω n)).withDensity
        (fun c => ENNReal.ofReal (Real.exp (observedLog p t c))) := by
  apply Measure.ext_of_singleton
  intro c
  rw [withDensity_apply _ (measurableSet_singleton c),lintegral_singleton]
  rw [Measure.map_apply (measurable_run R d n) (measurableSet_singleton c),
    Measure.map_apply (measurable_run R d n) (measurableSet_singleton c)]
  exact recorded_run_atom_ratio_any R ν ha hp hp1 ht0 ht d n c

theorem recorded_run_kl_any {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a p t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hp : 0<p) (hp1 : p<1) (ht0 : 0<t)
    (ht : t<1) (d n : ℕ) :
    klDiv ((lawQ ν a p).map (fun ω => run R d ω n)) ((lawQ ν a t).map (fun ω => run R d ω n)) =
      ENNReal.ofReal (klBer p t*(∫ ω, countAt R d n ω ∂lawQ ν a p)) := by
  have hpI : p ∈ Icc (0:ℝ) 1 := ⟨hp.le,hp1.le⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le,ht.le⟩
  letI : IsProbabilityMeasure (lawQ ν a p) := lawQ_probability_exact ν ha hpI
  letI : IsProbabilityMeasure (lawQ ν a t) := lawQ_probability_exact ν ha htI
  letI : IsProbabilityMeasure ((lawQ ν a p).map (fun ω => run R d ω n)) :=
    Measure.isProbabilityMeasure_map (measurable_run R d n).aemeasurable
  letI : IsProbabilityMeasure ((lawQ ν a t).map (fun ω => run R d ω n)) :=
    Measure.isProbabilityMeasure_map (measurable_run R d n).aemeasurable
  have M : Measurable (observedLog p t) := Measurable.of_discrete
  have I : Integrable (observedLog p t) ((lawQ ν a p).map (fun ω => run R d ω n)) :=
    (integrable_map_measure M.aestronglyMeasurable (measurable_run R d n).aemeasurable).2
      (integrable_observedLog _ R p t d n)
  rw [kl_of_exp_density _ _ _ M I (recorded_run_withDensity_any R ν ha hp hp1 ht0 ht d n),
    integral_map (measurable_run R d n).aemeasurable M.aestronglyMeasurable,
    expected_observedLog_eq R ν ha hpI p t d n]
  simp [logDrift,klBer,sprtIncr,zMinus,zPlus]

theorem run_laws_equiv_any {W : Type} [MeasurableSpace W] (R : Rule W)
    (ν : Measure W) [IsProbabilityMeasure ν] {a p t : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hp : 0<p) (hp1 : p<1) (ht0 : 0<t) (ht : t<1) (d n : ℕ) :
    let P := (lawQ ν a p).map (fun ω => run R d ω n)
    let Q := (lawQ ν a t).map (fun ω => run R d ω n)
    P ≪ Q ∧ Q ≪ P := by
  letI : IsProbabilityMeasure (lawQ ν a t) := lawQ_probability_exact ν ha ⟨ht0.le,ht.le⟩
  letI : IsProbabilityMeasure ((lawQ ν a t).map (fun ω => run R d ω n)) :=
    Measure.isProbabilityMeasure_map (measurable_run R d n).aemeasurable
  rw [recorded_run_withDensity_any R ν ha hp hp1 ht0 ht d n]
  exact ⟨withDensity_absolutelyContinuous _ _,withDensity_absolutelyContinuous'
    Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun _ => ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))⟩

/-- At every finite decision count the binary acceptance information is
bounded by the expected number of actual target observations. -/
theorem finite_accept_kl_le_any {W : Type} [MeasurableSpace W] (R : Rule W)
    (ν : Measure W) [IsProbabilityMeasure ν] {a p t : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hp : 0<p) (hp1 : p<1) (ht0 : 0<t) (ht : t<1) (d n : ℕ)
    (hP : 0 < lawQ ν a p (acceptAt R d n)) (hQ : lawQ ν a t (acceptAt R d n) < 1) :
    let P := lawQ ν a p
    let Q := lawQ ν a t
    let x := (P (acceptAt R d n)).toReal
    let y := (Q (acceptAt R d n)).toReal
    0 < x ∧ x<1 ∧ 0<y ∧ y<1 ∧
      ENNReal.ofReal (klBer x y) ≤
        ENNReal.ofReal (klBer p t) * expTargets R ν a d p := by
  let P := lawQ ν a p
  let Q := lawQ ν a t
  letI : IsProbabilityMeasure P := lawQ_probability_exact ν ha ⟨hp.le,hp1.le⟩
  letI : IsProbabilityMeasure Q := lawQ_probability_exact ν ha ⟨ht0.le,ht.le⟩
  let s := acceptAt R d n
  let g (ω : Omega W) := run R d ω n
  let z : Set Cfg := {c | c.halted=some true}
  have Mg : Measurable g := measurable_run R d n
  have mz : MeasurableSet z := by trivial
  have E : g ⁻¹' z = s := rfl
  have Pz : (P.map g) z = P s := by rw [Measure.map_apply Mg mz,E]
  have Qz : (Q.map g) z = Q s := by rw [Measure.map_apply Mg mz,E]
  have Pc : (P.map g) zᶜ = P sᶜ := by rw [Measure.map_apply Mg mz.compl,Set.preimage_compl,E]
  have Qc : (Q.map g) zᶜ = Q sᶜ := by rw [Measure.map_apply Mg mz.compl,Set.preimage_compl,E]
  have ⟨H₁,H₂⟩ := run_laws_equiv_any R ν ha hp hp1 ht0 ht d n
  have y0 : 0 < Q s := by
    by_contra hn
    have HZ : Q s=0 := le_antisymm (le_of_not_gt hn) zero_le
    have a := H₁ (s := z) (Qz.trans HZ)
    rw [Pz] at a
    exact (ne_of_gt hP) a
  have x1 : P s < 1 := by
    by_contra hn
    have HZ : P s=1 := le_antisymm prob_le_one (le_of_not_gt hn)
    have Cp : P sᶜ=0 := by
      rw [measure_compl (measurable_acceptAt R d n) (measure_ne_top _ _),measure_univ,HZ,tsub_self]
    have a := H₂ (s := zᶜ) (Pc.trans Cp)
    rw [Qc,measure_compl (measurable_acceptAt R d n) (measure_ne_top _ _),measure_univ] at a
    exact (not_le_of_gt hQ) (tsub_eq_zero_iff_le.mp a)
  have x0r : 0 < (P s).toReal := ENNReal.toReal_pos (ne_of_gt hP) (measure_ne_top _ _)
  have y0r : 0 < (Q s).toReal := ENNReal.toReal_pos (ne_of_gt y0) (measure_ne_top _ _)
  have x1r : (P s).toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.one_ne_top).mpr x1
  have y1r : (Q s).toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal (measure_ne_top Q _) ENNReal.one_ne_top).mpr hQ
  refine ⟨x0r,x1r,y0r,y1r,?_⟩
  have L := klDiv_map_le (μ := P.map g) (ν := Q.map g) (Measurable.of_discrete : Measurable acceptBit)
  change klDiv ((P.map (fun ω => run R d ω n)).map acceptBit)
    ((Q.map (fun ω => run R d ω n)).map acceptBit) ≤ _ at L
  rw [acceptBit_map,acceptBit_map,bern_kl_exact x0r x1r y0r y1r] at L
  have K := recorded_run_kl_any R ν ha hp hp1 ht0 ht d n
  change klDiv (P.map g) (Q.map g) = _ at K
  rw [K] at L
  have M : ENNReal.ofReal (∫ ω, countAt R d n ω ∂P) ≤ expTargets R ν a d p := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_countAt P R d n) (ae_of_all _ fun _ => by positivity)]
    unfold expTargets targetCount
    simp only [ENat.toENNReal_iSup, ENat.toENNReal_coe]
    exact lintegral_mono (fun ω => by simpa [countAt] using
      (le_iSup (fun j => ((run R d ω j).tgtUsed:ENNReal)) n))
  have D := kl_nonneg_any hp hp1 ht0 ht
  rw [ENNReal.ofReal_mul D] at L
  exact L.trans (mul_le_mul_right M _)

theorem finite_decisions_information_lower_any {W : Type} [MeasurableSpace W] (R : Rule W) (ν : Measure W)
    [IsProbabilityMeasure ν] {a p t δ : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hp : 0<p) (hp1 : p<1) (ht0 : 0<t) (ht : t<1)
    (hδ : 0<δ) (hδ2 : δ<1/2) (d : ℕ)
    (hgood : ENNReal.ofReal (1-δ) ≤ lawQ ν a p {ω | accepts R d ω})
    (hbad : lawQ ν a t {ω | accepts R d ω} ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (klBer (1-δ) δ) ≤ ENNReal.ofReal (klBer p t) * expTargets R ν a d p := by
  let P := lawQ ν a p
  let Q := lawQ ν a t
  letI : IsProbabilityMeasure P := lawQ_probability_exact ν ha ⟨hp.le,hp1.le⟩
  letI : IsProbabilityMeasure Q := lawQ_probability_exact ν ha ⟨ht0.le,ht.le⟩
  have E (s : ℝ) (hs : δ<s) (hs1 : s<1-δ) :
      ENNReal.ofReal (klBer s δ) ≤ ENNReal.ofReal (klBer p t) * expTargets R ν a d p := by
    have Hs : ENNReal.ofReal s < ⨆ n, P (acceptAt R d n) := by
      rw [←acceptAt_iSup R P d]
      exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0<1-δ)).mpr hs1).trans_le hgood
    obtain ⟨n,hn⟩ := lt_iSup_iff.mp Hs
    have Hz : 0 < P (acceptAt R d n) :=
      (ENNReal.ofReal_pos.mpr (hδ.trans hs)).trans hn
    have Hbad : Q (acceptAt R d n) ≤ ENNReal.ofReal δ :=
      (measure_mono (show acceptAt R d n ⊆ {ω : Omega W | accepts R d ω} from
        fun _ hx => ⟨n,hx⟩)).trans hbad
    have Hq : Q (acceptAt R d n) < 1 := Hbad.trans_lt (by
      rw [←ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith))
    obtain ⟨x0,x1,y0,y1,K⟩ := finite_accept_kl_le_any R ν ha hp hp1 ht0 ht d n Hz Hq
    let x := (P (acceptAt R d n)).toReal
    let y := (Q (acceptAt R d n)).toReal
    have sx : s≤x := by
      have U := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top P _)).mpr hn.le
      simpa [x,ENNReal.toReal_ofReal (hδ.trans hs).le] using U
    have yd : y≤δ := by
      have U := (ENNReal.toReal_le_toReal (measure_ne_top Q _) ENNReal.ofReal_ne_top).mpr Hbad
      simpa [y,ENNReal.toReal_ofReal hδ.le] using U
    have F := (klBer_mono_left hδ hs sx x1).trans (klBer_anti_right y0 yd (hs.trans_le sx) x1)
    exact (ENNReal.ofReal_le_ofReal F).trans K
  have hδ1 : δ<1 := by linarith
  have hbase : 0<1-δ := by linarith
  have hbase1 : 1-δ<1 := by linarith
  have C : ContinuousAt (fun s => ENNReal.ofReal (klBer s δ)) (1-δ) :=
    ENNReal.continuous_ofReal.continuousAt.comp (klBer_deriv_left hbase hbase1 hδ hδ1).continuousAt
  have EV : ∀ᶠ s in 𝓝[<] (1-δ), δ<s ∧ s<1-δ :=
    ((eventually_gt_nhds (by linarith : δ<1-δ)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  exact le_of_tendsto C.continuousWithinAt (EV.mono fun s hs => E s hs.1 hs.2)

end PhysReaudit
end

open MeasureTheory
open LimitedPriceChanges.LowerBound (klBer)

open PhysReaudit

/-- **Change of measure for an arbitrary audit** (Q. Li, *When Can Physical Evidence Survive a World-Model Update?*, review revision of 3 November 2026 (sha256 a20c437b…), proof of Theorem 4, p.4 (PDF p.5), display
"Eq0N kl(q0, u) ≥ kl(1 − δ, δ)").

For every side law `ν`, every rule `R` (adaptive, with aborts and restarts, using old data and private
randomness), every `0 < δ < 1/2` and every pair of target parameters `x, y ∈ (0, 1)`: if `R` accepts with
probability at least `1 − δ` under `x` and at most `δ` under `y`, then
`E_x N · kl(x, y) ≥ kl(1 − δ, δ)`.

**Formalization Note** The paper applies it with `x = q₀` and a harmful `y = u > t`; here `x, y` are any
interior parameters. Computed in `ℝ≥0∞`, so `E_x N = ⊤` is allowed. -/
theorem solution {W : Type} [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν]
    (R : Rule W) {a : ℝ} {d : ℕ} (ha : 0 < a) (ha1 : a ≤ 1) {δ x y : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1 / 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hgood : ENNReal.ofReal (1 - δ) ≤ lawQ ν a x {ω | accepts R d ω})
    (hbad : lawQ ν a y {ω | accepts R d ω} ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (klBer (1 - δ) δ) ≤ expTargets R ν a d x * ENNReal.ofReal (klBer x y)  := by
  simpa only [mul_comm] using
    finite_decisions_information_lower_any R ν ⟨ha.le,ha1⟩ hx.1 hx.2 hy.1 hy.2 hδ hδ1 d hgood hbad
