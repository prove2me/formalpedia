-- Prove2me | solution 1 for CapacitatedInventory.Discounted.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:37:05.908555+00:00
-- url     : https://prove2.me/submissions/2533eecf-6360-497c-b5fc-d6d0484611a9

import Mathlib
import Definitions.hex_a8.hex_2d.Def_CapacitatedInventory_Discounted_Cycle
import Definitions.hex_10.hex_11.Def_CapacitatedInventory_Discounted_Model
import Definitions.hex_a8.hex_2a.Def_CapacitatedInventory_Discounted_FiniteHorizon
import Definitions.hex_71.hex_b0.Def_CapacitatedInventory_Discounted_InfiniteHorizon

section  -- helper module InvProb
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CapacitatedInventory.Discounted.InvProb

def cons (d : ℝ) (ω : ℕ → ℝ) : ℕ → ℝ := fun k => match k with
  | 0 => d
  | k + 1 => ω k

lemma measurable_cons : Measurable (fun p : ℝ × (ℕ → ℝ) => cons p.1 p.2) := by
  apply measurable_pi_lambda
  intro k
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

lemma finset_prod_split (s : Finset ℕ) (f : ℕ → ℝ≥0∞) :
    ∏ i ∈ s, f i = (if 0 ∈ s then f 0 else 1) *
      ∏ k ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), f (k + 1) := by
  classical
  set g : ℕ → ℝ≥0∞ := fun i => if i = 0 then 1 else f i
  have h1 : ∏ k ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), f (k + 1) = ∏ i ∈ s, g i := by
    rw [← Finset.prod_preimage Nat.succ s (Nat.succ_injective.injOn) g]
    · rfl
    · intro x _ hx
      have : x = 0 := by
        by_contra h
        exact hx ⟨x - 1, by simp; omega⟩
      simp [g, this]
  rw [h1]
  have h2 : ∀ i, f i = (if i = 0 then f 0 else 1) * g i := by
    intro i; by_cases h : i = 0 <;> simp [g, h]
  conv_lhs => rw [Finset.prod_congr rfl (fun i _ => h2 i)]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma map_cons : (μ.prod (iidSeqLaw μ)).map (fun p => cons p.1 p.2) = iidSeqLaw μ := by
  unfold iidSeqLaw
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_cons (.pi s.countable_toSet fun _ _ => ht _)]
  classical
  have hpre : (fun p : ℝ × (ℕ → ℝ) => cons p.1 p.2) ⁻¹' (Set.pi (↑s) t) =
      (if 0 ∈ s then t 0 else univ) ×ˢ
        Set.pi (↑(s.preimage Nat.succ (Nat.succ_injective.injOn))) (fun k => t (k + 1)) := by
    ext ⟨d, ω⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun k hk => h (k + 1) hk⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => rw [if_pos hi] at h0; exact h0
      | succ k => exact h1 k hi
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht _), finset_prod_split s (fun i => μ (t i))]
  congr 1
  split_ifs <;> simp

lemma lintegral_cons (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(iidSeqLaw μ) = ∫⁻ d, ∫⁻ ω, F (cons d ω) ∂(iidSeqLaw μ) ∂μ := by
  haveI : IsProbabilityMeasure (iidSeqLaw μ) := by unfold iidSeqLaw; infer_instance
  conv_lhs => rw [← map_cons μ]
  rw [lintegral_map hF measurable_cons]
  exact lintegral_prod _ (hF.comp measurable_cons).aemeasurable

lemma stateSeq_cons (π : ℕ → ℝ → ℝ) (x d : ℝ) (ω : ℕ → ℝ) :
    ∀ t, stateSeq dynamics π x (cons d ω) (t + 1) =
      stateSeq dynamics (fun t => π (t + 1)) (π 0 x - d) ω t
  | 0 => rfl
  | t + 1 => by
    have ih := stateSeq_cons π x d ω t
    show dynamics (stateSeq dynamics π x (cons d ω) (t + 1))
        (π (t + 1) (stateSeq dynamics π x (cons d ω) (t + 1))) (cons d ω (t + 1)) =
      dynamics (stateSeq dynamics (fun t => π (t + 1)) (π 0 x - d) ω t)
        (π (t + 1) (stateSeq dynamics (fun t => π (t + 1)) (π 0 x - d) ω t)) (ω t)
    rw [ih]; rfl

lemma measurable_stateSeq (π : ℕ → ℝ → ℝ) (hπ : ∀ t, Measurable (π t)) (x : ℝ) :
    ∀ t, Measurable (fun ω => stateSeq dynamics π x ω t)
  | 0 => measurable_const
  | t + 1 => by
    have ih := measurable_stateSeq π hπ x t
    show Measurable (fun ω => π t (stateSeq dynamics π x ω t) - ω t)
    exact ((hπ t).comp ih).sub (measurable_pi_apply t)

end CapacitatedInventory.Discounted.InvProb
end

section  -- helper module InvRenew
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CapacitatedInventory.Discounted.InvProb

def shiftk (k : ℕ) (ω : ℕ → ℝ) : ℕ → ℝ := fun i => ω (i + k)

lemma measurable_shiftk (k : ℕ) : Measurable (shiftk k) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i + k)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma indep_shift : ∀ (k : ℕ) (G F : (ℕ → ℝ) → ℝ≥0∞), Measurable G → Measurable F →
    (∀ ω ω' : ℕ → ℝ, (∀ i < k, ω i = ω' i) → G ω = G ω') →
    ∫⁻ ω, G ω * F (shiftk k ω) ∂(iidSeqLaw μ) =
      (∫⁻ ω, G ω ∂(iidSeqLaw μ)) * ∫⁻ ω, F ω ∂(iidSeqLaw μ)
  | 0, G, F, hG, hF, hdep => by
    haveI : IsProbabilityMeasure (iidSeqLaw μ) := by unfold iidSeqLaw; infer_instance
    have hc : ∀ ω, G ω = G (fun _ => 0) := fun ω => hdep ω _ (fun i hi => absurd hi (Nat.not_lt_zero _))
    have hs : ∀ ω, shiftk 0 ω = ω := fun ω => rfl
    simp_rw [hc, hs]
    rw [lintegral_const_mul _ hF, lintegral_const, measure_univ, mul_one]
  | k + 1, G, F, hG, hF, hdep => by
    haveI : IsProbabilityMeasure (iidSeqLaw μ) := by unfold iidSeqLaw; infer_instance
    have hmc : ∀ d : ℝ, Measurable (fun ω : ℕ → ℝ => cons d ω) := fun d =>
      measurable_cons.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_cons μ (fun ω => G ω * F (shiftk (k + 1) ω)) (hG.mul (hF.comp (measurable_shiftk (k + 1))))]
    have hsh : ∀ d ω, shiftk (k + 1) (cons d ω) = shiftk k ω := fun d ω => rfl
    simp_rw [hsh]
    have step : ∀ d, ∫⁻ ω, G (cons d ω) * F (shiftk k ω) ∂(iidSeqLaw μ) =
        (∫⁻ ω, G (cons d ω) ∂(iidSeqLaw μ)) * ∫⁻ ω, F ω ∂(iidSeqLaw μ) := by
      intro d
      apply indep_shift k (fun ω => G (cons d ω)) F (hG.comp (hmc d)) hF
      intro ω ω' h
      apply hdep
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact h i (by omega)
    simp_rw [step]
    rw [lintegral_mul_const _ ?_, ← lintegral_cons μ G hG]
    exact (hG.comp measurable_cons).lintegral_prod_right'

end CapacitatedInventory.Discounted.InvProb
end

section  -- helper module InvCycle
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CapacitatedInventory.Discounted.InvCycle

lemma bs_translate (b ybar z : ℝ) : baseStock b ybar (ybar + z) = ybar + baseStock b 0 z := by
  unfold baseStock
  rw [show ybar + z + b = ybar + (z + b) by ring, ← max_add_add_left, ← min_add_add_left, add_zero]

lemma state_translate (b ybar : ℝ) (ω : ℕ → ℝ) : ∀ t,
    stateSeq dynamics (stationary (baseStock b ybar)) ybar ω t =
      ybar + stateSeq dynamics (stationary (baseStock b 0)) 0 ω t
  | 0 => by simp [stateSeq]
  | t + 1 => by
    have ih := state_translate b ybar ω t
    show baseStock b ybar (stateSeq dynamics (stationary (baseStock b ybar)) ybar ω t) - ω t =
      ybar + (baseStock b 0 (stateSeq dynamics (stationary (baseStock b 0)) 0 ω t) - ω t)
    rw [ih, bs_translate]; ring

lemma cond_translate (b ybar : ℝ) (ω : ℕ → ℝ) (t : ℕ) :
    baseStock b ybar (stateSeq dynamics (stationary (baseStock b ybar)) ybar ω t) = ybar ↔
      baseStock b 0 (stateSeq dynamics (stationary (baseStock b 0)) 0 ω t) = 0 := by
  rw [state_translate, bs_translate]; constructor <;> intro h <;> linarith

lemma cycleLength_translate (b ybar : ℝ) (ω : ℕ → ℝ) :
    cycleLength b ybar ω = cycleLength b 0 ω := by
  unfold cycleLength
  simp_rw [cond_translate b ybar ω]

lemma cycleDiscount_indep (M : Data) (b ybar ybar' : ℝ) :
    cycleDiscount M b ybar = cycleDiscount M b ybar' := by
  unfold cycleDiscount
  simp_rw [cycleLength_translate b ybar, cycleLength_translate b ybar']

/-- The infimum of a set of naturals cast to `ℕ∞`. -/
lemma iInf_eq_iff (P : ℕ → Prop) (t : ℕ) :
    (⨅ (s : ℕ) (_ : P s), (s : ℕ∞)) = (t : ℕ∞) ↔ P t ∧ ∀ s, P s → t ≤ s := by
  constructor
  · intro h
    by_cases hne : ∃ s, P s
    · classical
      set m := Nat.find hne
      have hm : P m := Nat.find_spec hne
      have hle : (⨅ (s : ℕ) (_ : P s), (s : ℕ∞)) = (m : ℕ∞) := by
        apply le_antisymm (iInf₂_le m hm)
        exact le_iInf₂ fun s hs => by exact_mod_cast Nat.find_min' hne hs
      rw [hle] at h
      have : m = t := by exact_mod_cast h
      rw [← this]
      exact ⟨hm, fun s hs => Nat.find_min' hne hs⟩
    · push Not at hne
      have : (⨅ (s : ℕ) (_ : P s), (s : ℕ∞)) = ⊤ := by
        simp [hne]
      rw [this] at h
      exact absurd h.symm (ENat.natCast_ne_top t)
  · rintro ⟨h1, h2⟩
    apply le_antisymm (iInf₂_le t h1)
    exact le_iInf₂ fun s hs => by exact_mod_cast h2 s hs

lemma measurableSet_cycle (b ybar : ℝ) (hb : 0 < b) (t : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | cycleLength b ybar ω = (t : ℕ∞)} := by
  have hm : ∀ s, Measurable (fun ω : ℕ → ℝ =>
      baseStock b ybar (stateSeq dynamics (stationary (baseStock b ybar)) ybar ω s)) := by
    intro s
    have hbs : Continuous (baseStock b ybar) := by unfold baseStock; fun_prop
    exact hbs.measurable.comp (InvProb.measurable_stateSeq _ (fun _ => hbs.measurable) ybar s)
  have hc : ∀ s, MeasurableSet {ω : ℕ → ℝ |
      baseStock b ybar (stateSeq dynamics (stationary (baseStock b ybar)) ybar ω s) = ybar} :=
    fun s => measurableSet_eq_fun (hm s) measurable_const
  have : {ω : ℕ → ℝ | cycleLength b ybar ω = (t : ℕ∞)} =
      {ω | 1 ≤ t ∧ baseStock b ybar (stateSeq dynamics (stationary (baseStock b ybar)) ybar ω t) = ybar} ∩
        ⋂ s ∈ Finset.range t, {ω | ¬ (1 ≤ s ∧
          baseStock b ybar (stateSeq dynamics (stationary (baseStock b ybar)) ybar ω s) = ybar)} := by
    ext ω
    simp only [mem_setOf_eq, cycleLength, mem_inter_iff, mem_iInter, Finset.mem_range]
    rw [iInf_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun s hs hP => absurd (h2 s hP) (by omega)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun s hs => ?_⟩
      by_contra hlt
      exact h2 s (by omega) hs
  have hc2 : ∀ s, MeasurableSet {ω : ℕ → ℝ | 1 ≤ s ∧
      baseStock b ybar (stateSeq dynamics (stationary (baseStock b ybar)) ybar ω s) = ybar} := by
    intro s
    by_cases hs : 1 ≤ s
    · simp only [hs, true_and]; exact hc s
    · simp [hs]
  rw [this]
  exact (hc2 t).inter (Finset.measurableSet_biInter _ fun s _ => (hc2 s).compl)

lemma cycleLength_ne_zero (b ybar : ℝ) (ω : ℕ → ℝ) : cycleLength b ybar ω ≠ 0 := by
  intro h
  unfold cycleLength at h
  rw [← Nat.cast_zero] at h
  have := ((iInf_eq_iff _ 0).mp h).1.1
  omega

lemma cycleSum_le (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (ybar : ℝ) :
    ∑' t : ℕ, ENNReal.ofReal (M.α ^ t) * iidSeqLaw M.μ {ω | cycleLength b ybar ω = (t : ℕ∞)} ≤
      ENNReal.ofReal M.α := by
  haveI := hM.μ_prob
  haveI : IsProbabilityMeasure (iidSeqLaw M.μ) := by unfold iidSeqLaw; infer_instance
  set P := iidSeqLaw M.μ
  have hdisj : Pairwise (Function.onFun Disjoint fun t : ℕ => {ω | cycleLength b ybar ω = (t : ℕ∞)}) := by
    intro i j hij
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [mem_setOf_eq] at h1 h2
    rw [h1] at h2
    exact hij (by exact_mod_cast h2)
  have hsum : ∑' t : ℕ, P {ω | cycleLength b ybar ω = (t : ℕ∞)} ≤ 1 := by
    rw [← measure_iUnion hdisj (fun t => measurableSet_cycle b ybar hb t)]
    exact prob_le_one
  have hterm : ∀ t : ℕ, ENNReal.ofReal (M.α ^ t) * P {ω | cycleLength b ybar ω = (t : ℕ∞)} ≤
      ENNReal.ofReal M.α * P {ω | cycleLength b ybar ω = (t : ℕ∞)} := by
    intro t
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      have : {ω : ℕ → ℝ | cycleLength b ybar ω = 0} = ∅ := by
        ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        exact cycleLength_ne_zero b ybar ω
      simp only [Nat.cast_zero, this, measure_empty, mul_zero, le_refl]
    · gcongr
      exact pow_le_of_le_one hM.α_pos.le hM.α_lt_one.le hpos.ne'
  have htot : ∑' t : ℕ, ENNReal.ofReal (M.α ^ t) * P {ω | cycleLength b ybar ω = (t : ℕ∞)} ≤
      ENNReal.ofReal M.α := by
    calc _ ≤ ∑' t : ℕ, ENNReal.ofReal M.α * P {ω | cycleLength b ybar ω = (t : ℕ∞)} :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal M.α * ∑' t : ℕ, P {ω | cycleLength b ybar ω = (t : ℕ∞)} := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal M.α * 1 := by gcongr
      _ = _ := mul_one _
  exact htot

lemma cycleDiscount_le (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (ybar : ℝ) :
    cycleDiscount M b ybar ≤ M.α := by
  unfold cycleDiscount
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (cycleSum_le M hM b hb ybar)
  rwa [ENNReal.toReal_ofReal hM.α_pos.le] at this

end CapacitatedInventory.Discounted.InvCycle
end

section  -- helper module InvRenew2
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CapacitatedInventory.Discounted.InvProb

variable (b y : ℝ)

/-- state of `δ[y]` started at `y`. -/
abbrev X (ω : ℕ → ℝ) (t : ℕ) : ℝ := stateSeq dynamics (stationary (baseStock b y)) y ω t

lemma bs_self (hb : 0 ≤ b) : baseStock b y y = y := by
  unfold baseStock; rw [min_eq_left (by linarith), max_self]

lemma X_dep (ω ω' : ℕ → ℝ) : ∀ s, (∀ i < s, ω i = ω' i) → X b y ω s = X b y ω' s
  | 0, _ => rfl
  | s + 1, h => by
    show baseStock b y (X b y ω s) - ω s = baseStock b y (X b y ω' s) - ω' s
    rw [X_dep ω ω' s (fun i hi => h i (by omega)), h s (by omega)]

lemma X_restart (hb : 0 ≤ b) (ω : ℕ → ℝ) (k : ℕ) (hk : baseStock b y (X b y ω k) = y) :
    ∀ t, X b y ω (k + t + 1) = X b y (shiftk k ω) (t + 1)
  | 0 => by
    show baseStock b y (X b y ω k) - ω k = baseStock b y y - shiftk k ω 0
    rw [hk, bs_self b y hb]; simp [shiftk]
  | t + 1 => by
    show baseStock b y (X b y ω (k + t + 1)) - ω (k + t + 1) =
      baseStock b y (X b y (shiftk k ω) (t + 1)) - shiftk k ω (t + 1)
    rw [X_restart hb ω k hk t]
    simp only [shiftk]; congr 2; omega

/-- discounted stage cost along the path -/
noncomputable def g (M : Data) (ω : ℕ → ℝ) (t : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal M.α ^ t * stageCost M (X b y ω t) (baseStock b y (X b y ω t))

noncomputable def Cost (M : Data) (ω : ℕ → ℝ) : ℝ≥0∞ := ∑' t, g b y M ω t

lemma cost_eq (M : Data) : cost M (stationary (baseStock b y)) y =
    ∫⁻ ω, Cost b y M ω ∂(iidSeqLaw M.μ) := rfl

lemma cost_split (M : Data) (hM : M.Standing) (hb : 0 ≤ b) (ω : ℕ → ℝ) (k : ℕ)
    (hk : baseStock b y (X b y ω k) = y) :
    Cost b y M ω = ∑ t ∈ Finset.range k, g b y M ω t + ENNReal.ofReal M.α ^ k *
      (ENNReal.ofReal (M.c * (y - X b y ω k)) + Cost b y M (shiftk k ω)) := by
  unfold Cost
  rw [← (ENNReal.summable (f := fun n => g b y M ω (n + k))).sum_add_tsum_nat_add']
  congr 1
  have h1 : ∀ t, g b y M ω (t + k) = ENNReal.ofReal M.α ^ k * (ENNReal.ofReal M.α ^ t *
      stageCost M (X b y ω (k + t)) (baseStock b y (X b y ω (k + t)))) := by
    intro t; simp only [g]; rw [add_comm t k, pow_add]; ring
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_eq_add_tsum_ite 0, ENNReal.tsum_eq_add_tsum_ite 0 (f := fun t => g b y M (shiftk k ω) t)]
  have hx0 : X b y ω k ≤ y := by
    have := le_max_left (X b y ω k) (min y (X b y ω k + b))
    unfold baseStock at hk; linarith
  have hfirst : ENNReal.ofReal M.α ^ 0 * stageCost M (X b y ω (k + 0)) (baseStock b y (X b y ω (k + 0))) =
      ENNReal.ofReal (M.c * (y - X b y ω k)) + g b y M (shiftk k ω) 0 := by
    simp only [g, pow_zero, one_mul, add_zero, hk]
    show stageCost M (X b y ω k) y = _ + stageCost M y (baseStock b y y)
    rw [bs_self b y hb]
    unfold stageCost
    rw [sub_self, mul_zero, zero_add, ← ENNReal.ofReal_add (mul_nonneg hM.c_nonneg (by linarith))
      (hM.G_nonneg y)]
  rw [hfirst, add_assoc]
  congr 2
  apply tsum_congr
  intro t
  split_ifs with ht
  · rfl
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    simp only [g]
    rw [show k + (s + 1) = k + s + 1 by ring, X_restart b y hb ω k hk s]

end CapacitatedInventory.Discounted.InvProb
end

section  -- helper module InvCore
open MeasureTheory Filter Topology Set

namespace InvCore

/-- Nice functions: convex, C¹, nonnegative, polynomially bounded. -/
def Nice (p : ℕ) (v : ℝ → ℝ) : Prop :=
  ConvexOn ℝ univ v ∧ ContDiff ℝ 1 v ∧ (∀ x, 0 ≤ v x) ∧ ∃ K, 0 ≤ K ∧ ∀ x, v x ≤ K * (1 + |x|) ^ p

lemma one_add_abs_sub_le (y d : ℝ) : 1 + |y - d| ≤ (1 + |y|) * (1 + |d|) := by
  have := abs_sub y d
  nlinarith [abs_nonneg y, abs_nonneg d, mul_nonneg (abs_nonneg y) (abs_nonneg d)]

lemma pow_shift_le (p : ℕ) (y d : ℝ) : (1 + |y - d|) ^ p ≤ (1 + |y|) ^ p * (1 + |d|) ^ p := by
  rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (one_add_abs_sub_le y d) _

lemma deriv_bound {p : ℕ} {v : ℝ → ℝ} (hv : Nice p v) :
    ∃ K, 0 ≤ K ∧ ∀ z, |deriv v z| ≤ K * (1 + |z|) ^ p := by
  obtain ⟨hcv, hcd, hnn, K, hK0, hK⟩ := hv
  have hd : Differentiable ℝ v := hcd.differentiable one_ne_zero
  refine ⟨K * 2 ^ p, by positivity, fun z => ?_⟩
  have b1 : ∀ w, |w - z| ≤ 1 → v w ≤ K * 2 ^ p * (1 + |z|) ^ p := by
    intro w hw
    have h1 : 1 + |w| ≤ 2 * (1 + |z|) := by
      have := abs_sub_abs_le_abs_sub w z
      linarith [abs_nonneg z]
    calc v w ≤ K * (1 + |w|) ^ p := hK w
      _ ≤ K * (2 * (1 + |z|)) ^ p := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hup : deriv v z ≤ v (z + 1) - v z := by
    have := hcv.deriv_le_slope (mem_univ z) (mem_univ (z + 1)) (by linarith) (hd z)
    simpa [slope_def_field] using this
  have hlo : v z - v (z - 1) ≤ deriv v z := by
    have := hcv.slope_le_deriv (mem_univ (z - 1)) (mem_univ z) (by linarith) (hd z)
    simpa [slope_def_field] using this
  have e1 := b1 (z + 1) (by simp)
  have e2 := b1 (z - 1) (by simp)
  have := hnn z; have := hnn (z + 1); have := hnn (z - 1)
  rw [abs_le]; constructor <;> linarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℕ}

lemma integrable_shift {v : ℝ → ℝ} (hc : Continuous v) {K : ℝ}
    (hK : ∀ x, |v x| ≤ K * (1 + |x|) ^ p) (hint : Integrable (fun d => (1 + |d|) ^ p) μ) (y : ℝ) :
    Integrable (fun d => v (y - d)) μ := by
  refine Integrable.mono' ((hint.const_mul (K * (1 + |y|) ^ p))) ?_ ?_
  · exact (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun d => ?_
    rw [Real.norm_eq_abs]
    have hK0 : 0 ≤ K := by
      have h0 := hK 0; simp at h0; linarith [abs_nonneg (v 0)]
    calc |v (y - d)| ≤ K * (1 + |y - d|) ^ p := hK _
      _ ≤ K * ((1 + |y|) ^ p * (1 + |d|) ^ p) := by gcongr; exact pow_shift_le p y d
      _ = _ := by ring

/-- Main expectation lemma: if `v` is nice then `y ↦ ∫ v (y - d)` is nice, with derivative
`∫ v' (y - d)`. -/
lemma expect_nice {v : ℝ → ℝ} (hv : Nice p v) (hint : Integrable (fun d => (1 + |d|) ^ p) μ) :
    (∀ y, Integrable (fun d => v (y - d)) μ) ∧
    (∀ y, HasDerivAt (fun y => ∫ d, v (y - d) ∂μ) (∫ d, deriv v (y - d) ∂μ) y) ∧
    Continuous (fun y => ∫ d, deriv v (y - d) ∂μ) ∧
    Nice p (fun y => ∫ d, v (y - d) ∂μ) := by
  obtain ⟨K', hK'0, hK'⟩ := deriv_bound hv
  obtain ⟨hcv, hcd, hnn, K, hK0, hK⟩ := hv
  have hd : Differentiable ℝ v := hcd.differentiable one_ne_zero
  have hdc : Continuous (deriv v) := (contDiff_one_iff_deriv.mp hcd).2
  have hKabs : ∀ x, |v x| ≤ K * (1 + |x|) ^ p := fun x => by
    rw [abs_of_nonneg (hnn x)]; exact hK x
  have hI := integrable_shift hcd.continuous hKabs hint
  have hI' := integrable_shift hdc hK' hint
  -- local bound
  have hloc : ∀ y, ∀ y' ∈ Metric.ball y 1, ∀ d, ‖deriv v (y' - d)‖ ≤
      K' * (2 + |y|) ^ p * (1 + |d|) ^ p := by
    intro y y' hy' d
    rw [Real.norm_eq_abs]
    have h1 : 1 + |y'| ≤ 2 + |y| := by
      rw [Metric.mem_ball, Real.dist_eq] at hy'
      have := abs_sub_abs_le_abs_sub y' y
      linarith
    calc |deriv v (y' - d)| ≤ K' * (1 + |y' - d|) ^ p := hK' _
      _ ≤ K' * ((1 + |y'|) ^ p * (1 + |d|) ^ p) := by gcongr; exact pow_shift_le p y' d
      _ ≤ K' * ((2 + |y|) ^ p * (1 + |d|) ^ p) := by gcongr
      _ = _ := by ring
  have hderiv : ∀ y, HasDerivAt (fun y => ∫ d, v (y - d) ∂μ) (∫ d, deriv v (y - d) ∂μ) y := by
    intro y
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := y)
      (F := fun y d => v (y - d)) (F' := fun y d => deriv v (y - d))
      (bound := fun d => K' * (2 + |y|) ^ p * (1 + |d|) ^ p) (Metric.ball_mem_nhds y one_pos)
      (Eventually.of_forall fun y' =>
        (hcd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (hI y) ((hdc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun d y' hy' => hloc y y' hy' d) (hint.const_mul _)
      (Eventually.of_forall fun d y' _ => (hd (y' - d)).hasDerivAt.comp_sub_const y' d)
    exact this.2
  have hcont : Continuous (fun y => ∫ d, deriv v (y - d) ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro y
    apply continuousAt_of_dominated (bound := fun d => K' * (2 + |y|) ^ p * (1 + |d|) ^ p)
    · exact Eventually.of_forall fun y' =>
        (hdc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds y one_pos] with y' hy'
      exact Eventually.of_forall fun d => hloc y y' hy' d
    · exact hint.const_mul _
    · exact Eventually.of_forall fun d => (hdc.comp (continuous_id.sub continuous_const)).continuousAt
  have hdiff : Differentiable ℝ (fun y => ∫ d, v (y - d) ∂μ) := fun y => (hderiv y).differentiableAt
  have hderiv_eq : deriv (fun y => ∫ d, v (y - d) ∂μ) = fun y => ∫ d, deriv v (y - d) ∂μ :=
    funext fun y => (hderiv y).deriv
  have hmono : Monotone (deriv v) := by
    have := hcv.monotoneOn_deriv (fun x _ => hd x)
    exact fun a b h => this (mem_univ a) (mem_univ b) h
  refine ⟨hI, hderiv, hcont, ?_, ?_, ?_, ?_⟩
  · apply Monotone.convexOn_univ_of_deriv hdiff
    rw [hderiv_eq]
    intro a b hab
    exact integral_mono (hI' a) (hI' b) fun d => hmono (by linarith)
  · exact contDiff_one_iff_deriv.mpr ⟨hdiff, by rw [hderiv_eq]; exact hcont⟩
  · exact fun y => integral_nonneg fun d => hnn _
  · refine ⟨K * ∫ d, (1 + |d|) ^ p ∂μ, mul_nonneg hK0 (integral_nonneg fun d => by positivity),
      fun y => ?_⟩
    calc ∫ d, v (y - d) ∂μ ≤ ∫ d, K * (1 + |y|) ^ p * (1 + |d|) ^ p ∂μ := by
          apply integral_mono (hI y) (hint.const_mul _)
          intro d
          calc v (y - d) ≤ K * (1 + |y - d|) ^ p := hK _
            _ ≤ K * ((1 + |y|) ^ p * (1 + |d|) ^ p) := by gcongr; exact pow_shift_le p y d
            _ = _ := by ring
      _ = _ := by rw [integral_const_mul]; ring

end InvCore
end

section  -- helper module InvMin
open Filter Topology Set

namespace InvMin

variable {J : ℝ → ℝ}

lemma least_min (hc : Continuous J) (ht : Tendsto J (cocompact ℝ) atTop) :
    IsLeast {y | ∀ z, J y ≤ J z} (sInf {y | ∀ z, J y ≤ J z}) := by
  obtain ⟨y0, hy0⟩ := hc.exists_forall_le ht
  have hne : ({y | ∀ z, J y ≤ J z} : Set ℝ).Nonempty := ⟨y0, hy0⟩
  have hcl : IsClosed {y | ∀ z, J y ≤ J z} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun z => isClosed_le hc continuous_const
  have hbdd : BddBelow {y | ∀ z, J y ≤ J z} := by
    have h := ht.eventually (eventually_gt_atTop (J y0))
    rw [Filter.Eventually, mem_cocompact] at h
    obtain ⟨K, hK, hKs⟩ := h
    obtain ⟨m, hm⟩ := hK.bddBelow
    refine ⟨m, fun y hy => ?_⟩
    by_cases hyK : y ∈ K
    · exact hm hyK
    · have := hKs hyK
      simp only [mem_setOf_eq] at this
      have := hy y0
      linarith
  exact ⟨hcl.csInf_mem hne hbdd, fun y hy => csInf_le hbdd hy⟩

variable (hd : Differentiable ℝ J) (hv : ConvexOn ℝ univ J) {a : ℝ}
  (ha : IsLeast {y | ∀ z, J y ≤ J z} a)
include hd hv ha

lemma deriv_mono : Monotone (deriv J) := fun x y h =>
  hv.monotoneOn_deriv (fun x _ => hd x) (mem_univ x) (mem_univ y) h

lemma deriv_at_min : deriv J a = 0 := by
  have : IsLocalMin J a := Filter.Eventually.of_forall fun z => ha.1 z
  exact this.deriv_eq_zero

lemma deriv_nonneg_of_ge {x : ℝ} (hx : a ≤ x) : 0 ≤ deriv J x := by
  rw [← deriv_at_min hd hv ha]; exact deriv_mono hd hv ha hx

lemma deriv_nonpos_of_le {x : ℝ} (hx : x ≤ a) : deriv J x ≤ 0 := by
  rw [← deriv_at_min hd hv ha]; exact deriv_mono hd hv ha hx

lemma deriv_neg_of_lt {x : ℝ} (hx : x < a) : deriv J x < 0 := by
  rcases (deriv_nonpos_of_le hd hv ha hx.le).lt_or_eq with h | h
  · exact h
  · exfalso
    have hmin : ∀ z, J x ≤ J z := by
      intro z
      rcases lt_trichotomy z x with hz | hz | hz
      · have := hv.slope_le_deriv (mem_univ z) (mem_univ x) hz (hd x)
        rw [h, slope_def_field] at this
        have : (J x - J z) / (x - z) * (x - z) ≤ 0 := by
          apply mul_nonpos_of_nonpos_of_nonneg this (by linarith)
        rw [div_mul_cancel₀ _ (by linarith)] at this
        linarith
      · rw [hz]
      · have := hv.deriv_le_slope (mem_univ x) (mem_univ z) hz (hd x)
        rw [h, slope_def_field] at this
        have : 0 ≤ (J z - J x) / (z - x) * (z - x) := mul_nonneg this (by linarith)
        rw [div_mul_cancel₀ _ (by linarith)] at this
        linarith
    have := ha.2 hmin
    linarith

lemma antitone_left : AntitoneOn J (Iic a) :=
  antitoneOn_of_deriv_nonpos (convex_Iic a) hd.continuous.continuousOn hd.differentiableOn
    fun x hx => deriv_nonpos_of_le hd hv ha (interior_subset hx : x ∈ Iic a)

lemma monotone_right : MonotoneOn J (Ici a) :=
  monotoneOn_of_deriv_nonneg (convex_Ici a) hd.continuous.continuousOn hd.differentiableOn
    fun x hx => deriv_nonneg_of_ge hd hv ha (interior_subset hx : x ∈ Ici a)

omit hd hv ha in
lemma bs_mem {b : ℝ} (hb : 0 < b) (x : ℝ) : max x (min a (x + b)) ∈ Icc x (x + b) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma bs_le {b : ℝ} (hb : 0 < b) (x : ℝ) : ∀ y ∈ Icc x (x + b), J (max x (min a (x + b))) ≤ J y := by
  intro y ⟨hy1, hy2⟩
  rcases le_or_gt a x with h1 | h1
  · rw [max_eq_left (min_le_left _ _ |>.trans h1)]
    exact monotone_right hd hv ha h1 (h1.trans hy1) hy1
  · rcases le_or_gt a (x + b) with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1.le]; exact ha.1 y
    · rw [min_eq_right h2.le, max_eq_right (by linarith)]
      exact antitone_left hd hv ha (hy2.trans h2.le) h2.le hy2

lemma sInf_eq {b : ℝ} (hb : 0 < b) (x : ℝ) :
    sInf (J '' Icc x (x + b)) = J (max x (min a (x + b))) := by
  apply IsLeast.csInf_eq
  refine ⟨mem_image_of_mem _ (bs_mem (a := a) hb x), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact bs_le hd hv ha hb x y hy

omit hv ha in
lemma hasDerivAt_max_comp (h0 : deriv J a = 0) (x : ℝ) :
    HasDerivAt (fun x => J (max x a)) (deriv J (max x a)) x := by
  rcases lt_trichotomy x a with h | h | h
  · rw [max_eq_right h.le, h0]
    apply (hasDerivAt_const x (J a)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy)]
  · rw [h, max_self]
    have h1 : HasDerivWithinAt (fun y => J (max y a)) (deriv J a) (Ici a) a :=
      (hd a).hasDerivAt.hasDerivWithinAt.congr (fun y hy => by simp [max_eq_left (show a ≤ y from hy)])
        (by simp)
    have h2 : HasDerivWithinAt (fun y => J (max y a)) (deriv J a) (Iic a) a := by
      rw [h0]
      exact (hasDerivWithinAt_const a _ (J a)).congr
        (fun y hy => by simp [max_eq_right (show y ≤ a from hy)]) (by simp)
    have := h2.union h1
    rw [Iic_union_Ici] at this
    exact this.hasDerivAt Filter.univ_mem
  · rw [max_eq_left h.le]
    apply (hd x).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

omit hv ha in
lemma hasDerivAt_min_comp (h0 : deriv J a = 0) (x : ℝ) :
    HasDerivAt (fun x => J (min x a)) (deriv J (min x a)) x := by
  rcases lt_trichotomy x a with h | h | h
  · rw [min_eq_left h.le]
    apply (hd x).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [min_eq_left (le_of_lt hy)]
  · rw [h, min_self]
    have h1 : HasDerivWithinAt (fun y => J (min y a)) (deriv J a) (Iic a) a :=
      (hd a).hasDerivAt.hasDerivWithinAt.congr (fun y hy => by simp [min_eq_left (show y ≤ a from hy)])
        (by simp)
    have h2 : HasDerivWithinAt (fun y => J (min y a)) (deriv J a) (Ici a) a := by
      rw [h0]
      exact (hasDerivWithinAt_const a _ (J a)).congr
        (fun y hy => by simp [min_eq_right (show a ≤ y from hy)]) (by simp)
    have := h1.union h2
    rw [Iic_union_Ici] at this
    exact this.hasDerivAt Filter.univ_mem
  · rw [min_eq_right h.le, h0]
    apply (hasDerivAt_const x (J a)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [min_eq_right (le_of_lt hy)]

omit hd hv ha in
lemma bs_split {b : ℝ} (hb : 0 < b) (x : ℝ) :
    J (max x (min a (x + b))) = J (min (x + b) a) + J (max x a) - J a := by
  rcases le_or_gt (x + b) a with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith : x ≤ a), min_eq_right h1,
      max_eq_right (by linarith : x ≤ x + b)]; ring
  · rcases le_or_gt x a with h2 | h2
    · rw [min_eq_right h1.le, max_eq_right h2, min_eq_left h1.le, max_eq_right h2]; ring
    · rw [min_eq_right h1.le, max_eq_left h2.le, min_eq_left h1.le, max_eq_left (by linarith)]
      ring

lemma bs_hasDerivAt {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun x => J (max x (min a (x + b)))) (deriv J (max x (min a (x + b)))) x := by
  have h0 := deriv_at_min hd hv ha
  have e : (fun x => J (max x (min a (x + b)))) =
      fun x => J (min (x + b) a) + J (max x a) - J a := funext (bs_split hb)
  rw [e]
  have h1 := (hasDerivAt_min_comp hd h0 (x + b)).comp_add_const x b
  have h2 := hasDerivAt_max_comp hd h0 x
  have h3 := (h1.add h2).sub_const (J a)
  have hval : deriv J (min (x + b) a) + deriv J (max x a) = deriv J (max x (min a (x + b))) := by
    rcases le_or_gt (x + b) a with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith : x ≤ a), h0, min_eq_right h1,
        max_eq_right (by linarith : x ≤ x + b)]; ring
    · rcases le_or_gt x a with h2 | h2
      · rw [min_eq_right h1.le, max_eq_right h2, min_eq_left h1.le, max_eq_right h2, h0]; ring
      · rw [min_eq_right h1.le, max_eq_left h2.le, min_eq_left h1.le, max_eq_left (by linarith), h0]
        ring
  exact h3.congr_deriv hval

/-- Properties of `I x = J (δ(x))`. -/
lemma bs_props {b : ℝ} (hb : 0 < b) (hcd : ContDiff ℝ 1 J) :
    ContDiff ℝ 1 (fun x => J (max x (min a (x + b)))) ∧
    ConvexOn ℝ univ (fun x => J (max x (min a (x + b)))) ∧
    deriv (fun x => J (max x (min a (x + b)))) = fun x => deriv J (max x (min a (x + b))) := by
  have hder := bs_hasDerivAt hd hv ha hb
  have heq : deriv (fun x => J (max x (min a (x + b)))) = fun x => deriv J (max x (min a (x + b))) :=
    funext fun x => (hder x).deriv
  have hdiff : Differentiable ℝ (fun x => J (max x (min a (x + b)))) := fun x => (hder x).differentiableAt
  have hbsmono : Monotone (fun x : ℝ => max x (min a (x + b))) := by
    intro x y hxy
    exact max_le_max hxy (min_le_min_left _ (by linarith))
  refine ⟨contDiff_one_iff_deriv.mpr ⟨hdiff, ?_⟩, ?_, heq⟩
  · rw [heq]
    exact (contDiff_one_iff_deriv.mp hcd).2.comp (by fun_prop)
  · apply Monotone.convexOn_univ_of_deriv hdiff
    rw [heq]
    exact fun x y h => deriv_mono hd hv ha (hbsmono h)

end InvMin
end

section  -- helper module InvStep
open MeasureTheory Filter Topology Set InvCore

namespace CapacitatedInventory.Discounted.InvStep

lemma G_bound (M : Data) (hM : M.Standing) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y, M.G y ≤ A * (1 + |y|) ^ M.p := by
  obtain ⟨C, hC⟩ := hM.G_growth.bound
  rw [Filter.Eventually, mem_cocompact] at hC
  obtain ⟨K, hK, hKs⟩ := hC
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hM.G_contDiff.continuous.continuousOn
  refine ⟨|B| + |C|, by positivity, fun y => ?_⟩
  have h1p : 1 ≤ (1 + |y|) ^ M.p := one_le_pow₀ (by linarith [abs_nonneg y])
  have hyp : |y| ^ M.p ≤ (1 + |y|) ^ M.p := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  by_cases hy : y ∈ K
  · have := hB y hy
    have h1 : M.G y ≤ ‖M.G y‖ := le_abs_self _
    have : B ≤ |B| := le_abs_self _
    nlinarith [abs_nonneg C, abs_nonneg B]
  · have := hKs hy
    simp only [Set.mem_setOf_eq, Real.norm_eq_abs, abs_pow, abs_abs] at this
    have h1 : M.G y ≤ |M.G y| := le_abs_self _
    have : C ≤ |C| := le_abs_self _
    nlinarith [abs_nonneg C, abs_nonneg B, mul_le_mul_of_nonneg_left hyp (abs_nonneg C),
      mul_le_mul_of_nonneg_right this (pow_nonneg (abs_nonneg y) M.p),
      mul_nonneg (abs_nonneg B) (zero_le_one.trans h1p)]

lemma hint (M : Data) (hM : M.Standing) : Integrable (fun d : ℝ => (1 + |d|) ^ M.p) M.μ := by
  haveI := hM.μ_prob
  have hm : Integrable (fun d : ℝ => |d| ^ M.p) M.μ := by
    have := (hM.moments M.p le_rfl).abs
    simpa [abs_pow] using this
  refine Integrable.mono' ((hm.add (integrable_const 1)).const_mul (2 ^ M.p)) (by fun_prop) ?_
  refine Eventually.of_forall fun d => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have ht := abs_nonneg d
  rcases le_total |d| 1 with h | h
  · calc (1 + |d|) ^ M.p ≤ 2 ^ M.p := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ 2 ^ M.p * (|d| ^ M.p + 1) := by
        have : 0 ≤ |d| ^ M.p := by positivity
        nlinarith [pow_pos (two_pos (α := ℝ)) M.p]
  · calc (1 + |d|) ^ M.p ≤ (2 * |d|) ^ M.p := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2 ^ M.p * |d| ^ M.p := mul_pow _ _ _
      _ ≤ 2 ^ M.p * (|d| ^ M.p + 1) := by nlinarith [pow_pos (two_pos (α := ℝ)) M.p]

lemma G_nice (M : Data) (hM : M.Standing) : Nice M.p M.G := by
  obtain ⟨A, hA0, hA⟩ := G_bound M hM
  exact ⟨hM.G_convex, hM.G_contDiff, hM.G_nonneg, A, hA0, hA⟩

/-- One step of the dynamic program. -/
structure StepFacts (M : Data) (b : ℝ) (n : ℕ) : Prop where
  J_cd : ContDiff ℝ 1 (J M b (n + 1))
  J_cvx : ConvexOn ℝ univ (J M b (n + 1))
  J_least : IsLeast (minimizers (J M b (n + 1))) (yStar M b (n + 1))
  J_deriv : ∀ y, deriv (J M b (n + 1)) y =
    M.c + deriv M.G y + M.α * ∫ d, deriv (value M b n) (y - d) ∂M.μ
  I_eq : ∀ x, I M b (n + 1) x = J M b (n + 1) (baseStock b (yStar M b (n + 1)) x)
  I_cd : ContDiff ℝ 1 (I M b (n + 1))
  I_cvx : ConvexOn ℝ univ (I M b (n + 1))
  I_deriv : ∀ x, deriv (I M b (n + 1)) x =
    deriv (J M b (n + 1)) (baseStock b (yStar M b (n + 1)) x)
  v_nice : Nice M.p (value M b (n + 1))

lemma step (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (n : ℕ)
    (hv : Nice M.p (value M b n)) : StepFacts M b n := by
  haveI := hM.μ_prob
  obtain ⟨hEi, hEd, hEc, hEn⟩ := expect_nice (μ := M.μ) hv (hint M hM)
  set E := fun y => ∫ d, value M b n (y - d) ∂M.μ with hE
  have hJeq : J M b (n + 1) = fun y => M.c * y + M.G y + M.α * E y := rfl
  have hGd : Differentiable ℝ M.G := hM.G_contDiff.differentiable one_ne_zero
  have hJder : ∀ y, HasDerivAt (J M b (n + 1))
      (M.c + deriv M.G y + M.α * ∫ d, deriv (value M b n) (y - d) ∂M.μ) y := by
    intro y
    rw [hJeq]
    have h1 : HasDerivAt (fun y => M.c * y) M.c y := by simpa using (hasDerivAt_id' y).const_mul M.c
    have h2 : HasDerivAt (fun y => M.G y) (deriv M.G y) y := (hGd y).hasDerivAt
    have h3 : HasDerivAt (fun y => M.α * E y) (M.α * ∫ d, deriv (value M b n) (y - d) ∂M.μ) y :=
      (hEd y).const_mul M.α
    exact (h1.add h2).add h3
  have hJd : Differentiable ℝ (J M b (n + 1)) := fun y => (hJder y).differentiableAt
  have hJderiv : ∀ y, deriv (J M b (n + 1)) y =
      M.c + deriv M.G y + M.α * ∫ d, deriv (value M b n) (y - d) ∂M.μ := fun y => (hJder y).deriv
  have hJcd : ContDiff ℝ 1 (J M b (n + 1)) := by
    refine contDiff_one_iff_deriv.mpr ⟨hJd, ?_⟩
    rw [funext hJderiv]
    exact (continuous_const.add (contDiff_one_iff_deriv.mp hM.G_contDiff).2).add
      (continuous_const.mul hEc)
  have hα0 : 0 ≤ M.α := hM.α_pos.le
  have hJcvx : ConvexOn ℝ univ (J M b (n + 1)) := by
    rw [hJeq]
    have h1 : ConvexOn ℝ univ (fun y : ℝ => M.c * y) := (convexOn_id convex_univ).smul hM.c_nonneg
      |>.congr (fun y _ => by simp [smul_eq_mul])
    have h2 := hEn.1.smul hα0
    exact (h1.add hM.G_convex).add (h2.congr fun y _ => by simp [smul_eq_mul])
  have hJge : ∀ y, M.c * y + M.G y ≤ J M b (n + 1) y := fun y => by
    rw [hJeq]; simp only; nlinarith [hEn.2.2.1 y]
  have hJt : Tendsto (J M b (n + 1)) (cocompact ℝ) atTop :=
    tendsto_atTop_mono hJge hM.cG_tendsto
  have hleast := InvMin.least_min hJcd.continuous hJt
  set a := yStar M b (n + 1) with ha
  have hleast' : IsLeast {y | ∀ z, J M b (n + 1) y ≤ J M b (n + 1) z} a := hleast
  have hIeq : ∀ x, I M b (n + 1) x = J M b (n + 1) (baseStock b a x) := fun x =>
    InvMin.sInf_eq hJd hJcvx hleast' hb x
  have hIfun : I M b (n + 1) = fun x => J M b (n + 1) (max x (min a (x + b))) := funext hIeq
  obtain ⟨hIcd, hIcvx, hIder⟩ := InvMin.bs_props hJd hJcvx hleast' hb hJcd
  have hveq : value M b (n + 1) = fun x => -M.c * x + I M b (n + 1) x := rfl
  refine ⟨hJcd, hJcvx, hleast, hJderiv, hIeq, hIfun ▸ hIcd, hIfun ▸ hIcvx,
    fun x => by rw [hIfun, hIder]; rfl, ?_⟩
  -- niceness of value (n+1)
  obtain ⟨A, hA0, hA⟩ := G_bound M hM
  obtain ⟨KE, hKE0, hKE⟩ := hEn.2.2.2
  refine ⟨?_, ?_, ?_, A + M.α * KE, by positivity, ?_⟩
  · rw [hveq, hIfun]
    have h1 : ConvexOn ℝ univ (fun y : ℝ => -M.c * y) :=
      (LinearMap.mul ℝ ℝ (-M.c)).convexOn convex_univ |>.congr fun y _ => by simp
    exact h1.add hIcvx
  · rw [hveq, hIfun]
    exact (contDiff_const.mul contDiff_id).add hIcd
  · intro x
    rw [hveq]; dsimp only; rw [hIeq]
    have hm := InvMin.bs_mem (a := a) hb x
    have := hJge (baseStock b a x)
    have := hM.G_nonneg (baseStock b a x)
    have : M.c * x ≤ M.c * baseStock b a x := mul_le_mul_of_nonneg_left hm.1 hM.c_nonneg
    linarith
  · intro x
    rw [hveq]; dsimp only; rw [hIeq]
    have hle := InvMin.bs_le hJd hJcvx hleast' hb x x ⟨le_rfl, by linarith⟩
    have : J M b (n + 1) x = M.c * x + M.G x + M.α * E x := rfl
    have := hA x
    have := mul_le_mul_of_nonneg_left (hKE x) hα0
    simp only [baseStock] at *
    nlinarith

end CapacitatedInventory.Discounted.InvStep
end

section  -- helper module InvT2
open MeasureTheory Filter Topology Set InvCore

namespace CapacitatedInventory.Discounted.InvStep

lemma value_zero_nice (M : Data) (b : ℝ) : Nice M.p (value M b 0) := by
  have h : value M b 0 = fun _ => 0 := rfl
  rw [h]
  exact ⟨convexOn_const 0 convex_univ, contDiff_const, fun _ => le_rfl, 0, le_rfl, fun x => by simp⟩

lemma value_nice (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    ∀ n, Nice M.p (value M b n)
  | 0 => value_zero_nice M b
  | n + 1 => (step M hM b hb n (value_nice M hM b hb n)).v_nice

lemma facts (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (n : ℕ) : StepFacts M b n :=
  step M hM b hb n (value_nice M hM b hb n)

lemma integrable_value (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (n : ℕ) (y : ℝ) :
    Integrable (fun d => value M b n (y - d)) M.μ := by
  haveI := hM.μ_prob
  exact (expect_nice (μ := M.μ) (value_nice M hM b hb n) (hint M hM)).1 y

lemma value_mono (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    ∀ n x, value M b n x ≤ value M b (n + 1) x
  | 0, x => (value_nice M hM b hb 1).2.2.1 x
  | n + 1, x => by
    have ih := value_mono M hM b hb n
    have hJ : ∀ y, J M b (n + 1) y ≤ J M b (n + 2) y := by
      intro y
      have : ∫ d, value M b n (y - d) ∂M.μ ≤ ∫ d, value M b (n + 1) (y - d) ∂M.μ :=
        integral_mono (integrable_value M hM b hb n y) (integrable_value M hM b hb (n + 1) y)
          fun d => ih (y - d)
      show M.c * y + M.G y + M.α * _ ≤ M.c * y + M.G y + M.α * _
      have := mul_le_mul_of_nonneg_left this hM.α_pos.le
      linarith
    show -M.c * x + I M b (n + 1) x ≤ -M.c * x + I M b (n + 2) x
    rw [(facts M hM b hb n).I_eq, (facts M hM b hb (n + 1)).I_eq]
    have hle := InvMin.bs_le ((facts M hM b hb n).J_cd.differentiable one_ne_zero)
      (facts M hM b hb n).J_cvx (facts M hM b hb n).J_least hb x
      (baseStock b (yStar M b (n + 2)) x) (InvMin.bs_mem hb x)
    have := hJ (baseStock b (yStar M b (n + 2)) x)
    unfold baseStock at *
    linarith

end CapacitatedInventory.Discounted.InvStep

namespace CapacitatedInventory.Discounted.InvStep

lemma deriv_value_succ (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (k : ℕ) (z : ℝ) :
    deriv (value M b (k + 1)) z = -M.c + deriv (I M b (k + 1)) z := by
  have hI := ((facts M hM b hb k).I_cd.differentiable one_ne_zero) z
  have h : HasDerivAt (value M b (k + 1)) (-M.c + deriv (I M b (k + 1)) z) z := by
    have h1 : HasDerivAt (fun x => -M.c * x) (-M.c) z := by
      simpa using (hasDerivAt_id' z).const_mul (-M.c)
    exact h1.add hI.hasDerivAt
  exact h.deriv

lemma deriv_value_zero (M : Data) (b : ℝ) (z : ℝ) : deriv (value M b 0) z = 0 := by
  have h : value M b 0 = fun _ => 0 := rfl
  rw [h]; simp

lemma deriv_I_zero (M : Data) (b : ℝ) (z : ℝ) : deriv (I M b 0) z = 0 := by
  have h : I M b 0 = fun _ => 0 := rfl
  rw [h]; simp

lemma integrable_deriv (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (n : ℕ) (y : ℝ) :
    Integrable (fun d => deriv (value M b n) (y - d)) M.μ := by
  haveI := hM.μ_prob
  obtain ⟨K, hK0, hK⟩ := deriv_bound (value_nice M hM b hb n)
  exact integrable_shift (contDiff_one_iff_deriv.mp (value_nice M hM b hb n).2.1).2 hK
    (hint M hM) y

end CapacitatedInventory.Discounted.InvStep

namespace CapacitatedInventory.Discounted.InvStep

variable (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
include hM hb

lemma e_of_d (m : ℕ)
    (hd : ∀ x, x ≤ yStar M b (m + 1) → deriv (I M b (m + 1)) x ≤ deriv (I M b m) x) :
    ∀ x, x ≤ yStar M b (m + 1) → deriv (J M b (m + 2)) x ≤ deriv (J M b (m + 1)) x := by
  have hv : ∀ z, z ≤ yStar M b (m + 1) →
      deriv (value M b (m + 1)) z ≤ deriv (value M b m) z := by
    intro z hz
    cases m with
    | zero =>
      rw [deriv_value_succ M hM b hb, deriv_value_zero]
      have := hd z hz
      rw [deriv_I_zero] at this
      linarith [hM.c_nonneg]
    | succ k =>
      rw [deriv_value_succ M hM b hb, deriv_value_succ M hM b hb]
      linarith [hd z hz]
  intro x hx
  rw [(facts M hM b hb (m + 1)).J_deriv, (facts M hM b hb m).J_deriv]
  have hae : ∀ᵐ d ∂M.μ, 0 ≤ d := by
    rw [ae_iff]
    have : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact hM.demand_nonneg
  have : ∫ d, deriv (value M b (m + 1)) (x - d) ∂M.μ ≤ ∫ d, deriv (value M b m) (x - d) ∂M.μ := by
    apply integral_mono_ae (integrable_deriv M hM b hb _ x) (integrable_deriv M hM b hb _ x)
    filter_upwards [hae] with d hd0
    exact hv _ (by linarith)
  have := mul_le_mul_of_nonneg_left this hM.α_pos.le
  linarith

lemma f_of_e (m : ℕ)
    (he : ∀ x, x ≤ yStar M b (m + 1) → deriv (J M b (m + 2)) x ≤ deriv (J M b (m + 1)) x) :
    yStar M b (m + 1) ≤ yStar M b (m + 2) := by
  by_contra h
  push_neg at h
  have F := facts M hM b hb m
  have F' := facts M hM b hb (m + 1)
  have h1 := InvMin.deriv_neg_of_lt (F.J_cd.differentiable one_ne_zero) F.J_cvx F.J_least h
  have h2 := InvMin.deriv_at_min (F'.J_cd.differentiable one_ne_zero) F'.J_cvx F'.J_least
  have := he _ h.le
  linarith

lemma d_zero : ∀ x, x ≤ yStar M b 1 → deriv (I M b 1) x ≤ deriv (I M b 0) x := by
  intro x hx
  have F := facts M hM b hb 0
  rw [F.I_deriv, deriv_I_zero]
  apply InvMin.deriv_nonpos_of_le (F.J_cd.differentiable one_ne_zero) F.J_cvx F.J_least
  exact max_le hx (min_le_left _ _)

lemma d_succ (m : ℕ)
    (he : ∀ x, x ≤ yStar M b (m + 1) → deriv (J M b (m + 2)) x ≤ deriv (J M b (m + 1)) x)
    (hf : yStar M b (m + 1) ≤ yStar M b (m + 2)) :
    ∀ x, x ≤ yStar M b (m + 2) → deriv (I M b (m + 2)) x ≤ deriv (I M b (m + 1)) x := by
  intro x hx
  have F := facts M hM b hb m
  have F' := facts M hM b hb (m + 1)
  have Fd := F.J_cd.differentiable one_ne_zero
  have Fd' := F'.J_cd.differentiable one_ne_zero
  rw [F'.I_deriv, F.I_deriv]
  unfold baseStock
  set A := yStar M b (m + 2)
  set a := yStar M b (m + 1)
  rcases le_or_gt A (x + b) with h1 | h1
  · rw [min_eq_left h1, max_eq_right hx, InvMin.deriv_at_min Fd' F'.J_cvx F'.J_least,
      min_eq_left (hf.trans h1)]
    exact InvMin.deriv_nonneg_of_ge Fd F.J_cvx F.J_least (le_max_right _ _)
  · rw [min_eq_right h1.le, max_eq_right (by linarith)]
    rcases le_or_gt (x + b) a with h2 | h2
    · rw [min_eq_right h2, max_eq_right (by linarith)]
      exact he _ h2
    · rw [min_eq_left h2.le]
      have := InvMin.deriv_nonneg_of_ge Fd F.J_cvx F.J_least (le_max_right x a)
      have := InvMin.deriv_nonpos_of_le Fd' F'.J_cvx F'.J_least h1.le
      linarith

lemma def_all : ∀ m : ℕ,
    (∀ x, x ≤ yStar M b (m + 1) → deriv (I M b (m + 1)) x ≤ deriv (I M b m) x) ∧
    (∀ x, x ≤ yStar M b (m + 1) → deriv (J M b (m + 2)) x ≤ deriv (J M b (m + 1)) x) ∧
    yStar M b (m + 1) ≤ yStar M b (m + 2)
  | 0 => by
    have hd := d_zero M hM b hb
    have he := e_of_d M hM b hb 0 hd
    exact ⟨hd, he, f_of_e M hM b hb 0 he⟩
  | m + 1 => by
    obtain ⟨_, he, hf⟩ := def_all m
    have hd := d_succ M hM b hb m he hf
    have he' := e_of_d M hM b hb (m + 1) hd
    exact ⟨hd, he', f_of_e M hM b hb (m + 1) he'⟩

end CapacitatedInventory.Discounted.InvStep
end

section  -- helper module InvT4
open MeasureTheory Filter Topology Set InvCore

namespace CapacitatedInventory.Discounted.InvStep

lemma bern (s : ℝ) (hs : 0 ≤ s) : ∀ n : ℕ, (1 + s) ^ (n + 1) ≤ 1 + (n + 1) * s * (1 + s) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bern s hs n
    have h1 : 1 ≤ (1 + s) ^ (n + 1) := one_le_pow₀ (by linarith)
    have e : (1 + s) ^ (n + 1 + 1) = (1 + s) ^ (n + 1) * (1 + s) := pow_succ _ _
    have e2 : (1 + s) ^ (n + 1) = (1 + s) ^ n * (1 + s) := pow_succ _ _
    rw [e]
    push_cast
    calc (1 + s) ^ (n + 1) * (1 + s) ≤ (1 + (n + 1) * s * (1 + s) ^ n) * (1 + s) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + s + (n + 1) * s * ((1 + s) ^ n * (1 + s)) := by ring
      _ = 1 + s + (n + 1) * s * (1 + s) ^ (n + 1) := by rw [← e2]
      _ ≤ 1 + (n + 1 + 1) * s * (1 + s) ^ (n + 1) := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hs]

lemma key (t L : ℝ) (ht : 0 ≤ t) (hL : 1 ≤ L) (n : ℕ) :
    (1 + t / L) ^ (n + 1) ≤ 1 + ((n + 1) / L) * (1 + t) ^ (n + 1) := by
  have hL0 : 0 < L := by linarith
  have hs : 0 ≤ t / L := div_nonneg ht hL0.le
  have hst : t / L ≤ t := div_le_self ht hL
  have h1 := bern (t / L) hs n
  have h2 : (1 + t / L) ^ n ≤ (1 + t) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3 : t * (1 + t) ^ n ≤ (1 + t) ^ (n + 1) := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + t) n]
  calc (1 + t / L) ^ (n + 1) ≤ 1 + (n + 1) * (t / L) * (1 + t / L) ^ n := h1
    _ ≤ 1 + (n + 1) * (t / L) * (1 + t) ^ n := by gcongr
    _ = 1 + ((n + 1) / L) * (t * (1 + t) ^ n) := by ring
    _ ≤ 1 + ((n + 1) / L) * (1 + t) ^ (n + 1) := by gcongr

lemma value_le_one_step (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (n : ℕ) (x : ℝ) :
    value M b (n + 1) x ≤ M.G x + M.α * ∫ d, value M b n (x - d) ∂M.μ := by
  have F := facts M hM b hb n
  show -M.c * x + I M b (n + 1) x ≤ _
  rw [F.I_eq]
  have := InvMin.bs_le (F.J_cd.differentiable one_ne_zero) F.J_cvx F.J_least hb x x
    ⟨le_rfl, by linarith⟩
  have e : J M b (n + 1) x = M.c * x + M.G x + M.α * ∫ d, value M b n (x - d) ∂M.μ := rfl
  unfold baseStock
  linarith

/-- Uniform polynomial bound on all `v_n`. -/
lemma value_uniform (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    ∃ K L : ℝ, 0 ≤ K ∧ 1 ≤ L ∧ ∀ n x, value M b n x ≤ K * (L + |x|) ^ M.p := by
  haveI := hM.μ_prob
  obtain ⟨A, hA0, hA⟩ := G_bound M hM
  obtain ⟨q, hq⟩ : ∃ q, M.p = q + 1 := ⟨M.p - 1, by have := hM.p_pos; omega⟩
  set M1 := ∫ d, (1 + |d|) ^ M.p ∂M.μ
  have hM1 : 0 ≤ M1 := integral_nonneg fun _ => by positivity
  have hα0 := hM.α_pos
  have hα1 := hM.α_lt_one
  set L := max 1 (2 * M.α * (q + 1) * M1 / (1 - M.α)) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  set lam := 1 + ((q + 1) / L) * M1 with hlam
  have hαlam : M.α * lam ≤ (1 + M.α) / 2 := by
    have h1 : 2 * M.α * (q + 1) * M1 / (1 - M.α) ≤ L := le_max_right _ _
    have h2 : 2 * M.α * (q + 1) * M1 ≤ L * (1 - M.α) := by
      rw [div_le_iff₀ (by linarith)] at h1; linarith
    have h3 : M.α * ((q + 1) / L * M1) ≤ (1 - M.α) / 2 := by
      rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ hL0 (by norm_num)]
      nlinarith
    rw [hlam]; nlinarith
  set K := A / (1 - M.α * lam) * 1 with hK
  have hden : 0 < 1 - M.α * lam := by linarith
  have hK0 : 0 ≤ K := by positivity
  have hKeq : A + M.α * lam * K ≤ K := by
    rw [hK, mul_one]
    have : A / (1 - M.α * lam) * (1 - M.α * lam) = A := div_mul_cancel₀ _ hden.ne'
    nlinarith
  refine ⟨K, L, hK0, hL1, fun n => ?_⟩
  induction n with
  | zero => intro x; show (0:ℝ) ≤ _; positivity
  | succ n ih =>
    intro x
    have hae : ∀ᵐ d ∂M.μ, 0 ≤ d := by
      rw [ae_iff]
      have : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext; simp
      rw [this]; exact hM.demand_nonneg
    have hX : 0 < L + |x| := by positivity
    have hint1 := hint M hM
    have hbd : ∀ᵐ d ∂M.μ, value M b n (x - d) ≤
        K * (L + |x|) ^ M.p * (1 + ((q + 1) / L) * (1 + |d|) ^ M.p) := by
      filter_upwards [hae] with d hd
      have e1 : L + |x - d| ≤ (L + |x|) * (1 + d / L) := by
        have := abs_sub x d
        rw [abs_of_nonneg hd] at this
        have : (L + |x|) * (1 + d / L) = L + |x| + d + |x| * d / L := by field_simp; ring
        rw [this]
        have : 0 ≤ |x| * d / L := by positivity
        linarith
      have e2 : (1 + d / L) ^ M.p ≤ 1 + ((q + 1) / L) * (1 + |d|) ^ M.p := by
        rw [hq, abs_of_nonneg hd]; exact key d L hd hL1 q
      calc value M b n (x - d) ≤ K * (L + |x - d|) ^ M.p := ih _
        _ ≤ K * ((L + |x|) * (1 + d / L)) ^ M.p := by gcongr
        _ = K * (L + |x|) ^ M.p * (1 + d / L) ^ M.p := by rw [mul_pow]; ring
        _ ≤ _ := by gcongr
    have hI : ∫ d, value M b n (x - d) ∂M.μ ≤ K * (L + |x|) ^ M.p * lam := by
      calc ∫ d, value M b n (x - d) ∂M.μ ≤
          ∫ d, K * (L + |x|) ^ M.p * (1 + ((q + 1) / L) * (1 + |d|) ^ M.p) ∂M.μ :=
            integral_mono_ae (integrable_value M hM b hb n x)
              (((integrable_const 1).add (hint1.const_mul _)).const_mul _) hbd
        _ = K * (L + |x|) ^ M.p * lam := by
            rw [integral_const_mul, integral_add (integrable_const 1) (hint1.const_mul _),
              integral_const_mul]
            simp only [integral_const, smul_eq_mul, hlam, probReal_univ, mul_one]; rfl
    have hG : M.G x ≤ A * (L + |x|) ^ M.p := by
      calc M.G x ≤ A * (1 + |x|) ^ M.p := hA x
        _ ≤ A * (L + |x|) ^ M.p := by gcongr
    have h1 := value_le_one_step M hM b hb n x
    have hP : 0 ≤ (L + |x|) ^ M.p := by positivity
    have := mul_le_mul_of_nonneg_left hI hα0.le
    nlinarith [mul_le_mul_of_nonneg_right hKeq hP]

end CapacitatedInventory.Discounted.InvStep
end

section  -- helper module InvT4b
open MeasureTheory Filter Topology Set InvCore

namespace CapacitatedInventory.Discounted.InvStep

variable (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
include hM hb

lemma value_monotone (x : ℝ) : Monotone (fun n => value M b n x) :=
  monotone_nat_of_le_succ fun n => value_mono M hM b hb n x

lemma value_bdd (x : ℝ) : BddAbove (range fun n => value M b n x) := by
  obtain ⟨K, L, hK, hL, h⟩ := value_uniform M hM b hb
  exact ⟨K * (L + |x|) ^ M.p, by rintro _ ⟨n, rfl⟩; exact h n x⟩

lemma vInf_tendsto (x : ℝ) : Tendsto (fun n => value M b n x) atTop (𝓝 (vInf M b x)) :=
  tendsto_atTop_ciSup (value_monotone M hM b hb x) (value_bdd M hM b hb x)

lemma value_le_vInf (n : ℕ) (x : ℝ) : value M b n x ≤ vInf M b x :=
  le_ciSup (value_bdd M hM b hb x) n

lemma vInf_nonneg (x : ℝ) : 0 ≤ vInf M b x :=
  ((value_nice M hM b hb 0).2.2.1 x).trans (value_le_vInf M hM b hb 0 x)

lemma vInf_convex : ConvexOn ℝ univ (vInf M b) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have h1 := vInf_tendsto M hM b hb (s • x + t • y)
  have h2 := ((vInf_tendsto M hM b hb x).const_smul s).add ((vInf_tendsto M hM b hb y).const_smul t)
  exact le_of_tendsto_of_tendsto' h1 h2 fun n =>
    (value_nice M hM b hb n).1.2 (mem_univ x) (mem_univ y) hs ht hst

lemma vInf_cont : Continuous (vInf M b) := by
  have := (vInf_convex M hM b hb).continuousOn isOpen_univ
  exact continuousOn_univ.mp this

lemma vInf_uniform : ∃ K L : ℝ, 0 ≤ K ∧ 1 ≤ L ∧ ∀ x, vInf M b x ≤ K * (L + |x|) ^ M.p := by
  obtain ⟨K, L, hK, hL, h⟩ := value_uniform M hM b hb
  exact ⟨K, L, hK, hL, fun x => ciSup_le fun n => h n x⟩

omit hM hb in
lemma shift_L (L y d : ℝ) (hL : 1 ≤ L) (p : ℕ) :
    (L + |y - d|) ^ p ≤ (L + |y|) ^ p * (1 + |d|) ^ p := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have := abs_sub y d
  nlinarith [abs_nonneg y, abs_nonneg d, mul_nonneg (abs_nonneg y) (abs_nonneg d)]

/-- A common integrable dominating function for `v_n(y - ·)` and `v_∞(y - ·)`. -/
lemma dom (y : ℝ) : ∃ g : ℝ → ℝ, Integrable g M.μ ∧
    (∀ n d, |value M b n (y - d)| ≤ g d) ∧ ∀ d, |vInf M b (y - d)| ≤ g d := by
  haveI := hM.μ_prob
  obtain ⟨K, L, hK, hL, h⟩ := vInf_uniform M hM b hb
  refine ⟨fun d => K * (L + |y|) ^ M.p * (1 + |d|) ^ M.p, (hint M hM).const_mul _, ?_, ?_⟩
  · intro n d
    rw [abs_of_nonneg ((value_nice M hM b hb n).2.2.1 _)]
    calc value M b n (y - d) ≤ vInf M b (y - d) := value_le_vInf M hM b hb n _
      _ ≤ K * (L + |y - d|) ^ M.p := h _
      _ ≤ K * ((L + |y|) ^ M.p * (1 + |d|) ^ M.p) := by gcongr; exact shift_L L y d hL _
      _ = _ := by ring
  · intro d
    rw [abs_of_nonneg (vInf_nonneg M hM b hb _)]
    calc vInf M b (y - d) ≤ K * (L + |y - d|) ^ M.p := h _
      _ ≤ K * ((L + |y|) ^ M.p * (1 + |d|) ^ M.p) := by gcongr; exact shift_L L y d hL _
      _ = _ := by ring

lemma vInf_integrable (y : ℝ) : Integrable (fun d => vInf M b (y - d)) M.μ := by
  obtain ⟨g, hg, _, h2⟩ := dom M hM b hb y
  exact hg.mono' ((vInf_cont M hM b hb).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun d => by rw [Real.norm_eq_abs]; exact h2 d)

lemma E_tendsto (y : ℝ) : Tendsto (fun n => ∫ d, value M b n (y - d) ∂M.μ) atTop
    (𝓝 (∫ d, vInf M b (y - d) ∂M.μ)) := by
  obtain ⟨g, hg, h1, _⟩ := dom M hM b hb y
  apply tendsto_integral_of_dominated_convergence g
  · intro n
    exact ((value_nice M hM b hb n).2.1.continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact hg
  · exact fun n => Eventually.of_forall fun d => by rw [Real.norm_eq_abs]; exact h1 n d
  · exact Eventually.of_forall fun d => vInf_tendsto M hM b hb (y - d)

lemma J_tendsto (y : ℝ) : Tendsto (fun n => J M b (n + 1) y) atTop (𝓝 (JInf M b y)) := by
  have := ((E_tendsto M hM b hb y).const_mul M.α).const_add (M.c * y + M.G y)
  exact this

lemma JInf_convex : ConvexOn ℝ univ (JInf M b) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have h1 := J_tendsto M hM b hb (s • x + t • y)
  have h2 := ((J_tendsto M hM b hb x).const_smul s).add ((J_tendsto M hM b hb y).const_smul t)
  exact le_of_tendsto_of_tendsto' h1 h2 fun n =>
    (facts M hM b hb n).J_cvx.2 (mem_univ x) (mem_univ y) hs ht hst

lemma JInf_cont : Continuous (JInf M b) :=
  continuousOn_univ.mp ((JInf_convex M hM b hb).continuousOn isOpen_univ)

lemma JInf_ge (y : ℝ) : M.c * y + M.G y ≤ JInf M b y := by
  have : 0 ≤ ∫ d, vInf M b (y - d) ∂M.μ := integral_nonneg fun d => vInf_nonneg M hM b hb _
  have := mul_nonneg hM.α_pos.le this
  show _ ≤ M.c * y + M.G y + M.α * _
  linarith

lemma JInf_least : IsLeast (minimizers (JInf M b)) (yInfStar M b) :=
  InvMin.least_min (JInf_cont M hM b hb) (tendsto_atTop_mono (JInf_ge M hM b hb) hM.cG_tendsto)

lemma value_one_ge (x : ℝ) : M.G (baseStock b (yStar M b 1) x) ≤ value M b 1 x := by
  have F := facts M hM b hb 0
  show _ ≤ -M.c * x + I M b 1 x
  rw [F.I_eq]
  have hm := InvMin.bs_mem (a := yStar M b 1) hb x
  have e : J M b 1 (baseStock b (yStar M b 1) x) = M.c * baseStock b (yStar M b 1) x +
      M.G (baseStock b (yStar M b 1) x) + M.α * ∫ d, value M b 0 (baseStock b (yStar M b 1) x - d) ∂M.μ := rfl
  have h0 : ∫ d, value M b 0 (baseStock b (yStar M b 1) x - d) ∂M.μ = 0 := by
    show ∫ d, (0:ℝ) ∂M.μ = 0; simp
  rw [e, h0]
  have : M.c * x ≤ M.c * baseStock b (yStar M b 1) x := mul_le_mul_of_nonneg_left hm.1 hM.c_nonneg
  linarith

lemma vInf_cocompact : Tendsto (vInf M b) (cocompact ℝ) atTop := by
  have hG := hM.G_tendsto
  rw [cocompact_eq_atBot_atTop] at hG ⊢
  have hbs : Tendsto (baseStock b (yStar M b 1)) (atBot ⊔ atTop) (atBot ⊔ atTop) := by
    apply Tendsto.sup
    · exact (tendsto_atBot_mono (fun x => (InvMin.bs_mem (a := yStar M b 1) hb x).2)
        (tendsto_atBot_add_const_right _ b tendsto_id)).mono_right le_sup_left
    · exact (tendsto_atTop_mono (fun x => (InvMin.bs_mem (a := yStar M b 1) hb x).1)
        tendsto_id).mono_right le_sup_right
  have h1 := hG.comp hbs
  refine tendsto_atTop_mono (fun x => ?_) h1
  exact (value_one_ge M hM b hb x).trans (value_le_vInf M hM b hb 1 x)

end CapacitatedInventory.Discounted.InvStep
end

section  -- helper module InvT4c
open MeasureTheory Filter Topology Set InvCore

namespace CapacitatedInventory.Discounted.InvStep

variable (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
include hM hb

lemma ae_nonneg : ∀ᵐ d ∂M.μ, 0 ≤ d := by
  rw [ae_iff]
  have : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext; simp
  rw [this]; exact hM.demand_nonneg

lemma dv_le (m : ℕ) (z : ℝ) (hz : z ≤ yStar M b (m + 1)) :
    deriv (value M b (m + 1)) z ≤ deriv (value M b m) z := by
  have hd := (def_all M hM b hb m).1
  cases m with
  | zero =>
    rw [deriv_value_succ M hM b hb, deriv_value_zero]
    have := hd z hz
    rw [deriv_I_zero] at this
    linarith [hM.c_nonneg]
  | succ k =>
    rw [deriv_value_succ M hM b hb, deriv_value_succ M hM b hb]
    linarith [hd z hz]

lemma ystar_mono : Monotone (fun n => yStar M b (n + 1)) :=
  monotone_nat_of_le_succ fun n => (def_all M hM b hb n).2.2

lemma diff_antitone (k : ℕ) :
    AntitoneOn (fun z => value M b (k + 1) z - value M b k z) (Iic (yStar M b (k + 1))) := by
  have d1 := (value_nice M hM b hb (k + 1)).2.1.differentiable one_ne_zero
  have d0 := (value_nice M hM b hb k).2.1.differentiable one_ne_zero
  apply antitoneOn_of_deriv_nonpos (convex_Iic _) (d1.sub d0).continuous.continuousOn
    (d1.sub d0).differentiableOn
  intro z hz
  rw [interior_Iic] at hz
  rw [deriv_sub (d1 z) (d0 z)]
  linarith [dv_le M hM b hb k z (le_of_lt hz)]

lemma gap_antitone (n : ℕ) :
    AntitoneOn (fun z => vInf M b z - value M b n z) (Iic (yStar M b (n + 1))) := by
  -- partial gaps
  have hpart : ∀ j, AntitoneOn (fun z => value M b (n + j) z - value M b n z)
      (Iic (yStar M b (n + 1))) := by
    intro j
    induction j with
    | zero => intro x _ y _ _; simp
    | succ j ih =>
      intro x hx y hy hxy
      have h := diff_antitone M hM b hb (n + j)
      have hsub : Iic (yStar M b (n + 1)) ⊆ Iic (yStar M b (n + j + 1)) :=
        Iic_subset_Iic.mpr (ystar_mono M hM b hb (by omega))
      have h1 : value M b (n + j + 1) y - value M b (n + j) y ≤
          value M b (n + j + 1) x - value M b (n + j) x := h (hsub hx) (hsub hy) hxy
      have h2 : value M b (n + j) y - value M b n y ≤ value M b (n + j) x - value M b n x :=
        ih hx hy hxy
      show value M b (n + j + 1) y - value M b n y ≤ value M b (n + j + 1) x - value M b n x
      linarith
  intro x hx y hy hxy
  have hj : Tendsto (fun j : ℕ => n + j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left j n) tendsto_id
  have tx : Tendsto (fun j => value M b (n + j) x - value M b n x) atTop
      (𝓝 (vInf M b x - value M b n x)) :=
    ((vInf_tendsto M hM b hb x).comp hj).sub_const _
  have ty : Tendsto (fun j => value M b (n + j) y - value M b n y) atTop
      (𝓝 (vInf M b y - value M b n y)) :=
    ((vInf_tendsto M hM b hb y).comp hj).sub_const _
  exact le_of_tendsto_of_tendsto' ty tx fun j => hpart j hx hy hxy

lemma J_le_JInf (n : ℕ) (y : ℝ) : J M b (n + 1) y ≤ JInf M b y := by
  have : ∫ d, value M b n (y - d) ∂M.μ ≤ ∫ d, vInf M b (y - d) ∂M.μ :=
    integral_mono (integrable_value M hM b hb n y) (vInf_integrable M hM b hb y)
      fun d => value_le_vInf M hM b hb n _
  show M.c * y + M.G y + M.α * _ ≤ M.c * y + M.G y + M.α * _
  have := mul_le_mul_of_nonneg_left this hM.α_pos.le
  linarith

lemma J_mono {m n : ℕ} (h : m ≤ n) (y : ℝ) : J M b (m + 1) y ≤ J M b (n + 1) y := by
  have : ∫ d, value M b m (y - d) ∂M.μ ≤ ∫ d, value M b n (y - d) ∂M.μ :=
    integral_mono (integrable_value M hM b hb m y) (integrable_value M hM b hb n y)
      fun d => value_monotone M hM b hb _ h
  show M.c * y + M.G y + M.α * _ ≤ M.c * y + M.G y + M.α * _
  have := mul_le_mul_of_nonneg_left this hM.α_pos.le
  linarith

lemma ystar_le_inf (n : ℕ) : yStar M b (n + 1) ≤ yInfStar M b := by
  by_contra h
  push Not at h
  set y := yInfStar M b
  set a := yStar M b (n + 1)
  have F := facts M hM b hb n
  -- J_{n+1}(y) > J_{n+1}(a)
  have hJ : J M b (n + 1) a < J M b (n + 1) y := by
    rcases (F.J_least.1 y).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : y ∈ minimizers (J M b (n + 1)) := fun z => h1 ▸ F.J_least.1 z
      exact absurd (F.J_least.2 this) (not_le.mpr h)
  -- gap comparison
  have hgap : ∫ d, (vInf M b (a - d) - value M b n (a - d)) ∂M.μ ≤
      ∫ d, (vInf M b (y - d) - value M b n (y - d)) ∂M.μ := by
    apply integral_mono_ae ((vInf_integrable M hM b hb a).sub (integrable_value M hM b hb n a))
      ((vInf_integrable M hM b hb y).sub (integrable_value M hM b hb n y))
    filter_upwards [ae_nonneg M hM b hb] with d hd
    exact gap_antitone M hM b hb n (show y - d ≤ a by linarith) (show a - d ≤ a by linarith)
      (by linarith)
  rw [integral_sub (vInf_integrable M hM b hb a) (integrable_value M hM b hb n a),
    integral_sub (vInf_integrable M hM b hb y) (integrable_value M hM b hb n y)] at hgap
  have eJ : ∀ z, JInf M b z - J M b (n + 1) z =
      M.α * (∫ d, vInf M b (z - d) ∂M.μ - ∫ d, value M b n (z - d) ∂M.μ) := by
    intro z
    show M.c * z + M.G z + M.α * _ - (M.c * z + M.G z + M.α * _) = _
    ring
  have := mul_le_mul_of_nonneg_left hgap hM.α_pos.le
  have hmin := (JInf_least M hM b hb).1 a
  have e1 := eJ a
  have e2 := eJ y
  linarith

lemma ystar_tendsto : Tendsto (fun n => yStar M b n) atTop (𝓝 (yInfStar M b)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hbdd : BddAbove (range fun n => yStar M b (n + 1)) :=
    ⟨yInfStar M b, by rintro _ ⟨n, rfl⟩; exact ystar_le_inf M hM b hb n⟩
  have ht := tendsto_atTop_ciSup (ystar_mono M hM b hb) hbdd
  set L := ⨆ n, yStar M b (n + 1)
  have hL : L ≤ yInfStar M b := ciSup_le fun n => ystar_le_inf M hM b hb n
  have hmin : L ∈ minimizers (JInf M b) := by
    intro z
    have hm : ∀ m, J M b (m + 1) L ≤ JInf M b z := by
      intro m
      have hc := (facts M hM b hb m).J_cd.continuous
      have t1 : Tendsto (fun n => J M b (m + 1) (yStar M b (n + 1))) atTop (𝓝 (J M b (m + 1) L)) :=
        (hc.tendsto L).comp ht
      apply le_of_tendsto t1
      filter_upwards [eventually_ge_atTop m] with n hn
      calc J M b (m + 1) (yStar M b (n + 1)) ≤ J M b (n + 1) (yStar M b (n + 1)) :=
            J_mono M hM b hb hn _
        _ ≤ J M b (n + 1) z := (facts M hM b hb n).J_least.1 z
        _ ≤ JInf M b z := J_le_JInf M hM b hb n z
    exact le_of_tendsto' (J_tendsto M hM b hb L) hm
  have : yInfStar M b ≤ L := (JInf_least M hM b hb).2 hmin
  have hLe : L = yInfStar M b := le_antisymm hL this
  rw [← hLe]; exact ht

end CapacitatedInventory.Discounted.InvStep
end

section  -- helper module InvT4d
open MeasureTheory Filter Topology Set InvCore

namespace CapacitatedInventory.Discounted.InvStep

lemma cvx_bs_le {J : ℝ → ℝ} (hv : ConvexOn ℝ univ J) {a : ℝ} (ha : ∀ z, J a ≤ J z)
    {b : ℝ} (x : ℝ) : ∀ y ∈ Icc x (x + b), J (max x (min a (x + b))) ≤ J y := by
  intro y ⟨hy1, hy2⟩
  have seg : ∀ u v w : ℝ, u ≤ w → w ≤ v → J w ≤ max (J u) (J v) := fun u v w h1 h2 =>
    hv.le_on_segment (mem_univ u) (mem_univ v) (by rw [segment_eq_Icc (h1.trans h2)]; exact ⟨h1, h2⟩)
  rcases le_or_gt a x with h1 | h1
  · rw [max_eq_left (min_le_left _ _ |>.trans h1)]
    have := seg a y x h1 hy1
    rcases max_cases (J a) (J y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at this
    · exact this.trans (ha y)
    · exact this
  · rcases le_or_gt a (x + b) with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1.le]; exact ha y
    · rw [min_eq_right h2.le, max_eq_right (by linarith)]
      have := seg y a (x + b) hy2 h2.le
      rcases max_cases (J y) (J a) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at this
      · exact this
      · exact this.trans (ha y)

variable (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
include hM hb

lemma opt_eq (x : ℝ) :
    vInf M b x = JInf M b (baseStock b (yInfStar M b) x) - M.c * x := by
  set z := baseStock b (yInfStar M b) x
  have hz : z ∈ Icc x (x + b) := InvMin.bs_mem hb x
  have hv : ∀ n, value M b (n + 1) x = -M.c * x + J M b (n + 1) (baseStock b (yStar M b (n + 1)) x) :=
    fun n => by show -M.c * x + I M b (n + 1) x = _; rw [(facts M hM b hb n).I_eq]
  have ht := (vInf_tendsto M hM b hb x).comp (tendsto_add_atTop_nat 1)
  apply le_antisymm
  · apply le_of_tendsto' ht
    intro n
    simp only [Function.comp_apply]
    rw [hv n]
    have F := facts M hM b hb n
    have := InvMin.bs_le (F.J_cd.differentiable one_ne_zero) F.J_cvx F.J_least hb x z hz
    have := J_le_JInf M hM b hb n z
    unfold baseStock at *
    linarith
  · have hzt : Tendsto (fun n => baseStock b (yStar M b (n + 1)) x) atTop (𝓝 z) := by
      have h1 := (ystar_tendsto M hM b hb).comp (tendsto_add_atTop_nat 1)
      have hc : Continuous (fun a : ℝ => baseStock b a x) := by unfold baseStock; fun_prop
      exact (hc.tendsto _).comp h1
    have hm : ∀ m, -M.c * x + J M b (m + 1) z ≤ vInf M b x := by
      intro m
      have hc := (facts M hM b hb m).J_cd.continuous
      have t1 := ((hc.tendsto z).comp hzt).const_add (-M.c * x)
      apply le_of_tendsto_of_tendsto t1 ht
      filter_upwards [eventually_ge_atTop m] with n hn
      simp only [Function.comp_apply]
      rw [hv n]
      have := J_mono M hM b hb hn (baseStock b (yStar M b (n + 1)) x)
      linarith
    have := le_of_tendsto' ((J_tendsto M hM b hb z).const_add (-M.c * x)) hm
    linarith

end CapacitatedInventory.Discounted.InvStep
end

section  -- helper module InvProb2
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CapacitatedInventory.Discounted.InvProb

lemma measurable_term (M : Data) (hGm : Measurable M.G) (π : ℕ → ℝ → ℝ)
    (hπ : ∀ t, Measurable (π t)) (x : ℝ) (t : ℕ) :
    Measurable (fun ω => ENNReal.ofReal M.α ^ t *
      stageCost M (stateSeq dynamics π x ω t) (π t (stateSeq dynamics π x ω t))) := by
  have hs := measurable_stateSeq π hπ x t
  have h1 := (hπ t).comp hs
  apply Measurable.const_mul
  unfold stageCost
  exact ENNReal.measurable_ofReal.comp (((h1.sub hs).const_mul M.c).add (hGm.comp h1))

lemma nPeriodCost_succ (M : Data) [IsProbabilityMeasure M.μ] (hGm : Measurable M.G)
    (π : ℕ → ℝ → ℝ) (hπ : ∀ t, Measurable (π t)) (n : ℕ) (x : ℝ) :
    nPeriodCost M π (n + 1) x = stageCost M x (π 0 x) +
      ENNReal.ofReal M.α * ∫⁻ d, nPeriodCost M (fun t => π (t + 1)) n (π 0 x - d) ∂M.μ := by
  haveI : IsProbabilityMeasure (iidSeqLaw M.μ) := by unfold iidSeqLaw; infer_instance
  unfold nPeriodCost horizonCost
  rw [lintegral_cons M.μ _ (Finset.measurable_sum _ fun t _ => measurable_term M hGm π hπ x t)]
  have hpt : ∀ d ω, (∑ t ∈ Finset.range (n + 1), ENNReal.ofReal M.α ^ t *
      stageCost M (stateSeq dynamics π x (cons d ω) t) (π t (stateSeq dynamics π x (cons d ω) t))) =
      stageCost M x (π 0 x) + ENNReal.ofReal M.α * ∑ t ∈ Finset.range n, ENNReal.ofReal M.α ^ t *
        stageCost M (stateSeq dynamics (fun t => π (t + 1)) (π 0 x - d) ω t)
          ((fun t => π (t + 1)) t (stateSeq dynamics (fun t => π (t + 1)) (π 0 x - d) ω t)) := by
    intro d ω
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [stateSeq_cons, pow_zero, one_mul, pow_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro t _; ring
  simp_rw [hpt]
  have hπ' : ∀ t, Measurable ((fun t => π (t + 1)) t) := fun t => hπ (t + 1)
  have inner : ∀ d, ∫⁻ ω, (stageCost M x (π 0 x) + ENNReal.ofReal M.α *
      ∑ t ∈ Finset.range n, ENNReal.ofReal M.α ^ t *
        stageCost M (stateSeq dynamics (fun t => π (t + 1)) (π 0 x - d) ω t)
          ((fun t => π (t + 1)) t (stateSeq dynamics (fun t => π (t + 1)) (π 0 x - d) ω t)))
      ∂(iidSeqLaw M.μ) = stageCost M x (π 0 x) + ENNReal.ofReal M.α *
      ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal M.α ^ t *
        stageCost M (stateSeq dynamics (fun t => π (t + 1)) (π 0 x - d) ω t)
          ((fun t => π (t + 1)) t (stateSeq dynamics (fun t => π (t + 1)) (π 0 x - d) ω t))
      ∂(iidSeqLaw M.μ) := by
    intro d
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [inner]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end CapacitatedInventory.Discounted.InvProb
end

section  -- helper module InvRenew3
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CapacitatedInventory.Discounted.InvProb

open CapacitatedInventory.Discounted.InvCycle

variable (b y : ℝ)

noncomputable def CycleCost (M : Data) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  (∑' t : ℕ, if (t : ℕ∞) < cycleLength b y ω then g b y M ω t else 0) +
    ∑' k : ℕ, if cycleLength b y ω = (k : ℕ∞) then
      ENNReal.ofReal M.α ^ k * ENNReal.ofReal (M.c * (y - X b y ω k)) else 0

noncomputable def Renewal (M : Data) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, if cycleLength b y ω = (k : ℕ∞) then ENNReal.ofReal M.α ^ k * Cost b y M (shiftk k ω) else 0

lemma cond_of_eq {ω : ℕ → ℝ} {k : ℕ} (h : cycleLength b y ω = (k : ℕ∞)) :
    1 ≤ k ∧ baseStock b y (X b y ω k) = y := by
  unfold cycleLength at h
  exact ((iInf_eq_iff _ k).mp h).1

lemma cost_decomp (M : Data) (hM : M.Standing) (hb : 0 ≤ b) (ω : ℕ → ℝ) :
    Cost b y M ω = CycleCost b y M ω + Renewal b y M ω := by
  unfold CycleCost Renewal
  cases h : cycleLength b y ω using ENat.recTopCoe with
  | top =>
    simp only [ENat.natCast_lt_top, if_true]
    have : ∀ k : ℕ, ¬ ((⊤ : ℕ∞) = (k : ℕ∞)) := fun k => (ENat.natCast_ne_top k).symm
    simp only [this, if_false, tsum_zero, add_zero]
    rfl
  | coe k =>
    have hk := cond_of_eq b y (show cycleLength b y ω = (k : ℕ∞) from h)
    have e1 : (∑' t, if ((t : ℕ) : ℕ∞) < ((k : ℕ) : ℕ∞) then g b y M ω t else 0) =
        ∑ t ∈ Finset.range k, g b y M ω t := by
      rw [tsum_eq_sum (s := Finset.range k)]
      · apply Finset.sum_congr rfl
        intro t ht
        rw [if_pos (by exact_mod_cast Finset.mem_range.mp ht)]
      · intro t ht
        rw [if_neg]
        intro hlt
        exact ht (Finset.mem_range.mpr (by exact_mod_cast hlt))
    have e2 : ∀ (F : ℕ → ℝ≥0∞), (∑' j, if ((k : ℕ) : ℕ∞) = ((j : ℕ) : ℕ∞) then F j else 0) = F k := by
      intro F
      rw [tsum_eq_single k]
      · simp
      · intro j hj
        rw [if_neg]
        intro hc
        exact hj (by exact_mod_cast hc.symm)
    rw [e1, e2 (fun j => ENNReal.ofReal M.α ^ j * ENNReal.ofReal (M.c * (y - X b y ω j))),
      e2 (fun j => ENNReal.ofReal M.α ^ j * Cost b y M (shiftk j ω)),
      cost_split b y M hM hb ω k hk.2]
    ring

end CapacitatedInventory.Discounted.InvProb

namespace CapacitatedInventory.Discounted.InvProb

open CapacitatedInventory.Discounted.InvCycle

variable (b y : ℝ)

lemma T_dep (k : ℕ) (ω ω' : ℕ → ℝ) (h : ∀ i < k, ω i = ω' i) :
    cycleLength b y ω = (k : ℕ∞) ↔ cycleLength b y ω' = (k : ℕ∞) := by
  have hc : ∀ s ≤ k, (baseStock b y (X b y ω s) = y ↔ baseStock b y (X b y ω' s) = y) := by
    intro s hs
    rw [X_dep b y ω ω' s (fun i hi => h i (by omega))]
  unfold cycleLength
  rw [iInf_eq_iff, iInf_eq_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, (hc k le_rfl).mp h2⟩, fun s ⟨hs1, hs2⟩ => ?_⟩
    by_contra hlt
    push Not at hlt
    exact absurd (h3 s ⟨hs1, (hc s hlt.le).mpr hs2⟩) (by omega)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, (hc k le_rfl).mpr h2⟩, fun s ⟨hs1, hs2⟩ => ?_⟩
    by_contra hlt
    push Not at hlt
    exact absurd (h3 s ⟨hs1, (hc s hlt.le).mp hs2⟩) (by omega)

variable (M : Data) (hM : M.Standing) (hb : 0 < b)
include hM hb

lemma measurable_g (t : ℕ) : Measurable (fun ω => g b y M ω t) := by
  have hbs : Continuous (baseStock b y) := by unfold baseStock; fun_prop
  exact measurable_term M hM.G_contDiff.continuous.measurable (stationary (baseStock b y))
    (fun _ => hbs.measurable) y t

lemma measurable_Cost : Measurable (Cost b y M) :=
  Measurable.ennreal_tsum fun t => measurable_g b y M hM hb t

lemma B_eq : cost M (stationary (baseStock b y)) y =
    ∫⁻ ω, CycleCost b y M ω ∂(iidSeqLaw M.μ) +
      (∑' k : ℕ, ENNReal.ofReal M.α ^ k * iidSeqLaw M.μ {ω | cycleLength b y ω = (k : ℕ∞)}) *
        cost M (stationary (baseStock b y)) y := by
  haveI := hM.μ_prob
  have hC := measurable_Cost b y M hM hb
  have hRterm : ∀ k : ℕ, Measurable (fun ω => if cycleLength b y ω = (k : ℕ∞) then
      ENNReal.ofReal M.α ^ k * Cost b y M (shiftk k ω) else 0) := fun k =>
    Measurable.ite (measurableSet_cycle b y hb k)
      (measurable_const.mul (hC.comp (measurable_shiftk k))) measurable_const
  rw [cost_eq]
  conv_lhs => rw [show (fun ω => Cost b y M ω) = fun ω => CycleCost b y M ω + Renewal b y M ω from
    funext fun ω => cost_decomp b y M hM hb.le ω]
  rw [lintegral_add_right _ (show Measurable (Renewal b y M) from Measurable.ennreal_tsum hRterm)]
  congr 1
  unfold Renewal
  rw [lintegral_tsum fun k => (hRterm k).aemeasurable, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro k
  have e : (fun ω => if cycleLength b y ω = (k : ℕ∞) then
      ENNReal.ofReal M.α ^ k * Cost b y M (shiftk k ω) else 0) =
      fun ω => ENNReal.ofReal M.α ^ k * ({ω | cycleLength b y ω = (k : ℕ∞)}.indicator 1 ω *
        Cost b y M (shiftk k ω)) := by
    funext ω
    by_cases h : cycleLength b y ω = (k : ℕ∞) <;> simp [h, Set.indicator]
  rw [e, lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    indep_shift M.μ k ({ω | cycleLength b y ω = (k : ℕ∞)}.indicator 1) (Cost b y M)
      (measurable_one.indicator (measurableSet_cycle b y hb k))
      hC, lintegral_indicator_one (measurableSet_cycle b y hb k), mul_assoc]
  intro ω ω' h
  simp only [Set.indicator, mem_setOf_eq, T_dep b y k ω ω' h, Pi.one_apply]

end CapacitatedInventory.Discounted.InvProb
end

section  -- helper module InvRenew4
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CapacitatedInventory.Discounted.InvProb

open CapacitatedInventory.Discounted.InvCycle

variable (b y : ℝ)

/-- `w_t = D^{(t)} - t b`. -/
def wt (t : ℕ) (ω : ℕ → ℝ) : ℝ := cumDemand t ω - t * b

/-- `A_t`: no renewal in periods `1, …, t-1`. -/
def At (t : ℕ) (ω : ℕ → ℝ) : Prop := ∀ i : ℕ, 1 ≤ i → i < t → 0 < cumDemand i ω - i * b

lemma wt_succ (t : ℕ) (ω : ℕ → ℝ) : wt b (t + 1) ω = wt b t ω + ω t - b := by
  unfold wt cumDemand; rw [Finset.sum_range_succ]; push_cast; ring

lemma bs_pos {w : ℝ} (hb : 0 < b) (hw : 0 < w) : baseStock b y (y - b - w) = y - w := by
  unfold baseStock
  rw [show y - b - w + b = y - w by ring, min_eq_right (by linarith), max_eq_right (by linarith)]

lemma X_path (hb : 0 < b) (ω : ℕ → ℝ) : ∀ t, 1 ≤ t → At b t ω → X b y ω t = y - b - wt b t ω
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, _ => by
    show baseStock b y y - ω 0 = _
    rw [bs_self b y hb.le]; unfold wt cumDemand; simp
  | t + 2, _, hA => by
    have hA' : At b (t + 1) ω := fun i h1 h2 => hA i h1 (by omega)
    have ih := X_path hb ω (t + 1) (by omega) hA'
    have hw : 0 < wt b (t + 1) ω := hA (t + 1) (by omega) (by omega)
    show baseStock b y (X b y ω (t + 1)) - ω (t + 1) = _
    rw [ih, bs_pos b y hb hw, wt_succ b (t + 1)]; ring

lemma wt_lower (hb : 0 < b) (ω : ℕ → ℝ) (hω : ∀ i, 0 ≤ ω i) :
    ∀ t, 1 ≤ t → At b t ω → -b ≤ wt b t ω
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, _ => by unfold wt cumDemand; simp; linarith [hω 0]
  | t + 2, _, hA => by
    have hw : 0 < wt b (t + 1) ω := hA (t + 1) (by omega) (by omega)
    rw [wt_succ]; linarith [hω (t + 1)]

lemma cond_iff (hb : 0 < b) (ω : ℕ → ℝ) (hω : ∀ i, 0 ≤ ω i) (t : ℕ) (ht : 1 ≤ t)
    (hA : At b t ω) : baseStock b y (X b y ω t) = y ↔ wt b t ω ≤ 0 := by
  rw [X_path b y hb ω t ht hA]
  have hl := wt_lower b hb ω hω t ht hA
  constructor
  · intro h
    by_contra hw; push Not at hw
    rw [bs_pos b y hb hw] at h; linarith
  · intro hw
    unfold baseStock
    rw [show y - b - wt b t ω + b = y - wt b t ω by ring, min_eq_left (by linarith),
      max_eq_right (by linarith)]

lemma noCond_iff (hb : 0 < b) (ω : ℕ → ℝ) (hω : ∀ i, 0 ≤ ω i) :
    ∀ t, (∀ s, 1 ≤ s → s ≤ t → ¬ baseStock b y (X b y ω s) = y) ↔ At b (t + 1) ω
  | 0 => by
    constructor
    · intro _ i h1 h2; omega
    · intro _ s h1 h2; omega
  | t + 1 => by
    have ih := noCond_iff hb ω hω t
    constructor
    · intro h
      have hA : At b (t + 1) ω := ih.mp fun s h1 h2 => h s h1 (by omega)
      have hc := h (t + 1) (by omega) le_rfl
      rw [cond_iff b y hb ω hω (t + 1) (by omega) hA] at hc
      push Not at hc
      intro i h1 h2
      rcases (show i < t + 1 ∨ i = t + 1 by omega) with h3 | h3
      · exact hA i h1 h3
      · subst h3; exact hc
    · intro hA s h1 h2
      have hA' : At b (t + 1) ω := fun i h1 h2 => hA i h1 (by omega)
      rcases (show s ≤ t ∨ s = t + 1 by omega) with h3 | h3
      · exact ih.mpr hA' s h1 h3
      · subst h3
        rw [cond_iff b y hb ω hω (t + 1) (by omega) hA']
        push Not
        exact hA (t + 1) (by omega) (by omega)

lemma lt_T_iff (t : ℕ) (ω : ℕ → ℝ) :
    (t : ℕ∞) < cycleLength b y ω ↔ ∀ s, 1 ≤ s → s ≤ t → ¬ baseStock b y (X b y ω s) = y := by
  constructor
  · intro h s h1 h2 hc
    have : cycleLength b y ω ≤ s := iInf₂_le s ⟨h1, hc⟩
    have : (t : ℕ∞) < s := lt_of_lt_of_le h this
    have : t < s := by exact_mod_cast this
    omega
  · intro h
    by_contra hle
    push Not at hle
    have hne : cycleLength b y ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top t) hle
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have hc := cond_of_eq b y hm.symm
    have : (m : ℕ∞) ≤ t := hm ▸ hle
    exact h m hc.1 (by exact_mod_cast this) hc.2

lemma eq_T_iff (hb : 0 < b) (ω : ℕ → ℝ) (hω : ∀ i, 0 ≤ ω i) (k : ℕ) (hk : 1 ≤ k) :
    cycleLength b y ω = (k : ℕ∞) ↔ At b k ω ∧ wt b k ω ≤ 0 := by
  unfold cycleLength
  rw [iInf_eq_iff]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hn := noCond_iff b y hb ω hω j
  constructor
  · rintro ⟨⟨_, hc⟩, hmin⟩
    have hA : At b (j + 1) ω := hn.mp fun s h1 h2 hcs => absurd (hmin s ⟨h1, hcs⟩) (by omega)
    exact ⟨hA, (cond_iff b y hb ω hω (j + 1) hk hA).mp hc⟩
  · rintro ⟨hA, hw⟩
    refine ⟨⟨hk, (cond_iff b y hb ω hω (j + 1) hk hA).mpr hw⟩, fun s ⟨h1, hcs⟩ => ?_⟩
    by_contra hlt; push Not at hlt
    exact hn.mpr hA s h1 (by omega) hcs

end CapacitatedInventory.Discounted.InvProb
end

section  -- helper module InvRenew5
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CapacitatedInventory.Discounted.InvProb

open CapacitatedInventory.Discounted.InvCycle

variable (b y : ℝ)

lemma measurable_wt (t : ℕ) : Measurable (wt b t) := by
  unfold wt cumDemand
  exact (Finset.measurable_sum _ fun j _ => measurable_pi_apply j).sub_const _

lemma measurableSet_At (t : ℕ) : MeasurableSet {ω : ℕ → ℝ | At b t ω} := by
  have : {ω : ℕ → ℝ | At b t ω} = ⋂ i ∈ Finset.range t, {ω | 1 ≤ i → 0 < wt b i ω} := by
    ext ω; simp only [At, mem_setOf_eq, mem_iInter, Finset.mem_range, wt]
    constructor
    · intro h i hi h1; exact h i h1 hi
    · intro h i h1 hi; exact h i hi h1
  rw [this]
  refine Finset.measurableSet_biInter _ fun i _ => ?_
  by_cases h : 1 ≤ i
  · simp only [h, true_implies]
    exact measurableSet_lt measurable_const (measurable_wt b i)
  · simp [h]

lemma Q_lintegral (M : Data) (t : ℕ) (S : Set ℝ) (hS : MeasurableSet S) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ w in S, f w ∂(cycleQ M b t) =
      ∫⁻ ω, ({ω | At b t ω} ∩ (wt b t) ⁻¹' S).indicator (fun ω => f (wt b t ω)) ω ∂(iidSeqLaw M.μ) := by
  unfold cycleQ
  have hw := measurable_wt b t
  show ∫⁻ w in S, f w ∂(Measure.map (wt b t) ((iidSeqLaw M.μ).restrict {ω | At b t ω})) = _
  rw [setLIntegral_map hS hf hw]
  rw [Measure.restrict_restrict (hw hS), lintegral_indicator ((measurableSet_At b t).inter (hw hS)),
    Set.inter_comm]

lemma ae_nonneg_seq (M : Data) (hM : M.Standing) : ∀ᵐ ω ∂(iidSeqLaw M.μ), ∀ i, 0 ≤ ω i := by
  haveI := hM.μ_prob
  rw [ae_all_iff]
  intro i
  have h : (iidSeqLaw M.μ).map (fun ω => ω i) = M.μ := Measure.infinitePi_map_eval _ i
  have hae : ∀ᵐ d ∂M.μ, 0 ≤ d := by
    rw [ae_iff]
    have : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact hM.demand_nonneg
  rw [← h] at hae
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hae

noncomputable def Fcyc (M : Data) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (M.G y) +
    (∑' s : ℕ, ENNReal.ofReal (M.α ^ (s + 1)) * {ω | At b (s + 2) ω}.indicator
      (fun ω => ENNReal.ofReal (M.c * b + M.G (y - wt b (s + 1) ω))) ω) +
    ∑' s : ℕ, ENNReal.ofReal (M.α ^ (s + 1)) * ({ω | At b (s + 1) ω} ∩ (wt b (s + 1)) ⁻¹' Ioc (-b) 0).indicator
      (fun ω => ENNReal.ofReal (M.c * (b + wt b (s + 1) ω))) ω

lemma cyc_eq (M : Data) (hM : M.Standing) (hb : 0 < b) (ω : ℕ → ℝ) (hω : ∀ i, 0 ≤ ω i) :
    CycleCost b y M ω = Fcyc b y M ω := by
  have hα := hM.α_pos.le
  unfold CycleCost Fcyc
  rw [tsum_eq_zero_add' (f := fun t : ℕ => if (t : ℕ∞) < cycleLength b y ω then g b y M ω t else 0)
    ENNReal.summable, tsum_eq_zero_add' (f := fun k : ℕ => if cycleLength b y ω = (k : ℕ∞) then
      ENNReal.ofReal M.α ^ k * ENNReal.ofReal (M.c * (y - X b y ω k)) else 0) ENNReal.summable]
  have hT0 : ((0 : ℕ) : ℕ∞) < cycleLength b y ω := by
    rw [lt_T_iff]; intro s h1 h2; omega
  have hT0' : ¬ cycleLength b y ω = ((0 : ℕ) : ℕ∞) := fun h => by rw [h] at hT0; exact lt_irrefl _ hT0
  rw [if_pos hT0, if_neg hT0', zero_add]
  have hg0 : g b y M ω 0 = ENNReal.ofReal (M.G y) := by
    simp only [g, pow_zero, one_mul]
    show stageCost M y (baseStock b y y) = _
    rw [bs_self b y hb.le]; unfold stageCost; simp
  rw [hg0, add_assoc, add_assoc (ENNReal.ofReal (M.G y))]
  congr 2
  · apply tsum_congr
    intro s
    by_cases hA : At b (s + 2) ω
    · have hlt : ((s + 1 : ℕ) : ℕ∞) < cycleLength b y ω :=
        (lt_T_iff b y (s + 1) ω).mpr ((noCond_iff b y hb ω hω (s + 1)).mpr hA)
      rw [if_pos hlt, Set.indicator_of_mem (show ω ∈ {ω | At b (s + 2) ω} from hA)]
      have hA' : At b (s + 1) ω := fun i h1 h2 => hA i h1 (by omega)
      have hw : 0 < wt b (s + 1) ω := hA (s + 1) (by omega) (by omega)
      simp only [g]
      rw [X_path b y hb ω (s + 1) (by omega) hA', bs_pos b y hb hw, ENNReal.ofReal_pow hα]
      unfold stageCost
      congr 3; ring
    · have hlt : ¬ ((s + 1 : ℕ) : ℕ∞) < cycleLength b y ω := by
        rw [lt_T_iff, noCond_iff b y hb ω hω (s + 1)]; exact hA
      rw [if_neg hlt, Set.indicator_of_notMem (show ω ∉ {ω | At b (s + 2) ω} from hA), mul_zero]
  · apply tsum_congr
    intro s
    by_cases hT : cycleLength b y ω = ((s + 1 : ℕ) : ℕ∞)
    · rw [if_pos hT]
      obtain ⟨hA, hw⟩ := (eq_T_iff b y hb ω hω (s + 1) (by omega)).mp hT
      have hl := wt_lower b hb ω hω (s + 1) (by omega) hA
      rw [X_path b y hb ω (s + 1) (by omega) hA, ENNReal.ofReal_pow hα]
      rcases hl.lt_or_eq with hl | hl
      · rw [Set.indicator_of_mem (show ω ∈ {ω | At b (s + 1) ω} ∩ (wt b (s + 1)) ⁻¹' Ioc (-b) 0 from
          ⟨hA, hl, hw⟩)]
        congr 2; ring
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | At b (s + 1) ω} ∩ (wt b (s + 1)) ⁻¹' Ioc (-b) 0 from
          fun h => by
            have := h.2
            rw [mem_preimage, mem_Ioc, ← hl] at this
            exact lt_irrefl _ this.1)]
        rw [show y - (y - b - wt b (s + 1) ω) = b + wt b (s + 1) ω by ring, ← hl]
        simp
    · rw [if_neg hT, Set.indicator_of_notMem, mul_zero]
      rintro ⟨hA, _, hw⟩
      exact hT ((eq_T_iff b y hb ω hω (s + 1) (by omega)).mpr ⟨hA, hw⟩)

end CapacitatedInventory.Discounted.InvProb

namespace CapacitatedInventory.Discounted.InvProb

variable (b y : ℝ)

lemma At_succ_eq (s : ℕ) : {ω : ℕ → ℝ | At b (s + 2) ω} =
    {ω | At b (s + 1) ω} ∩ (wt b (s + 1)) ⁻¹' Ioi 0 := by
  ext ω
  simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ioi, At, wt]
  constructor
  · intro h; exact ⟨fun i h1 h2 => h i h1 (by omega), h (s + 1) (by omega) (by omega)⟩
  · rintro ⟨h, h'⟩ i h1 h2
    rcases (show i < s + 1 ∨ i = s + 1 by omega) with h3 | h3
    · exact h i h1 h3
    · subst h3; exact h'

lemma int_cycle (M : Data) (hM : M.Standing) (hb : 0 < b) :
    ∫⁻ ω, CycleCost b y M ω ∂(iidSeqLaw M.μ) = cycleH M b y := by
  haveI := hM.μ_prob
  haveI : IsProbabilityMeasure (iidSeqLaw M.μ) := by unfold iidSeqLaw; infer_instance
  have hGc := hM.G_contDiff.continuous
  have hae : ∀ᵐ ω ∂(iidSeqLaw M.μ), CycleCost b y M ω = Fcyc b y M ω := by
    filter_upwards [ae_nonneg_seq M hM] with ω hω
    exact cyc_eq b y M hM hb ω hω
  rw [lintegral_congr_ae hae]
  have hm1 : ∀ s : ℕ, Measurable (fun ω => ENNReal.ofReal (M.α ^ (s + 1)) * {ω | At b (s + 2) ω}.indicator
      (fun ω => ENNReal.ofReal (M.c * b + M.G (y - wt b (s + 1) ω))) ω) := by
    intro s
    apply Measurable.const_mul
    apply Measurable.indicator _ (measurableSet_At b (s + 2))
    exact ENNReal.measurable_ofReal.comp (measurable_const.add
      (hGc.measurable.comp (measurable_const.sub (measurable_wt b (s + 1)))))
  have hm2 : ∀ s : ℕ, Measurable (fun ω => ENNReal.ofReal (M.α ^ (s + 1)) *
      ({ω | At b (s + 1) ω} ∩ (wt b (s + 1)) ⁻¹' Ioc (-b) 0).indicator
      (fun ω => ENNReal.ofReal (M.c * (b + wt b (s + 1) ω))) ω) := by
    intro s
    apply Measurable.const_mul
    apply Measurable.indicator _ ((measurableSet_At b (s + 1)).inter (measurable_wt b (s + 1) measurableSet_Ioc))
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.add (measurable_wt b (s + 1))))
  unfold Fcyc cycleH cycleC
  rw [lintegral_add_right _ (Measurable.ennreal_tsum hm2), lintegral_add_left measurable_const, lintegral_const,
    measure_univ, mul_one, lintegral_tsum (fun s => (hm1 s).aemeasurable),
    lintegral_tsum (fun s => (hm2 s).aemeasurable)]
  congr 1
  · congr 1
    apply tsum_congr; intro s
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Q_lintegral b M (s + 1) (Ioi 0) measurableSet_Ioi (fun w => ENNReal.ofReal (M.c * b + M.G (y - w)))
        (ENNReal.measurable_ofReal.comp (measurable_const.add (hGc.measurable.comp (measurable_const.sub measurable_id)))),
      At_succ_eq]
  · apply tsum_congr; intro s
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Q_lintegral b M (s + 1) (Ioc (-b) 0) measurableSet_Ioc (fun w => ENNReal.ofReal (M.c * (b + w)))
        (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.add measurable_id)))]

end CapacitatedInventory.Discounted.InvProb
end

section  -- helper module InvT1
open MeasureTheory Filter
open scoped ENNReal

namespace CapacitatedInventory.Discounted.T1

lemma G_bound (M : Data) (hM : M.Standing) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y, M.G y ≤ A * (1 + |y| ^ M.p) := by
  obtain ⟨C, hC⟩ := hM.G_growth.bound
  rw [Filter.Eventually, mem_cocompact] at hC
  obtain ⟨K, hK, hKs⟩ := hC
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hM.G_contDiff.continuous.continuousOn
  refine ⟨|B| + |C|, by positivity, fun y => ?_⟩
  have hyp : 0 ≤ |y| ^ M.p := by positivity
  by_cases hy : y ∈ K
  · have := hB y hy
    have h1 : M.G y ≤ ‖M.G y‖ := le_abs_self _
    have : B ≤ |B| := le_abs_self _
    nlinarith [abs_nonneg C, abs_nonneg B]
  · have := hKs hy
    simp only [Set.mem_setOf_eq, Real.norm_eq_abs, abs_pow, abs_abs] at this
    have h1 : M.G y ≤ |M.G y| := le_abs_self _
    have : C ≤ |C| := le_abs_self _
    nlinarith [abs_nonneg C, abs_nonneg B]

lemma state_bound (b : ℝ) (π : ℕ → ℝ → ℝ) (hπ : IsPolicySeq b π) (x : ℝ) (ω : ℕ → ℝ) :
    ∀ t, |stateSeq dynamics π x ω t| ≤ |x| + t * b + ∑ j ∈ Finset.range t, |ω j| := by
  intro t
  induction t with
  | zero => simp [stateSeq]
  | succ t ih =>
    simp only [stateSeq, dynamics, Finset.sum_range_succ]
    have hf := (hπ t).2 (stateSeq dynamics π x ω t)
    simp only [feasibleSet, Set.mem_Icc] at hf
    set z := stateSeq dynamics π x ω t
    have h1 : |π t z| ≤ |z| + b := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le z, le_abs_self z, hf.1, hf.2]
    have h2 : |π t z - ω t| ≤ |π t z| + |ω t| := abs_sub _ _
    push_cast
    linarith


lemma pow3 (n : ℕ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ (n + 1) ≤ 3 ^ n * (a ^ (n + 1) + b ^ (n + 1) + c ^ (n + 1)) := by
  have := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 3))) (f := ![a, b, c])
    (by intro i _; fin_cases i <;> simp [ha, hb, hc]) n
  simpa [Fin.sum_univ_three, add_assoc] using this

lemma stage_real (p n : ℕ) (hp : p = n + 1) (c A b x z y Gy : ℝ) (t : ℕ) (ω : ℕ → ℝ)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hb : 0 ≤ b) (hG : Gy ≤ A * (1 + |y| ^ p))
    (hzy : z ≤ y) (hyz : y ≤ z + b)
    (hz : |z| ≤ |x| + t * b + ∑ j ∈ Finset.range t, |ω j|) :
    c * (y - z) + Gy ≤ c * b + A + A * 3 ^ n * (|x| ^ p + (((t : ℝ) + 1) * b) ^ p) +
      A * 3 ^ n * (t : ℝ) ^ n * ∑ j ∈ Finset.range t, |ω j| ^ p := by
  subst hp
  set S := ∑ j ∈ Finset.range t, |ω j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hy : |y| ≤ |x| + ((t : ℝ) + 1) * b + S := by
    have : |y| ≤ |z| + b := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le z, le_abs_self z]
    linarith
  have h1 : c * (y - z) ≤ c * b := mul_le_mul_of_nonneg_left (by linarith) hc
  have h2 : |y| ^ (n + 1) ≤ (|x| + ((t : ℝ) + 1) * b + S) ^ (n + 1) :=
    pow_le_pow_left₀ (abs_nonneg _) hy _
  have h3 := pow3 n |x| (((t : ℝ) + 1) * b) S (abs_nonneg _) (by positivity) hS
  have h4 : S ^ (n + 1) ≤ (t : ℝ) ^ n * ∑ j ∈ Finset.range t, |ω j| ^ (n + 1) := by
    have := pow_sum_le_card_mul_sum_pow (s := Finset.range t) (f := fun j => |ω j|)
      (fun j _ => abs_nonneg _) n
    simpa using this
  have hA3 : 0 ≤ A * 3 ^ n := by positivity
  have h5 : A * |y| ^ (n + 1) ≤ A * (3 ^ n * (|x| ^ (n + 1) + (((t : ℝ) + 1) * b) ^ (n + 1) +
      (t : ℝ) ^ n * ∑ j ∈ Finset.range t, |ω j| ^ (n + 1))) := by
    apply mul_le_mul_of_nonneg_left _ hA
    calc |y| ^ (n + 1) ≤ _ := h2
      _ ≤ _ := h3
      _ ≤ _ := by gcongr
  nlinarith

end CapacitatedInventory.Discounted.T1

open CapacitatedInventory.Discounted CapacitatedInventory.Discounted.T1 in
theorem CapacitatedInventory.Discounted.T1.cost_bound (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, ∀ π : ℕ → ℝ → ℝ, IsPolicySeq b π → ∀ x : ℝ,
      cost M π x ≤ ENNReal.ofReal (K * (1 + |x| ^ M.p)) := by
  obtain ⟨A, hA0, hA⟩ := G_bound M hM
  obtain ⟨n, hn⟩ : ∃ n, M.p = n + 1 := ⟨M.p - 1, by have := hM.p_pos; omega⟩
  haveI := hM.μ_prob
  set m := ∫ d, |d| ^ M.p ∂M.μ with hm_def
  have hm0 : 0 ≤ m := integral_nonneg (fun _ => by positivity)
  have hmint : Integrable (fun d : ℝ => |d| ^ M.p) M.μ := by
    have := (hM.moments M.p le_rfl).abs
    simpa [abs_pow] using this
  have hα0 : 0 ≤ M.α := hM.α_pos.le
  have hα1 : ‖M.α‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hα0]; exact hM.α_lt_one
  set K0 := M.c * b + A + A * 3 ^ n * (1 + b ^ M.p + m) with hK0
  have hc := hM.c_nonneg
  have hK00 : 0 ≤ K0 := by positivity
  have hsum : Summable (fun t : ℕ => M.α ^ t * ((t : ℝ) + 1) ^ M.p) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one M.p hα1
    have h2 := (summable_nat_add_iff 1).mpr h
    have h3 := h2.mul_left (M.α⁻¹)
    refine h3.congr fun t => ?_
    push_cast
    rw [pow_succ]
    field_simp [hM.α_pos.ne']
  refine ⟨K0 * ∑' t : ℕ, M.α ^ t * ((t : ℝ) + 1) ^ M.p, fun π hπ x => ?_⟩
  let F : ℕ → (ℕ → ℝ) → ℝ := fun t ω =>
    M.c * b + A + A * 3 ^ n * (|x| ^ M.p + (((t : ℝ) + 1) * b) ^ M.p) +
      A * 3 ^ n * (t : ℝ) ^ n * ∑ j ∈ Finset.range t, |ω j| ^ M.p
  let g : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun t ω => ENNReal.ofReal (M.α ^ t) * ENNReal.ofReal (F t ω)
  have hpt : ∀ ω t, ENNReal.ofReal M.α ^ t *
      stageCost M (stateSeq dynamics π x ω t) (π t (stateSeq dynamics π x ω t)) ≤ g t ω := by
    intro ω t
    rw [← ENNReal.ofReal_pow hα0]
    simp only [g]
    gcongr
    unfold stageCost
    apply ENNReal.ofReal_le_ofReal
    have hf := (hπ t).2 (stateSeq dynamics π x ω t)
    simp only [feasibleSet, Set.mem_Icc] at hf
    exact stage_real M.p n hn M.c A b x _ _ _ t ω hc hA0 hb.le (hA _) hf.1 hf.2
      (state_bound b π hπ x ω t)
  have hgm : ∀ t, Measurable (g t) := by
    intro t
    apply Measurable.const_mul
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.const_add
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro j _
    fun_prop
  have hjint : ∀ j, Integrable (fun ω : ℕ → ℝ => |ω j| ^ M.p) (iidSeqLaw M.μ) := by
    intro j
    have := (integrable_map_measure (g := fun d : ℝ => |d| ^ M.p) (f := fun ω : ℕ → ℝ => ω j)
      (μ := iidSeqLaw M.μ) (by fun_prop) (measurable_pi_apply j).aemeasurable).mp
    apply this
    unfold iidSeqLaw
    rw [Measure.infinitePi_map_eval]
    exact hmint
  have hjval : ∀ j, ∫ ω, |ω j| ^ M.p ∂(iidSeqLaw M.μ) = m := by
    intro j
    rw [hm_def]
    conv_rhs => rw [← Measure.infinitePi_map_eval (fun _ : ℕ => M.μ) j]
    rw [integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]
    rfl
  have : IsProbabilityMeasure (iidSeqLaw M.μ) := by unfold iidSeqLaw; infer_instance
  have hgi : ∀ t, ∫⁻ ω, g t ω ∂(iidSeqLaw M.μ) ≤
      ENNReal.ofReal (M.α ^ t * ((t : ℝ) + 1) ^ M.p) * ENNReal.ofReal (K0 * (1 + |x| ^ M.p)) := by
    intro t
    have hFint : Integrable (F t) (iidSeqLaw M.μ) :=
      (integrable_const _).add ((integrable_finsetSum _ fun j _ => hjint j).const_mul _)
    have hFnn : 0 ≤ᵐ[iidSeqLaw M.μ] F t := Filter.Eventually.of_forall fun ω => by
      simp only [F]; positivity
    have hFm : Measurable (F t) := by
      apply Measurable.const_add
      apply Measurable.const_mul
      apply Finset.measurable_sum
      intro j _
      fun_prop
    simp only [g]
    rw [lintegral_const_mul _ hFm.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hFint hFnn]
    have hval : ∫ ω, F t ω ∂(iidSeqLaw M.μ) =
        M.c * b + A + A * 3 ^ n * (|x| ^ M.p + (((t : ℝ) + 1) * b) ^ M.p) +
          A * 3 ^ n * (t : ℝ) ^ n * (t * m) := by
      simp only [F]
      rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun j _ => hjint j).const_mul _),
        integral_const, integral_const_mul, integral_finsetSum _ fun j _ => hjint j]
      simp [hjval]
    rw [hval, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc (M.α ^ t)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα0 t)
    have hu : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ M.p := one_le_pow₀ (by linarith [t.cast_nonneg (α := ℝ)])
    have htp : (t : ℝ) ^ n * t ≤ ((t : ℝ) + 1) ^ M.p := by
      rw [hn, pow_succ]; gcongr <;> linarith
    have hX : 0 ≤ |x| ^ M.p := by positivity
    have hbp : (((t : ℝ) + 1) * b) ^ M.p = ((t : ℝ) + 1) ^ M.p * b ^ M.p := mul_pow _ _ _
    rw [hbp]
    set u := ((t : ℝ) + 1) ^ M.p
    have hA3 : 0 ≤ A * 3 ^ n := by positivity
    have hbp0 : 0 ≤ b ^ M.p := by positivity
    have e1 : A * 3 ^ n * (t : ℝ) ^ n * (t * m) ≤ A * 3 ^ n * u * m := by
      have : (t : ℝ) ^ n * (t * m) ≤ u * m := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right htp hm0
      nlinarith
    have e2 : u * K0 * (1 + |x| ^ M.p) = u * K0 + u * K0 * |x| ^ M.p := by ring
    have e3 : (M.c * b + A) ≤ u * (M.c * b + A) := by nlinarith [mul_nonneg hc hb.le]
    have e4 : A * 3 ^ n * |x| ^ M.p ≤ u * K0 * |x| ^ M.p := by
      have : A * 3 ^ n ≤ u * K0 := by
        rw [hK0]; nlinarith [mul_nonneg hc hb.le, mul_nonneg hA3 hbp0, mul_nonneg hA3 hm0]
      exact mul_le_mul_of_nonneg_right this hX
    have e5 : u * K0 = u * (M.c * b + A) + u * (A * 3 ^ n) + u * (A * 3 ^ n * b ^ M.p) +
        u * (A * 3 ^ n * m) := by rw [hK0]; ring
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ u) hA3]
  calc cost M π x ≤ ∫⁻ ω, ∑' t, g t ω ∂(iidSeqLaw M.μ) :=
        lintegral_mono fun ω => ENNReal.tsum_le_tsum (hpt ω)
    _ = ∑' t, ∫⁻ ω, g t ω ∂(iidSeqLaw M.μ) := lintegral_tsum fun t => (hgm t).aemeasurable
    _ ≤ ∑' t : ℕ, ENNReal.ofReal (M.α ^ t * ((t : ℝ) + 1) ^ M.p) *
          ENNReal.ofReal (K0 * (1 + |x| ^ M.p)) := ENNReal.tsum_le_tsum hgi
    _ = ENNReal.ofReal (K0 * (∑' t : ℕ, M.α ^ t * ((t : ℝ) + 1) ^ M.p) * (1 + |x| ^ M.p)) := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) hsum,
          ← ENNReal.ofReal_mul (tsum_nonneg fun t => by positivity)]
        congr 1; ring
end

section  -- helper module InvProb3
open MeasureTheory Filter Topology Set
open scoped ENNReal
open CapacitatedInventory.Discounted.InvStep

namespace CapacitatedInventory.Discounted.InvProb

variable (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
include hM hb

lemma ofReal_formula (w : ℝ → ℝ) (hw0 : ∀ z, 0 ≤ w z) (x y : ℝ) (hy : x ≤ y)
    (hwi : Integrable (fun d => w (y - d)) M.μ) :
    stageCost M x y + ENNReal.ofReal M.α * ∫⁻ d, ENNReal.ofReal (w (y - d)) ∂M.μ =
      ENNReal.ofReal (M.c * (y - x) + M.G y + M.α * ∫ d, w (y - d) ∂M.μ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hwi (Eventually.of_forall fun d => hw0 _),
    ← ENNReal.ofReal_mul hM.α_pos.le, stageCost, ← ENNReal.ofReal_add]
  · have := mul_nonneg hM.c_nonneg (sub_nonneg.mpr hy)
    have := hM.G_nonneg y
    positivity
  · exact mul_nonneg hM.α_pos.le (integral_nonneg fun d => hw0 _)

lemma policy_shift {π : ℕ → ℝ → ℝ} (hπ : IsPolicySeq b π) : IsPolicySeq b (fun t => π (t + 1)) :=
  fun t => hπ (t + 1)

lemma lower : ∀ n (π : ℕ → ℝ → ℝ), IsPolicySeq b π → ∀ x,
    ENNReal.ofReal (value M b n x) ≤ nPeriodCost M π n x
  | 0, π, _, x => by
    have : value M b 0 x = 0 := rfl
    rw [this, ENNReal.ofReal_zero]; exact bot_le
  | n + 1, π, hπ, x => by
    haveI := hM.μ_prob
    have hGm : Measurable M.G := hM.G_contDiff.continuous.measurable
    rw [nPeriodCost_succ M hGm π (fun t => (hπ t).1) n x]
    have hy := (hπ 0).2 x
    set y := π 0 x
    have ih := lower n (fun t => π (t + 1)) (policy_shift M hM b hb hπ)
    calc ENNReal.ofReal (value M b (n + 1) x)
        ≤ ENNReal.ofReal (M.c * (y - x) + M.G y + M.α * ∫ d, value M b n (y - d) ∂M.μ) := by
          apply ENNReal.ofReal_le_ofReal
          have F := facts M hM b hb n
          show -M.c * x + I M b (n + 1) x ≤ _
          rw [F.I_eq]
          have := InvMin.bs_le (F.J_cd.differentiable one_ne_zero) F.J_cvx F.J_least hb x y hy
          have e : J M b (n + 1) y = M.c * y + M.G y + M.α * ∫ d, value M b n (y - d) ∂M.μ := rfl
          unfold baseStock
          linarith
      _ = stageCost M x y + ENNReal.ofReal M.α *
            ∫⁻ d, ENNReal.ofReal (value M b n (y - d)) ∂M.μ :=
          (ofReal_formula M hM b hb (value M b n) (value_nice M hM b hb n).2.2.1 x y hy.1
            (integrable_value M hM b hb n y)).symm
      _ ≤ _ := by
          gcongr with d
          exact ih (y - d)

lemma bs_policy (f : ℕ → ℝ) : IsPolicySeq b (fun t => baseStock b (f t)) := by
  intro t
  refine ⟨?_, fun x => InvMin.bs_mem hb x⟩
  unfold baseStock
  exact (by fun_prop : Continuous fun x : ℝ => max x (min (f t) (x + b))).measurable

lemma exact_cost : ∀ n x, nPeriodCost M (fun t => baseStock b (yStar M b (n - t))) n x =
    ENNReal.ofReal (value M b n x)
  | 0, x => by
    have : value M b 0 x = 0 := rfl
    rw [this, ENNReal.ofReal_zero]
    simp [nPeriodCost, horizonCost]
  | n + 1, x => by
    haveI := hM.μ_prob
    have hGm : Measurable M.G := hM.G_contDiff.continuous.measurable
    rw [nPeriodCost_succ M hGm (fun t => baseStock b (yStar M b (n + 1 - t)))
      (fun t => (bs_policy M hM b hb (fun t => yStar M b (n + 1 - t)) t).1) n x]
    have hsh : (fun t => (fun t => baseStock b (yStar M b (n + 1 - t))) (t + 1)) =
        fun t => baseStock b (yStar M b (n - t)) := by
      funext t; simp only [Nat.add_sub_add_right]
    rw [hsh]
    simp only [Nat.sub_zero]
    set y := baseStock b (yStar M b (n + 1)) x
    have hy : y ∈ Icc x (x + b) := InvMin.bs_mem hb x
    simp_rw [exact_cost n]
    rw [ofReal_formula M hM b hb (value M b n) (value_nice M hM b hb n).2.2.1 x y hy.1
      (integrable_value M hM b hb n y)]
    congr 1
    show _ = -M.c * x + I M b (n + 1) x
    rw [(facts M hM b hb n).I_eq]
    show _ = -M.c * x + (M.c * y + M.G y + M.α * _)
    ring

lemma cost_ge_n (π : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : nPeriodCost M π n x ≤ cost M π x := by
  unfold nPeriodCost cost horizonCost discountedCost
  exact lintegral_mono fun ω => ENNReal.sum_le_tsum _

lemma vInf_le_cost (π : ℕ → ℝ → ℝ) (hπ : IsPolicySeq b π) (x : ℝ) :
    ENNReal.ofReal (vInf M b x) ≤ cost M π x := by
  have t := (ENNReal.continuous_ofReal.tendsto _).comp (vInf_tendsto M hM b hb x)
  exact le_of_tendsto' t fun n =>
    (lower M hM b hb n π hπ x).trans (cost_ge_n M hM b hb π n x)

lemma stat_n_le : ∀ n x, nPeriodCost M (stationary (baseStock b (yInfStar M b))) n x ≤
    ENNReal.ofReal (vInf M b x)
  | 0, x => by simp [nPeriodCost, horizonCost]
  | n + 1, x => by
    haveI := hM.μ_prob
    have hGm : Measurable M.G := hM.G_contDiff.continuous.measurable
    rw [nPeriodCost_succ M hGm (stationary (baseStock b (yInfStar M b)))
      (fun t => (bs_policy M hM b hb (fun _ => yInfStar M b) t).1) n x]
    set y := baseStock b (yInfStar M b) x
    have hy : y ∈ Icc x (x + b) := InvMin.bs_mem hb x
    have hst : (fun t => stationary (baseStock b (yInfStar M b)) (t + 1)) =
      stationary (baseStock b (yInfStar M b)) := rfl
    rw [hst]
    calc stageCost M x (stationary (baseStock b (yInfStar M b)) 0 x) + ENNReal.ofReal M.α *
          ∫⁻ d, nPeriodCost M (stationary (baseStock b (yInfStar M b))) n
            (stationary (baseStock b (yInfStar M b)) 0 x - d) ∂M.μ
        ≤ stageCost M x y + ENNReal.ofReal M.α * ∫⁻ d, ENNReal.ofReal (vInf M b (y - d)) ∂M.μ := by
          apply add_le_add le_rfl
          gcongr with d
          exact stat_n_le n _
      _ = ENNReal.ofReal (M.c * (y - x) + M.G y + M.α * ∫ d, vInf M b (y - d) ∂M.μ) :=
          ofReal_formula M hM b hb (vInf M b) (vInf_nonneg M hM b hb) x y hy.1
            (vInf_integrable M hM b hb y)
      _ = ENNReal.ofReal (vInf M b x) := by
          congr 1
          rw [opt_eq M hM b hb x]
          show _ = M.c * y + M.G y + M.α * _ - M.c * x
          ring

lemma stat_cost_le (x : ℝ) :
    cost M (stationary (baseStock b (yInfStar M b))) x ≤ ENNReal.ofReal (vInf M b x) := by
  haveI := hM.μ_prob
  have hGm : Measurable M.G := hM.G_contDiff.continuous.measurable
  set π := stationary (baseStock b (yInfStar M b))
  have hπ : ∀ t, Measurable (π t) := fun t => (bs_policy M hM b hb (fun _ => yInfStar M b) t).1
  unfold cost discountedCost
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  rw [lintegral_iSup]
  · exact iSup_le fun n => stat_n_le M hM b hb n x
  · intro n
    exact Finset.measurable_sum _ fun t _ => measurable_term M hGm π hπ x t
  · intro m n hmn ω
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

end CapacitatedInventory.Discounted.InvProb
end

section  -- helper module InvRenew6
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CapacitatedInventory.Discounted.InvProb

open CapacitatedInventory.Discounted.InvCycle

variable (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
include hM hb

lemma cost_ne_top (y : ℝ) : cost M (stationary (baseStock b y)) y ≠ ⊤ := by
  obtain ⟨K, hK⟩ := T1.cost_bound M hM b hb
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hK _ (bs_policy M hM b hb (fun _ => y)) y)

lemma betaE_le (y : ℝ) :
    (∑' k : ℕ, ENNReal.ofReal M.α ^ k * iidSeqLaw M.μ {ω | cycleLength b y ω = (k : ℕ∞)}) ≤
      ENNReal.ofReal M.α := by
  simp_rw [← ENNReal.ofReal_pow hM.α_pos.le]
  exact cycleSum_le M hM b hb y

end CapacitatedInventory.Discounted.InvProb

namespace CapacitatedInventory.Discounted.InvProb

open CapacitatedInventory.Discounted.InvCycle

variable (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
include hM hb

lemma H_le_B (y : ℝ) : cycleH M b y ≤ cost M (stationary (baseStock b y)) y := by
  conv_rhs => rw [B_eq b y M hM hb]
  rw [int_cycle b y M hM hb]
  exact le_self_add

lemma H_ne_top (y : ℝ) : cycleH M b y ≠ ⊤ :=
  ne_top_of_le_ne_top (cost_ne_top M hM b hb y) (H_le_B M hM b hb y)

lemma H_eq (y : ℝ) : (cycleH M b y).toReal =
    (1 - cycleDiscount M b y) * (cost M (stationary (baseStock b y)) y).toReal := by
  have hB := B_eq b y M hM hb
  rw [int_cycle b y M hM hb] at hB
  have hBt := cost_ne_top M hM b hb y
  have hβ := betaE_le M hM b hb y
  have hβt : (∑' k : ℕ, ENNReal.ofReal M.α ^ k * iidSeqLaw M.μ {ω | cycleLength b y ω = (k : ℕ∞)}) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hβ
  have e := congrArg ENNReal.toReal hB
  rw [ENNReal.toReal_add (H_ne_top M hM b hb y) (ENNReal.mul_ne_top hβt hBt),
    ENNReal.toReal_mul] at e
  have hcd : cycleDiscount M b y = (∑' k : ℕ, ENNReal.ofReal M.α ^ k *
      iidSeqLaw M.μ {ω | cycleLength b y ω = (k : ℕ∞)}).toReal := by
    unfold cycleDiscount
    simp_rw [ENNReal.ofReal_pow hM.α_pos.le]
  rw [hcd]
  linarith

omit hb in
lemma state_shift (x y : ℝ) (hxy : baseStock b y x = y) (hyy : baseStock b y y = y) (ω : ℕ → ℝ) :
    ∀ t, stateSeq dynamics (stationary (baseStock b y)) x ω (t + 1) =
      stateSeq dynamics (stationary (baseStock b y)) y ω (t + 1)
  | 0 => by
    show baseStock b y x - ω 0 = baseStock b y y - ω 0
    rw [hxy, hyy]
  | t + 1 => by
    show baseStock b y (stateSeq dynamics (stationary (baseStock b y)) x ω (t + 1)) - ω (t + 1) =
      baseStock b y (stateSeq dynamics (stationary (baseStock b y)) y ω (t + 1)) - ω (t + 1)
    rw [state_shift x y hxy hyy ω t]

lemma shift_cost (x y : ℝ) (h1 : x ≤ y) (h2 : y ≤ x + b) :
    cost M (stationary (baseStock b y)) x =
      ENNReal.ofReal (M.c * (y - x)) + cost M (stationary (baseStock b y)) y := by
  haveI := hM.μ_prob
  haveI : IsProbabilityMeasure (iidSeqLaw M.μ) := by unfold iidSeqLaw; infer_instance
  have hxy : baseStock b y x = y := by
    unfold baseStock; rw [min_eq_left h2, max_eq_right h1]
  have hyy : baseStock b y y = y := bs_self b y hb.le
  unfold cost discountedCost
  have hconst : ∀ (f : (ℕ → ℝ) → ℝ≥0∞) (a : ℝ≥0∞),
      a + ∫⁻ ω, f ω ∂(iidSeqLaw M.μ) = ∫⁻ ω, (a + f ω) ∂(iidSeqLaw M.μ) := fun f a => by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [hconst]
  apply lintegral_congr
  intro ω
  rw [tsum_eq_zero_add' (f := fun t => ENNReal.ofReal M.α ^ t *
      stageCost M (stateSeq dynamics (stationary (baseStock b y)) x ω t)
        (stationary (baseStock b y) t (stateSeq dynamics (stationary (baseStock b y)) x ω t)))
      ENNReal.summable,
    tsum_eq_zero_add' (f := fun t => ENNReal.ofReal M.α ^ t *
      stageCost M (stateSeq dynamics (stationary (baseStock b y)) y ω t)
        (stationary (baseStock b y) t (stateSeq dynamics (stationary (baseStock b y)) y ω t)))
      ENNReal.summable]
  simp only [pow_zero, one_mul]
  have e0 : stageCost M (stateSeq dynamics (stationary (baseStock b y)) x ω 0)
      (stationary (baseStock b y) 0 (stateSeq dynamics (stationary (baseStock b y)) x ω 0)) =
      ENNReal.ofReal (M.c * (y - x)) + stageCost M (stateSeq dynamics (stationary (baseStock b y)) y ω 0)
      (stationary (baseStock b y) 0 (stateSeq dynamics (stationary (baseStock b y)) y ω 0)) := by
    show stageCost M x (baseStock b y x) = _ + stageCost M y (baseStock b y y)
    rw [hxy, hyy]; unfold stageCost
    rw [sub_self, mul_zero, zero_add, ← ENNReal.ofReal_add (mul_nonneg hM.c_nonneg (by linarith))
      (hM.G_nonneg y)]
  rw [e0, add_assoc]
  congr 2
  apply tsum_congr; intro t
  rw [state_shift M hM b x y hxy hyy ω t]

end CapacitatedInventory.Discounted.InvProb
end

section  -- helper module InvRenew7
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CapacitatedInventory.Discounted.InvProb

lemma ofReal_cvx {s t f f1 f2 : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h1 : 0 ≤ f1) (h2 : 0 ≤ f2)
    (h : f ≤ s * f1 + t * f2) :
    ENNReal.ofReal f ≤ ENNReal.ofReal s * ENNReal.ofReal f1 + ENNReal.ofReal t * ENNReal.ofReal f2 := by
  rw [← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

variable (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
include hM hb

lemma H_cvx_E (y1 y2 s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    cycleH M b (s * y1 + t * y2) ≤
      ENNReal.ofReal s * cycleH M b y1 + ENNReal.ofReal t * cycleH M b y2 := by
  have hG := hM.G_convex
  have hGc := hM.G_contDiff.continuous
  have Gc : ∀ u v, M.G (s * u + t * v) ≤ s * M.G u + t * M.G v := fun u v => by
    have := hG.2 (mem_univ u) (mem_univ v) hs ht hst
    simpa [smul_eq_mul] using this
  have hsum : ENNReal.ofReal s + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add hs ht, hst, ENNReal.ofReal_one]
  have hcb : 0 ≤ M.c * b := mul_nonneg hM.c_nonneg hb.le
  unfold cycleH
  -- integrand bound
  have hint : ∀ τ : ℕ, ∫⁻ w in Ioi 0, ENNReal.ofReal (M.c * b + M.G (s * y1 + t * y2 - w)) ∂(cycleQ M b (τ + 1)) ≤
      ENNReal.ofReal s * ∫⁻ w in Ioi 0, ENNReal.ofReal (M.c * b + M.G (y1 - w)) ∂(cycleQ M b (τ + 1)) +
      ENNReal.ofReal t * ∫⁻ w in Ioi 0, ENNReal.ofReal (M.c * b + M.G (y2 - w)) ∂(cycleQ M b (τ + 1)) := by
    intro τ
    have m1 : Measurable (fun w => ENNReal.ofReal (M.c * b + M.G (y1 - w))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.add (hGc.measurable.comp (measurable_const.sub measurable_id)))
    have m2 : Measurable (fun w => ENNReal.ofReal (M.c * b + M.G (y2 - w))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.add (hGc.measurable.comp (measurable_const.sub measurable_id)))
    rw [← lintegral_const_mul _ m1, ← lintegral_const_mul _ m2, ← lintegral_add_left (m1.const_mul _)]
    apply lintegral_mono
    intro w
    apply ofReal_cvx hs ht (by linarith [hM.G_nonneg (y1 - w)]) (by linarith [hM.G_nonneg (y2 - w)])
    have := Gc (y1 - w) (y2 - w)
    rw [show s * (y1 - w) + t * (y2 - w) = s * y1 + t * y2 - w by
      linear_combination (-w) * hst] at this
    nlinarith
  have hG0 := ofReal_cvx hs ht (hM.G_nonneg y1) (hM.G_nonneg y2) (Gc y1 y2)
  set C := cycleC M b
  have hC : C = ENNReal.ofReal s * C + ENNReal.ofReal t * C := by
    rw [← add_mul, hsum, one_mul]
  have hT : (∑' τ : ℕ, ENNReal.ofReal (M.α ^ (τ + 1)) *
      ∫⁻ w in Ioi 0, ENNReal.ofReal (M.c * b + M.G (s * y1 + t * y2 - w)) ∂(cycleQ M b (τ + 1))) ≤
      ENNReal.ofReal s * (∑' τ : ℕ, ENNReal.ofReal (M.α ^ (τ + 1)) *
        ∫⁻ w in Ioi 0, ENNReal.ofReal (M.c * b + M.G (y1 - w)) ∂(cycleQ M b (τ + 1))) +
      ENNReal.ofReal t * (∑' τ : ℕ, ENNReal.ofReal (M.α ^ (τ + 1)) *
        ∫⁻ w in Ioi 0, ENNReal.ofReal (M.c * b + M.G (y2 - w)) ∂(cycleQ M b (τ + 1))) := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro τ
    calc _ ≤ ENNReal.ofReal (M.α ^ (τ + 1)) * (ENNReal.ofReal s *
          ∫⁻ w in Ioi 0, ENNReal.ofReal (M.c * b + M.G (y1 - w)) ∂(cycleQ M b (τ + 1)) +
          ENNReal.ofReal t * ∫⁻ w in Ioi 0, ENNReal.ofReal (M.c * b + M.G (y2 - w)) ∂(cycleQ M b (τ + 1))) := by
          gcongr; exact hint τ
      _ = _ := by ring
  calc _ ≤ (ENNReal.ofReal s * ENNReal.ofReal (M.G y1) + ENNReal.ofReal t * ENNReal.ofReal (M.G y2)) +
        (ENNReal.ofReal s * (∑' τ : ℕ, ENNReal.ofReal (M.α ^ (τ + 1)) *
        ∫⁻ w in Ioi 0, ENNReal.ofReal (M.c * b + M.G (y1 - w)) ∂(cycleQ M b (τ + 1))) +
      ENNReal.ofReal t * (∑' τ : ℕ, ENNReal.ofReal (M.α ^ (τ + 1)) *
        ∫⁻ w in Ioi 0, ENNReal.ofReal (M.c * b + M.G (y2 - w)) ∂(cycleQ M b (τ + 1)))) +
        (ENNReal.ofReal s * C + ENNReal.ofReal t * C) := by
        rw [← hC]; gcongr
    _ = _ := by ring

lemma H_convex : ConvexOn ℝ univ (fun y => (cycleH M b y).toReal) := by
  refine ⟨convex_univ, fun y1 _ y2 _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  have h := H_cvx_E M hM b hb y1 y2 s t hs ht hst
  have hfin : ENNReal.ofReal s * cycleH M b y1 + ENNReal.ofReal t * cycleH M b y2 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (H_ne_top M hM b hb y1),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (H_ne_top M hM b hb y2)⟩
  have := ENNReal.toReal_mono hfin h
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (H_ne_top M hM b hb y1))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (H_ne_top M hM b hb y2)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal ht] at this

omit hM in
lemma local_global {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (a : ℝ)
    (h : ∀ y, |y - a| ≤ b → f a ≤ f y) : ∀ z, f a ≤ f z := by
  intro z
  by_cases hz : |z - a| ≤ b
  · exact h z hz
  · push Not at hz
    have hpos : 0 < |z - a| := lt_trans hb hz
    set θ := b / |z - a|
    have hθ0 : 0 < θ := div_pos hb hpos
    have hθ1 : θ < 1 := (div_lt_one hpos).mpr hz
    have hy : |((1 - θ) * a + θ * z) - a| = b := by
      rw [show (1 - θ) * a + θ * z - a = θ * (z - a) by ring, abs_mul, abs_of_pos hθ0]
      exact div_mul_cancel₀ b hpos.ne'
    have h1 := h _ hy.le
    have h2 := hf.2 (mem_univ a) (mem_univ z) (by linarith : (0:ℝ) ≤ 1 - θ) hθ0.le (by ring)
    simp only [smul_eq_mul] at h2
    nlinarith

end CapacitatedInventory.Discounted.InvProb
end

section  -- helper module InvCor1
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CapacitatedInventory.Discounted.InvProb

open CapacitatedInventory.Discounted.InvCycle

lemma cum_cons (t : ℕ) (d : ℝ) (ω : ℕ → ℝ) :
    cumDemand (t + 1) (cons d ω) = d + cumDemand t ω := by
  unfold cumDemand
  rw [Finset.sum_range_succ', add_comm]
  rfl

lemma cum_atomless (M : Data) (hM : M.Standing) (t : ℕ) (c : ℝ) :
    iidSeqLaw M.μ {ω | cumDemand (t + 1) ω = c} = 0 := by
  haveI := hM.μ_prob
  haveI : IsProbabilityMeasure (iidSeqLaw M.μ) := by unfold iidSeqLaw; infer_instance
  have hS : ∀ s, Measurable (cumDemand s) := fun s => by
    unfold cumDemand; exact Finset.measurable_sum _ fun j _ => measurable_pi_apply j
  have hE : MeasurableSet {ω : ℕ → ℝ | cumDemand (t + 1) ω = c} :=
    measurableSet_eq_fun (hS (t + 1)) measurable_const
  rw [← lintegral_indicator_one hE, lintegral_cons M.μ _ (measurable_one.indicator hE)]
  have hpt : ∀ d ω, ({ω : ℕ → ℝ | cumDemand (t + 1) ω = c}.indicator 1 (cons d ω) : ℝ≥0∞) =
      {p : ℝ × (ℕ → ℝ) | p.1 = c - cumDemand t p.2}.indicator 1 (d, ω) := by
    intro d ω
    simp only [Set.indicator, mem_setOf_eq, cum_cons]
    congr 1
    apply propext; constructor <;> intro h <;> linarith
  simp_rw [hpt]
  have hF : MeasurableSet {p : ℝ × (ℕ → ℝ) | p.1 = c - cumDemand t p.2} :=
    measurableSet_eq_fun measurable_fst (measurable_const.sub ((hS t).comp measurable_snd))
  rw [lintegral_lintegral_swap (f := fun d ω => ({p : ℝ × (ℕ → ℝ) | p.1 = c - cumDemand t p.2}.indicator 1 (d, ω) : ℝ≥0∞))
    (show Measurable (Function.uncurry fun d ω => ({p : ℝ × (ℕ → ℝ) | p.1 = c - cumDemand t p.2}.indicator 1 (d, ω) : ℝ≥0∞))
      from measurable_one.indicator hF).aemeasurable]
  have h0 : ∀ ω : ℕ → ℝ, ∫⁻ d, {p : ℝ × (ℕ → ℝ) | p.1 = c - cumDemand t p.2}.indicator 1 (d, ω) ∂M.μ = 0 := by
    intro ω
    have : (fun d => ({p : ℝ × (ℕ → ℝ) | p.1 = c - cumDemand t p.2}.indicator 1 (d, ω) : ℝ≥0∞)) =
        ({c - cumDemand t ω} : Set ℝ).indicator 1 := by
      funext d; simp [Set.indicator]
    rw [this, lintegral_indicator_one (measurableSet_singleton _)]
    exact hM.demand_density (Real.volume_singleton)
  simp [h0]

lemma Q_zero (M : Data) (hM : M.Standing) (b : ℝ) (t : ℕ) : cycleQ M b (t + 1) {0} = 0 := by
  unfold cycleQ
  have hm : Measurable (fun ω : ℕ → ℝ => cumDemand (t + 1) ω - ((t + 1 : ℕ) : ℝ) * b) :=
    measurable_wt b (t + 1)
  rw [Measure.map_apply hm (measurableSet_singleton 0)]
  apply le_antisymm _ bot_le
  calc _ ≤ iidSeqLaw M.μ ((fun ω : ℕ → ℝ => cumDemand (t + 1) ω - ((t + 1 : ℕ) : ℝ) * b) ⁻¹' {0}) :=
        Measure.restrict_apply_le _ _
    _ = iidSeqLaw M.μ {ω | cumDemand (t + 1) ω = ((t + 1 : ℕ) : ℝ) * b} := by
        congr 1; ext ω; simp [sub_eq_zero]
    _ = 0 := cum_atomless M hM t _

end CapacitatedInventory.Discounted.InvProb
end

section  -- helper module InvCor2
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CapacitatedInventory.Discounted.InvProb

open CapacitatedInventory.Discounted.InvCycle

variable (b y : ℝ)

lemma measurableSet_condY (hb : 0 < b) (s : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | baseStock b y (X b y ω s) = y} := by
  have hbs : Continuous (baseStock b y) := by unfold baseStock; fun_prop
  exact measurableSet_eq_fun (hbs.measurable.comp
    (measurable_stateSeq _ (fun _ => hbs.measurable) y s)) measurable_const

lemma measurableSet_ltT (hb : 0 < b) (t : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | (t : ℕ∞) < cycleLength b y ω} := by
  have : {ω : ℕ → ℝ | (t : ℕ∞) < cycleLength b y ω} =
      ⋂ s ∈ Finset.range (t + 1), {ω | 1 ≤ s → ¬ baseStock b y (X b y ω s) = y} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, Finset.mem_range, lt_T_iff]
    constructor
    · intro h s hs h1; exact h s h1 (by omega)
    · intro h s h1 h2; exact h s (by omega) h1
  rw [this]
  refine Finset.measurableSet_biInter _ fun s _ => ?_
  by_cases h : 1 ≤ s
  · simp only [h, true_implies]; exact (measurableSet_condY b y hb s).compl
  · simp [h]

lemma path_identity (M : Data) (hM : M.Standing) (ω : ℕ → ℝ) :
    ENNReal.ofReal (1 - M.α) * (∑' t : ℕ, ENNReal.ofReal (M.α ^ t) *
      {ω | (t : ℕ∞) < cycleLength b y ω}.indicator 1 ω) +
    (∑' k : ℕ, ENNReal.ofReal (M.α ^ k) * {ω | cycleLength b y ω = (k : ℕ∞)}.indicator 1 ω) = 1 := by
  have hα0 := hM.α_pos.le
  have hα1 := hM.α_lt_one
  cases h : cycleLength b y ω using ENat.recTopCoe with
  | top =>
    simp only [Set.indicator, mem_setOf_eq, h, ENat.natCast_lt_top, if_true, Pi.one_apply, mul_one]
    have : ∀ k : ℕ, ¬ ((⊤ : ℕ∞) = (k : ℕ∞)) := fun k => (ENat.natCast_ne_top k).symm
    simp only [this, if_false, mul_zero, tsum_zero, add_zero]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => pow_nonneg hα0 t)
      (summable_geometric_of_lt_one hα0 hα1), tsum_geometric_of_lt_one hα0 hα1,
      ← ENNReal.ofReal_mul (by linarith), mul_inv_cancel₀ (by linarith), ENNReal.ofReal_one]
  | coe k =>
    have e1 : (∑' t : ℕ, ENNReal.ofReal (M.α ^ t) *
        {ω | (t : ℕ∞) < cycleLength b y ω}.indicator 1 ω) = ∑ t ∈ Finset.range k, ENNReal.ofReal (M.α ^ t) := by
      rw [tsum_eq_sum (s := Finset.range k)]
      · apply Finset.sum_congr rfl; intro t ht
        rw [Set.indicator_of_mem (show ω ∈ {ω | (t : ℕ∞) < cycleLength b y ω} by
          simp only [mem_setOf_eq, h]; exact_mod_cast Finset.mem_range.mp ht)]
        simp
      · intro t ht
        rw [Set.indicator_of_notMem (show ω ∉ {ω | (t : ℕ∞) < cycleLength b y ω} by
          simp only [mem_setOf_eq, h, not_lt]; exact_mod_cast (not_lt.mp (fun h' => ht (Finset.mem_range.mpr h')))),
          mul_zero]
    have e2 : (∑' j : ℕ, ENNReal.ofReal (M.α ^ j) * {ω | cycleLength b y ω = (j : ℕ∞)}.indicator 1 ω) =
        ENNReal.ofReal (M.α ^ k) := by
      rw [tsum_eq_single k]
      · rw [Set.indicator_of_mem (show ω ∈ {ω | cycleLength b y ω = (k : ℕ∞)} from h)]; simp
      · intro j hj
        rw [Set.indicator_of_notMem (show ω ∉ {ω | cycleLength b y ω = (j : ℕ∞)} by
          simp only [mem_setOf_eq, h]; exact fun h' => hj (by exact_mod_cast h'.symm)), mul_zero]
    rw [e1, e2, ← ENNReal.ofReal_sum_of_nonneg (fun t _ => pow_nonneg hα0 t),
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [show (1 - M.α) * ∑ t ∈ Finset.range k, M.α ^ t + M.α ^ k = 1 by
      rw [mul_comm, geom_sum_mul_neg]; ring, ENNReal.ofReal_one]

end CapacitatedInventory.Discounted.InvProb

namespace CapacitatedInventory.Discounted.InvProb

open CapacitatedInventory.Discounted.InvCycle

variable (b y : ℝ)

lemma Qt_Ici (M : Data) (hM : M.Standing) (hb : 0 < b) (t : ℕ) :
    cycleQ M b t (Ici 0) = iidSeqLaw M.μ {ω | (t : ℕ∞) < cycleLength b y ω} := by
  haveI := hM.μ_prob
  haveI : IsProbabilityMeasure (iidSeqLaw M.μ) := by unfold iidSeqLaw; infer_instance
  have h1 : cycleQ M b t (Ici 0) = ∫⁻ w in Ici 0, 1 ∂(cycleQ M b t) := by
    rw [setLIntegral_one]
  rw [h1, Q_lintegral b M t (Ici 0) measurableSet_Ici (fun _ => 1) measurable_const]
  have hmeas : MeasurableSet ({ω | At b t ω} ∩ (wt b t) ⁻¹' Ici 0) :=
    (measurableSet_At b t).inter (measurable_wt b t measurableSet_Ici)
  rw [show (fun ω : ℕ → ℝ => ({ω | At b t ω} ∩ (wt b t) ⁻¹' Ici 0).indicator (fun _ => (1 : ℝ≥0∞)) ω) =
    ({ω | At b t ω} ∩ (wt b t) ⁻¹' Ici 0).indicator 1 from rfl, lintegral_indicator_one hmeas]
  cases t with
  | zero =>
    have e1 : {ω : ℕ → ℝ | At b 0 ω} ∩ (wt b 0) ⁻¹' Ici 0 = univ := by
      ext ω; simp [At, wt, cumDemand]
    have e2 : {ω : ℕ → ℝ | ((0 : ℕ) : ℕ∞) < cycleLength b y ω} = univ := by
      ext ω; simp only [mem_setOf_eq, mem_univ, iff_true]
      rw [lt_T_iff]; intro s h1 h2; omega
    rw [e1, e2]
  | succ s =>
    apply measure_congr
    rw [Filter.eventuallyEq_set]
    have hnz : ∀ᵐ ω ∂(iidSeqLaw M.μ), wt b (s + 1) ω ≠ 0 := by
      have := cum_atomless M hM s (((s + 1 : ℕ) : ℝ) * b)
      rw [measure_eq_zero_iff_ae_notMem] at this
      filter_upwards [this] with ω hω
      intro h0
      apply hω
      show cumDemand (s + 1) ω = ((s + 1 : ℕ) : ℝ) * b
      unfold wt at h0; linarith
    filter_upwards [hnz, ae_nonneg_seq M hM] with ω hw hω
    simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ici]
    rw [lt_T_iff, noCond_iff b y hb ω hω (s + 1)]
    have := At_succ_eq b s
    rw [Set.ext_iff] at this
    have h := this ω
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ioi] at h
    rw [h]
    constructor
    · rintro ⟨hA, hw0⟩; exact ⟨hA, lt_of_le_of_ne hw0 (Ne.symm hw)⟩
    · rintro ⟨hA, hw0⟩; exact ⟨hA, hw0.le⟩

lemma E1 (M : Data) (hM : M.Standing) (hb : 0 < b) :
    ENNReal.ofReal (1 - M.α) * discountedQ M b (Ici 0) +
      (∑' k : ℕ, ENNReal.ofReal (M.α ^ k) * iidSeqLaw M.μ {ω | cycleLength b y ω = (k : ℕ∞)}) = 1 := by
  haveI := hM.μ_prob
  haveI : IsProbabilityMeasure (iidSeqLaw M.μ) := by unfold iidSeqLaw; infer_instance
  have hQ : discountedQ M b (Ici 0) = ∑' t : ℕ, ENNReal.ofReal (M.α ^ t) *
      iidSeqLaw M.μ {ω | (t : ℕ∞) < cycleLength b y ω} := by
    unfold discountedQ
    rw [Measure.sum_apply _ measurableSet_Ici]
    apply tsum_congr; intro t
    rw [Measure.smul_apply, smul_eq_mul, Qt_Ici b y M hM hb t]
  have hpath := lintegral_congr (μ := iidSeqLaw M.μ) (fun ω => path_identity b y M hM ω)
  rw [lintegral_const, measure_univ, mul_one] at hpath
  have hm1 : ∀ t : ℕ, Measurable (fun ω => ENNReal.ofReal (M.α ^ t) *
      {ω | (t : ℕ∞) < cycleLength b y ω}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) ω) := fun t =>
    measurable_const.mul (measurable_one.indicator (measurableSet_ltT b y hb t))
  have hm2 : ∀ k : ℕ, Measurable (fun ω => ENNReal.ofReal (M.α ^ k) *
      {ω | cycleLength b y ω = (k : ℕ∞)}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) ω) := fun k =>
    measurable_const.mul (measurable_one.indicator (measurableSet_cycle b y hb k))
  rw [lintegral_add_left ((Measurable.ennreal_tsum hm1).const_mul _), lintegral_const_mul _
    (Measurable.ennreal_tsum hm1), lintegral_tsum (fun t => (hm1 t).aemeasurable),
    lintegral_tsum (fun k => (hm2 k).aemeasurable)] at hpath
  simp_rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_ltT b y hb _)),
    lintegral_const_mul _ (measurable_one.indicator (measurableSet_cycle b y hb _)),
    lintegral_indicator_one (measurableSet_ltT b y hb _),
    lintegral_indicator_one (measurableSet_cycle b y hb _)] at hpath
  rw [hQ]; exact hpath

end CapacitatedInventory.Discounted.InvProb
end

section  -- helper module InvCor3
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CapacitatedInventory.Discounted.InvProb

open CapacitatedInventory.Discounted.InvCycle

variable (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
include hM hb

/-- lintegral over `Ici 0` against `Q̄`. -/
lemma lint_Qbar (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w in Ici 0, F w ∂(discountedQ M b) =
      F 0 + ∑' t : ℕ, ENNReal.ofReal (M.α ^ (t + 1)) * ∫⁻ w in Ioi 0, F w ∂(cycleQ M b (t + 1)) := by
  haveI := hM.μ_prob
  haveI : IsProbabilityMeasure (iidSeqLaw M.μ) := by unfold iidSeqLaw; infer_instance
  unfold discountedQ
  rw [Measure.restrict_sum _ measurableSet_Ici, lintegral_sum_measure,
    tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [Measure.restrict_smul, lintegral_smul_measure, pow_zero, ENNReal.ofReal_one, one_smul,
      Q_lintegral b M 0 (Ici 0) measurableSet_Ici F hF]
    have e1 : {ω : ℕ → ℝ | At b 0 ω} ∩ (wt b 0) ⁻¹' Ici 0 = univ := by
      ext ω; simp [At, wt, cumDemand]
    rw [e1]
    simp only [indicator_univ]
    have : ∀ ω : ℕ → ℝ, wt b 0 ω = 0 := fun ω => by simp [wt, cumDemand]
    simp_rw [this]
    rw [lintegral_const, measure_univ, mul_one]
  · apply tsum_congr; intro t
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact setLIntegral_congr (Ioi_ae_eq_Ici' (Q_zero M hM b t)).symm

noncomputable def Lfun (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (M.G y) + ∑' t : ℕ, ENNReal.ofReal (M.α ^ (t + 1)) *
    ∫⁻ w in Ioi 0, ENNReal.ofReal (M.G (y - w)) ∂(cycleQ M b (t + 1))

noncomputable def K1E : ℝ≥0∞ :=
  (∑' t : ℕ, ENNReal.ofReal (M.α ^ (t + 1)) *
    ∫⁻ w in Ioi 0, ENNReal.ofReal (M.c * b) ∂(cycleQ M b (t + 1))) + cycleC M b

omit hb in
lemma H_split (y : ℝ) (hb : 0 < b) : cycleH M b y = Lfun M b y + K1E M b := by
  unfold cycleH Lfun K1E
  have hGc := hM.G_contDiff.continuous
  have hsplit : ∀ t : ℕ, ∫⁻ w in Ioi 0, ENNReal.ofReal (M.c * b + M.G (y - w)) ∂(cycleQ M b (t + 1)) =
      ∫⁻ w in Ioi 0, ENNReal.ofReal (M.G (y - w)) ∂(cycleQ M b (t + 1)) +
      ∫⁻ w in Ioi 0, ENNReal.ofReal (M.c * b) ∂(cycleQ M b (t + 1)) := by
    intro t
    rw [← lintegral_add_right _ measurable_const]
    apply lintegral_congr; intro w
    rw [← ENNReal.ofReal_add (hM.G_nonneg _) (mul_nonneg hM.c_nonneg hb.le), add_comm]
  simp_rw [hsplit, mul_add]
  rw [ENNReal.tsum_add]
  ring

lemma L_eq (y : ℝ) : ∫⁻ w in Ici 0, ENNReal.ofReal (M.G (y - w)) ∂(discountedQ M b) = Lfun M b y := by
  rw [lint_Qbar M hM b hb (fun w => ENNReal.ofReal (M.G (y - w))) (ENNReal.measurable_ofReal.comp
    (hM.G_contDiff.continuous.measurable.comp (measurable_const.sub measurable_id)))]
  simp [Lfun]

lemma L_ne_top (y : ℝ) : Lfun M b y ≠ ⊤ := by
  have := H_ne_top M hM b hb y
  rw [H_split M hM b y hb] at this
  exact (ENNReal.add_ne_top.mp this).1

lemma K1E_ne_top : K1E M b ≠ ⊤ := by
  have := H_ne_top M hM b hb 0
  rw [H_split M hM b 0 hb] at this
  exact (ENNReal.add_ne_top.mp this).2

lemma Qbar_ne_top : discountedQ M b (Ici 0) ≠ ⊤ := by
  have h := E1 b 0 M hM hb
  have h1 : ENNReal.ofReal (1 - M.α) * discountedQ M b (Ici 0) ≤ 1 := h ▸ le_self_add
  intro htop
  rw [htop, ENNReal.mul_top (by simp; linarith [hM.α_lt_one])] at h1
  exact absurd h1 (by simp)

omit hb in
lemma linear_growth : ∃ m K : ℝ, 0 < m ∧ ∀ w, 0 ≤ w → m * w ≤ M.G (-w) + K := by
  have hG := hM.G_tendsto
  rw [cocompact_eq_atBot_atTop] at hG
  have hbot : Tendsto M.G atBot atTop := hG.mono_left le_sup_left
  obtain ⟨z0, hz0⟩ := (hbot.eventually (eventually_gt_atTop (M.G 0))).exists_forall_of_atBot
  set z1 := min z0 (-1)
  have hz1 : z1 < 0 := by have := min_le_right z0 (-1); linarith
  have hGz1 : M.G 0 < M.G z1 := hz0 z1 (min_le_left _ _)
  set m := (M.G z1 - M.G 0) / (-z1)
  have hm : 0 < m := div_pos (by linarith) (by linarith)
  refine ⟨m, |M.G z1| + m * |z1|, hm, fun w hw => ?_⟩
  have hGn := hM.G_nonneg (-w)
  rcases le_or_gt w (-z1) with h | h
  · have : m * w ≤ m * |z1| := by
      rw [abs_of_neg hz1]; exact mul_le_mul_of_nonneg_left h hm.le
    linarith [abs_nonneg (M.G z1)]
  · have hs := hM.G_convex.slope_mono_adjacent (mem_univ (-w)) (mem_univ 0)
      (show -w < z1 by linarith) hz1
    rw [show (0:ℝ) - z1 = -z1 by ring, div_le_div_iff₀ (by linarith) (by linarith)] at hs
    have hm' : m * (-z1) = M.G z1 - M.G 0 := div_mul_cancel₀ _ (by linarith)
    have key : M.G z1 - M.G (-w) ≤ -m * (z1 + w) := by
      by_contra hc; push Not at hc
      have h2 := mul_lt_mul_of_pos_right hc (show (0:ℝ) < -z1 by linarith)
      have e : -m * (z1 + w) * (-z1) = (M.G 0 - M.G z1) * (z1 - -w) := by
        linear_combination (-(z1 + w)) * hm'
      linarith
    rw [abs_of_neg hz1]
    have h3 := le_abs_self (M.G z1)
    have e1 : -m * (z1 + w) = -(m * z1) - m * w := by ring
    have e2 : m * -z1 = -(m * z1) := by ring
    rw [e1] at key; rw [e2]
    linarith [neg_le_abs (M.G z1)]

end CapacitatedInventory.Discounted.InvProb
end

section  -- helper module InvT7
open MeasureTheory
open scoped ENNReal
open CapacitatedInventory.Discounted CapacitatedInventory.Discounted.InvProb
  CapacitatedInventory.Discounted.InvCycle

theorem CapacitatedInventory.Discounted.InvProb.thm7 (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    (∀ y : ℝ, cycleH M b y ≠ ⊤) ∧
    (∀ ybar ybar' : ℝ, cycleDiscount M b ybar = cycleDiscount M b ybar') ∧
    (∀ ybar : ℝ, cycleDiscount M b ybar ≤ M.α) ∧
    ∀ ybar : ℝ, IsOptimal M b (stationary (baseStock b ybar)) →
      ∀ y : ℝ,
        (1 - cycleDiscount M b ybar) * M.c * ybar + (cycleH M b ybar).toReal ≤
          (1 - cycleDiscount M b ybar) * M.c * y + (cycleH M b y).toReal := by
  refine ⟨H_ne_top M hM b hb, cycleDiscount_indep M b, cycleDiscount_le M hM b hb, ?_⟩
  intro ybar hopt
  set β := cycleDiscount M b ybar with hβ
  have hβ1 : β < 1 := lt_of_le_of_lt (cycleDiscount_le M hM b hb ybar) hM.α_lt_one
  have hβy : ∀ y', cycleDiscount M b y' = β := fun y' => cycleDiscount_indep M b y' ybar
  set f : ℝ → ℝ := fun y => (1 - β) * M.c * y + (cycleH M b y).toReal
  have hf : ConvexOn ℝ Set.univ f := by
    have h1 : ConvexOn ℝ Set.univ (fun y : ℝ => (1 - β) * M.c * y) :=
      (LinearMap.mul ℝ ℝ ((1 - β) * M.c)).convexOn convex_univ |>.congr fun y _ => by simp
    exact h1.add (H_convex M hM b hb)
  have hloc : ∀ y', |y' - ybar| ≤ b → f ybar ≤ f y' := by
    intro y' hy'
    rw [abs_le] at hy'
    obtain ⟨x, hx⟩ : ∃ x, x = min y' ybar := ⟨_, rfl⟩
    have hx1 : x ≤ ybar := hx ▸ min_le_right _ _
    have hx2 : x ≤ y' := hx ▸ min_le_left _ _
    have hx3 : ybar ≤ x + b := by
      rcases le_total y' ybar with h | h
      · rw [hx, min_eq_left h]; linarith
      · rw [hx, min_eq_right h]; linarith
    have hx4 : y' ≤ x + b := by
      rcases le_total y' ybar with h | h
      · rw [hx, min_eq_left h]; linarith
      · rw [hx, min_eq_right h]; linarith
    have hc := hopt.2 x (stationary (baseStock b y')) (bs_policy M hM b hb (fun _ => y'))
    rw [shift_cost M hM b hb x ybar hx1 hx3, shift_cost M hM b hb x y' hx2 hx4] at hc
    have hfin2 := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top (r := M.c * (y' - x)),
      cost_ne_top M hM b hb y'⟩
    have hr := ENNReal.toReal_mono hfin2 hc
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (cost_ne_top M hM b hb ybar),
      ENNReal.toReal_add ENNReal.ofReal_ne_top (cost_ne_top M hM b hb y'),
      ENNReal.toReal_ofReal (mul_nonneg hM.c_nonneg (by linarith)),
      ENNReal.toReal_ofReal (mul_nonneg hM.c_nonneg (by linarith))] at hr
    have e1 := H_eq M hM b hb ybar
    have e2 := H_eq M hM b hb y'
    rw [hβy] at e1 e2
    have := mul_le_mul_of_nonneg_left hr (by linarith : (0:ℝ) ≤ 1 - β)
    simp only [f]
    nlinarith
  exact local_global b hb hf ybar hloc
end

open MeasureTheory Set
open scoped ENNReal
open CapacitatedInventory.Discounted CapacitatedInventory.Discounted.InvProb
  CapacitatedInventory.Discounted.InvCycle

theorem solution (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
    (hbD : ∫ d, d ∂M.μ ≤ b) :
    (∀ y : ℝ, Integrable (fun w => (1 - M.α) * M.c * (y - w) + M.G (y - w))
      ((discountedQ M b).restrict (Set.Ici 0))) ∧
    ∀ ybar : ℝ, IsOptimal M b (stationary (baseStock b ybar)) →
      ∀ y : ℝ,
        ∫ w in Set.Ici 0, ((1 - M.α) * M.c * (ybar - w) + M.G (ybar - w)) ∂(discountedQ M b) ≤
          ∫ w in Set.Ici 0, ((1 - M.α) * M.c * (y - w) + M.G (y - w)) ∂(discountedQ M b) := by
  set μQ := (discountedQ M b).restrict (Set.Ici 0)
  haveI : IsFiniteMeasure μQ := isFiniteMeasure_restrict.mpr (Qbar_ne_top M hM b hb)
  have hGc := hM.G_contDiff.continuous
  have hGint : ∀ y, Integrable (fun w => M.G (y - w)) μQ := by
    intro y
    refine ⟨(hGc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun w => hM.G_nonneg _)]
    rw [L_eq M hM b hb y]
    exact lt_top_iff_ne_top.mpr (L_ne_top M hM b hb y)
  obtain ⟨m, K, hm, hmK⟩ := linear_growth M hM
  have hwint : Integrable (fun w : ℝ => w) μQ := by
    refine Integrable.mono' (((hGint 0).add (integrable_const K)).div_const m)
      continuous_id.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ w from hw), le_div_iff₀ hm]
    show w * m ≤ M.G (0 - w) + K
    rw [zero_sub]
    linarith [hmK w hw]
  have hfint : ∀ y, Integrable (fun w => (1 - M.α) * M.c * (y - w) + M.G (y - w)) μQ := by
    intro y
    have := ((integrable_const ((1 - M.α) * M.c * y)).sub (hwint.const_mul ((1 - M.α) * M.c))).add (hGint y)
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  refine ⟨hfint, fun ybar hopt y => ?_⟩
  -- value of the integral
  have hval : ∀ z, ∫ w, ((1 - M.α) * M.c * (z - w) + M.G (z - w)) ∂μQ =
      (1 - M.α) * M.c * z * (discountedQ M b (Ici 0)).toReal -
        (1 - M.α) * M.c * (∫ w, w ∂μQ) + (Lfun M b z).toReal := by
    intro z
    have e : (fun w => (1 - M.α) * M.c * (z - w) + M.G (z - w)) =
        fun w => ((1 - M.α) * M.c * z - (1 - M.α) * M.c * w) + M.G (z - w) := by
      funext w; ring
    rw [e, integral_add (f := fun w => (1 - M.α) * M.c * z - (1 - M.α) * M.c * w)
        (g := fun w => M.G (z - w)) ((integrable_const _).sub (hwint.const_mul _)) (hGint z),
      integral_sub (f := fun _ => (1 - M.α) * M.c * z) (g := fun w => (1 - M.α) * M.c * w)
        (integrable_const _) (hwint.const_mul _), integral_const, integral_const_mul,
      integral_eq_lintegral_of_nonneg_ae (f := fun w => M.G (z - w))
        (Filter.Eventually.of_forall fun w => hM.G_nonneg _)
        (hGc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable]
    rw [show ∫⁻ w, ENNReal.ofReal (M.G (z - w)) ∂μQ = Lfun M b z from L_eq M hM b hb z]
    simp only [smul_eq_mul, Measure.real]
    rw [show μQ univ = discountedQ M b (Ici 0) from Measure.restrict_apply_univ _]
    ring
  -- E1 for ybar
  have hE := E1 b ybar M hM hb
  have hβfin : (∑' k : ℕ, ENNReal.ofReal (M.α ^ k) * iidSeqLaw M.μ {ω | cycleLength b ybar ω = (k : ℕ∞)}) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cycleSum_le M hM b hb ybar)
  have hE' := congrArg ENNReal.toReal hE
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Qbar_ne_top M hM b hb)) hβfin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hM.α_lt_one]), ENNReal.toReal_one] at hE'
  have hβ : cycleDiscount M b ybar = (∑' k : ℕ, ENNReal.ofReal (M.α ^ k) *
      iidSeqLaw M.μ {ω | cycleLength b ybar ω = (k : ℕ∞)}).toReal := rfl
  have hH : ∀ z, (cycleH M b z).toReal = (Lfun M b z).toReal + (K1E M b).toReal := by
    intro z
    rw [H_split M hM b z hb, ENNReal.toReal_add (L_ne_top M hM b hb z) (K1E_ne_top M hM b hb)]
  have h7 := (thm7 M hM b hb).2.2.2 ybar hopt y
  rw [hH, hH] at h7
  show ∫ w, ((1 - M.α) * M.c * (ybar - w) + M.G (ybar - w)) ∂μQ ≤
    ∫ w, ((1 - M.α) * M.c * (y - w) + M.G (y - w)) ∂μQ
  rw [hval, hval]
  have hq : (1 - M.α) * (discountedQ M b (Ici 0)).toReal = 1 - cycleDiscount M b ybar := by
    rw [hβ]; linarith
  have e1 : (1 - M.α) * M.c * ybar * (discountedQ M b (Ici 0)).toReal =
      (1 - cycleDiscount M b ybar) * M.c * ybar := by rw [← hq]; ring
  have e2 : (1 - M.α) * M.c * y * (discountedQ M b (Ici 0)).toReal =
      (1 - cycleDiscount M b ybar) * M.c * y := by rw [← hq]; ring
  rw [e1, e2]
  linarith
