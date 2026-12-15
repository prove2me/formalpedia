-- Prove2me | solution 1 for ForestRoundingNSW.Rounding.sampling_conditional
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:19:44.81209+00:00
-- url     : https://prove2.me/submissions/11bd7245-5182-4278-83a5-cf81a535df3f

import Mathlib
import Definitions.hex_dc.hex_e9.Def_ForestRoundingNSW_Rounding_SetFunctions
import Definitions.hex_2a.hex_eb.Def_ForestRoundingNSW_Rounding_BalancedRounding

open ForestRoundingNSW.Rounding NonmonotoneSubmod.Shared Filter Topology

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace SCAux

variable {X : Type} [Fintype X] [DecidableEq X]

lemma mem_fracSet (y : X → ℝ) (j : X) : j ∈ fracSet y ↔ 0 < y j ∧ y j < 1 := by
  simp [fracSet]

lemma mem_roundedSet (y : X → ℝ) (j : X) : j ∈ roundedSet y ↔ y j = 1 := by
  simp [roundedSet]

lemma eventually_cube (y d : X → ℝ) (hy : InUnitCube y)
    (hs : ∀ j, d j ≠ 0 → 0 < y j ∧ y j < 1) :
    ∀ᶠ t in 𝓝 (0:ℝ), InUnitCube (y + t • d) := by
  unfold InUnitCube
  rw [Filter.eventually_all]
  intro j
  by_cases hdj : d j = 0
  · exact Filter.Eventually.of_forall fun t => by simp [hdj, hy j]
  · have hc : Continuous fun t : ℝ => y j + t * d j := by fun_prop
    have h0 : (fun t : ℝ => y j + t * d j) 0 ∈ Set.Ioo (0:ℝ) 1 := by
      simpa using hs j hdj
    have : ∀ᶠ t in 𝓝 (0:ℝ), y j + t * d j ∈ Set.Ioo (0:ℝ) 1 :=
      hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h0)
    filter_upwards [this] with t ht
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨ht.1.le, ht.2.le⟩

lemma exists_pos_of_eventually (P : ℝ → Prop) (h : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ ε, P ε ∧ 0 < ε := by
  have h' : ∀ᶠ t in 𝓝[>] (0:ℝ), P t ∧ 0 < t :=
    (h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  exact h'.exists

lemma maxStep_spec (y d : X → ℝ) (hy : InUnitCube y) (hne : ∃ j, d j ≠ 0)
    (hs : ∀ j, d j ≠ 0 → j ∈ fracSet y) :
    0 < maxStep y d ∧ InUnitCube (y + maxStep y d • d) ∧
      fracSet (y + maxStep y d • d) ⊂ fracSet y := by
  set A := {t : ℝ | 0 ≤ t ∧ InUnitCube (y + t • d)} with hA
  have hm : maxStep y d = sSup A := rfl
  rw [hm]
  have hclosed : IsClosed A := by
    have : A = {t : ℝ | 0 ≤ t} ∩
        ⋂ j, ({t : ℝ | 0 ≤ y j + t * d j} ∩ {t | y j + t * d j ≤ 1}) := by
      ext t; simp [A, InUnitCube, forall_and]
    rw [this]
    refine (isClosed_le continuous_const continuous_id).inter (isClosed_iInter fun j => ?_)
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  obtain ⟨j0, hj0⟩ := hne
  have hbdd : BddAbove A := by
    refine ⟨1 / |d j0|, fun t ht => ?_⟩
    have h1 := ht.2 j0
    have h2 := hy j0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [le_div_iff₀ (abs_pos.mpr hj0)]
    have : |t * d j0| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rwa [abs_mul, abs_of_nonneg ht.1] at this
  have hev := eventually_cube y d hy (fun j hj => (mem_fracSet y j).1 (hs j hj))
  obtain ⟨ε, hεA, hεpos⟩ := exists_pos_of_eventually _ hev
  have hεmem : ε ∈ A := ⟨hεpos.le, hεA⟩
  have hTmem : sSup A ∈ A := hclosed.csSup_mem ⟨ε, hεmem⟩ hbdd
  have hT : ε ≤ sSup A := le_csSup hbdd hεmem
  refine ⟨lt_of_lt_of_le hεpos hT, hTmem.2, ?_⟩
  have hsub : fracSet (y + sSup A • d) ⊆ fracSet y := by
    intro j hj
    by_cases hdj : d j = 0
    · rw [mem_fracSet] at hj ⊢
      simpa [hdj] using hj
    · exact hs j hdj
  rw [Finset.ssubset_iff_of_subset hsub]
  by_contra hcon
  push_neg at hcon
  have hev2 := eventually_cube (y + sSup A • d) d hTmem.2
    (fun j hj => (mem_fracSet _ j).1 (hcon j (hs j hj)))
  obtain ⟨δ, hδA, hδpos⟩ := exists_pos_of_eventually _ hev2
  have hmem : sSup A + δ ∈ A := by
    refine ⟨by linarith [hTmem.1], ?_⟩
    rw [add_smul, ← add_assoc]
    exact hδA
  have := le_csSup hbdd hmem
  linarith

/-- The properties of a rounding step. -/
def MoveOK (y : X → ℝ) (M : Move X) : Prop :=
  0 ≤ M.q ∧ M.q ≤ 1 ∧ InUnitCube M.up ∧ InUnitCube M.down ∧
    fracSet M.up ⊂ fracSet y ∧ fracSet M.down ⊂ fracSet y ∧
    ∀ j, M.q * M.up j + (1 - M.q) * M.down j = y j

lemma frac_update (y : X → ℝ) (r : X) (v : ℝ) (hv : v = 0 ∨ v = 1) (hr : r ∈ fracSet y) :
    fracSet (Function.update y r v) ⊂ fracSet y := by
  have hsub : fracSet (Function.update y r v) ⊆ fracSet y := by
    intro j hj
    rw [mem_fracSet] at hj ⊢
    by_cases hjr : j = r
    · subst hjr
      simp only [Function.update_self] at hj
      rcases hv with h | h <;> subst h <;> linarith [hj.1, hj.2]
    · simpa [Function.update_of_ne hjr] using hj
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨r, hr, ?_⟩
  rw [mem_fracSet]
  simp only [Function.update_self]
  rcases hv with h | h <;> subst h <;> norm_num

lemma cube_update (y : X → ℝ) (hy : InUnitCube y) (r : X) (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    InUnitCube (Function.update y r v) := by
  intro j
  by_cases hjr : j = r
  · subst hjr; simp [h0, h1]
  · simpa [Function.update_of_ne hjr] using hy j

lemma coord_moveOK (y : X → ℝ) (hy : InUnitCube y) (r : X) (hr : r ∈ fracSet y) :
    MoveOK y ⟨y r, Function.update y r 1, Function.update y r 0⟩ := by
  have hr' := (mem_fracSet y r).1 hr
  refine ⟨hr'.1.le, hr'.2.le, cube_update y hy r 1 (by norm_num) le_rfl,
    cube_update y hy r 0 le_rfl (by norm_num), frac_update y r 1 (Or.inr rfl) hr,
    frac_update y r 0 (Or.inl rfl) hr, ?_⟩
  intro j
  by_cases hjr : j = r
  · subst hjr; simp
  · simp [Function.update_of_ne hjr]; ring

lemma move_ok (f : Finset X → ℝ) (ρ : (X → ℝ) → X × X) (hρ : IsChoiceRule ρ)
    (y : X → ℝ) (hy : InUnitCube y) (hne : (fracSet y).card ≠ 0) :
    MoveOK y (move f ρ y) := by
  by_cases h2 : 2 ≤ (fracSet y).card
  · obtain ⟨hrs, hr, hs⟩ := hρ y h2
    by_cases hz : partialDeriv (F f) (ρ y).1 y = 0 ∧ partialDeriv (F f) (ρ y).2 y = 0
    · have : move f ρ y = ⟨y (ρ y).1, Function.update y (ρ y).1 1,
          Function.update y (ρ y).1 0⟩ := by
        simp only [move, if_pos h2, if_pos hz]
      rw [this]
      exact coord_moveOK y hy _ hr
    · have hmv : move f ρ y =
          let d : X → ℝ := partialDeriv (F f) (ρ y).2 y • Pi.single (ρ y).1 (1 : ℝ) -
            partialDeriv (F f) (ρ y).1 y • Pi.single (ρ y).2 (1 : ℝ)
          ⟨maxStep y (-d) / (maxStep y d + maxStep y (-d)),
            y + maxStep y d • d, y - maxStep y (-d) • d⟩ := by
        simp only [move, if_pos h2, if_neg hz]
      rw [hmv]
      set a := partialDeriv (F f) (ρ y).2 y with ha
      set b := partialDeriv (F f) (ρ y).1 y with hb
      set d : X → ℝ := a • Pi.single (ρ y).1 (1 : ℝ) - b • Pi.single (ρ y).2 (1 : ℝ) with hd
      simp only []
      have hdj : ∀ j, d j = a * (if j = (ρ y).1 then 1 else 0) -
          b * (if j = (ρ y).2 then 1 else 0) := by
        intro j
        simp [hd, Pi.single_apply]
      have hsupp : ∀ j, d j ≠ 0 → j ∈ fracSet y := by
        intro j hj
        rw [hdj] at hj
        by_cases h1 : j = (ρ y).1
        · rw [h1]; exact hr
        by_cases h2' : j = (ρ y).2
        · rw [h2']; exact hs
        simp [h1, h2'] at hj
      have hne' : ∃ j, d j ≠ 0 := by
        by_cases ha0 : a = 0
        · refine ⟨(ρ y).2, ?_⟩
          rw [hdj]
          have hb0 : b ≠ 0 := fun hb0 => hz ⟨hb0, ha0⟩
          simp [ha0, hb0]
        · refine ⟨(ρ y).1, ?_⟩
          rw [hdj]
          simp [hrs, ha0]
      obtain ⟨hp0, hpc, hps⟩ := maxStep_spec y d hy hne' hsupp
      obtain ⟨hm0, hmc, hms⟩ := maxStep_spec y (-d) hy
        (by obtain ⟨j, hj⟩ := hne'; exact ⟨j, by simpa using hj⟩)
        (fun j hj => hsupp j (by simpa using hj))
      have hdown : y - maxStep y (-d) • d = y + maxStep y (-d) • (-d) := by
        rw [smul_neg, sub_eq_add_neg]
      set lp := maxStep y d
      set lm := maxStep y (-d)
      refine ⟨div_nonneg hm0.le (by linarith), ?_, hpc, ?_, hps, ?_, ?_⟩
      · rw [div_le_one (by linarith)]; linarith
      · rw [hdown]; exact hmc
      · rw [hdown]; exact hms
      · intro j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
  · have hne2 : (fracSet y).Nonempty := Finset.card_ne_zero.mp hne
    have : move f ρ y = ⟨y (Classical.choose hne2), Function.update y (Classical.choose hne2) 1,
        Function.update y (Classical.choose hne2) 0⟩ := by
      simp only [move, if_neg h2, dif_pos hne2]
    rw [this]
    exact coord_moveOK y hy _ (Classical.choose_spec hne2)

lemma coin_true (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : ((coin r) true).toReal = r := by
  simp only [coin, PMF.ofFintype_apply, if_true]
  have : min (Real.toNNReal r) 1 = Real.toNNReal r :=
    min_eq_left (Real.toNNReal_le_one.mpr h1)
  rw [this]
  simp [h0]

lemma coin_false (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : ((coin r) false).toReal = 1 - r := by
  simp only [coin, PMF.ofFintype_apply, Bool.false_eq_true, if_false]
  have : min (Real.toNNReal r) 1 = Real.toNNReal r :=
    min_eq_left (Real.toNNReal_le_one.mpr h1)
  rw [this, ENNReal.toReal_sub_of_le (by exact_mod_cast Real.toNNReal_le_one.mpr h1)
    ENNReal.one_ne_top]
  simp [h0]

lemma run_succ (f : Finset X → ℝ) (ρ : (X → ℝ) → X × X) (wt : (X → ℝ) → (X → ℝ) → ℝ)
    (k : ℕ) (y : X → ℝ) (h : (fracSet y).card ≠ 0) (a : Finset X × Bool) :
    (runAlg1 f ρ wt (k + 1) y a).toReal =
      ((coin ((move f ρ y).q * wt y (move f ρ y).up)) true).toReal *
        (runAlg1 f ρ wt k (move f ρ y).up a).toReal +
      ((coin ((move f ρ y).q * wt y (move f ρ y).up)) false).toReal *
        (runAlg1 f ρ wt k (move f ρ y).down a).toReal := by
  rw [runAlg1, if_neg h, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]

lemma run_done (f : Finset X → ℝ) (ρ : (X → ℝ) → X × X) (wt : (X → ℝ) → (X → ℝ) → ℝ)
    (k : ℕ) (y : X → ℝ) (h : (fracSet y).card = 0) :
    runAlg1 f ρ wt k y = PMF.pure (roundedSet y, true) := by
  cases k with
  | zero => simp [runAlg1, h]
  | succ k => simp [runAlg1, h]

lemma sum_pure (c : Finset X × Bool) (g : Finset X × Bool → ℝ) :
    ∑ a, ((PMF.pure c : PMF (Finset X × Bool)) a).toReal * g a = g c := by
  rw [Finset.sum_eq_single c]
  · simp [PMF.pure_apply]
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · simp

lemma pmf_sum_toReal {α : Type} [Fintype α] (P : PMF α) : ∑ a, (P a).toReal = 1 := by
  have h := P.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top P a), h]
  simp

lemma key_done (f : Finset X → ℝ) (ρ : (X → ℝ) → X × X) (p : X) (k : ℕ) (y : X → ℝ)
    (hy : InUnitCube y) (h0 : (fracSet y).card = 0) :
      (∀ j, ∑ a : Finset X × Bool,
          (runAlg1 f ρ (fun _ _ => 1) k y a).toReal * (if j ∈ a.1 then 1 else 0) = y j) ∧
      (∀ a, (runAlg1 f ρ (condWeight p true) k y a).toReal * y p =
          (runAlg1 f ρ (fun _ _ => 1) k y a).toReal * (if p ∈ a.1 then 1 else 0)) ∧
      (∀ a, (runAlg1 f ρ (condWeight p false) k y a).toReal * (1 - y p) =
          (runAlg1 f ρ (fun _ _ => 1) k y a).toReal * (if p ∈ a.1 then 0 else 1)) ∧
      (∀ a : Finset X × Bool, a.2 = false → runAlg1 f ρ (fun _ _ => 1) k y a = 0) := by
  have hint : ∀ j, y j = 0 ∨ y j = 1 := by
    intro j
    have hj : j ∉ fracSet y := by
      rw [Finset.card_eq_zero] at h0; rw [h0]; simp
    rw [mem_fracSet] at hj
    rcases (hy j).1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (le_antisymm (hy j).2 (not_lt.1 fun h' => hj ⟨h, h'⟩))
  have hmem : ∀ j, (if j ∈ roundedSet y then (1:ℝ) else 0) = y j := by
    intro j
    rcases hint j with h | h <;> simp [roundedSet, h]
  simp only [run_done f ρ _ k y h0]
  refine ⟨fun j => by rw [sum_pure]; exact hmem j, ?_, ?_, ?_⟩
  · intro a
    by_cases ha : a = (roundedSet y, true)
    · subst ha; simp only [PMF.pure_apply, if_true]; rw [← hmem p]
    · simp [PMF.pure_apply, ha]
  · intro a
    by_cases ha : a = (roundedSet y, true)
    · subst ha; simp only [PMF.pure_apply, if_true]; rw [← hmem p]; split_ifs <;> norm_num
    · simp [PMF.pure_apply, ha]
  · intro a ha
    rw [PMF.pure_apply, if_neg]
    rintro rfl
    simp at ha

theorem key (f : Finset X → ℝ) (ρ : (X → ℝ) → X × X) (hρ : IsChoiceRule ρ) (p : X) :
    ∀ k (y : X → ℝ), InUnitCube y → (fracSet y).card ≤ k →
      (∀ j, ∑ a : Finset X × Bool,
          (runAlg1 f ρ (fun _ _ => 1) k y a).toReal * (if j ∈ a.1 then 1 else 0) = y j) ∧
      (∀ a, (runAlg1 f ρ (condWeight p true) k y a).toReal * y p =
          (runAlg1 f ρ (fun _ _ => 1) k y a).toReal * (if p ∈ a.1 then 1 else 0)) ∧
      (∀ a, (runAlg1 f ρ (condWeight p false) k y a).toReal * (1 - y p) =
          (runAlg1 f ρ (fun _ _ => 1) k y a).toReal * (if p ∈ a.1 then 0 else 1)) ∧
      (∀ a : Finset X × Bool, a.2 = false → runAlg1 f ρ (fun _ _ => 1) k y a = 0) := by
  intro k
  induction k with
  | zero =>
    intro y hy hk
    exact key_done f ρ p 0 y hy (Nat.le_zero.mp hk)
  | succ k ih =>
    intro y hy hk
    by_cases h0 : (fracSet y).card = 0
    · exact key_done f ρ p (k + 1) y hy h0
    obtain ⟨hq0, hq1, hcu, hcd, hsu, hsd, hmart⟩ := move_ok f ρ hρ y hy h0
    set M := move f ρ y with hM
    have ihu := ih M.up hcu (by have := Finset.card_lt_card hsu; omega)
    have ihd := ih M.down hcd (by have := Finset.card_lt_card hsd; omega)
    have hP : ∀ a, (runAlg1 f ρ (fun _ _ => 1) (k + 1) y a).toReal =
        M.q * (runAlg1 f ρ (fun _ _ => 1) k M.up a).toReal +
        (1 - M.q) * (runAlg1 f ρ (fun _ _ => 1) k M.down a).toReal := by
      intro a
      rw [run_succ f ρ _ k y h0 a, ← hM, mul_one, coin_true _ hq0 hq1, coin_false _ hq0 hq1]
    have hB : ∀ j, ∑ a : Finset X × Bool,
        (runAlg1 f ρ (fun _ _ => 1) (k + 1) y a).toReal * (if j ∈ a.1 then 1 else 0) = y j := by
      intro j
      simp_rw [hP, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ihu.1 j,
        ihd.1 j]
      exact hmart j
    refine ⟨hB, ?_, ?_, ?_⟩
    · intro a
      rcases (hy p).1.eq_or_lt with hyp | hyp
      · -- y p = 0
        rw [← hyp, mul_zero]
        have hsum := hB p
        rw [← hyp] at hsum
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg
          ENNReal.toReal_nonneg (by split_ifs <;> norm_num))).1 hsum a (Finset.mem_univ a)
        exact hall.symm
      · have hup : 0 ≤ M.up p := (hcu p).1
        have hdp : 0 ≤ M.down p := (hcd p).1
        have hm := hmart p
        set c := M.q * (M.up p / y p) with hc
        have hc0 : 0 ≤ c := mul_nonneg hq0 (div_nonneg hup hyp.le)
        have hc1 : c ≤ 1 := by
          rw [hc, ← mul_div_assoc, div_le_one hyp]
          nlinarith
        have hwt : M.q * condWeight p true y M.up = c := by simp [condWeight, hc]
        rw [run_succ f ρ _ k y h0 a, ← hM, hwt, coin_true _ hc0 hc1, coin_false _ hc0 hc1]
        have e1 : c * y p = M.q * M.up p := by rw [hc]; field_simp
        have e2 : (1 - c) * y p = (1 - M.q) * M.down p := by
          rw [sub_mul, e1]; linarith
        calc (c * (runAlg1 f ρ (condWeight p true) k M.up a).toReal +
              (1 - c) * (runAlg1 f ρ (condWeight p true) k M.down a).toReal) * y p
            = M.q * ((runAlg1 f ρ (condWeight p true) k M.up a).toReal * M.up p) +
              (1 - M.q) * ((runAlg1 f ρ (condWeight p true) k M.down a).toReal * M.down p) := by
              linear_combination (runAlg1 f ρ (condWeight p true) k M.up a).toReal * e1 + (runAlg1 f ρ (condWeight p true) k M.down a).toReal * e2
          _ = _ := by rw [ihu.2.1 a, ihd.2.1 a, hP a]; ring
    · intro a
      rcases (hy p).2.eq_or_lt with hyp | hyp
      · -- y p = 1
        rw [hyp, sub_self, mul_zero]
        have htot : ∑ a : Finset X × Bool,
            (runAlg1 f ρ (fun _ _ => 1) (k + 1) y a).toReal = 1 := pmf_sum_toReal _
        have hsum : ∑ a : Finset X × Bool, (runAlg1 f ρ (fun _ _ => 1) (k + 1) y a).toReal *
            (if p ∈ a.1 then 0 else 1) = 0 := by
          have : ∀ a : Finset X × Bool, (runAlg1 f ρ (fun _ _ => 1) (k + 1) y a).toReal *
              (if p ∈ a.1 then 0 else 1) = (runAlg1 f ρ (fun _ _ => 1) (k + 1) y a).toReal -
              (runAlg1 f ρ (fun _ _ => 1) (k + 1) y a).toReal * (if p ∈ a.1 then 1 else 0) := by
            intro a; split_ifs <;> ring
          rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_sub_distrib, htot, hB p, hyp]
          norm_num
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg
          ENNReal.toReal_nonneg (by split_ifs <;> norm_num))).1 hsum a (Finset.mem_univ a)
        exact hall.symm
      · have hyp' : 0 < 1 - y p := by linarith
        have hup : 0 ≤ 1 - M.up p := by linarith [(hcu p).2]
        have hdp : 0 ≤ 1 - M.down p := by linarith [(hcd p).2]
        have hm := hmart p
        set c := M.q * ((1 - M.up p) / (1 - y p)) with hc
        have hc0 : 0 ≤ c := mul_nonneg hq0 (div_nonneg hup hyp'.le)
        have hc1 : c ≤ 1 := by
          rw [hc, ← mul_div_assoc, div_le_one hyp']
          nlinarith
        have hwt : M.q * condWeight p false y M.up = c := by simp [condWeight, hc]
        rw [run_succ f ρ _ k y h0 a, ← hM, hwt, coin_true _ hc0 hc1, coin_false _ hc0 hc1]
        have e1 : c * (1 - y p) = M.q * (1 - M.up p) := by rw [hc]; field_simp
        have e2 : (1 - c) * (1 - y p) = (1 - M.q) * (1 - M.down p) := by
          rw [sub_mul, e1]; linarith
        calc (c * (runAlg1 f ρ (condWeight p false) k M.up a).toReal +
              (1 - c) * (runAlg1 f ρ (condWeight p false) k M.down a).toReal) * (1 - y p)
            = M.q * ((runAlg1 f ρ (condWeight p false) k M.up a).toReal * (1 - M.up p)) +
              (1 - M.q) * ((runAlg1 f ρ (condWeight p false) k M.down a).toReal *
                (1 - M.down p)) := by
              linear_combination (runAlg1 f ρ (condWeight p false) k M.up a).toReal * e1 + (runAlg1 f ρ (condWeight p false) k M.down a).toReal * e2
          _ = _ := by rw [ihu.2.2.1 a, ihd.2.2.1 a, hP a]; ring
    · intro a ha
      have := hP a
      rw [ihu.2.2.2 a ha, ihd.2.2.2 a ha] at this
      simp only [ENNReal.toReal_zero, mul_zero, add_zero] at this
      exact (ENNReal.toReal_eq_zero_iff _).1 this |>.resolve_right (PMF.apply_ne_top _ _)

end SCAux

namespace SCAux

variable {X : Type} [Fintype X] [DecidableEq X]

lemma map_fst_toReal (P : PMF (Finset X × Bool)) (S : Finset X) :
    ((P.map Prod.fst) S).toReal = (P (S, true)).toReal + (P (S, false)).toReal := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single S]
  · rw [Fintype.sum_bool]
    simp only [if_true]
    exact ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

end SCAux

open SCAux in
theorem solution {X : Type} [Fintype X] [DecidableEq X] (f : Finset X → ℝ)
    (hf : IsNMS f) (ρ : (X → ℝ) → X × X) (hρ : IsChoiceRule ρ) (z : X → ℝ)
    (hz : InUnitCube z) (p : X) :
    prob (alg1Law f ρ z) (fun S => p ∈ S) = z p ∧
    (0 < z p → ∀ S : Finset X,
      (condLaw f ρ z p true S).toReal =
        (alg1Law f ρ z S).toReal * (if p ∈ S then 1 else 0) / z p) ∧
    (z p < 1 → ∀ S : Finset X,
      (condLaw f ρ z p false S).toReal =
        (alg1Law f ρ z S).toReal * (if p ∈ S then 0 else 1) / (1 - z p)) := by
  have hk := key f ρ hρ p (Fintype.card X) z hz (Finset.card_le_univ _)
  refine ⟨?_, ?_, ?_⟩
  · have h := hk.1 p
    rw [Fintype.sum_prod_type] at h
    simp only [Fintype.sum_bool] at h
    rw [← h]
    simp only [prob, expect, alg1Law, alg1Run, map_fst_toReal]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hp : p ∈ S <;> simp [hp]
  · intro hzp S
    rw [eq_div_iff hzp.ne', condLaw, alg1Law, alg1Run, map_fst_toReal, map_fst_toReal,
      add_mul, hk.2.1 (S, true), hk.2.1 (S, false)]
    ring
  · intro hzp S
    have : 1 - z p ≠ 0 := by linarith
    rw [eq_div_iff this, condLaw, alg1Law, alg1Run, map_fst_toReal, map_fst_toReal,
      add_mul, hk.2.2.1 (S, true), hk.2.2.1 (S, false)]
    ring
