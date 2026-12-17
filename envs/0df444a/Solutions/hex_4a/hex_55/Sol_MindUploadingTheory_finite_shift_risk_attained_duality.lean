-- Prove2me | solution 1 for MindUploadingTheory.finite_shift_risk_attained_duality
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-13T07:30:27.080176+00:00
-- url     : https://prove2.me/submissions/ba94b233-c9de-4010-8d64-319a6608d4d1

import Definitions.hex_c8.hex_45.Def_MUT_JointEnvironmentShift
import Mathlib.Tactic
import Mathlib.Topology.Order.Lattice
open scoped BigOperators
open MindUploadingTheory Filter Topology

namespace P2MShift

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]

noncomputable def phi (loss : X → ℝ) (l : ℝ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y => loss y - l * dist x y)

lemma phi_ge (loss : X → ℝ) (l : ℝ) (x y : X) : loss y - l * dist x y ≤ phi loss l x :=
  Finset.le_sup' (fun y => loss y - l * dist x y) (Finset.mem_univ y)

lemma phi_attained (loss : X → ℝ) (l : ℝ) (x : X) : ∃ y, loss y - l * dist x y = phi loss l x := by
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun y => loss y - l * dist x y)
  exact ⟨y, hy.symm⟩

lemma phi_le (loss : X → ℝ) (l : ℝ) (x : X) (c : ℝ) (h : ∀ y, loss y - l * dist x y ≤ c) :
    phi loss l x ≤ c :=
  Finset.sup'_le _ _ (fun y _ => h y)

lemma phi_cont (loss : X → ℝ) (x : X) : Continuous (fun l : ℝ => phi loss l x) := by
  unfold phi
  exact Continuous.finset_sup'_apply Finset.univ_nonempty
    (f := fun (y : X) (l : ℝ) => loss y - l * dist x y)
    (fun y _ => by fun_prop)

lemma weak_duality (p loss : X → ℝ) (rho : ℝ) (h : X → X → ℝ) (hh : FiniteShiftPlan p rho h)
    (a : ℝ) (psi : X → ℝ) (hd : ShiftDualFeasible loss a psi) :
    shiftPlanRisk h loss ≤ shiftDualRisk p rho a psi := by
  obtain ⟨h0, hrow, hcost⟩ := hh
  obtain ⟨ha, hfeas⟩ := hd
  unfold shiftPlanRisk shiftDualRisk
  have h1 : ∑ x, ∑ y, h x y * loss y ≤ ∑ x, ∑ y, h x y * (psi x + a * dist x y) :=
    Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ =>
      mul_le_mul_of_nonneg_left (hfeas x y) (h0 x y)))
  have h2 : ∑ x, ∑ y, h x y * (psi x + a * dist x y) =
      ∑ x, p x * psi x + a * ∑ x, ∑ y, h x y * dist x y := by
    have : ∀ x, ∑ y, h x y * (psi x + a * dist x y) =
        p x * psi x + a * ∑ y, h x y * dist x y := by
      intro x
      have e : ∀ y, h x y * (psi x + a * dist x y) = h x y * psi x + a * (h x y * dist x y) := by
        intro y; ring
      simp_rw [e]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hrow x, ← Finset.mul_sum]
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h2] at h1
  nlinarith [mul_le_mul_of_nonneg_left hcost ha]


noncomputable def Lam (loss : X → ℝ) : ℝ := ∑ x, ∑ y, |loss y - loss x| / dist x y

lemma Lam_nonneg (loss : X → ℝ) : 0 ≤ Lam loss :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))

lemma phi_large (loss : X → ℝ) (l : ℝ) (hl : Lam loss ≤ l) (x : X) : phi loss l x = loss x := by
  apply le_antisymm
  · apply phi_le
    intro y
    by_cases hxy : y = x
    · subst hxy; simp
    · have hd : 0 < dist x y := dist_pos.mpr (Ne.symm hxy)
      have h1 : |loss y - loss x| / dist x y ≤ Lam loss := by
        unfold Lam
        calc |loss y - loss x| / dist x y ≤ ∑ y', |loss y' - loss x| / dist x y' :=
              Finset.single_le_sum (f := fun y' => |loss y' - loss x| / dist x y')
                (fun _ _ => by positivity) (Finset.mem_univ y)
          _ ≤ ∑ x', ∑ y', |loss y' - loss x'| / dist x' y' :=
              Finset.single_le_sum (f := fun x' => ∑ y', |loss y' - loss x'| / dist x' y')
                (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_univ x)
      have h2 : |loss y - loss x| ≤ l * dist x y := by
        have := (div_le_iff₀ hd).mp (h1.trans hl)
        linarith
      linarith [le_abs_self (loss y - loss x)]
  · have := phi_ge loss l x x
    simpa using this

noncomputable def Vf (p loss : X → ℝ) (rho l : ℝ) : ℝ := l * rho + ∑ x, p x * phi loss l x

lemma Vf_cont (p loss : X → ℝ) (rho : ℝ) : Continuous (Vf p loss rho) := by
  unfold Vf
  exact (continuous_id.mul continuous_const).add
    (continuous_finset_sum _ (fun x _ => continuous_const.mul (phi_cont loss x)))

lemma exists_min (p loss : X → ℝ) (rho : ℝ) (hrho : 0 ≤ rho) :
    ∃ l, 0 ≤ l ∧ ∀ m, 0 ≤ m → Vf p loss rho l ≤ Vf p loss rho m := by
  obtain ⟨l, hl, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) (Lam loss))).exists_isMinOn
    (Set.nonempty_Icc.mpr (Lam_nonneg loss)) (Vf_cont p loss rho).continuousOn
  refine ⟨l, hl.1, fun m hm => ?_⟩
  by_cases hmL : m ≤ Lam loss
  · exact isMinOn_iff.mp hmin m ⟨hm, hmL⟩
  · push_neg at hmL
    have h1 : Vf p loss rho l ≤ Vf p loss rho (Lam loss) :=
      isMinOn_iff.mp hmin (Lam loss) ⟨Lam_nonneg loss, le_rfl⟩
    have h2 : Vf p loss rho (Lam loss) ≤ Vf p loss rho m := by
      unfold Vf
      have e1 : ∀ x, phi loss m x = phi loss (Lam loss) x := by
        intro x; rw [phi_large loss m hmL.le, phi_large loss (Lam loss) le_rfl]
      simp_rw [e1]
      nlinarith [mul_le_mul_of_nonneg_right hmL.le hrho]
    exact h1.trans h2


lemma off_support (loss : X → ℝ) (l : ℝ) (s : X → X) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ x y, loss y - l * dist x y < phi loss l x →
      loss y - (l + k) * dist x y ≤ phi loss l x - k * dist x (s x) := by
  rw [Filter.eventually_all]; intro x
  rw [Filter.eventually_all]; intro y
  by_cases hlt : loss y - l * dist x y < phi loss l x
  · have hc : Continuous fun k : ℝ =>
        loss y - (l + k) * dist x y - (phi loss l x - k * dist x (s x)) := by fun_prop
    have h0 : (0:ℝ) ∈ {k : ℝ | loss y - (l + k) * dist x y - (phi loss l x - k * dist x (s x)) < 0} := by
      simp only [Set.mem_setOf_eq, add_zero, zero_mul, sub_zero]
      linarith
    have hmem := (isOpen_lt hc continuous_const).mem_nhds h0
    filter_upwards [hmem] with k hk _
    have hk' : loss y - (l + k) * dist x y - (phi loss l x - k * dist x (s x)) < 0 := hk
    linarith
  · exact Filter.Eventually.of_forall (fun _ hh => absurd hh hlt)

lemma exists_right (loss : X → ℝ) (l : ℝ) (smin : X → X)
    (hsm : ∀ x y, loss y - l * dist x y = phi loss l x → dist x (smin x) ≤ dist x y) :
    ∃ h : ℝ, 0 < h ∧ ∀ x, phi loss (l + h) x ≤ phi loss l x - h * dist x (smin x) := by
  have h1 : ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ x y, loss y - l * dist x y < phi loss l x →
      loss y - (l + k) * dist x y ≤ phi loss l x - k * dist x (smin x) :=
    (off_support loss l smin).filter_mono nhdsWithin_le_nhds
  obtain ⟨h, hh, hpos⟩ := (h1.and self_mem_nhdsWithin).exists
  have hpos' : 0 < h := hpos
  refine ⟨h, hpos', fun x => ?_⟩
  apply phi_le
  intro y
  by_cases hA : loss y - l * dist x y = phi loss l x
  · have := hsm x y hA
    nlinarith [mul_le_mul_of_nonneg_left this hpos'.le]
  · have hlt : loss y - l * dist x y < phi loss l x :=
      lt_of_le_of_ne (phi_ge loss l x y) hA
    exact hh x y hlt

lemma exists_left (loss : X → ℝ) (l : ℝ) (hl : 0 < l) (smax : X → X)
    (hsm : ∀ x y, loss y - l * dist x y = phi loss l x → dist x y ≤ dist x (smax x)) :
    ∃ h : ℝ, 0 < h ∧ h ≤ l ∧ ∀ x, phi loss (l - h) x ≤ phi loss l x + h * dist x (smax x) := by
  have h1 : ∀ᶠ k in 𝓝[<] (0:ℝ), ∀ x y, loss y - l * dist x y < phi loss l x →
      loss y - (l + k) * dist x y ≤ phi loss l x - k * dist x (smax x) :=
    (off_support loss l smax).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ k in 𝓝[<] (0:ℝ), -l < k :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : (-l : ℝ) < 0))
  obtain ⟨k, hk1, hk2, hneg⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have hneg' : k < 0 := hneg
  refine ⟨-k, by linarith, by linarith, fun x => ?_⟩
  apply phi_le
  intro y
  by_cases hA : loss y - l * dist x y = phi loss l x
  · have := hsm x y hA
    have e : l - -k = l + k := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ -k)]
  · have hlt : loss y - l * dist x y < phi loss l x :=
      lt_of_le_of_ne (phi_ge loss l x y) hA
    have e : l - -k = l + k := by ring
    rw [e]
    have := hk1 x y hlt
    linarith


lemma interp {c1 c2 r : ℝ} (h1 : c1 ≤ r) (h2 : r ≤ c2) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * c1 + t * c2 = r := by
  by_cases h : c1 = c2
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    simp
    linarith
  · have hlt : c1 < c2 := lt_of_le_of_ne (h1.trans h2) h
    have hpos : 0 < c2 - c1 := by linarith
    refine ⟨(r - c1) / (c2 - c1), div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).mpr (by linarith), ?_⟩
    field_simp
    ring

noncomputable def mixg (p : X → ℝ) (s1 s2 : X → X) (t : ℝ) (x y : X) : ℝ := by
  classical
  exact (1 - t) * (if y = s1 x then p x else 0) + t * (if y = s2 x then p x else 0)

lemma mixg_nonneg (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (s1 s2 : X → X) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (x y : X) : 0 ≤ mixg p s1 s2 t x y := by
  classical
  unfold mixg
  have h1 : 0 ≤ (1 - t) := by linarith
  have a : 0 ≤ (if y = s1 x then p x else 0) := by split_ifs <;> simp [hp x]
  have b : 0 ≤ (if y = s2 x then p x else 0) := by split_ifs <;> simp [hp x]
  positivity

lemma mixg_row (p : X → ℝ) (s1 s2 : X → X) (t : ℝ) (x : X) :
    ∑ y, mixg p s1 s2 t x y = p x := by
  classical
  unfold mixg
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp
  ring

lemma mixg_cost (p : X → ℝ) (s1 s2 : X → X) (t : ℝ) :
    ∑ x, ∑ y, mixg p s1 s2 t x y * dist x y =
      (1 - t) * ∑ x, p x * dist x (s1 x) + t * ∑ x, p x * dist x (s2 x) := by
  classical
  have : ∀ x, ∑ y, mixg p s1 s2 t x y * dist x y =
      (1 - t) * (p x * dist x (s1 x)) + t * (p x * dist x (s2 x)) := by
    intro x
    unfold mixg
    have e : ∀ y, ((1 - t) * (if y = s1 x then p x else 0) + t * (if y = s2 x then p x else 0))
        * dist x y = (1 - t) * ((if y = s1 x then p x else 0) * dist x y) +
          t * ((if y = s2 x then p x else 0) * dist x y) := by intro y; ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp
  simp_rw [this]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma mixg_support (p : X → ℝ) (s1 s2 : X → X) (t : ℝ) (x y : X)
    (h1 : y ≠ s1 x) (h2 : y ≠ s2 x) : mixg p s1 s2 t x y = 0 := by
  classical
  unfold mixg
  simp [h1, h2]


lemma exists_selections (loss : X → ℝ) (l : ℝ) :
    (∃ s : X → X, ∀ x, loss (s x) - l * dist x (s x) = phi loss l x ∧
      ∀ y, loss y - l * dist x y = phi loss l x → dist x (s x) ≤ dist x y) ∧
    (∃ s : X → X, ∀ x, loss (s x) - l * dist x (s x) = phi loss l x ∧
      ∀ y, loss y - l * dist x y = phi loss l x → dist x y ≤ dist x (s x)) := by
  classical
  constructor
  · have : ∀ x, ∃ y, loss y - l * dist x y = phi loss l x ∧
        ∀ y', loss y' - l * dist x y' = phi loss l x → dist x y ≤ dist x y' := by
      intro x
      obtain ⟨y0, hy0⟩ := phi_attained loss l x
      have hne : (Finset.univ.filter fun y => loss y - l * dist x y = phi loss l x).Nonempty :=
        ⟨y0, by simp [hy0]⟩
      obtain ⟨y, hy, hymin⟩ := Finset.exists_min_image _ (fun y => dist x y) hne
      exact ⟨y, (Finset.mem_filter.mp hy).2, fun y' hy' => hymin y' (by simp [hy'])⟩
    choose s hs using this
    exact ⟨s, hs⟩
  · have : ∀ x, ∃ y, loss y - l * dist x y = phi loss l x ∧
        ∀ y', loss y' - l * dist x y' = phi loss l x → dist x y' ≤ dist x y := by
      intro x
      obtain ⟨y0, hy0⟩ := phi_attained loss l x
      have hne : (Finset.univ.filter fun y => loss y - l * dist x y = phi loss l x).Nonempty :=
        ⟨y0, by simp [hy0]⟩
      obtain ⟨y, hy, hymax⟩ := Finset.exists_max_image _ (fun y => dist x y) hne
      exact ⟨y, (Finset.mem_filter.mp hy).2, fun y' hy' => hymax y' (by simp [hy'])⟩
    choose s hs using this
    exact ⟨s, hs⟩

lemma exists_pair (p loss : X → ℝ) (hp : IsFiniteLaw p) (rho : ℝ) (hrho : 0 ≤ rho) :
    ∃ l : ℝ, 0 ≤ l ∧ ∃ g : X → X → ℝ, FiniteShiftPlan p rho g ∧
      (∀ x y, 0 < g x y → loss y - l * dist x y = phi loss l x) ∧
      (l = 0 ∨ ∑ x, ∑ y, g x y * dist x y = rho) := by
  classical
  obtain ⟨l, hl0, hmin⟩ := exists_min p loss rho hrho
  obtain ⟨⟨s1, hs1⟩, ⟨s2, hs2⟩⟩ := exists_selections loss l
  set c1 := ∑ x, p x * dist x (s1 x) with hc1def
  set c2 := ∑ x, p x * dist x (s2 x) with hc2def
  have hc1 : c1 ≤ rho := by
    obtain ⟨h, hh, hphi⟩ := exists_right loss l s1 (fun x y hy => (hs1 x).2 y hy)
    have hm := hmin (l + h) (by linarith)
    unfold Vf at hm
    have h1 : ∑ x, p x * phi loss (l + h) x ≤ ∑ x, p x * (phi loss l x - h * dist x (s1 x)) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hphi x) (hp.1 x))
    have e : ∑ x, p x * (phi loss l x - h * dist x (s1 x)) =
        ∑ x, p x * phi loss l x - h * c1 := by
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [hc1def, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    have : h * c1 ≤ h * rho := by nlinarith
    exact le_of_mul_le_mul_left this hh
  have hc2 : 0 < l → rho ≤ c2 := by
    intro hlpos
    obtain ⟨h, hh, hhl, hphi⟩ := exists_left loss l hlpos s2 (fun x y hy => (hs2 x).2 y hy)
    have hm := hmin (l - h) (by linarith)
    unfold Vf at hm
    have h1 : ∑ x, p x * phi loss (l - h) x ≤ ∑ x, p x * (phi loss l x + h * dist x (s2 x)) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hphi x) (hp.1 x))
    have e : ∑ x, p x * (phi loss l x + h * dist x (s2 x)) =
        ∑ x, p x * phi loss l x + h * c2 := by
      simp only [mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [hc2def, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    have : h * rho ≤ h * c2 := by nlinarith
    exact le_of_mul_le_mul_left this hh
  -- choose the mixing parameter
  obtain ⟨t, ht0, ht1, htc, hsupp⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (1 - t) * c1 + t * c2 ≤ rho ∧ (l = 0 ∨ (1 - t) * c1 + t * c2 = rho) := by
    rcases hl0.eq_or_lt with h0 | hpos
    · exact ⟨0, le_rfl, zero_le_one, by simpa using hc1, Or.inl h0.symm⟩
    · obtain ⟨t, ht0, ht1, hteq⟩ := interp hc1 (hc2 hpos)
      exact ⟨t, ht0, ht1, hteq.le, Or.inr hteq⟩
  refine ⟨l, hl0, mixg p s1 s2 t, ⟨mixg_nonneg p hp.1 s1 s2 ht0 ht1, mixg_row p s1 s2 t, ?_⟩,
    ?_, ?_⟩
  · rw [mixg_cost]; exact htc
  · intro x y hy
    by_cases h1 : y = s1 x
    · rw [h1]; exact (hs1 x).1
    · by_cases h2 : y = s2 x
      · rw [h2]; exact (hs2 x).1
      · rw [mixg_support p s1 s2 t x y h1 h2] at hy
        exact absurd hy (lt_irrefl 0)
  · rcases hsupp with h | h
    · exact Or.inl h
    · right; rw [mixg_cost]; exact h

end P2MShift

open P2MShift in
theorem solution
    {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]
    (p loss : X → ℝ) (hp : IsFiniteLaw p)
    (rho : ℝ) (hrho : 0 ≤ rho) :
    ∃ (g : X → X → ℝ) (lambda : ℝ) (phi : X → ℝ),
      FiniteShiftPlan p rho g ∧ ShiftDualFeasible loss lambda phi ∧
      shiftPlanRisk g loss = shiftDualRisk p rho lambda phi ∧
      (∀ h, FiniteShiftPlan p rho h → shiftPlanRisk h loss ≤ shiftPlanRisk g loss) ∧
      (∀ a psi, ShiftDualFeasible loss a psi →
        shiftDualRisk p rho lambda phi ≤ shiftDualRisk p rho a psi) := by
  classical
  obtain ⟨l, hl0, g, hg, hsupp, hcomp⟩ := exists_pair p loss hp rho hrho
  have hfeas : ShiftDualFeasible loss l (P2MShift.phi loss l) :=
    ⟨hl0, fun x y => by have := P2MShift.phi_ge loss l x y; linarith⟩
  have hrisk : shiftPlanRisk g loss = shiftDualRisk p rho l (P2MShift.phi loss l) := by
    obtain ⟨hg0, hrow, hcost⟩ := hg
    unfold shiftPlanRisk shiftDualRisk
    have h1 : ∀ x y, g x y * loss y = g x y * (P2MShift.phi loss l x + l * dist x y) := by
      intro x y
      rcases (hg0 x y).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [← hsupp x y h]; ring
    have h2 : ∑ x, ∑ y, g x y * loss y = ∑ x, ∑ y, g x y * (P2MShift.phi loss l x + l * dist x y) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h1 x y))
    have h3 : ∑ x, ∑ y, g x y * (P2MShift.phi loss l x + l * dist x y) =
        ∑ x, p x * P2MShift.phi loss l x + l * ∑ x, ∑ y, g x y * dist x y := by
      have : ∀ x, ∑ y, g x y * (P2MShift.phi loss l x + l * dist x y) =
          p x * P2MShift.phi loss l x + l * ∑ y, g x y * dist x y := by
        intro x
        have e : ∀ y, g x y * (P2MShift.phi loss l x + l * dist x y) =
            g x y * P2MShift.phi loss l x + l * (g x y * dist x y) := by intro y; ring
        simp_rw [e]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hrow x, ← Finset.mul_sum]
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h2, h3]
    rcases hcomp with h | h
    · rw [h]; ring
    · rw [h]; ring
  have hg' : FiniteShiftPlan p rho g := by
    exact ⟨hg.1, hg.2.1, hg.2.2⟩
  refine ⟨g, l, P2MShift.phi loss l, hg', hfeas, hrisk, ?_, ?_⟩
  · intro h hh
    rw [hrisk]
    exact P2MShift.weak_duality p loss rho h hh l _ hfeas
  · intro a psi hd
    rw [← hrisk]
    exact P2MShift.weak_duality p loss rho g hg' a psi hd

