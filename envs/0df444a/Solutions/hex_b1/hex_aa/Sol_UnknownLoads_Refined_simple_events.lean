-- Prove2me | solution 1 for UnknownLoads.Refined.simple_events
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:34:55.115918+00:00
-- url     : https://prove2.me/submissions/0400840e-a4be-4d50-a043-0f1a98fd5829

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System
import Theorems.hex_36.hex_77.Thm_UnknownLoads_Refined_cadlag_integrableOn
import Theorems.hex_18.hex_5a.Thm_UnknownLoads_Refined_poisson_unit_jumps
import Theorems.hex_1b.hex_54.Thm_UnknownLoads_Refined_poisson_points_generic


open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined.Ev

open UnknownLoads.Refined

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}

lemma lam_int (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    IntervalIntegrable D.lam volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  refine Measure.integrableOn_of_bounded (M := D.C) (by simp)
    D.lam_measurable.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc (fun r hr => ?_)
  have h0 := D.lam_nonneg r ⟨hs.trans hr.1, hr.2.trans ht⟩
  rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact D.lam_le r ⟨hs.trans hr.1, hr.2.trans ht⟩

lemma cumRate_nonneg (D : LoadData) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ D.T) : 0 ≤ D.cumRate s := by
  unfold LoadData.cumRate
  exact intervalIntegral.integral_nonneg hs (fun x hx => D.lam_nonneg x ⟨hx.1, hx.2.trans hsT⟩)

lemma cumRate_sub (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    D.cumRate t - D.cumRate s = ∫ x in s..t, D.lam x := by
  unfold LoadData.cumRate
  rw [← intervalIntegral.integral_add_adjacent_intervals (lam_int D le_rfl hs (hst.trans ht))
    (lam_int D hs hst ht)]
  ring

lemma cumRate_mono (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    D.cumRate s ≤ D.cumRate t := by
  have h := cumRate_sub D hs hst ht
  have : 0 ≤ ∫ x in s..t, D.lam x :=
    intervalIntegral.integral_nonneg hst (fun x hx => D.lam_nonneg x ⟨hs.trans hx.1, hx.2.trans ht⟩)
  linarith

lemma cumRate_lip (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    D.cumRate t - D.cumRate s ≤ D.C * (t - s) := by
  rw [cumRate_sub D hs hst ht]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := D.C)
    (f := D.lam) (fun x hx => by
      rw [uIoc_of_le hst] at hx
      have h0 := D.lam_nonneg x ⟨hs.trans hx.1.le, hx.2.trans ht⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact D.lam_le x ⟨hs.trans hx.1.le, hx.2.trans ht⟩)
  rw [abs_of_nonneg (by linarith)] at this
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact this)

section prim

variable (prim : Primitives D Ω P) (n : ℕ) (ω : Ω)

lemma N_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    prim.arrivals n ω s ≤ prim.arrivals n ω t := by
  unfold Primitives.arrivals
  exact (prim.N 0).mono ω (mul_nonneg n.cast_nonneg (cumRate_nonneg D hs (hst.trans ht)))
    (mul_le_mul_of_nonneg_left (cumRate_mono D hs hst ht) n.cast_nonneg)

/-- Right-continuity of the arrival process: it is locally constant to the right. -/
lemma N_right {τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ < D.T) :
    ∃ δ > 0, ∀ r ∈ Ico τ (τ + δ), r ≤ D.T → prim.arrivals n ω r = prim.arrivals n ω τ := by
  set x0 := (n : ℝ) * D.cumRate τ with hx0
  have hx0nn : 0 ≤ x0 := mul_nonneg n.cast_nonneg (cumRate_nonneg D hτ hτT.le)
  have hrc := (prim.N 0).rightContinuous ω x0 hx0nn
  have hev : ∀ᶠ x in 𝓝[≥] x0, (prim.N 0).count x ω = (prim.N 0).count x0 ω := by
    have : Tendsto (fun s => (prim.N 0).count s ω) (𝓝[≥] x0)
        (𝓝 ((prim.N 0).count x0 ω)) := hrc
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
  have hC0 : 0 ≤ D.C :=
    (D.lam_nonneg 0 ⟨le_rfl, D.T_pos.le⟩).trans (D.lam_le 0 ⟨le_rfl, D.T_pos.le⟩)
  have hden : 0 < (n : ℝ) * D.C + 1 := by positivity
  refine ⟨(u - x0) / ((n : ℝ) * D.C + 1), div_pos (sub_pos.mpr hu) hden, ?_⟩
  intro r hr hrT
  have h1 := cumRate_lip D hτ hr.1 hrT
  have h2 := cumRate_mono D hτ hr.1 hrT
  have h3 : r - τ < (u - x0) / ((n : ℝ) * D.C + 1) := by linarith [hr.2]
  rw [lt_div_iff₀ hden] at h3
  have hx : (n : ℝ) * D.cumRate r ∈ Ico x0 u := by
    constructor
    · exact mul_le_mul_of_nonneg_left h2 n.cast_nonneg
    · have : (n : ℝ) * (D.cumRate r - D.cumRate τ) ≤ (n : ℝ) * (D.C * (r - τ)) :=
        mul_le_mul_of_nonneg_left h1 n.cast_nonneg
      have h4 : (n : ℝ) * (D.C * (r - τ)) ≤ ((n : ℝ) * D.C + 1) * (r - τ) := by
        nlinarith [hr.1]
      linarith
  unfold Primitives.arrivals
  exact hsub hx

end prim

/-- An `ℕ`-valued nondecreasing bounded function on `[0, t)` is eventually constant near `t⁻`. -/
lemma evconst (f : ℝ → ℕ) {t : ℝ} (ht : 0 < t) (M : ℕ)
    (hmono : ∀ s s', 0 ≤ s → s ≤ s' → s' < t → f s ≤ f s')
    (hb : ∀ s, 0 ≤ s → s < t → f s ≤ M) :
    ∃ s0 ∈ Ico 0 t, ∀ s ∈ Ico s0 t, f s = f s0 := by
  have hne : (f '' Ico 0 t).Nonempty := ⟨f 0, 0, ⟨le_rfl, ht⟩, rfl⟩
  have hbdd : BddAbove (f '' Ico 0 t) := ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hb s hs.1 hs.2⟩
  obtain ⟨s0, hs0, hfs0⟩ := Nat.sSup_mem hne hbdd
  refine ⟨s0, hs0, fun s hs => le_antisymm ?_ (hmono s0 s hs0.1 hs.1 hs.2)⟩
  rw [hfs0]
  exact le_csSup hbdd ⟨s, ⟨hs0.1.trans hs.1, hs.2⟩, rfl⟩

section sys

variable (sys : System D Ω P α) (n : ℕ) (ω : Ω)

/-- The departure count `n𝒟ₙ(t, i)` as a natural number. -/
noncomputable def Dc (i : ℕ) (s : ℝ) : ℕ :=
  if i = 0 then 0 else
    (sys.N i).count ((n : ℝ) * ∫ r in (0 : ℝ)..s, D.mu * i * (sys.q n ω r i - sys.q n ω r (i + 1))) ω

lemma dep_eq (i : ℕ) (s : ℝ) : sys.dep n ω s i = (1 / (n : ℝ)) * (Dc sys n ω i s : ℝ) := by
  unfold System.dep Primitives.departureProc Dc
  split_ifs <;> simp

variable {sys n ω}

lemma q_int (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) :
    IntegrableOn (fun r => sys.q n ω r i) (Icc 0 D.T) := by
  refine cadlag_integrableOn _ D.T (hsol.1 i) 1 (fun t ht => ?_)
  have := (hsol.2.2.1 t ht).2.1 i
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma Dc_mono (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) : Dc sys n ω i s ≤ Dc sys n ω i t := by
  unfold Dc
  split_ifs with hi
  · exact le_rfl
  · set g : ℝ → ℝ := fun r => D.mu * i * (sys.q n ω r i - sys.q n ω r (i + 1)) with hg
    have hgnn : ∀ r ∈ Icc 0 D.T, 0 ≤ g r := by
      intro r hr
      have hQ := hsol.2.2.1 r hr
      have := hQ.2.2 i
      have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
      exact mul_nonneg hmi (by linarith)
    have hgint : ∀ a b, 0 ≤ a → a ≤ b → b ≤ D.T → IntervalIntegrable g volume a b := by
      intro a b ha hab hb
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      have h1 := (q_int hsol i).mono_set (Icc_subset_Icc ha hb)
      have h2 := (q_int hsol (i + 1)).mono_set (Icc_subset_Icc ha hb)
      exact (h1.sub h2).const_mul _
    have h0 : 0 ≤ ∫ r in (0 : ℝ)..s, g r :=
      intervalIntegral.integral_nonneg hs (fun r hr => hgnn r ⟨hr.1, hr.2.trans (hst.trans ht)⟩)
    have h1 : ∫ r in (0 : ℝ)..t, g r = (∫ r in (0 : ℝ)..s, g r) + ∫ r in s..t, g r :=
      (intervalIntegral.integral_add_adjacent_intervals (hgint 0 s le_rfl hs (hst.trans ht))
        (hgint s t hs hst ht)).symm
    have h2 : 0 ≤ ∫ r in s..t, g r :=
      intervalIntegral.integral_nonneg hst (fun r hr => hgnn r ⟨hs.trans hr.1, hr.2.trans ht⟩)
    apply (sys.N i).mono ω (mul_nonneg n.cast_nonneg h0)
    apply mul_le_mul_of_nonneg_left _ n.cast_nonneg
    simp only [hg] at h1 h2 h0 ⊢
    linarith

lemma arr_congr {s t : ℝ} (h : sys.arrivals n ω s = sys.arrivals n ω t) (i : ℕ) :
    sys.arr n ω s i = sys.arr n ω t i := by
  unfold System.arr Primitives.arrivalProc
  rw [h]

lemma arr_succ {s t : ℝ} (h : sys.arrivals n ω t = sys.arrivals n ω s + 1) (i : ℕ) (hi : i ≠ 0) :
    sys.arr n ω t i = sys.arr n ω s i + (1 / (n : ℝ)) *
      route D.Δ (sys.U (sys.arrivals n ω t) ω)
        (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω (sys.arrivals n ω t)))
        (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω (sys.arrivals n ω t))) i := by
  unfold System.arr Primitives.arrivalProc
  simp only [hi, if_false]
  rw [h, Finset.sum_Icc_succ_top (by omega), mul_add]

lemma ell_congr (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {s t : ℝ}
    (hs : s ∈ Icc 0 D.T) (ht : t ∈ Icc 0 D.T) (h : sys.arrivals n ω s = sys.arrivals n ω t) :
    sys.ℓ n ω s = sys.ℓ n ω t := by
  have h1 := hsol.2.2.2.2 s hs
  have h2 := hsol.2.2.2.2 t ht
  rw [h] at h1
  exact_mod_cast h1.trans h2.symm

/-- Between arrivals the threshold is constant and the occupancy can only decrease. -/
lemma no_arrival (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) (h : sys.arrivals n ω s = sys.arrivals n ω t) :
    sys.ℓ n ω t = sys.ℓ n ω s ∧ ∀ i, sys.q n ω t i ≤ sys.q n ω s i := by
  have hsT : s ∈ Icc 0 D.T := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc 0 D.T := ⟨hs.trans hst, ht⟩
  refine ⟨(ell_congr hsol hsT htT h).symm, fun i => ?_⟩
  have e1 := hsol.2.2.2.1 s hsT i
  have e2 := hsol.2.2.2.1 t htT i
  have ha := arr_congr (sys := sys) h i
  have hd := Dc_mono hsol i hs hst ht
  have hd' : sys.dep n ω s i ≤ sys.dep n ω t i := by
    rw [dep_eq, dep_eq]
    apply mul_le_mul_of_nonneg_left (by exact_mod_cast hd)
    positivity
  unfold System.arr at ha
  unfold System.dep at hd'
  linarith

/-- Near `t⁻`, the arrival count, the threshold, and a given coordinate of the occupancy and of
the departure count are constant, equal to their left limits. -/
lemma left_const (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {t : ℝ}
    (ht : t ∈ Ioc 0 D.T) (i : ℕ) :
    ∃ s0 ∈ Ico 0 t, ∀ s ∈ Ico s0 t, sys.arrivals n ω s = sys.arrivals n ω s0 ∧
      Dc sys n ω i s = Dc sys n ω i s0 ∧ sys.q n ω s i = Primitives.qLeft (sys.q n ω) t i ∧
      sys.ℓ n ω s = Function.leftLim (sys.ℓ n ω) t ∧ sys.q n ω s i = sys.q n ω s0 i := by
  set f : ℝ → ℕ := fun s => sys.arrivals n ω s + Dc sys n ω i s with hf
  have hmono : ∀ s s', 0 ≤ s → s ≤ s' → s' < t → f s ≤ f s' := fun s s' hs hss' hs' =>
    add_le_add (N_mono sys.toPrimitives n ω hs hss' (hs'.le.trans ht.2))
      (Dc_mono hsol i hs hss' (hs'.le.trans ht.2))
  obtain ⟨s0, hs0, hc⟩ := evconst f ht.1 (f t) hmono
    (fun s hs hst => add_le_add (N_mono sys.toPrimitives n ω hs hst.le ht.2)
      (Dc_mono hsol i hs hst.le ht.2))
  have hboth : ∀ s ∈ Ico s0 t, sys.arrivals n ω s = sys.arrivals n ω s0 ∧
      Dc sys n ω i s = Dc sys n ω i s0 := by
    intro s hs
    have e := hc s hs
    have a1 := N_mono sys.toPrimitives n ω hs0.1 hs.1 (hs.2.le.trans ht.2)
    have a2 := Dc_mono hsol i hs0.1 hs.1 (hs.2.le.trans ht.2)
    simp only [hf] at e
    constructor <;> omega
  have hq : ∀ s ∈ Ico s0 t, sys.q n ω s i = sys.q n ω s0 i := by
    intro s hs
    obtain ⟨h1, h2⟩ := hboth s hs
    have hsT : s ∈ Icc 0 D.T := ⟨hs0.1.trans hs.1, hs.2.le.trans ht.2⟩
    have hs0T : s0 ∈ Icc 0 D.T := ⟨hs0.1, hs0.2.le.trans ht.2⟩
    rw [hsol.2.2.2.1 s hsT i, hsol.2.2.2.1 s0 hs0T i]
    have := arr_congr (sys := sys) h1 i
    unfold System.arr at this
    rw [this]
    have e1 := dep_eq sys n ω i s
    have e2 := dep_eq sys n ω i s0
    unfold System.dep at e1 e2
    rw [e1, e2, h2]
  have hℓ : ∀ s ∈ Ico s0 t, sys.ℓ n ω s = sys.ℓ n ω s0 := fun s hs =>
    ell_congr hsol ⟨hs0.1.trans hs.1, hs.2.le.trans ht.2⟩ ⟨hs0.1, hs0.2.le.trans ht.2⟩
      (hboth s hs).1
  have hmem : Ico s0 t ∈ 𝓝[<] t := Ico_mem_nhdsLT hs0.2
  have hqL : Primitives.qLeft (sys.q n ω) t i = sys.q n ω s0 i := by
    unfold Primitives.qLeft
    apply leftLim_eq_of_tendsto
    exact tendsto_const_nhds.congr' (eventually_of_mem hmem (fun s hs => (hq s hs).symm))
  have hℓL : Function.leftLim (sys.ℓ n ω) t = sys.ℓ n ω s0 := by
    apply leftLim_eq_of_tendsto
    exact tendsto_const_nhds.congr' (eventually_of_mem hmem (fun s hs => (hℓ s hs).symm))
  refine ⟨s0, hs0, fun s hs => ⟨(hboth s hs).1, (hboth s hs).2, ?_, ?_, hq s hs⟩⟩
  · rw [hqL]; exact hq s hs
  · rw [hℓL]; exact hℓ s hs

end sys

section jump

variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

lemma route_01 (Δ : ℕ) (u : ℝ) (q : ℕ → ℝ) (ℓ i : ℕ) :
    route Δ u q ℓ i = 0 ∨ route Δ u q ℓ i = 1 := by
  unfold route; split_ifs <;> simp

lemma route_nonneg (Δ : ℕ) (u : ℝ) (q : ℕ → ℝ) (ℓ i : ℕ) : 0 ≤ route Δ u q ℓ i := by
  rcases route_01 Δ u q ℓ i with h | h <;> rw [h] <;> norm_num

lemma route_le_one (Δ : ℕ) (u : ℝ) (q : ℕ → ℝ) (ℓ i : ℕ) : route Δ u q ℓ i ≤ 1 := by
  rcases route_01 Δ u q ℓ i with h | h <;> rw [h] <;> norm_num

/-- The left limit of the occupancy is an occupancy state. -/
lemma qLeft_mem (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {t : ℝ}
    (ht : t ∈ Ioc 0 D.T) : Primitives.qLeft (sys.q n ω) t ∈ OccupancySpace := by
  have key : ∀ i j : ℕ, ∃ s ∈ Icc 0 D.T, sys.q n ω s i = Primitives.qLeft (sys.q n ω) t i ∧
      sys.q n ω s j = Primitives.qLeft (sys.q n ω) t j := by
    intro i j
    obtain ⟨s1, hs1, h1⟩ := left_const hsol ht i
    obtain ⟨s2, hs2, h2⟩ := left_const hsol ht j
    refine ⟨max s1 s2, ⟨le_max_of_le_left hs1.1, (max_lt hs1.2 hs2.2).le.trans ht.2⟩,
      (h1 _ ⟨le_max_left _ _, max_lt hs1.2 hs2.2⟩).2.2.1,
      (h2 _ ⟨le_max_right _ _, max_lt hs1.2 hs2.2⟩).2.2.1⟩
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨s, hs, h1, -⟩ := key 0 0
    rw [← h1]; exact (hsol.2.2.1 s hs).1
  · obtain ⟨s, hs, h1, -⟩ := key i i
    rw [← h1]; exact (hsol.2.2.1 s hs).2.1 i
  · obtain ⟨s, hs, h1, h2⟩ := key (i + 1) i
    rw [← h1, ← h2]; exact (hsol.2.2.1 s hs).2.2 i

/-- The jump of the system at an arrival epoch `t`. -/
lemma arrival_jump (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) {t : ℝ} (ht : t ∈ Ioc 0 D.T)
    (harr : ∀ s ∈ Ico 0 t, sys.arrivals n ω s < sys.arrivals n ω t) :
    1 ≤ sys.arrivals n ω t ∧ sys.jumpTime n ω (sys.arrivals n ω t) = t ∧
    (∃ s0 ∈ Ico 0 t, ∀ s ∈ Ico s0 t, sys.arrivals n ω s + 1 = sys.arrivals n ω t) ∧
    (∀ i, i ≠ 0 → sys.q n ω t i = Primitives.qLeft (sys.q n ω) t i + (1 / (n : ℝ)) *
      route D.Δ (sys.U (sys.arrivals n ω t) ω) (Primitives.qLeft (sys.q n ω) t)
        (Function.leftLim (sys.ℓ n ω) t) i) ∧
    (sys.ℓ n ω t : ℝ) = ((Function.leftLim (sys.ℓ n ω) t : ℕ) : ℝ) + (D.Δ : ℝ) *
      ((if Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t) = 1 ∧
            (n : ℝ) * Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t + D.Δ) ≥
              (n : ℝ) - 1 then (1 : ℝ) else 0) -
        (if Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t) ≤ α n
          then (1 : ℝ) else 0)) := by
  obtain ⟨s0, hs0, h0⟩ := left_const hsol ht 0
  set m := sys.arrivals n ω s0 with hm
  have hNl : Function.leftLim (fun s => (sys.arrivals n ω s : ℝ)) t = m := by
    apply leftLim_eq_of_tendsto
    exact tendsto_const_nhds.congr' (eventually_of_mem (Ico_mem_nhdsLT hs0.2)
      (fun s hs => by simp only; rw [(h0 s hs).1]))
  have hsimpt := hsimp t ht
  have hj1 := hsimpt.1
  unfold jumpAt at hj1
  rw [hNl] at hj1
  have hlt := harr s0 hs0
  have hNt : sys.arrivals n ω t = m + 1 := by
    have : (sys.arrivals n ω t : ℝ) ≤ m + 1 := by linarith
    have h2 : sys.arrivals n ω t ≤ m + 1 := by exact_mod_cast this
    omega
  have hjt : sys.jumpTime n ω (sys.arrivals n ω t) = t := by
    unfold Primitives.jumpTime
    rw [if_neg (by omega)]
    apply le_antisymm
    · exact csInf_le ⟨0, fun s hs => hs.1⟩ ⟨ht.1.le, le_rfl⟩
    · refine le_csInf ⟨t, ht.1.le, le_rfl⟩ (fun s hs => ?_)
      by_contra hst
      push Not at hst
      have := harr s ⟨hs.1, hst⟩
      have h2 : sys.arrivals n ω t ≤ sys.arrivals n ω s := hs.2
      omega
  have hNjump : jumpAt (fun s => (sys.arrivals n ω s : ℝ)) t ≠ 0 := by
    unfold jumpAt; rw [hNl]; simp only; rw [hNt]; push_cast; norm_num
  have hDnj : ∀ i, jumpAt (fun s => (n : ℝ) * sys.dep n ω s i) t = 0 :=
    hsimpt.2.2.1.resolve_left hNjump
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by omega, hjt, ⟨s0, hs0, fun s hs => by rw [(h0 s hs).1, hNt]⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨s1, hs1, h1⟩ := left_const hsol ht i
    set s' := max s0 s1 with hs'
    have hs'm : s' ∈ Ico s1 t := ⟨le_max_right _ _, max_lt hs0.2 hs1.2⟩
    have hs'0 : s' ∈ Ico s0 t := ⟨le_max_left _ _, max_lt hs0.2 hs1.2⟩
    have hNs' : sys.arrivals n ω t = sys.arrivals n ω s' + 1 := by
      rw [(h0 s' hs'0).1, hNt]
    -- no departure at `t`
    have hdep : sys.dep n ω t i = sys.dep n ω s' i := by
      have hj := hDnj i
      unfold jumpAt at hj
      have hL : Function.leftLim (fun s => (n : ℝ) * sys.dep n ω s i) t =
          (n : ℝ) * sys.dep n ω s1 i := by
        apply leftLim_eq_of_tendsto
        refine tendsto_const_nhds.congr' (eventually_of_mem (Ico_mem_nhdsLT hs1.2)
          (fun s hs => ?_))
        simp only
        rw [dep_eq, dep_eq, (h1 s hs).2.1]
      rw [hL] at hj
      have e2 : sys.dep n ω s' i = sys.dep n ω s1 i := by
        rw [dep_eq, dep_eq, (h1 s' hs'm).2.1]
      rw [e2]
      have : (n : ℝ) * (sys.dep n ω t i - sys.dep n ω s1 i) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have htT : t ∈ Icc 0 D.T := ⟨ht.1.le, ht.2⟩
    have hs'T : s' ∈ Icc 0 D.T := ⟨hs0.1.trans hs'0.1, hs'0.2.le.trans ht.2⟩
    have e1 := hsol.2.2.2.1 t htT i
    have e2 := hsol.2.2.2.1 s' hs'T i
    have ha := arr_succ (sys := sys) hNs' i hi
    rw [hjt] at ha
    unfold System.arr at ha
    unfold System.dep at hdep
    rw [← (h1 s' hs'm).2.2.1]
    rw [e1, e2, ha, hdep]
    ring
  · have htT : t ∈ Icc 0 D.T := ⟨ht.1.le, ht.2⟩
    have hs0T : s0 ∈ Icc 0 D.T := ⟨hs0.1, hs0.2.le.trans ht.2⟩
    have e1 := hsol.2.2.2.2 t htT
    have e2 := hsol.2.2.2.2 s0 hs0T
    rw [hNt, Finset.sum_Icc_succ_top (by omega), ← hNt, hjt] at e1
    have hl : ((Function.leftLim (sys.ℓ n ω) t : ℕ) : ℝ) = (sys.ℓ n ω s0 : ℝ) := by
      rw [(h0 s0 ⟨le_rfl, hs0.2⟩).2.2.2.1]
    rw [hl, e1, e2]
    ring

/-- Integrality: `n qₙ(t, i) ∈ ℤ`. -/
lemma q_integral (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) {t : ℝ} (ht : t ∈ Icc 0 D.T)
    (i : ℕ) : ∃ z : ℤ, (n : ℝ) * sys.q n ω t i = z := by
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨k, hk⟩ := hinit i
  have e := hsol.2.2.2.1 t ht i
  have hd := dep_eq sys n ω i t
  unfold System.dep at hd
  have harr : ∃ z : ℤ, (n : ℝ) * sys.arrivalProc n ω (sys.q n ω) (sys.ℓ n ω) t i = z := by
    unfold Primitives.arrivalProc
    split_ifs
    · exact ⟨0, by simp⟩
    · rw [← mul_assoc, mul_one_div_cancel hnpos, one_mul]
      refine Finset.sum_induction _ (fun x : ℝ => ∃ z : ℤ, x = z) ?_ ⟨0, by simp⟩ ?_
      · rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩; exact ⟨za + zb, by push_cast; ring⟩
      · intro j _
        rcases route_01 D.Δ (sys.U j ω) (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω j))
          (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω j)) i with h | h
        · exact ⟨0, by rw [h]; simp⟩
        · exact ⟨1, by rw [h]; simp⟩
  obtain ⟨za, hza⟩ := harr
  refine ⟨k + za - Dc sys n ω i t, ?_⟩
  rw [e, hd, mul_sub, mul_add, hk, hza, ← mul_assoc, mul_one_div_cancel hnpos, one_mul]
  push_cast; ring

lemma qLeft_integral (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) {t : ℝ} (ht : t ∈ Ioc 0 D.T)
    (i : ℕ) : ∃ z : ℤ, (n : ℝ) * Primitives.qLeft (sys.q n ω) t i = z := by
  obtain ⟨s0, hs0, h0⟩ := left_const hsol ht i
  rw [← (h0 s0 ⟨le_rfl, hs0.2⟩).2.2.1]
  exact q_integral hn hsol hinit ⟨hs0.1, hs0.2.le.trans ht.2⟩ i

end jump

section r2

variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

/-- The first arrival after `s` (when there is one by time `t`). -/
lemma next_arrival {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T)
    (hlt : sys.arrivals n ω s < sys.arrivals n ω t) :
    ∃ τ ∈ Ioc s t, sys.arrivals n ω s < sys.arrivals n ω τ ∧
      (∀ r ∈ Ico 0 τ, sys.arrivals n ω r < sys.arrivals n ω τ) ∧
      (∀ r ∈ Ico s τ, sys.arrivals n ω r = sys.arrivals n ω s) := by
  set k := sys.arrivals n ω s + 1 with hk
  set S := {r : ℝ | 0 ≤ r ∧ k ≤ sys.arrivals n ω r} with hS
  have htS : t ∈ S := ⟨hs.trans hst, hlt⟩
  have hbdd : BddBelow S := ⟨0, fun r hr => hr.1⟩
  set τ := sInf S with hτ
  have hτt : τ ≤ t := csInf_le hbdd htS
  have hgt : ∀ r ∈ S, s < r := by
    intro r hr
    by_contra h
    push Not at h
    have := N_mono sys.toPrimitives n ω hr.1 h (hst.trans ht)
    have := hr.2
    omega
  have hτs : s ≤ τ := le_csInf ⟨t, htS⟩ (fun r hr => (hgt r hr).le)
  have hτ0 : 0 ≤ τ := hs.trans hτs
  -- the infimum is attained
  have hNτ : k ≤ sys.arrivals n ω τ := by
    rcases lt_or_eq_of_le (hτt.trans ht) with hτT | hτT
    · obtain ⟨δ, hδ, hδr⟩ := N_right sys.toPrimitives n ω hτ0 hτT
      have hδ' : τ < τ + min δ (D.T - τ) := by
        have := lt_min hδ (sub_pos.mpr hτT); linarith
      obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt ⟨t, htS⟩ hδ'
      have hrτ : τ ≤ r := csInf_le hbdd hrS
      have hr1 : r < τ + δ := lt_of_lt_of_le hr (by linarith [min_le_left δ (D.T - τ)])
      have hrt : r ≤ D.T := by linarith [min_le_right δ (D.T - τ)]
      rw [← hδr r ⟨hrτ, hr1⟩ hrt]
      exact hrS.2
    · have : τ = t := le_antisymm hτt (hτT ▸ ht)
      rw [this]; exact hlt
  have hτgt : s < τ := by
    rcases lt_or_eq_of_le hτs with h | h
    · exact h
    · rw [← h] at hNτ; omega
  have hbelow : ∀ r ∈ Ico 0 τ, sys.arrivals n ω r < k := by
    intro r hr
    by_contra h
    push Not at h
    have := csInf_le hbdd ⟨hr.1, h⟩
    linarith [hr.2]
  refine ⟨τ, ⟨hτgt, hτt⟩, by omega, fun r hr => (hbelow r hr).trans_le hNτ, fun r hr => ?_⟩
  have a1 := N_mono sys.toPrimitives n ω hs hr.1 (hr.2.le.trans (hτt.trans ht))
  have a2 := hbelow r ⟨hs.trans hr.1, hr.2⟩
  omega

/-- Remark 2, one arrival: if fewer than `n` pools have at least `hₙ` tasks right before an
arrival, the same holds right after it (when `αₙ < 1 − 1/n`). -/
lemma r2_step (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) {t : ℝ} (ht : t ∈ Ioc 0 D.T)
    (harr : ∀ s ∈ Ico 0 t, sys.arrivals n ω s < sys.arrivals n ω t)
    (hP : Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t + D.Δ) < 1) :
    sys.q n ω t (sys.ℓ n ω t + D.Δ) < 1 := by
  obtain ⟨-, -, -, hq, hℓ⟩ := arrival_jump hn hsol hsimp ht harr
  set Q' := Primitives.qLeft (sys.q n ω) t with hQ'
  set l' := Function.leftLim (sys.ℓ n ω) t with hl'
  set u := sys.U (sys.arrivals n ω t) ω with hu
  have hQ := qLeft_mem hsol ht
  have hΔ := D.one_le_Δ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hα1 : α n < 1 := by
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have hanti := antitone_nat_of_succ_le hQ.2.2
  by_cases hinc : Q' l' = 1 ∧ (n : ℝ) * Q' (l' + D.Δ) ≥ (n : ℝ) - 1
  · have hndec : ¬ Q' l' ≤ α n := by rw [hinc.1]; linarith
    rw [if_pos hinc, if_neg hndec] at hℓ
    have hℓt : sys.ℓ n ω t = l' + D.Δ := by
      have : (sys.ℓ n ω t : ℝ) = ((l' + D.Δ : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    rw [hℓt, hq _ (by omega)]
    have hr : route D.Δ u Q' l' (l' + D.Δ + D.Δ) = 0 := by
      unfold route
      rw [if_neg (by omega), if_neg (by omega), if_neg (fun h => by linarith [h.1])]
    rw [hr, mul_zero, add_zero]
    exact lt_of_le_of_lt (hanti (by omega)) hP
  · rw [if_neg hinc] at hℓ
    by_cases hdec : Q' l' ≤ α n
    · rw [if_pos hdec] at hℓ
      have hℓt : sys.ℓ n ω t + D.Δ = l' := by
        have : ((sys.ℓ n ω t + D.Δ : ℕ) : ℝ) = (l' : ℝ) := by push_cast; linarith
        exact_mod_cast this
      rw [hℓt, hq _ (by omega)]
      have h1 := route_le_one D.Δ u Q' l' l'
      have h2 : (1 / (n : ℝ)) * route D.Δ u Q' l' l' ≤ 1 / (n : ℝ) := by
        calc (1 / (n : ℝ)) * route D.Δ u Q' l' l' ≤ (1 / (n : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / (n : ℝ) := mul_one _
      linarith
    · rw [if_neg hdec] at hℓ
      have hℓt : sys.ℓ n ω t = l' := by
        have : (sys.ℓ n ω t : ℝ) = (l' : ℝ) := by linarith
        exact_mod_cast this
      rw [hℓt, hq _ (by omega)]
      rcases route_01 D.Δ u Q' l' (l' + D.Δ) with hr | hr
      · rw [hr, mul_zero, add_zero]; exact hP
      · -- the task went to a pool with `hₙ − 1` tasks: then `ℓ(t⁻)` was full
        have hfull : Q' l' = 1 := by
          unfold route at hr
          rw [if_neg (by omega), if_pos (by omega)] at hr
          by_contra hne
          rw [if_neg (fun h => hne h.1)] at hr
          norm_num at hr
        have hlow : (n : ℝ) * Q' (l' + D.Δ) < (n : ℝ) - 1 := by
          by_contra h; push Not at h; exact hinc ⟨hfull, h⟩
        obtain ⟨z, hz⟩ := qLeft_integral hn hsol hinit ht (l' + D.Δ)
        rw [← hQ'] at hz
        rw [hz] at hlow
        have hz2 : (z : ℝ) ≤ (n : ℝ) - 2 := by
          have : z < (n : ℤ) - 1 := by exact_mod_cast hlow
          have : z ≤ (n : ℤ) - 2 := by omega
          exact_mod_cast this
        rw [hr, mul_one]
        have : Q' (l' + D.Δ) = z / n := by rw [← hz]; field_simp
        rw [this, ← add_div, div_lt_one hnpos]
        linarith

/-- Remark 2: once fewer than `n` pools have at least `hₙ` tasks, this persists (when
`αₙ < 1 − 1/n`). -/
lemma r2 (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) :
    ∀ (d : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ D.T →
      sys.arrivals n ω t - sys.arrivals n ω s ≤ d →
      sys.q n ω s (sys.ℓ n ω s + D.Δ) < 1 → sys.q n ω t (sys.ℓ n ω t + D.Δ) < 1 := by
  intro d
  induction d with
  | zero =>
    intro s t hs hst ht hd hP
    have hmono := N_mono sys.toPrimitives n ω hs hst ht
    have heq : sys.arrivals n ω s = sys.arrivals n ω t := by omega
    obtain ⟨hℓ, hq⟩ := no_arrival hsol hs hst ht heq
    rw [hℓ]; exact lt_of_le_of_lt (hq _) hP
  | succ d ih =>
    intro s t hs hst ht hd hP
    by_cases heq : sys.arrivals n ω s = sys.arrivals n ω t
    · obtain ⟨hℓ, hq⟩ := no_arrival hsol hs hst ht heq
      rw [hℓ]; exact lt_of_le_of_lt (hq _) hP
    · have hmono := N_mono sys.toPrimitives n ω hs hst ht
      have hlt : sys.arrivals n ω s < sys.arrivals n ω t := lt_of_le_of_ne hmono heq
      obtain ⟨τ, hτ, hNτ, harr, hconst⟩ := next_arrival hs hst ht hlt
      have hτT : τ ∈ Ioc 0 D.T := ⟨hs.trans_lt hτ.1, hτ.2.trans ht⟩
      -- the property right before `τ`
      obtain ⟨s0, hs0, h0⟩ := left_const hsol hτT (Function.leftLim (sys.ℓ n ω) τ + D.Δ)
      set s' := max s0 s with hs'
      have hs'1 : s' ∈ Ico s0 τ := ⟨le_max_left _ _, max_lt hs0.2 hτ.1⟩
      have hs'2 : s' ∈ Ico s τ := ⟨le_max_right _ _, max_lt hs0.2 hτ.1⟩
      obtain ⟨-, -, hqs', hℓs', -⟩ := h0 s' hs'1
      obtain ⟨hℓ2, hq2⟩ := no_arrival hsol hs hs'2.1 (hs'2.2.le.trans hτT.2)
        (hconst s' hs'2).symm
      have hPm : Primitives.qLeft (sys.q n ω) τ (Function.leftLim (sys.ℓ n ω) τ + D.Δ) < 1 := by
        rw [← hqs', ← hℓs', hℓ2]
        exact lt_of_le_of_lt (hq2 _) hP
      have hPτ := r2_step hn hsol hsimp hα hinit hτT harr hPm
      have hmono2 := N_mono sys.toPrimitives n ω (hs.trans hτ.1.le) hτ.2 ht
      exact ih (hs.trans hτ.1.le) hτ.2 ht (by omega) hPτ

end r2

section dvd

variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

lemma ell_dvd (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hdvd : D.Δ ∣ sys.ℓInit n ω) {t : ℝ} (ht : t ∈ Icc 0 D.T) : D.Δ ∣ sys.ℓ n ω t := by
  have e := hsol.2.2.2.2 t ht
  obtain ⟨c, hc⟩ := hdvd
  have hz : ∃ z : ℤ, ∑ k ∈ Finset.Icc 1 (sys.arrivals n ω t), (D.Δ : ℝ) *
      ((if Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
            (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) = 1 ∧
          (n : ℝ) * Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
              (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k) + D.Δ) ≥ (n : ℝ) - 1
        then (1 : ℝ) else 0) -
        (if Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
            (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) ≤ α n
          then (1 : ℝ) else 0)) = (D.Δ : ℝ) * z := by
    refine Finset.sum_induction _ (fun x : ℝ => ∃ z : ℤ, x = (D.Δ : ℝ) * z) ?_ ⟨0, by simp⟩ ?_
    · rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩; exact ⟨za + zb, by push_cast; ring⟩
    · intro k _
      split_ifs
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
      · exact ⟨0, by simp⟩
  obtain ⟨z, hz⟩ := hz
  rw [hz, hc] at e
  push_cast at e
  have : ((sys.ℓ n ω t : ℤ) : ℝ) = ((D.Δ * c + D.Δ * z : ℤ) : ℝ) := by push_cast; linarith
  have h2 : (sys.ℓ n ω t : ℤ) = D.Δ * (c + z) := by rw [mul_add]; exact_mod_cast this
  have : (D.Δ : ℤ) ∣ (sys.ℓ n ω t : ℤ) := ⟨c + z, h2⟩
  exact Int.natCast_dvd_natCast.mp this

end dvd

end UnknownLoads.Refined.Ev


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Interval

namespace UnknownLoads.Refined.P4

open UnknownLoads.Refined UnknownLoads.Refined.Ev

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

/-- The clock `cᵢ(t) = ∫₀ᵗ µ i [q(s,i) − q(s,i+1)] ds`. -/
noncomputable def clk (sys : System D Ω P α) (n : ℕ) (ω : Ω) (i : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1))

lemma clk_int (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.T) :
    IntervalIntegrable (fun s => D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1))) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have h1 := (q_int hsol i).mono_set (Icc_subset_Icc ha hb)
  have h2 := (q_int hsol (i + 1)).mono_set (Icc_subset_Icc ha hb)
  exact (h1.sub h2).const_mul _

lemma integrand_mem (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {s : ℝ}
    (hs : s ∈ Icc 0 D.T) :
    0 ≤ D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ∧
      D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ≤ D.mu * i := by
  have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
  have hQ := hsol.2.2.1 s hs
  have h1 := hQ.2.2 i
  have h2 := (hQ.2.1 i).2
  have h3 := (hQ.2.1 (i + 1)).1
  constructor
  · exact mul_nonneg hmi (by linarith)
  · calc D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ≤ D.mu * i * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hmi
      _ = D.mu * i := mul_one _

/-- `0 ≤ cᵢ(t) − cᵢ(s) ≤ µ i (t − s)` for `0 ≤ s ≤ t ≤ T`. -/
lemma clk_diff (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    0 ≤ clk sys n ω i t - clk sys n ω i s ∧
      clk sys n ω i t - clk sys n ω i s ≤ D.mu * i * (t - s) := by
  unfold clk
  rw [← intervalIntegral.integral_add_adjacent_intervals (clk_int hsol i le_rfl hs (hst.trans ht))
    (clk_int hsol i hs hst ht), add_sub_cancel_left]
  constructor
  · exact intervalIntegral.integral_nonneg hst
      (fun r hr => (integrand_mem hsol i ⟨hs.trans hr.1, hr.2.trans ht⟩).1)
  · have := intervalIntegral.integral_mono_on hst (clk_int hsol i hs hst ht)
      intervalIntegrable_const
      (fun r hr => (integrand_mem hsol i ⟨hs.trans hr.1, hr.2.trans ht⟩).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

lemma clk_mem (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 D.T) : clk sys n ω i t ∈ Icc 0 (D.mu * i * D.T) := by
  have h0 : clk sys n ω i 0 = 0 := by simp [clk]
  have h1 := clk_diff hsol i le_rfl ht.1 ht.2
  have h2 := clk_diff hsol i ht.1 ht.2 le_rfl
  have h3 := clk_diff hsol i le_rfl D.T_pos.le le_rfl
  rw [h0, sub_zero] at h1 h3
  refine ⟨h1.1, ?_⟩
  have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
  nlinarith [h2.1]

lemma Dc_eq (i : ℕ) (hi : i ≠ 0) (s : ℝ) :
    Dc sys n ω i s = (sys.N i).count ((n : ℝ) * clk sys n ω i s) ω := by
  simp [Dc, clk, hi]

/-- Right-continuity of the departure count: locally constant to the right. -/
lemma Dc_right (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ < D.T) :
    ∃ δ > 0, ∀ r ∈ Ico τ (τ + δ), r ≤ D.T → Dc sys n ω i r = Dc sys n ω i τ := by
  by_cases hi : i = 0
  · exact ⟨1, one_pos, fun r _ _ => by simp [Dc, hi]⟩
  set x0 := (n : ℝ) * clk sys n ω i τ with hx0
  have hx0nn : 0 ≤ x0 :=
    mul_nonneg n.cast_nonneg (clk_mem hsol i ⟨hτ, hτT.le⟩).1
  have hrc := (sys.N i).rightContinuous ω x0 hx0nn
  have hev : ∀ᶠ x in 𝓝[≥] x0, (sys.N i).count x ω = (sys.N i).count x0 ω := by
    have : Tendsto (fun s => (sys.N i).count s ω) (𝓝[≥] x0)
        (𝓝 ((sys.N i).count x0 ω)) := hrc
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
  have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
  have hden : 0 < (n : ℝ) * (D.mu * i) + 1 := by positivity
  refine ⟨(u - x0) / ((n : ℝ) * (D.mu * i) + 1), div_pos (sub_pos.mpr hu) hden, ?_⟩
  intro r hr hrT
  obtain ⟨h1, h2⟩ := clk_diff hsol i hτ hr.1 hrT
  have h3 : r - τ < (u - x0) / ((n : ℝ) * (D.mu * i) + 1) := by linarith [hr.2]
  rw [lt_div_iff₀ hden] at h3
  have hx : (n : ℝ) * clk sys n ω i r ∈ Ico x0 u := by
    constructor
    · rw [hx0]; exact mul_le_mul_of_nonneg_left (by linarith) n.cast_nonneg
    · have : (n : ℝ) * (clk sys n ω i r - clk sys n ω i τ) ≤ (n : ℝ) * (D.mu * i * (r - τ)) :=
        mul_le_mul_of_nonneg_left h2 n.cast_nonneg
      have h4 : (n : ℝ) * (D.mu * i * (r - τ)) ≤ ((n : ℝ) * (D.mu * i) + 1) * (r - τ) := by
        nlinarith [hr.1]
      linarith
  rw [Dc_eq i hi, Dc_eq i hi]
  exact hsub hx

/-- The departure process is càdlàg on `[0, T]`. -/
lemma dep_cadlag (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) :
    IsCadlagOn (fun t => sys.dep n ω t i) D.T := by
  constructor
  · intro τ hτ
    obtain ⟨δ, hδ, hconst⟩ := Dc_right hsol i hτ.1 hτ.2
    have hev : (fun t => sys.dep n ω t i) =ᶠ[𝓝[≥] τ] fun _ => sys.dep n ω τ i := by
      have hmem : Ico τ (min (τ + δ) D.T) ∈ 𝓝[≥] τ :=
        Ico_mem_nhdsGE (lt_min (by linarith) hτ.2)
      filter_upwards [hmem] with r hr
      rw [dep_eq, dep_eq, hconst r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
        (le_trans hr.2.le (min_le_right _ _))]
    exact (continuousWithinAt_const.congr_of_eventuallyEq hev (by simp))
  · intro t ht
    obtain ⟨s0, hs0, hconst⟩ := evconst (fun s => Dc sys n ω i s) ht.1 (Dc sys n ω i D.T)
      (fun s s' hs hss' hs't => Dc_mono hsol i hs hss' (hs't.le.trans ht.2))
      (fun s hs hst => Dc_mono hsol i hs (hst.le.trans ht.2) le_rfl)
    refine ⟨(1 / (n : ℝ)) * (Dc sys n ω i s0 : ℝ), ?_⟩
    refine tendsto_const_nhds.congr' ?_
    have hmem : Ioo s0 t ∈ 𝓝[<] t := Ioo_mem_nhdsLT hs0.2
    filter_upwards [hmem] with r hr
    rw [dep_eq, hconst r ⟨hr.1.le, hr.2⟩]

/-- The arrival process is càdlàg on `[0, T]` (it differs from `q − qₙ(0) + 𝒟` only off
`[0, T]`). -/
lemma arr_cadlag (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) :
    IsCadlagOn (fun t => sys.arr n ω t i) D.T := by
  have heq : ∀ t ∈ Icc 0 D.T, sys.arr n ω t i =
      sys.q n ω t i - sys.qInit n ω i + sys.dep n ω t i := by
    intro t ht
    have := hsol.2.2.2.1 t ht i
    simp only [System.arr, System.dep]
    linarith
  obtain ⟨hq1, hq2⟩ := hsol.1 i
  obtain ⟨hd1, hd2⟩ := dep_cadlag hsol i
  constructor
  · intro τ hτ
    have hc : ContinuousWithinAt (fun t => sys.q n ω t i - sys.qInit n ω i + sys.dep n ω t i)
        (Ici τ) τ := ((hq1 τ hτ).sub continuousWithinAt_const).add (hd1 τ hτ)
    refine hc.congr_of_eventuallyEq ?_ (heq τ ⟨hτ.1, hτ.2.le⟩)
    filter_upwards [Ico_mem_nhdsGE hτ.2] with r hr
    exact heq r ⟨hτ.1.trans hr.1, hr.2.le⟩
  · intro t ht
    obtain ⟨L1, h1⟩ := hq2 t ht
    obtain ⟨L2, h2⟩ := hd2 t ht
    refine ⟨L1 - sys.qInit n ω i + L2, ((h1.sub tendsto_const_nhds).add h2).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr
    exact (heq r ⟨hr.1.le, hr.2.le.trans ht.2⟩).symm

/-- Increments of the arrival process are controlled by those of `𝒩^λ_n`. -/
lemma arr_diff {s t : ℝ} (hst : s ≤ t) (hs : 0 ≤ s) (ht : t ≤ D.T) (i : ℕ) :
    0 ≤ sys.arr n ω t i - sys.arr n ω s i ∧
      sys.arr n ω t i - sys.arr n ω s i ≤
        (1 / (n : ℝ)) * ((sys.arrivals n ω t : ℝ) - sys.arrivals n ω s) := by
  have hmono := N_mono sys.toPrimitives n ω hs hst ht
  simp only [System.arr, Primitives.arrivalProc]
  split_ifs with hi
  · simp only [sub_self, le_refl, true_and]
    have : (0 : ℝ) ≤ (sys.arrivals n ω t : ℝ) - sys.arrivals n ω s := by
      have : (sys.arrivals n ω s : ℝ) ≤ sys.arrivals n ω t := by exact_mod_cast hmono
      linarith
    exact mul_nonneg (by positivity) this
  · set f : ℕ → ℝ := fun j => route D.Δ (sys.U j ω)
      (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω j))
      (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω j)) i with hf
    have hsplit : ∑ j ∈ Finset.Icc 1 (sys.arrivals n ω t), f j =
        ∑ j ∈ Finset.Icc 1 (sys.arrivals n ω s), f j +
          ∑ j ∈ Finset.Ioc (sys.arrivals n ω s) (sys.arrivals n ω t), f j := by
      have hu : Finset.Icc 1 (sys.arrivals n ω t) =
          Finset.Icc 1 (sys.arrivals n ω s) ∪ Finset.Ioc (sys.arrivals n ω s) (sys.arrivals n ω t) := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hu, Finset.sum_union]
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hb0 : 0 ≤ ∑ j ∈ Finset.Ioc (sys.arrivals n ω s) (sys.arrivals n ω t), f j :=
      Finset.sum_nonneg (fun j _ => route_nonneg _ _ _ _ _)
    have hb1 : ∑ j ∈ Finset.Ioc (sys.arrivals n ω s) (sys.arrivals n ω t), f j ≤
        (sys.arrivals n ω t : ℝ) - sys.arrivals n ω s := by
      calc _ ≤ ∑ j ∈ Finset.Ioc (sys.arrivals n ω s) (sys.arrivals n ω t), (1 : ℝ) :=
            Finset.sum_le_sum (fun j _ => route_le_one _ _ _ _ _)
        _ = (sys.arrivals n ω t : ℝ) - sys.arrivals n ω s := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hmono]
    rw [hsplit, mul_add, add_sub_cancel_left]
    exact ⟨mul_nonneg (by positivity) hb0, mul_le_mul_of_nonneg_left hb1 (by positivity)⟩

section errs

variable (sys : System D Ω P α) (ω : Ω)

/-- `sup_{t ∈ [0,T]} |𝒩^λ_n(t)/n − ∫₀ᵗ λ|`. -/
noncomputable def errA (n : ℕ) : ℝ :=
  sSup ((fun t => |(1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) - D.cumRate t|) '' Icc 0 D.T)

/-- `sup_{x ∈ [0, µ i T]} |𝒩ᵢ(nx)/n − x|`. -/
noncomputable def errD (i n : ℕ) : ℝ :=
  sSup ((fun x => |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * x) ω : ℝ) - x|) ''
    Icc 0 (D.mu * i * D.T))

lemma bddA (n : ℕ) :
    BddAbove ((fun t => |(1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) - D.cumRate t|) '' Icc 0 D.T) := by
  refine ⟨(1 / (n : ℝ)) * (sys.arrivals n ω D.T : ℝ) + D.cumRate D.T, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h1 : (sys.arrivals n ω t : ℝ) ≤ sys.arrivals n ω D.T := by
    exact_mod_cast N_mono sys.toPrimitives n ω ht.1 ht.2 le_rfl
  have h2 := cumRate_nonneg D ht.1 ht.2
  have h3 := cumRate_mono D ht.1 ht.2 le_rfl
  have h4 : 0 ≤ (1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) := by positivity
  have h5 : (1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) ≤ (1 / (n : ℝ)) * (sys.arrivals n ω D.T : ℝ) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [abs_le]; constructor <;> linarith

lemma bddD (i n : ℕ) :
    BddAbove ((fun x => |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * x) ω : ℝ) - x|) ''
      Icc 0 (D.mu * i * D.T)) := by
  refine ⟨(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * (D.mu * i * D.T)) ω : ℝ) + D.mu * i * D.T, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : ((sys.N i).count ((n : ℝ) * x) ω : ℝ) ≤ (sys.N i).count ((n : ℝ) * (D.mu * i * D.T)) ω := by
    exact_mod_cast (sys.N i).mono ω (mul_nonneg n.cast_nonneg hx.1)
      (mul_le_mul_of_nonneg_left hx.2 n.cast_nonneg)
  have h4 : 0 ≤ (1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * x) ω : ℝ) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2]

lemma le_errA (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    |(1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) - D.cumRate t| ≤ errA sys ω n :=
  le_csSup (bddA sys ω n) (mem_image_of_mem _ ht)

lemma le_errD (i n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 (D.mu * i * D.T)) :
    |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * x) ω : ℝ) - x| ≤ errD sys ω i n :=
  le_csSup (bddD sys ω i n) (mem_image_of_mem _ hx)

lemma errA_nonneg (n : ℕ) : 0 ≤ errA sys ω n :=
  (abs_nonneg _).trans (le_errA sys ω n ⟨le_rfl, D.T_pos.le⟩)

lemma errD_nonneg (i n : ℕ) : 0 ≤ errD sys ω i n := by
  have hmi : 0 ≤ D.mu * (i : ℝ) * D.T :=
    mul_nonneg (mul_nonneg D.mu_pos.le i.cast_nonneg) D.T_pos.le
  exact (abs_nonneg _).trans (le_errD sys ω i n ⟨le_rfl, hmi⟩)

lemma errA_tendsto
    (h30b : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 D.T,
      |(1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) - D.cumRate t| ≤ ε) :
    Tendsto (errA sys ω) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (h30b (ε / 2) (by positivity))
  refine ⟨N0, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (errA_nonneg sys ω n)]
  have : errA sys ω n ≤ ε / 2 := by
    refine csSup_le ⟨_, mem_image_of_mem _ (⟨le_rfl, D.T_pos.le⟩ : (0 : ℝ) ∈ Icc 0 D.T)⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hN0 n hn t ht
  linarith

lemma errD_tendsto (i : ℕ) (hi : 1 ≤ i)
    (h30c : ∀ i : ℕ, 1 ≤ i → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Icc 0 (D.mu * i * D.T), |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * t) ω : ℝ) - t| ≤ ε) :
    Tendsto (errD sys ω i) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (h30c i hi (ε / 2) (by positivity))
  refine ⟨N0, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (errD_nonneg sys ω i n)]
  have hmi : 0 ≤ D.mu * (i : ℝ) * D.T :=
    mul_nonneg (mul_nonneg D.mu_pos.le i.cast_nonneg) D.T_pos.le
  have : errD sys ω i n ≤ ε / 2 := by
    refine csSup_le ⟨_, mem_image_of_mem _ (⟨le_rfl, hmi⟩ : (0 : ℝ) ∈ Icc 0 (D.mu * i * D.T))⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hN0 n hn t ht
  linarith

end errs

lemma arr_lip (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {s t : ℝ}
    (hs : s ∈ Icc 0 D.T) (ht : t ∈ Icc 0 D.T) :
    |sys.arr n ω t i - sys.arr n ω s i| ≤ max D.C 0 * |t - s| + 2 * errA sys ω n := by
  have key : ∀ a b : ℝ, a ∈ Icc 0 D.T → b ∈ Icc 0 D.T → a ≤ b →
      |sys.arr n ω b i - sys.arr n ω a i| ≤ max D.C 0 * |b - a| + 2 * errA sys ω n := by
    intro a b ha hb hab
    obtain ⟨h1, h2⟩ := arr_diff (sys := sys) (n := n) (ω := ω) hab ha.1 hb.2 i
    have e1 := (abs_le.1 (le_errA sys ω n ha))
    have e2 := (abs_le.1 (le_errA sys ω n hb))
    have hc := cumRate_lip D ha.1 hab hb.2
    have hC : D.C * (b - a) ≤ max D.C 0 * |b - a| := by
      rw [abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    rw [abs_of_nonneg h1]
    have : (1 / (n : ℝ)) * ((sys.arrivals n ω b : ℝ) - sys.arrivals n ω a) =
        ((1 / (n : ℝ)) * (sys.arrivals n ω b : ℝ) - D.cumRate b) -
          ((1 / (n : ℝ)) * (sys.arrivals n ω a : ℝ) - D.cumRate a) +
            (D.cumRate b - D.cumRate a) := by ring
    linarith [e1.1, e2.2]
  rcases le_total s t with h | h
  · exact key s t hs ht h
  · rw [abs_sub_comm, abs_sub_comm t s]; exact key t s ht hs h

lemma dep_lip (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) (hi : i ≠ 0)
    {s t : ℝ} (hs : s ∈ Icc 0 D.T) (ht : t ∈ Icc 0 D.T) :
    |sys.dep n ω t i - sys.dep n ω s i| ≤ D.mu * i * |t - s| + 2 * errD sys ω i n := by
  have key : ∀ a b : ℝ, a ∈ Icc 0 D.T → b ∈ Icc 0 D.T → a ≤ b →
      |sys.dep n ω b i - sys.dep n ω a i| ≤ D.mu * i * |b - a| + 2 * errD sys ω i n := by
    intro a b ha hb hab
    rw [dep_eq, dep_eq, Dc_eq i hi, Dc_eq i hi]
    have e1 := abs_le.1 (le_errD sys ω i n (clk_mem hsol i ha))
    have e2 := abs_le.1 (le_errD sys ω i n (clk_mem hsol i hb))
    obtain ⟨c1, c2⟩ := clk_diff hsol i ha.1 hab hb.2
    rw [abs_of_nonneg (sub_nonneg.2 hab), abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  rcases le_total s t with h | h
  · exact key s t hs ht h
  · rw [abs_sub_comm, abs_sub_comm t s]; exact key t s ht hs h

lemma arr_zero_t (i : ℕ) : sys.arr n ω 0 i = 0 := by
  simp [System.arr, Primitives.arrivalProc, Primitives.arrivals, LoadData.cumRate, (sys.N 0).zero]

lemma dep_zero_t (i : ℕ) : sys.dep n ω 0 i = 0 := by
  simp [System.dep, Primitives.departureProc, (sys.N i).zero]

theorem lemma22 (ω : Ω)
    (hsol : ∀ n : ℕ, 1 ≤ n → sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (h30b : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 D.T,
      |(1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) - D.cumRate t| ≤ ε)
    (h30c : ∀ i : ℕ, 1 ≤ i → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Icc 0 (D.mu * i * D.T), |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * t) ω : ℝ) - t| ≤ ε) :
    ∀ i : ℕ, ∃ M > (0 : ℝ), ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        LipSet D.T M (ε n) (fun t => sys.arr n ω t i) ∧
        LipSet D.T M (ε n) (fun t => sys.dep n ω t i) := by
  intro i
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases hi : i = 0
  · subst hi
    refine ⟨1, one_pos, fun n => 1 / ((n : ℝ) + 1), fun n => by positivity, hinv, ?_⟩
    intro n hn
    have ha0 : ∀ t, sys.arr n ω t 0 = 0 := fun t => by simp [System.arr, Primitives.arrivalProc]
    have hd0 : ∀ t, sys.dep n ω t 0 = 0 := fun t => by simp [System.dep, Primitives.departureProc]
    have hz : ∀ (x : ℝ → ℝ), (∀ t, x t = 0) → LipSet D.T 1 (1 / ((n : ℝ) + 1)) x := by
      intro x hx
      have hxe : x = fun _ => 0 := funext hx
      subst hxe
      refine ⟨⟨fun t _ => continuousWithinAt_const, fun t _ => ⟨0, tendsto_const_nhds⟩⟩, rfl, ?_⟩
      intro s _ t _
      simp only [sub_self, abs_zero]
      positivity
    exact ⟨hz _ ha0, hz _ hd0⟩
  have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 hi
  set M : ℝ := max D.C 0 + D.mu * i + 1 with hM
  have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
  refine ⟨M, by positivity, fun n => 2 * errA sys ω n + 2 * errD sys ω i n + 1 / ((n : ℝ) + 1),
    fun n => by have := errA_nonneg sys ω n; have := errD_nonneg sys ω i n; positivity, ?_, ?_⟩
  · have h1 := errA_tendsto sys ω h30b
    have h2 := errD_tendsto sys ω i hi1 h30c
    simpa using ((h1.const_mul 2).add (h2.const_mul 2)).add hinv
  · intro n hn
    have hA := errA_nonneg sys ω n
    have hD := errD_nonneg sys ω i n
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨⟨arr_cadlag (hsol n hn) i, arr_zero_t i, fun s hs t ht => ?_⟩,
      ⟨dep_cadlag (hsol n hn) i, dep_zero_t i, fun s hs t ht => ?_⟩⟩
    · have := arr_lip (hsol n hn) i hs ht
      have : max D.C 0 * |t - s| ≤ M * |t - s| :=
        mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (abs_nonneg _)
      linarith
    · have := dep_lip (hsol n hn) i hi hs ht
      have : D.mu * i * |t - s| ≤ M * |t - s| :=
        mul_le_mul_of_nonneg_right (by rw [hM]; linarith [le_max_right D.C 0]) (abs_nonneg _)
      linarith

end UnknownLoads.Refined.P4


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Interval

namespace UnknownLoads.Refined.P9

open UnknownLoads.Refined UnknownLoads.Refined.Ev

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

lemma arr_zero : sys.arrivals n ω 0 = 0 := by
  simp [Primitives.arrivals, LoadData.cumRate, (sys.N 0).zero]

/-- The `k`-th arrival epoch `τ_{n,k}`: it lies in `(0, t]` when `k ≤ 𝒩(t)`, the arrival count
there equals `k`, and it is smaller before. -/
lemma jt_props (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Icc 0 D.T)
    (hkt : k ≤ sys.arrivals n ω t) :
    sys.jumpTime n ω k ∈ Ioc 0 t ∧ sys.arrivals n ω (sys.jumpTime n ω k) = k ∧
      ∀ s ∈ Ico 0 (sys.jumpTime n ω k), sys.arrivals n ω s < k := by
  set S := {r : ℝ | 0 ≤ r ∧ k ≤ sys.arrivals n ω r} with hS
  have htS : t ∈ S := ⟨ht.1, hkt⟩
  have hbdd : BddBelow S := ⟨0, fun r hr => hr.1⟩
  have hτdef : sys.jumpTime n ω k = sInf S := by
    unfold Primitives.jumpTime; rw [if_neg (by omega)]
  set τ := sys.jumpTime n ω k with hτ
  have hτt : τ ≤ t := hτdef ▸ csInf_le hbdd htS
  have hτ0 : 0 ≤ τ := hτdef ▸ le_csInf ⟨t, htS⟩ (fun r hr => hr.1)
  have hNτ : k ≤ sys.arrivals n ω τ := by
    rcases lt_or_eq_of_le (hτt.trans ht.2) with hτT | hτT
    · obtain ⟨δ, hδ, hδr⟩ := N_right sys.toPrimitives n ω hτ0 hτT
      have hδ' : sInf S < τ + min δ (D.T - τ) := by
        have := lt_min hδ (sub_pos.mpr hτT); rw [← hτdef]; linarith
      obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt ⟨t, htS⟩ hδ'
      have hrτ : τ ≤ r := hτdef ▸ csInf_le hbdd hrS
      have hr1 : r < τ + δ := lt_of_lt_of_le hr (by linarith [min_le_left δ (D.T - τ)])
      have hrt : r ≤ D.T := by linarith [min_le_right δ (D.T - τ)]
      rw [← hδr r ⟨hrτ, hr1⟩ hrt]
      exact hrS.2
    · have : τ = t := le_antisymm hτt (hτT ▸ ht.2)
      rw [this]; exact hkt
  have hbelow : ∀ r ∈ Ico 0 τ, sys.arrivals n ω r < k := by
    intro r hr
    by_contra h
    push Not at h
    have := hτdef ▸ csInf_le hbdd ⟨hr.1, h⟩
    linarith [hr.2]
  have hτpos : 0 < τ := by
    rcases lt_or_eq_of_le hτ0 with h | h
    · exact h
    · rw [← h, arr_zero] at hNτ; omega
  have harr : ∀ s ∈ Ico 0 τ, sys.arrivals n ω s < sys.arrivals n ω τ :=
    fun s hs => (hbelow s hs).trans_le hNτ
  obtain ⟨-, -, ⟨s0, hs0, h0⟩, -⟩ :=
    arrival_jump hn hsol hsimp ⟨hτpos, hτt.trans ht.2⟩ harr
  have e := h0 s0 ⟨le_rfl, hs0.2⟩
  have := hbelow s0 hs0
  exact ⟨⟨hτpos, hτt⟩, by omega, hbelow⟩

/-- `Δ ∣ a`, `Δ ∣ b`, `a < b` give `a + Δ ≤ b`. -/
lemma dvd_add_le {Δ a b : ℕ} (ha : Δ ∣ a) (hb : Δ ∣ b) (hab : a < b) : a + Δ ≤ b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have hxy : x < y := by
    by_contra h; push Not at h
    have := Nat.mul_le_mul_left Δ h; omega
  have := Nat.mul_le_mul_left Δ (show x + 1 ≤ y by omega)
  rw [mul_add, mul_one] at this; exact this

/-- If `ℓ ≤ j` (both multiples of `Δ`), `q(j) < 1` and `q(ℓ + Δ) < 1`, no arrival is routed to
a column `i > j`. -/
lemma route_zero_above (Δ : ℕ) (u : ℝ) (q : ℕ → ℝ) {ℓ j i : ℕ} (hℓj : ℓ ≤ j) (hdl : Δ ∣ ℓ)
    (hdj : Δ ∣ j) (hqj : q j < 1) (hh : q (ℓ + Δ) ≠ 1) (hi : j < i) : route Δ u q ℓ i = 0 := by
  unfold route
  rw [if_neg (by omega)]
  by_cases hb : i - 1 < ℓ + Δ
  · rw [if_pos hb]
    have hlj : ℓ = j := by
      by_contra hne
      have := dvd_add_le hdl hdj (lt_of_le_of_ne hℓj hne)
      omega
    subst hlj
    rw [if_neg (fun h => by linarith [h.1])]
  · rw [if_neg hb, if_neg (fun h => hh h.1)]

/-- At an arrival epoch where all pools have at least `hₙ` tasks right before the arrival, the
threshold increases by `Δ`. -/
lemma incr_of_mis (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα1 : α n < 1) {t : ℝ} (ht : t ∈ Ioc 0 D.T)
    (harr : ∀ s ∈ Ico 0 t, sys.arrivals n ω s < sys.arrivals n ω t)
    (hmis : Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t + D.Δ) = 1) :
    sys.ℓ n ω t = Function.leftLim (sys.ℓ n ω) t + D.Δ := by
  obtain ⟨-, -, -, -, hℓ⟩ := arrival_jump hn hsol hsimp ht harr
  have hQ := qLeft_mem hsol ht
  set Q' := Primitives.qLeft (sys.q n ω) t with hQ'
  set l' := Function.leftLim (sys.ℓ n ω) t with hl'
  have h1 : Q' l' = 1 := by
    have a := antitone_nat_of_succ_le hQ.2.2 (show l' ≤ l' + D.Δ by omega)
    have b := (hQ.2.1 l').2
    rw [hmis] at a; linarith
  have hinc : Q' l' = 1 ∧ (n : ℝ) * Q' (l' + D.Δ) ≥ (n : ℝ) - 1 := ⟨h1, by rw [hmis]; linarith⟩
  have hndec : ¬ Q' l' ≤ α n := by rw [h1]; linarith
  rw [if_pos hinc, if_neg hndec] at hℓ
  have : (sys.ℓ n ω t : ℝ) = ((l' + D.Δ : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- If the invariant of Remark 2 fails right before the `k`-th arrival, then it failed before
every earlier arrival, each of which raised the threshold: `ℓₙ(τ_{n,k}) ≥ kΔ`. -/
lemma mis_ell (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) :
    ∀ k : ℕ, 1 ≤ k → k ≤ sys.arrivals n ω D.T →
      Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
        (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k) + D.Δ) = 1 →
      k * D.Δ ≤ sys.ℓ n ω (sys.jumpTime n ω k) := by
  have hTT : D.T ∈ Icc 0 D.T := ⟨D.T_pos.le, le_rfl⟩
  have hα1 : α n < 1 := by
    have : 0 < 1 / (n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    linarith
  have harr_of : ∀ k, 1 ≤ k → k ≤ sys.arrivals n ω D.T →
      ∀ s ∈ Ico 0 (sys.jumpTime n ω k),
        sys.arrivals n ω s < sys.arrivals n ω (sys.jumpTime n ω k) := by
    intro k hk hkT s hs
    obtain ⟨-, h2, h3⟩ := jt_props hn hsol hsimp hk hTT hkT
    rw [h2]; exact h3 s hs
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro hkT hmis
    obtain ⟨h1, -, -⟩ := jt_props hn hsol hsimp le_rfl hTT hkT
    rw [incr_of_mis hn hsol hsimp hα1 ⟨h1.1, h1.2⟩ (harr_of 1 le_rfl hkT) hmis]
    omega
  | succ k hk ih =>
    intro hkT hmis
    have hkT' : k ≤ sys.arrivals n ω D.T := by omega
    obtain ⟨a1, a2, a3⟩ := jt_props hn hsol hsimp hk hTT hkT'
    obtain ⟨b1, b2, b3⟩ := jt_props hn hsol hsimp (by omega : 1 ≤ k + 1) hTT hkT
    set τ' := sys.jumpTime n ω k with hτ'
    set τ := sys.jumpTime n ω (k + 1) with hτ
    have hlt : τ' < τ := by
      by_contra h; push Not at h
      rcases lt_or_eq_of_le h with h | h
      · have := a3 τ ⟨b1.1.le, h⟩; omega
      · rw [h] at b2; omega
    -- between `τ'` and `τ` there is no arrival
    have hflat : ∀ s ∈ Ico τ' τ, sys.arrivals n ω s = sys.arrivals n ω τ' := by
      intro s hs
      have c1 := N_mono sys.toPrimitives n ω a1.1.le hs.1 (hs.2.le.trans b1.2)
      have c2 := b3 s ⟨a1.1.le.trans hs.1, hs.2⟩
      omega
    have hτI : τ ∈ Ioc 0 D.T := ⟨b1.1, b1.2⟩
    obtain ⟨s0, hs0, hc⟩ := left_const hsol hτI (Function.leftLim (sys.ℓ n ω) τ + D.Δ)
    set s := max s0 τ' with hs
    have hsI : s ∈ Ico s0 τ := ⟨le_max_left _ _, max_lt hs0.2 hlt⟩
    have hsI' : s ∈ Ico τ' τ := ⟨le_max_right _ _, max_lt hs0.2 hlt⟩
    obtain ⟨-, -, hqs, hℓs, -⟩ := hc s hsI
    have hsT : s ∈ Icc 0 D.T := ⟨a1.1.le.trans hsI'.1, hsI'.2.le.trans b1.2⟩
    have hτ'T : τ' ∈ Icc 0 D.T := ⟨a1.1.le, a1.2⟩
    -- the invariant also failed before the `k`-th arrival
    have hmis' : Primitives.qLeft (sys.q n ω) τ'
        (Function.leftLim (sys.ℓ n ω) τ' + D.Δ) = 1 := by
      by_contra hne
      have hQ := qLeft_mem hsol (t := τ') ⟨a1.1, a1.2⟩
      have hlt1 := lt_of_le_of_ne ((hQ.2.1 _).2) hne
      have hstep := r2_step hn hsol hsimp hα hinit ⟨a1.1, a1.2⟩ (harr_of k hk hkT') hlt1
      have hr := r2 hn hsol hsimp hα hinit 0 a1.1.le hsI'.1 hsT.2
        (by rw [hflat s hsI']; omega) hstep
      rw [hℓs, hqs, hmis] at hr
      exact lt_irrefl _ hr
    have ih' := ih hkT' hmis'
    have hℓeq : Function.leftLim (sys.ℓ n ω) τ = sys.ℓ n ω τ' := by
      rw [← hℓs]; exact ell_congr hsol hsT hτ'T (hflat s hsI')
    rw [incr_of_mis hn hsol hsimp hα1 hτI (harr_of (k + 1) (by omega) hkT) hmis, hℓeq]
    rw [add_mul, one_mul]; omega

/-- On an interval where `ℓₙ ≤ j` and `qₙ(j) < 1` (with `j ∈ Δℕ`), the columns `i > j` receive at
most `j/n` arrivals (scaled), all of them before Remark 2's invariant sets in. -/
lemma arr_tail (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) (hdvd : D.Δ ∣ sys.ℓInit n ω)
    {j : ℕ} (hdj : D.Δ ∣ j) {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (_h01 : t0 ≤ t1) (ht1 : t1 ≤ D.T)
    (hb : ∀ t ∈ Icc t0 t1, sys.ℓ n ω t ≤ j ∧ sys.q n ω t j < 1) {t : ℝ} (ht : t ∈ Icc t0 t1)
    {i : ℕ} (hi : j < i) :
    0 ≤ sys.arr n ω t i - sys.arr n ω t0 i ∧
      sys.arr n ω t i - sys.arr n ω t0 i ≤ (j : ℝ) / n := by
  have hi0 : i ≠ 0 := by omega
  have htT : t ∈ Icc 0 D.T := ⟨ht0.trans ht.1, ht.2.trans ht1⟩
  set m := sys.arrivals n ω t0 with hm
  set M := sys.arrivals n ω t with hM
  have hmM : m ≤ M := N_mono sys.toPrimitives n ω ht0 ht.1 htT.2
  have hMT : M ≤ sys.arrivals n ω D.T := N_mono sys.toPrimitives n ω htT.1 htT.2 le_rfl
  set r : ℕ → ℝ := fun k => route D.Δ (sys.U k ω)
    (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k))
    (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) i with hr
  have hsplit : sys.arr n ω t i - sys.arr n ω t0 i =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Ioc m M, r k := by
    unfold System.arr Primitives.arrivalProc
    simp only [hi0, if_false]
    have hI : ∀ a b : ℕ, Finset.Icc (a + 1) b = Finset.Ioc a b := fun a b => by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← hm, ← hM, show (1 : ℕ) = 0 + 1 from rfl, hI, hI]
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le m) hmM]
    simp only [hr]
    ring
  have hsupp : ∀ k ∈ Finset.Ioc m M, r k ≠ 0 → k ≤ j := by
    intro k hk hrk
    rw [Finset.mem_Ioc] at hk
    have hk1 : 1 ≤ k := by omega
    obtain ⟨c1, c2, c3⟩ := jt_props hn hsol hsimp hk1 htT hk.2
    set τ := sys.jumpTime n ω k with hτ
    have hτ0 : t0 < τ := by
      by_contra h; push Not at h
      have := N_mono sys.toPrimitives n ω c1.1.le h (ht.1.trans htT.2) |>.trans_eq hm.symm
      omega
    have hτI : τ ∈ Ioc 0 D.T := ⟨c1.1, c1.2.trans htT.2⟩
    obtain ⟨s0, hs0, hc⟩ := left_const hsol hτI j
    set s := max s0 t0 with hs
    have hsI : s ∈ Ico s0 τ := ⟨le_max_left _ _, max_lt hs0.2 hτ0⟩
    obtain ⟨-, -, hqs, hℓs, -⟩ := hc s hsI
    have hst : s ∈ Icc t0 t1 := ⟨le_max_right _ _, (hsI.2.le.trans c1.2).trans ht.2⟩
    have hsT : s ∈ Icc 0 D.T := ⟨ht0.trans hst.1, hst.2.trans ht1⟩
    obtain ⟨hbl, hbq⟩ := hb s hst
    have hdl := ell_dvd hsol hdvd hsT
    rw [hℓs] at hbl hdl
    rw [hqs] at hbq
    by_cases hmis : Primitives.qLeft (sys.q n ω) τ (Function.leftLim (sys.ℓ n ω) τ + D.Δ) = 1
    · have h1 : k * D.Δ ≤ sys.ℓ n ω τ := mis_ell hn hsol hsimp hα hinit k hk1 (hk.2.trans hMT) hmis
      have h2 := (hb τ ⟨hτ0.le, c1.2.trans ht.2⟩).1
      have h3 : k ≤ k * D.Δ := Nat.le_mul_of_pos_right k D.one_le_Δ
      omega
    · exact absurd (route_zero_above D.Δ (sys.U k ω) _ hbl hdl hdj hbq hmis hi) hrk
  have hsum : ∑ k ∈ Finset.Ioc m M, r k ≤ j := by
    calc ∑ k ∈ Finset.Ioc m M, r k ≤ ∑ k ∈ Finset.Ioc m M, (if k ≤ j then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro k hk
          by_cases hkj : k ≤ j
          · rw [if_pos hkj]; exact route_le_one _ _ _ _ _
          · rw [if_neg hkj]
            by_contra h; push Not at h
            exact hkj (hsupp k hk (ne_of_gt (lt_of_le_of_ne (route_nonneg _ _ _ _ _)
              (Ne.symm (by intro h'; rw [h'] at h; exact lt_irrefl _ h)))))
      _ = ((Finset.Ioc m M).filter (fun k => k ≤ j)).card := by
          rw [Finset.sum_boole]
      _ ≤ (Finset.Icc 1 j).card := by
          exact_mod_cast Finset.card_le_card (fun k hk => by
            rw [Finset.mem_filter, Finset.mem_Ioc] at hk
            rw [Finset.mem_Icc]; omega)
      _ = j := by simp
  have hnn : 0 ≤ ∑ k ∈ Finset.Ioc m M, r k :=
    Finset.sum_nonneg (fun k _ => route_nonneg _ _ _ _ _)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hsplit]
  refine ⟨by positivity, ?_⟩
  calc (1 / (n : ℝ)) * ∑ k ∈ Finset.Ioc m M, r k ≤ (1 / (n : ℝ)) * j :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (j : ℝ) / n := by ring

/-- The departure clock `∫₀ᵗ µ i [q(s, i) − q(s, i+1)] ds` lies in `[0, µ i T]`. -/
lemma clock_mem (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 D.T) :
    (∫ s in (0 : ℝ)..t, D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1))) ∈
      Icc 0 (D.mu * i * D.T) := by
  have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
  have hb : ∀ s ∈ Icc 0 D.T, 0 ≤ D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ∧
      D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ≤ D.mu * i := by
    intro s hs
    have hQ := hsol.2.2.1 s hs
    have h1 := hQ.2.2 i
    have h2 := (hQ.2.1 i).2
    have h3 := (hQ.2.1 (i + 1)).1
    constructor
    · exact mul_nonneg hmi (by linarith)
    · calc D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ≤ D.mu * i * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hmi
        _ = D.mu * i := mul_one _
  constructor
  · exact intervalIntegral.integral_nonneg ht.1 (fun s hs => (hb s ⟨hs.1, hs.2.trans ht.2⟩).1)
  · have hint : IntervalIntegrable (fun s => D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)))
        volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      have h1 := (q_int hsol i).mono_set (Icc_subset_Icc le_rfl ht.2)
      have h2 := (q_int hsol (i + 1)).mono_set (Icc_subset_Icc le_rfl ht.2)
      exact (h1.sub h2).const_mul _
    have := intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const
      (fun s hs => (hb s ⟨hs.1, hs.2.trans ht.2⟩).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    calc _ ≤ t * (D.mu * i) := this
      _ ≤ D.T * (D.mu * i) := mul_le_mul_of_nonneg_right ht.2 hmi
      _ = D.mu * i * D.T := by ring

/-- Abel summation: `∑_{i<N} (a+i)(zᵢ − zᵢ₊₁) = ∑_{i<N} zᵢ + (a−1) z₀ − (a+N−1) z_N`. -/
lemma abel_id (z : ℕ → ℝ) (a : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (a + i) * (z i - z (i + 1)) =
      ∑ i ∈ Finset.range N, z i + (a - 1) * z 0 - (a + N - 1) * z N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast; ring

/-- (12c)-type control of the departures: `|𝒟ₙ(t, i) − ∫₀ᵗ µ i [qₙ(s,i) − qₙ(s,i+1)] ds| ≤ ε`. -/
lemma dep_close (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {i : ℕ} (hi : 1 ≤ i)
    {ε : ℝ} (h : ∀ x ∈ Icc 0 (D.mu * i * D.T),
      (n : ℝ) ^ (0 : ℝ) * |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * x) ω : ℝ) - x| ≤ ε)
    {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    |sys.dep n ω t i - ∫ s in (0 : ℝ)..t, D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1))| ≤ ε := by
  have := h _ (clock_mem hsol i ht)
  rw [Real.rpow_zero, one_mul] at this
  unfold System.dep Primitives.departureProc
  rw [if_neg (by omega)]
  exact this

end UnknownLoads.Refined.P9


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Interval

namespace UnknownLoads.Refined.P5

open UnknownLoads.Refined UnknownLoads.Refined.Ev UnknownLoads.Refined.P9

lemma tele (y : ℕ → ℝ) (hy : Monotone y) (u : ℝ) (M : ℕ) :
    ∑ i ∈ Finset.Icc 1 M, (if u ∈ Ico (y (i - 1)) (y i) then (1 : ℝ) else 0) =
      (if u < y M then 1 else 0) - (if u < y 0 then 1 else 0) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel, mem_Ico]
    have h := hy (Nat.le_succ M)
    by_cases h1 : u < y M
    · have h2 : u < y (M + 1) := lt_of_lt_of_le h1 h
      simp [h1, h2, not_le.mpr h1]
    · by_cases h2 : u < y (M + 1)
      · simp [h1, h2, not_lt.mp h1]; ring
      · simp [h1, h2]

lemma occ_anti {q : ℕ → ℝ} (hq : q ∈ OccupancySpace) : Antitone q :=
  antitone_nat_of_succ_le hq.2.2

lemma occ_eq_one {q : ℕ → ℝ} (hq : q ∈ OccupancySpace) {a b : ℕ} (hab : a ≤ b) (hb : q b = 1) :
    q a = 1 :=
  le_antisymm (hq.2.1 a).2 (hb ▸ occ_anti hq hab)

lemma occ_eq_zero {q : ℕ → ℝ} (hq : q ∈ OccupancySpace) {a b : ℕ} (hab : a ≤ b) (ha : q a = 0) :
    q b = 0 :=
  le_antisymm (ha ▸ occ_anti hq hab) (hq.2.1 b).1

/-- At most one column receives an arriving task: `∑_{i ≤ M} r_{ij} ≤ 1` for every `M`. -/
lemma route_sum_le_aux (Δ : ℕ) (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) (q : ℕ → ℝ)
    (hq : q ∈ OccupancySpace) (ℓ M : ℕ) (hℓM : ℓ + Δ ≤ M) :
    ∑ i ∈ Finset.Icc 1 M, route Δ u q ℓ i ≤ 1 := by
  have hq0 : q 0 = 1 := hq.1
  have hℓh : ℓ ≤ ℓ + Δ := Nat.le_add_right ℓ Δ
  suffices H : ∃ y : ℕ → ℝ, Monotone y ∧ y 0 = 0 ∧
      ∀ i ∈ Finset.Icc 1 M, route Δ u q ℓ i = if u ∈ Ico (y (i - 1)) (y i) then 1 else 0 by
    obtain ⟨y, hy, hy0, hr⟩ := H
    rw [Finset.sum_congr rfl hr, tele y hy u M, hy0]
    split_ifs <;> norm_num
  by_cases hA : q ℓ < 1
  · have hd : 0 < 1 - q ℓ := by linarith
    refine ⟨fun i => (1 - q (min i ℓ)) / (1 - q ℓ), ?_, ?_, ?_⟩
    · intro a b hab
      apply div_le_div_of_nonneg_right _ hd.le
      have := occ_anti hq (min_le_min_right ℓ hab)
      linarith
    · simp [hq0]
    · intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hqh : ¬ q (ℓ + Δ) = 1 := fun e => by
        have := occ_eq_one hq hℓh e; linarith
      unfold route intJ
      by_cases c1 : i - 1 < ℓ
      · have e1 : min (i - 1) ℓ = i - 1 := min_eq_left c1.le
        have e2 : min i ℓ = i := min_eq_left (by omega)
        simp [c1, hA, e1, e2]
      · have e1 : min (i - 1) ℓ = ℓ := min_eq_right (by omega)
        have e2 : min i ℓ = ℓ := min_eq_right (by omega)
        simp [c1, hA.ne, hqh, e1, e2]
  · have hℓ1 : q ℓ = 1 := le_antisymm (hq.2.1 ℓ).2 (not_lt.mp hA)
    by_cases hB : q (ℓ + Δ) < 1
    · have hd : 0 < 1 - q (ℓ + Δ) := by linarith
      refine ⟨fun i => (1 - q (min i (ℓ + Δ))) / (1 - q (ℓ + Δ)), ?_, ?_, ?_⟩
      · intro a b hab
        apply div_le_div_of_nonneg_right _ hd.le
        have := occ_anti hq (min_le_min_right (ℓ + Δ) hab)
        linarith
      · simp [hq0]
      · intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        unfold route intJ
        by_cases c1 : i - 1 < ℓ
        · have e1 : min (i - 1) (ℓ + Δ) = i - 1 := min_eq_left (by omega)
          have e2 : min i (ℓ + Δ) = i := min_eq_left (by omega)
          have q1 : q (i - 1) = 1 := occ_eq_one hq (by omega) hℓ1
          have q2 : q i = 1 := occ_eq_one hq (by omega) hℓ1
          simp [c1, hA, e1, e2, q1, q2]
        · by_cases c2 : i - 1 < ℓ + Δ
          · have e1 : min (i - 1) (ℓ + Δ) = i - 1 := min_eq_left (by omega)
            have e2 : min i (ℓ + Δ) = i := min_eq_left (by omega)
            simp [c1, c2, hℓ1, hB, e1, e2]
          · have e1 : min (i - 1) (ℓ + Δ) = (ℓ + Δ) := min_eq_right (by omega)
            have e2 : min i (ℓ + Δ) = (ℓ + Δ) := min_eq_right (by omega)
            simp [c1, c2, hB.ne, e1, e2]
    · have hh1 : q (ℓ + Δ) = 1 := le_antisymm (hq.2.1 (ℓ + Δ)).2 (not_lt.mp hB)
      refine ⟨fun i => 1 - q i, ?_, ?_, ?_⟩
      · intro a b hab
        have := occ_anti hq hab
        simp only; linarith
      · simp [hq0]
      · intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        unfold route intJ intI
        by_cases c1 : i - 1 < ℓ
        · have q1 : q (i - 1) = 1 := occ_eq_one hq (by omega) hℓ1
          have q2 : q i = 1 := occ_eq_one hq (by omega) hℓ1
          simp [c1, hA, q1, q2]
        · by_cases c2 : i - 1 < ℓ + Δ
          · have q1 : q (i - 1) = 1 := occ_eq_one hq (by omega) hh1
            have q2 : q i = 1 := occ_eq_one hq (by omega) hh1
            simp [c1, c2, hℓ1, hB, q1, q2]
          · simp [c1, c2, hh1]

lemma route_sum_le (Δ : ℕ) (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) (q : ℕ → ℝ)
    (hq : q ∈ OccupancySpace) (ℓ M : ℕ) :
    ∑ i ∈ Finset.Icc 1 M, route Δ u q ℓ i ≤ 1 := by
  refine le_trans ?_ (route_sum_le_aux Δ u hu q hq ℓ (max M (ℓ + Δ)) (le_max_right _ _))
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (le_max_left _ _)) (fun i _ _ => route_nonneg _ _ _ _ _)

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

lemma qInit_sum (hQ : sys.qInit n ω ∈ OccupancySpace) (hB : sys.qInit n ω (sys.B + 1) = 0)
    (K : ℕ) : ∑ i ∈ Finset.Icc 1 K, sys.qInit n ω i ≤ sys.B := by
  calc ∑ i ∈ Finset.Icc 1 K, sys.qInit n ω i
      ≤ ∑ i ∈ Finset.Icc 1 K, (if i ≤ sys.B then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        split_ifs with h
        · exact (hQ.2.1 i).2
        · rw [occ_eq_zero hQ (by omega) hB]
    _ = ((Finset.Icc 1 K).filter (fun i => i ≤ sys.B)).card := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]
    _ ≤ (Finset.Icc 1 sys.B).card := by
        exact_mod_cast Finset.card_le_card (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega)
    _ = sys.B := by simp

/-- The mass bound `∑_{i ≤ K} qₙ(t, i) ≤ B + 𝒩^λ_n(t)/n`. -/
lemma mass_bound (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω)
    (hQ : sys.qInit n ω ∈ OccupancySpace) (hB : sys.qInit n ω (sys.B + 1) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 D.T) (K : ℕ) :
    ∑ i ∈ Finset.Icc 1 K, sys.q n ω t i ≤ sys.B + (1 / (n : ℝ)) * sys.arrivals n ω t := by
  have hdep : ∀ i, 0 ≤ sys.dep n ω t i := fun i => by
    rw [dep_eq]; positivity
  have h1 : ∑ i ∈ Finset.Icc 1 K, sys.q n ω t i ≤
      ∑ i ∈ Finset.Icc 1 K, (sys.qInit n ω i + sys.arr n ω t i) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := hsol.2.2.2.1 t ht i
    have h2 := hdep i
    simp only [System.arr, System.dep] at h2 ⊢
    linarith
  have h2 : ∑ i ∈ Finset.Icc 1 K, sys.arr n ω t i ≤ (1 / (n : ℝ)) * sys.arrivals n ω t := by
    have e : ∀ i ∈ Finset.Icc 1 K, sys.arr n ω t i = (1 / (n : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (sys.arrivals n ω t), route D.Δ (sys.U j ω)
          (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω j))
          (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω j)) i := by
      intro i hi
      have : i ≠ 0 := by have := (Finset.mem_Icc.1 hi).1; omega
      simp [System.arr, Primitives.arrivalProc, this]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc _ ≤ ∑ j ∈ Finset.Icc 1 (sys.arrivals n ω t), (1 : ℝ) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj1 := (Finset.mem_Icc.1 hj)
          obtain ⟨c1, -, -⟩ := jt_props hn hsol hsimp hj1.1 ht hj1.2
          exact route_sum_le _ _ (sys.U_mem j ω) _
            (qLeft_mem hsol ⟨c1.1, c1.2.trans ht.2⟩) _ _
      _ = sys.arrivals n ω t := by simp
  have h3 := qInit_sum hQ hB K
  rw [Finset.sum_add_distrib] at h1
  linarith

/-- The mass bound passes to left limits. -/
lemma mass_left (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {τ : ℝ}
    (hτ : τ ∈ Ioc 0 D.T) (K : ℕ) (c : ℝ)
    (hm : ∀ s ∈ Icc 0 D.T, ∑ i ∈ Finset.Icc 1 K, sys.q n ω s i ≤ c) :
    ∑ i ∈ Finset.Icc 1 K, Primitives.qLeft (sys.q n ω) τ i ≤ c := by
  have ht : ∀ i, Tendsto (fun s => sys.q n ω s i) (𝓝[<] τ)
      (𝓝 (Primitives.qLeft (sys.q n ω) τ i)) := by
    intro i
    obtain ⟨L, hL⟩ := (hsol.1 i).2 τ hτ
    have : Primitives.qLeft (sys.q n ω) τ i = L := leftLim_eq_of_tendsto hL
    rw [this]; exact hL
  have hsum := tendsto_finsetSum (Finset.Icc 1 K) (fun i _ => ht i)
  refine le_of_tendsto hsum ?_
  filter_upwards [Ioo_mem_nhdsLT hτ.1] with s hs
  exact hm s ⟨hs.1.le, hs.2.le.trans hτ.2⟩

section inv

variable (hn2 : 2 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
  (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
  (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k)
  (hQ : sys.qInit n ω ∈ OccupancySpace) (hB : sys.qInit n ω (sys.B + 1) = 0)
  {R : ℝ} (hR : (1 / (n : ℝ)) * sys.arrivals n ω D.T ≤ R) {L G0 : ℕ}
  (hL : 2 * ((sys.B : ℝ) + R) ≤ L) (hG0 : L + D.Δ ≤ G0)

include hn2 hsol hsimp hα hinit hQ hB hR hL hG0 in
lemma inv_step {τ : ℝ} (hτ : τ ∈ Ioc 0 D.T)
    (harr : ∀ s ∈ Ico 0 τ, sys.arrivals n ω s < sys.arrivals n ω τ)
    (hℓl : Function.leftLim (sys.ℓ n ω) τ ≤ L)
    (hql : ∀ c, G0 + min (sys.arrivals n ω τ - 1) L < c →
      Primitives.qLeft (sys.q n ω) τ c = 0) :
    sys.ℓ n ω τ ≤ L ∧ ∀ c, G0 + min (sys.arrivals n ω τ) L < c → sys.q n ω τ c = 0 := by
  have hn : 1 ≤ n := by omega
  obtain ⟨hk1, hjt, -, hqτ, hℓτ⟩ := arrival_jump hn hsol hsimp hτ harr
  set k := sys.arrivals n ω τ with hk
  set ℓm := Function.leftLim (sys.ℓ n ω) τ with hℓm
  set qL := Primitives.qLeft (sys.q n ω) τ with hqLdef
  have hqL : qL ∈ OccupancySpace := qLeft_mem hsol hτ
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hα1 : α n < 1 := by
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have hkT : k ≤ sys.arrivals n ω D.T := N_mono sys.toPrimitives n ω hτ.1.le hτ.2 le_rfl
  have hmassL : ∀ K, ∑ i ∈ Finset.Icc 1 K, qL i ≤ sys.B + R := by
    intro K
    refine mass_left hsol hτ K _ (fun s hs => (mass_bound hn hsol hsimp hQ hB hs K).trans ?_)
    have : (sys.arrivals n ω s : ℝ) ≤ sys.arrivals n ω D.T := by
      exact_mod_cast N_mono sys.toPrimitives n ω hs.1 hs.2 le_rfl
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    linarith
  have hℓ : sys.ℓ n ω τ ≤ L := by
    by_cases hinc : qL ℓm = 1 ∧ (n : ℝ) * qL (ℓm + D.Δ) ≥ (n : ℝ) - 1
    · have hdec : ¬ qL ℓm ≤ α n := by rw [hinc.1]; linarith
      rw [if_pos hinc, if_neg hdec] at hℓτ
      have hlow : ((ℓm + D.Δ : ℕ) : ℝ) * qL (ℓm + D.Δ) ≤ ∑ i ∈ Finset.Icc 1 (ℓm + D.Δ), qL i := by
        calc ((ℓm + D.Δ : ℕ) : ℝ) * qL (ℓm + D.Δ)
            = ∑ i ∈ Finset.Icc 1 (ℓm + D.Δ), qL (ℓm + D.Δ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
          _ ≤ _ := Finset.sum_le_sum (fun i hi => occ_anti hqL (Finset.mem_Icc.1 hi).2)
      have h1 := hmassL (ℓm + D.Δ)
      have hq' : 1 / 2 ≤ qL (ℓm + D.Δ) := by
        have h2 : (n : ℝ) - 1 ≤ (n : ℝ) * qL (ℓm + D.Δ) := hinc.2
        by_contra hc; push Not at hc
        nlinarith
      have hpos : (0 : ℝ) ≤ ((ℓm + D.Δ : ℕ) : ℝ) := Nat.cast_nonneg _
      have h3 : ((ℓm + D.Δ : ℕ) : ℝ) ≤ L := by nlinarith
      have h4 : (sys.ℓ n ω τ : ℝ) = ((ℓm + D.Δ : ℕ) : ℝ) := by rw [hℓτ]; push_cast; ring
      exact_mod_cast h4 ▸ h3
    · rw [if_neg hinc] at hℓτ
      have hΔ : (0 : ℝ) ≤ D.Δ := Nat.cast_nonneg _
      have : (sys.ℓ n ω τ : ℝ) ≤ ℓm := by
        split_ifs at hℓτ <;> nlinarith
      have : (sys.ℓ n ω τ : ℝ) ≤ L := this.trans (by exact_mod_cast hℓl)
      exact_mod_cast this
  refine ⟨hℓ, fun c hc => ?_⟩
  have hc0 : c ≠ 0 := by omega
  rw [hqτ c hc0]
  have hqLc : qL c = 0 := hql c (by omega)
  rw [hqLc, zero_add]
  suffices hr : route D.Δ (sys.U k ω) qL ℓm c = 0 by rw [hr]; ring
  unfold route
  have c1 : ¬ (c - 1 < ℓm) := by omega
  have c2 : ¬ (c - 1 < ℓm + D.Δ) := by omega
  rw [if_neg c1, if_neg c2]
  split_ifs with h3
  · exfalso
    have hmis := mis_ell hn hsol hsimp hα hinit k hk1 hkT (by rw [hjt]; exact h3.1)
    rw [hjt] at hmis
    have hkL : k ≤ L := by
      have := Nat.le_mul_of_pos_right k D.one_le_Δ
      omega
    have hq1 : qL (c - 1) = 0 := hql (c - 1) (by omega)
    have h4 := h3.2
    unfold intI at h4
    rw [hq1, hqLc] at h4
    simp at h4
  · rfl

include hn2 hsol hsimp hα hinit hQ hB hR hL hG0 in
lemma inv_all :
    ∀ (d : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ D.T →
      sys.arrivals n ω t - sys.arrivals n ω s ≤ d →
      (sys.ℓ n ω s ≤ L ∧ ∀ c, G0 + min (sys.arrivals n ω s) L < c → sys.q n ω s c = 0) →
      (sys.ℓ n ω t ≤ L ∧ ∀ c, G0 + min (sys.arrivals n ω t) L < c → sys.q n ω t c = 0) := by
  have noarr : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ D.T →
      sys.arrivals n ω s = sys.arrivals n ω t →
      (sys.ℓ n ω s ≤ L ∧ ∀ c, G0 + min (sys.arrivals n ω s) L < c → sys.q n ω s c = 0) →
      (sys.ℓ n ω t ≤ L ∧ ∀ c, G0 + min (sys.arrivals n ω t) L < c → sys.q n ω t c = 0) := by
    intro s t hs hst ht heq hI
    obtain ⟨hℓ, hq⟩ := no_arrival hsol hs hst ht heq
    refine ⟨hℓ ▸ hI.1, fun c hc => ?_⟩
    rw [← heq] at hc
    have h1 := hq c
    rw [hI.2 c hc] at h1
    exact le_antisymm h1 ((hsol.2.2.1 t ⟨hs.trans hst, ht⟩).2.1 c).1
  intro d
  induction d with
  | zero =>
    intro s t hs hst ht hd hI
    have hmono := N_mono sys.toPrimitives n ω hs hst ht
    exact noarr hs hst ht (by omega) hI
  | succ d ih =>
    intro s t hs hst ht hd hI
    by_cases heq : sys.arrivals n ω s = sys.arrivals n ω t
    · exact noarr hs hst ht heq hI
    · have hmono := N_mono sys.toPrimitives n ω hs hst ht
      have hlt : sys.arrivals n ω s < sys.arrivals n ω t := lt_of_le_of_ne hmono heq
      obtain ⟨τ, hτ, hNτ, harr, hconst⟩ := next_arrival hs hst ht hlt
      have hτT : τ ∈ Ioc 0 D.T := ⟨hs.trans_lt hτ.1, hτ.2.trans ht⟩
      have hn : 1 ≤ n := by omega
      obtain ⟨-, -, ⟨s1, hs1, hs1c⟩, -, -⟩ := arrival_jump hn hsol hsimp hτT harr
      have hkτ : sys.arrivals n ω τ - 1 = sys.arrivals n ω s := by
        have h1 := hs1c (max s1 s) ⟨le_max_left _ _, max_lt hs1.2 hτ.1⟩
        have h2 := hconst (max s1 s) ⟨le_max_right _ _, max_lt hs1.2 hτ.1⟩
        omega
      have hleft : ∀ c, ∃ s' ∈ Ico s τ, sys.q n ω s' c = Primitives.qLeft (sys.q n ω) τ c ∧
          sys.ℓ n ω s' = Function.leftLim (sys.ℓ n ω) τ := by
        intro c
        obtain ⟨s0, hs0, h0⟩ := left_const hsol hτT c
        refine ⟨max s0 s, ⟨le_max_right _ _, max_lt hs0.2 hτ.1⟩, ?_⟩
        obtain ⟨-, -, a, b, -⟩ := h0 (max s0 s) ⟨le_max_left _ _, max_lt hs0.2 hτ.1⟩
        exact ⟨a, b⟩
      have hIs' : ∀ s' ∈ Ico s τ, sys.ℓ n ω s' ≤ L ∧
          ∀ c, G0 + min (sys.arrivals n ω s) L < c → sys.q n ω s' c = 0 := by
        intro s' hs'
        have := noarr hs hs'.1 (hs'.2.le.trans hτT.2) (hconst s' hs').symm hI
        rw [hconst s' hs'] at this
        exact this
      have hℓl : Function.leftLim (sys.ℓ n ω) τ ≤ L := by
        obtain ⟨s', hs', -, h2⟩ := hleft 0
        rw [← h2]; exact (hIs' s' hs').1
      have hql : ∀ c, G0 + min (sys.arrivals n ω τ - 1) L < c →
          Primitives.qLeft (sys.q n ω) τ c = 0 := by
        intro c hc
        obtain ⟨s', hs', h1, -⟩ := hleft c
        rw [← h1]; rw [hkτ] at hc; exact (hIs' s' hs').2 c hc
      have hIτ := inv_step hn2 hsol hsimp hα hinit hQ hB hR hL hG0 hτT harr hℓl hql
      have hmono2 := N_mono sys.toPrimitives n ω (hs.trans hτ.1.le) hτ.2 ht
      exact ih (hs.trans hτ.1.le) hτ.2 ht (by omega) hIτ

end inv

theorem lemma5_path (hn2 : 2 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k)
    (hQ : sys.qInit n ω ∈ OccupancySpace) (hB : sys.qInit n ω (sys.B + 1) = 0)
    (hℓ0 : sys.ℓInit n ω ≤ sys.B)
    {R : ℝ} (hR : (1 / (n : ℝ)) * sys.arrivals n ω D.T ≤ R) {L : ℕ}
    (hL : 2 * ((sys.B : ℝ) + R) ≤ L) (hLB : sys.B ≤ L) :
    ∀ t ∈ Icc 0 D.T, sys.q n ω t (max sys.B (L + D.Δ) + L + 1) = 0 ∧
      sys.ℓ n ω t ≤ max sys.B (L + D.Δ) + L := by
  intro t ht
  set G0 := max sys.B (L + D.Δ) with hG0
  have h0 : (0 : ℝ) ∈ Icc 0 D.T := ⟨le_rfl, D.T_pos.le⟩
  have ha0 : sys.arrivals n ω 0 = 0 := by
    simp [Primitives.arrivals, LoadData.cumRate, (sys.N 0).zero]
  have hI0 : sys.ℓ n ω 0 ≤ L ∧ ∀ c, G0 + min (sys.arrivals n ω 0) L < c → sys.q n ω 0 c = 0 := by
    constructor
    · have := hsol.2.2.2.2 0 h0
      rw [ha0] at this
      simp at this
      have : sys.ℓ n ω 0 = sys.ℓInit n ω := by exact_mod_cast this
      omega
    · intro c hc
      rw [ha0] at hc
      have e := hsol.2.2.2.1 0 h0 c
      have ha : sys.arrivalProc n ω (sys.q n ω) (sys.ℓ n ω) 0 c = 0 := by
        unfold Primitives.arrivalProc
        split_ifs
        · rfl
        · simp [Primitives.arrivals, LoadData.cumRate, (sys.N 0).zero]
      have hd : sys.departureProc n ω (sys.q n ω) 0 c = 0 := by
        unfold Primitives.departureProc
        split_ifs
        · rfl
        · simp [(sys.N c).zero]
      rw [e, ha, hd, occ_eq_zero hQ (by omega) hB]; ring
  obtain ⟨h1, h2⟩ := inv_all hn2 hsol hsimp hα hinit hQ hB hR hL (le_max_right _ _)
    (sys.arrivals n ω t) le_rfl ht.1 ht.2 (by omega) hI0
  exact ⟨h2 _ (by omega), by omega⟩

end UnknownLoads.Refined.P5


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Interval

namespace UnknownLoads.Refined.SE

open UnknownLoads.Refined UnknownLoads.Refined.Ev

/-- A nondecreasing, right-continuous `ℕ`-valued step function on `[0, T]` started at `0`. -/
structure StepFn (f : ℝ → ℕ) (T : ℝ) : Prop where
  zero : f 0 = 0
  mono : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → f s ≤ f t
  right : ∀ τ, 0 ≤ τ → τ < T → ∃ δ > 0, ∀ r ∈ Ico τ (τ + δ), r ≤ T → f r = f τ

/-- The epoch at which `f` reaches level `k`. -/
noncomputable def crossT (f : ℝ → ℕ) (T : ℝ) (k : ℕ) : ℝ := sInf {t | t ∈ Icc 0 T ∧ k ≤ f t}

lemma cross_spec {f : ℝ → ℕ} {T : ℝ} (hf : StepFn f T) {k : ℕ} (hk : 1 ≤ k)
    (hkT : k ≤ f T) (hT : 0 ≤ T) :
    crossT f T k ∈ Ioc 0 T ∧ ∀ t ∈ Icc 0 T, (k ≤ f t ↔ crossT f T k ≤ t) := by
  set S := {t | t ∈ Icc 0 T ∧ k ≤ f t} with hS
  have hTS : T ∈ S := ⟨⟨hT, le_rfl⟩, hkT⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set e := crossT f T k with he
  have heS : e = sInf S := rfl
  have heT : e ≤ T := csInf_le hbdd hTS
  have he0 : 0 ≤ e := le_csInf ⟨T, hTS⟩ (fun t ht => ht.1.1)
  have hfe : k ≤ f e := by
    rcases lt_or_eq_of_le heT with hlt | heq
    · obtain ⟨δ, hδ, hc⟩ := hf.right e he0 hlt
      have hδ' : e < e + min δ (T - e) := by
        have := lt_min hδ (sub_pos.mpr hlt); linarith
      obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt ⟨T, hTS⟩ hδ'
      have hre : e ≤ r := csInf_le hbdd hrS
      rw [← hc r ⟨hre, lt_of_lt_of_le hr (by linarith [min_le_left δ (T - e)])⟩ hrS.1.2]
      exact hrS.2
    · rw [heq]; exact hkT
  have hiff : ∀ t ∈ Icc 0 T, (k ≤ f t ↔ e ≤ t) := by
    intro t ht
    constructor
    · intro h; exact csInf_le hbdd ⟨ht, h⟩
    · intro h; exact hfe.trans (hf.mono e t he0 h ht.2)
  refine ⟨⟨?_, heT⟩, hiff⟩
  rcases lt_or_eq_of_le he0 with h | h
  · exact h
  · exfalso
    rw [← h, hf.zero] at hfe
    omega

lemma count_eq_sum {f : ℝ → ℕ} {T : ℝ} (hf : StepFn f T) (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    (f t : ℝ) = ∑ k ∈ Finset.Icc 1 (f T), (if crossT f T k ≤ t then (1 : ℝ) else 0) := by
  have hft : f t ≤ f T := hf.mono t T ht.1 ht.2 le_rfl
  have e1 : ∀ k ∈ Finset.Icc 1 (f T), (if crossT f T k ≤ t then (1 : ℝ) else 0) =
      if k ≤ f t then 1 else 0 := by
    intro k hk
    have hk' := Finset.mem_Icc.1 hk
    have hc := (cross_spec hf hk'.1 hk'.2 hT).2 t ht
    by_cases h : k ≤ f t
    · rw [if_pos (hc.1 h), if_pos h]
    · rw [if_neg (fun h' => h (hc.2 h')), if_neg h]
  rw [Finset.sum_congr rfl e1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_one]
  congr 1
  have : (Finset.Icc 1 (f T)).filter (fun k => k ≤ f t) = Finset.Icc 1 (f t) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [this, Nat.card_Icc]; omega

/-- The jump at level `f t` happens at `t`. -/
lemma cross_at_jump {f : ℝ → ℕ} {T : ℝ} (hf : StepFn f T) (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Ioc 0 T) (hlt : ∀ s ∈ Ico 0 t, f s < f t) (h1 : 1 ≤ f t) :
    crossT f T (f t) = t := by
  have hs := cross_spec hf h1 (hf.mono t T ht.1.le ht.2 le_rfl) hT
  apply le_antisymm
  · exact (hs.2 t ⟨ht.1.le, ht.2⟩).1 le_rfl
  · by_contra hc
    push Not at hc
    have h2 := (hs.2 _ ⟨hs.1.1.le, hs.1.2⟩).2 le_rfl
    have := hlt _ ⟨hs.1.1.le, hc⟩
    omega

lemma int_ind {e t : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (if e ≤ s then (1 : ℝ) else 0) = max (t - e) 0 := by
  have h1 : (fun s => if e ≤ s then (1 : ℝ) else 0) = (Ici e).indicator (fun _ => (1 : ℝ)) := by
    ext s; simp [indicator, mem_Ici]
  rw [h1, intervalIntegral.integral_of_le ht, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
  have hsub1 : Ioc e t ⊆ Ici e ∩ Ioc 0 t := by
    intro s hs; exact ⟨hs.1.le, lt_of_le_of_lt he hs.1, hs.2⟩
  have hsub2 : Ici e ∩ Ioc 0 t ⊆ Icc e t := fun s hs => ⟨hs.1, hs.2.2⟩
  have hv : volume (Ici e ∩ Ioc 0 t) = ENNReal.ofReal (t - e) := by
    apply le_antisymm
    · exact (measure_mono hsub2).trans (by rw [Real.volume_Icc])
    · exact (by rw [Real.volume_Ioc] : ENNReal.ofReal (t - e) = volume (Ioc e t)) ▸
        measure_mono hsub1
  rw [measureReal_def, hv, ENNReal.toReal_ofReal']

/-- Piecewise-linear functions: at `σ`, with all kinks before `σ` collected. -/
lemma pl {ι : Type*} (S : Finset ι) (z : ι → ℤ) (e : ι → ℝ) (Z0 : ℤ) (F : ℝ → ℝ) {T : ℝ}
    (hF : ∀ t ∈ Icc 0 T, F t = Z0 * t + ∑ i ∈ S, (z i : ℝ) * max (t - e i) 0)
    {σ : ℝ} (hσ : σ ∈ Ioc 0 T) (hlt : ∀ s ∈ Ico 0 σ, F s < F σ) :
    (Z0 + ∑ i ∈ S.filter (fun i => e i < σ), z i) ≠ 0 ∧
      F σ = ((Z0 + ∑ i ∈ S.filter (fun i => e i < σ), z i : ℤ) : ℝ) * σ -
        ∑ i ∈ S.filter (fun i => e i < σ), (z i : ℝ) * e i := by
  set W : ℤ := Z0 + ∑ i ∈ S.filter (fun i => e i < σ), z i with hW
  -- value of `F` on `[m, σ]` where `m` is past all kinks before `σ`
  set A := insert 0 ((S.filter (fun i => e i < σ)).image e) with hA
  have hAne : A.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  set m := A.max' hAne with hm
  have hmσ : m < σ := by
    rw [hm, Finset.max'_lt_iff]
    intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · rw [h]; exact hσ.1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      exact (Finset.mem_filter.1 hi).2
  have hm0 : 0 ≤ m := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hval : ∀ t ∈ Icc m σ, F t = (W : ℝ) * t -
      ∑ i ∈ S.filter (fun i => e i < σ), (z i : ℝ) * e i := by
    intro t ht
    rw [hF t ⟨hm0.trans ht.1, ht.2.trans hσ.2⟩, ← Finset.sum_filter_add_sum_filter_not S
      (fun i => e i < σ)]
    have h1 : ∀ i ∈ S.filter (fun i => e i < σ), (z i : ℝ) * max (t - e i) 0 =
        (z i : ℝ) * t - (z i : ℝ) * e i := by
      intro i hi
      have hei : e i ≤ m := Finset.le_max' _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem e hi))
      rw [max_eq_left (by linarith [ht.1])]; ring
    have h2 : ∀ i ∈ S.filter (fun i => ¬ e i < σ), (z i : ℝ) * max (t - e i) 0 = 0 := by
      intro i hi
      have := (Finset.mem_filter.1 hi).2
      rw [max_eq_right (by linarith [ht.2])]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hW]
    push_cast; ring
  refine ⟨fun hW0 => ?_, hval σ ⟨hmσ.le, le_rfl⟩⟩
  set s := (m + σ) / 2 with hs
  have hs1 : s ∈ Icc m σ := ⟨by linarith, by linarith⟩
  have := hlt s ⟨by linarith, by linarith⟩
  rw [hval s hs1, hval σ ⟨hmσ.le, le_rfl⟩, hW0] at this
  simp at this

lemma sum_eq {f : ℝ → ℕ} {T : ℝ} (hf : StepFn f T) (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Icc 0 T) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (f t), g k =
      ∑ k ∈ Finset.Icc 1 (f T), g k * (if crossT f T k ≤ t then (1 : ℝ) else 0) := by
  have hft : f t ≤ f T := hf.mono t T ht.1 ht.2 le_rfl
  have e1 : ∀ k ∈ Finset.Icc 1 (f T), g k * (if crossT f T k ≤ t then (1 : ℝ) else 0) =
      if k ≤ f t then g k else 0 := by
    intro k hk
    have hk' := Finset.mem_Icc.1 hk
    have hc := (cross_spec hf hk'.1 hk'.2 hT).2 t ht
    by_cases h : k ≤ f t
    · rw [if_pos (hc.1 h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h (hc.2 h')), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
  congr 1
  ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega

/-- Left limit and jump of a step function. -/
lemma jump_eq {f : ℝ → ℕ} {T : ℝ} (hf : StepFn f T) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ s0 ∈ Ico 0 t, (∀ s ∈ Ico 0 t, f s ≤ f s0) ∧ (∀ s ∈ Ico s0 t, f s = f s0) ∧
      jumpAt (fun s => (f s : ℝ)) t = (f t : ℝ) - f s0 := by
  have hmono : ∀ s s', 0 ≤ s → s ≤ s' → s' < t → f s ≤ f s' := fun s s' hs hss' hs' =>
    hf.mono s s' hs hss' (hs'.le.trans ht.2)
  obtain ⟨s0, hs0, hc⟩ := evconst f ht.1 (f t) hmono
    (fun s hs hst => hf.mono s t hs hst.le ht.2)
  have hle : ∀ s ∈ Ico 0 t, f s ≤ f s0 := by
    intro s hs
    rcases le_total s s0 with h | h
    · exact hmono s s0 hs.1 h hs0.2
    · exact (hc s ⟨h, hs.2⟩).le
  refine ⟨s0, hs0, hle, hc, ?_⟩
  unfold jumpAt
  congr 1
  apply leftLim_eq_of_tendsto
  · exact tendsto_const_nhds.congr' (eventually_of_mem (Ico_mem_nhdsLT hs0.2)
      (fun s hs => by simp only [hc s hs]))

/-- The points of a counting path: `y j = inf {x ≥ 0 : j ≤ N(x)}`. -/
noncomputable def pt (cnt : ℝ → ℕ) (j : ℕ) : ℝ := sInf {x : ℝ | 0 ≤ x ∧ j ≤ cnt x}

lemma pt_spec {cnt : ℝ → ℕ} (h0 : cnt 0 = 0) (hmono : ∀ a b, 0 ≤ a → a ≤ b → cnt a ≤ cnt b)
    (hright : ∀ a, 0 ≤ a → ∃ δ > 0, ∀ r ∈ Ico a (a + δ), cnt r = cnt a)
    {j : ℕ} (hj : 1 ≤ j) {X : ℝ} (hX : 0 ≤ X) (hjX : j ≤ cnt X) :
    0 < pt cnt j ∧ pt cnt j ≤ X ∧ j ≤ cnt (pt cnt j) ∧ ∀ x ∈ Ico 0 (pt cnt j), cnt x < j := by
  set S := {x : ℝ | 0 ≤ x ∧ j ≤ cnt x} with hS
  have hXS : X ∈ S := ⟨hX, hjX⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  have hyX : pt cnt j ≤ X := csInf_le hbdd hXS
  have hy0 : 0 ≤ pt cnt j := le_csInf ⟨X, hXS⟩ (fun x hx => hx.1)
  have hjy : j ≤ cnt (pt cnt j) := by
    obtain ⟨δ, hδ, hc⟩ := hright _ hy0
    obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt ⟨X, hXS⟩ (show pt cnt j < pt cnt j + δ by linarith)
    have hre : pt cnt j ≤ r := csInf_le hbdd hrS
    rw [← hc r ⟨hre, hr⟩]; exact hrS.2
  have hbelow : ∀ x ∈ Ico 0 (pt cnt j), cnt x < j := by
    intro x hx
    by_contra h
    push Not at h
    have := csInf_le hbdd (show x ∈ S from ⟨hx.1, h⟩)
    exact absurd hx.2 (not_lt.2 this)
  refine ⟨?_, hyX, hjy, hbelow⟩
  rcases lt_or_eq_of_le hy0 with h | h
  · exact h
  · exfalso; rw [← h, h0] at hjy; omega

/-- Extracting a nontrivial rational relation. -/
lemma extract (v : ℕ × ℕ → ℝ) (V0 : Submodule ℚ ℝ) (s : Finset (ℕ × ℕ)) {p' : ℕ × ℕ}
    (hp' : p' ∉ s) (h : v p' ∈ V0 ⊔ Submodule.span ℚ (v '' (s : Set (ℕ × ℕ)))) :
    ∃ l : (ℕ × ℕ) →₀ ℚ, l ≠ 0 ∧ (∀ p ∈ l.support, p = p' ∨ p ∈ s) ∧
      (∑ p ∈ l.support, (l p : ℝ) * v p) ∈ V0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
  obtain ⟨m, hm, hmb⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).1 hb
  have hmp : m p' = 0 := by
    by_contra hne
    exact hp' (by exact_mod_cast hm (Finsupp.mem_support_iff.2 hne))
  refine ⟨Finsupp.single p' 1 - m, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun f => f p') h0
    simp [hmp] at this
  · intro p hp
    by_cases hpp : p = p'
    · exact Or.inl hpp
    · right
      have hp2 : m p ≠ 0 := by
        intro hz
        apply Finsupp.mem_support_iff.1 hp
        simp [Finsupp.single_apply, Ne.symm hpp, hz]
      exact_mod_cast hm (Finsupp.mem_support_iff.2 hp2)
  · have hlc : ∀ l : (ℕ × ℕ) →₀ ℚ, (∑ p ∈ l.support, (l p : ℝ) * v p) =
        Finsupp.linearCombination ℚ v l := by
      intro l
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Rat.smul_def]
    rw [hlc, map_sub, hmb, Finsupp.linearCombination_single, one_smul]
    have : v p' - b = a := by rw [← hab]; ring
    rw [this]; exact ha

lemma cnt_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω P) (ω : Ω) (a : ℝ) (ha : 0 ≤ a) :
    ∃ δ > 0, ∀ r ∈ Ico a (a + δ), N.count r ω = N.count a ω := by
  have hev : ∀ᶠ x in 𝓝[≥] a, N.count x ω = N.count a ω := by
    have : Tendsto (fun s => N.count s ω) (𝓝[≥] a) (𝓝 (N.count a ω)) :=
      N.rightContinuous ω a ha
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
  refine ⟨u - a, sub_pos.mpr hu, fun r hr => hsub ⟨hr.1, by linarith [hr.2]⟩⟩

/-- A count composed with a Lipschitz nondecreasing clock jumps by at most one. -/
lemma comp_jump {cnt : ℝ → ℕ} (hmono_cnt : ∀ a b, 0 ≤ a → a ≤ b → cnt a ≤ cnt b)
    (h0 : cnt 0 = 0) (hG1 : ∀ x, 0 < x → ∃ y ∈ Ico 0 x, cnt x ≤ cnt y + 1)
    {g : ℝ → ℝ} {T L : ℝ} (hL : 0 ≤ L) (hg0 : ∀ s ∈ Icc 0 T, 0 ≤ g s)
    (hgl : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → g t - g s ≤ L * (t - s))
    {t s0 : ℝ} (ht : t ∈ Ioc 0 T) (hs0 : s0 ∈ Ico 0 t) :
    ∃ s ∈ Ico s0 t, cnt (g t) ≤ cnt (g s) + 1 := by
  rcases eq_or_lt_of_le (hg0 t ⟨ht.1.le, ht.2⟩) with hz | hpos
  · exact ⟨s0, ⟨le_rfl, hs0.2⟩, by rw [← hz, h0]; omega⟩
  obtain ⟨y, hy, hcy⟩ := hG1 _ hpos
  set ε := (g t - y) / (L + 1) with hε
  have hε0 : 0 < ε := div_pos (by linarith [hy.2]) (by linarith)
  set s := max s0 (t - ε / 2) with hs
  have hs1 : s0 ≤ s := le_max_left _ _
  have hs2 : s < t := max_lt hs0.2 (by linarith)
  have hs3 : t - s ≤ ε / 2 := by have := le_max_right s0 (t - ε / 2); linarith
  have h1 := hgl s t (hs0.1.trans hs1) hs2.le ht.2
  have h2 : L * (t - s) < g t - y := by
    have : L * (t - s) ≤ L * (ε / 2) := mul_le_mul_of_nonneg_left hs3 hL
    have h3 : L * (ε / 2) < (L + 1) * ε := by nlinarith
    have h4 : (L + 1) * ε = g t - y := by rw [hε]; field_simp
    linarith
  have hgy : y ≤ g s := by linarith
  exact ⟨s, ⟨hs1, hs2⟩, hcy.trans (Nat.add_le_add_right (hmono_cnt _ _ hy.1 hgy) 1)⟩

section sys

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

open UnknownLoads.Refined.P4 UnknownLoads.Refined.P9 UnknownLoads.Refined.P5

/-- The pathwise hypotheses at `ω` for the `n`-th system. -/
structure Good (sys : System D Ω P α) (n : ℕ) (ω : Ω) : Prop where
  one_le : 1 ≤ n
  sol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)
  occ : sys.qInit n ω ∈ OccupancySpace
  integ : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k
  qB : sys.qInit n ω (sys.B + 1) = 0
  ℓB : sys.ℓInit n ω ≤ sys.B

lemma stepA : StepFn (sys.arrivals n ω) D.T :=
  ⟨arr_zero, fun s t hs hst ht => N_mono sys.toPrimitives n ω hs hst ht,
    fun τ hτ hτT => N_right sys.toPrimitives n ω hτ hτT⟩

lemma stepD (hg : Good sys n ω) (c : ℕ) : StepFn (Dc sys n ω c) D.T :=
  ⟨by simp [Dc, (sys.N c).zero], fun s t hs hst ht => Dc_mono hg.sol c hs hst ht,
    fun τ hτ hτT => Dc_right hg.sol c hτ hτT⟩

lemma ndep_eq (hg : Good sys n ω) (c : ℕ) :
    (fun s => (n : ℝ) * sys.dep n ω s c) = fun s => (Dc sys n ω c s : ℝ) := by
  funext s
  rw [dep_eq]
  have : (n : ℝ) ≠ 0 := by have := hg.one_le; positivity
  field_simp

lemma C_nonneg : 0 ≤ D.C :=
  (D.lam_nonneg 0 ⟨le_rfl, D.T_pos.le⟩).trans (D.lam_le 0 ⟨le_rfl, D.T_pos.le⟩)

lemma A_jump_le
    (hG1 : ∀ x : ℝ, 0 < x → ∃ y ∈ Ico 0 x, (sys.N 0).count x ω ≤ (sys.N 0).count y ω + 1)
    {t : ℝ} (ht : t ∈ Ioc 0 D.T) : jumpAt (fun s => (sys.arrivals n ω s : ℝ)) t ≤ 1 := by
  obtain ⟨s0, hs0, -, hc, hj⟩ := jump_eq (stepA (sys := sys) (n := n) (ω := ω)) ht
  rw [hj]
  obtain ⟨s, hs, hle⟩ := comp_jump (cnt := fun x => (sys.N 0).count x ω)
    (fun a b ha hab => (sys.N 0).mono ω ha hab) ((sys.N 0).zero ω) hG1
    (g := fun s => (n : ℝ) * D.cumRate s) (T := D.T) (L := (n : ℝ) * D.C)
    (mul_nonneg n.cast_nonneg C_nonneg)
    (fun s hs => mul_nonneg n.cast_nonneg (cumRate_nonneg D hs.1 hs.2))
    (fun s t hs hst ht => by
      have := cumRate_lip D hs hst ht
      have h2 : (n : ℝ) * (D.cumRate t - D.cumRate s) ≤ (n : ℝ) * (D.C * (t - s)) :=
        mul_le_mul_of_nonneg_left this n.cast_nonneg
      linarith) ht hs0
  have e1 : sys.arrivals n ω s = sys.arrivals n ω s0 := hc s hs
  have e2 : sys.arrivals n ω t ≤ sys.arrivals n ω s + 1 := hle
  have : (sys.arrivals n ω t : ℝ) ≤ sys.arrivals n ω s0 + 1 := by
    rw [← e1]; exact_mod_cast e2
  linarith

lemma D_jump_le (hg : Good sys n ω) (c : ℕ)
    (hG1 : ∀ x : ℝ, 0 < x → ∃ y ∈ Ico 0 x, (sys.N c).count x ω ≤ (sys.N c).count y ω + 1)
    {t : ℝ} (ht : t ∈ Ioc 0 D.T) : jumpAt (fun s => (n : ℝ) * sys.dep n ω s c) t ≤ 1 := by
  rw [ndep_eq hg]
  obtain ⟨s0, hs0, -, hc, hj⟩ := jump_eq (stepD hg c) ht
  rw [hj]
  by_cases hc0 : c = 0
  · subst hc0; simp [Dc]
  have hmi : 0 ≤ D.mu * (c : ℝ) := mul_nonneg D.mu_pos.le c.cast_nonneg
  obtain ⟨s, hs, hle⟩ := comp_jump (cnt := fun x => (sys.N c).count x ω)
    (fun a b ha hab => (sys.N c).mono ω ha hab) ((sys.N c).zero ω) hG1
    (g := fun s => (n : ℝ) * clk sys n ω c s) (T := D.T) (L := (n : ℝ) * (D.mu * c))
    (mul_nonneg n.cast_nonneg hmi)
    (fun s hs => mul_nonneg n.cast_nonneg (clk_mem hg.sol c hs).1)
    (fun s t hs hst ht => by
      have := (clk_diff hg.sol c hs hst ht).2
      have h2 : (n : ℝ) * (clk sys n ω c t - clk sys n ω c s) ≤
          (n : ℝ) * (D.mu * c * (t - s)) := mul_le_mul_of_nonneg_left this n.cast_nonneg
      linarith) ht hs0
  have e1 : Dc sys n ω c s = Dc sys n ω c s0 := hc s hs
  have e2 : Dc sys n ω c t ≤ Dc sys n ω c s + 1 := by
    rw [Dc_eq c hc0, Dc_eq c hc0]; exact hle
  have : (Dc sys n ω c t : ℝ) ≤ Dc sys n ω c s0 + 1 := by
    rw [← e1]; exact_mod_cast e2
  linarith

/-- The arrival epochs, without the simple-events hypothesis. -/
lemma jt_basic {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ Icc 0 D.T)
    (hjt : j ≤ sys.arrivals n ω t) :
    sys.jumpTime n ω j ∈ Ioc 0 t ∧ ∀ r ∈ Ico 0 (sys.jumpTime n ω j), sys.arrivals n ω r < j := by
  set S := {r : ℝ | 0 ≤ r ∧ j ≤ sys.arrivals n ω r} with hS
  have htS : t ∈ S := ⟨ht.1, hjt⟩
  have hbdd : BddBelow S := ⟨0, fun r hr => hr.1⟩
  have hτdef : sys.jumpTime n ω j = sInf S := by
    unfold Primitives.jumpTime; rw [if_neg (by omega)]
  set τ := sys.jumpTime n ω j with hτ
  have hτt : τ ≤ t := hτdef ▸ csInf_le hbdd htS
  have hτ0 : 0 ≤ τ := hτdef ▸ le_csInf ⟨t, htS⟩ (fun r hr => hr.1)
  have hNτ : j ≤ sys.arrivals n ω τ := by
    rcases lt_or_eq_of_le (hτt.trans ht.2) with hτT | hτT
    · obtain ⟨δ, hδ, hδr⟩ := N_right sys.toPrimitives n ω hτ0 hτT
      have hδ' : sInf S < τ + min δ (D.T - τ) := by
        have := lt_min hδ (sub_pos.mpr hτT); rw [← hτdef]; linarith
      obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt ⟨t, htS⟩ hδ'
      have hrτ : τ ≤ r := hτdef ▸ csInf_le hbdd hrS
      have hr1 : r < τ + δ := lt_of_lt_of_le hr (by linarith [min_le_left δ (D.T - τ)])
      have hrt : r ≤ D.T := by linarith [min_le_right δ (D.T - τ)]
      rw [← hδr r ⟨hrτ, hr1⟩ hrt]
      exact hrS.2
    · have : τ = t := le_antisymm hτt (hτT ▸ ht.2)
      rw [this]; exact hjt
  have hbelow : ∀ r ∈ Ico 0 τ, sys.arrivals n ω r < j := by
    intro r hr
    by_contra h
    push Not at h
    have := hτdef ▸ csInf_le hbdd ⟨hr.1, h⟩
    linarith [hr.2]
  have hτpos : 0 < τ := by
    rcases lt_or_eq_of_le hτ0 with h | h
    · exact h
    · rw [← h, arr_zero] at hNτ; omega
  exact ⟨⟨hτpos, hτt⟩, hbelow⟩

lemma ell_le (hg : Good sys n ω) {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    sys.ℓ n ω t ≤ sys.B + D.Δ * sys.arrivals n ω t := by
  have e := hg.sol.2.2.2.2 t ht
  have hsum : ∑ k ∈ Finset.Icc 1 (sys.arrivals n ω t), (D.Δ : ℝ) *
      ((if Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
            (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) = 1 ∧
          (n : ℝ) * Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
              (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k) + D.Δ) ≥ (n : ℝ) - 1
        then (1 : ℝ) else 0) -
      (if Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
            (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) ≤ α n
        then (1 : ℝ) else 0)) ≤ (sys.arrivals n ω t : ℝ) * D.Δ := by
    have hΔ : (0 : ℝ) ≤ D.Δ := D.Δ.cast_nonneg
    calc _ ≤ ∑ k ∈ Finset.Icc 1 (sys.arrivals n ω t), (D.Δ : ℝ) :=
          Finset.sum_le_sum (fun k _ => by split_ifs <;> nlinarith)
      _ = _ := by simp [Nat.card_Icc]
  have hB : (sys.ℓInit n ω : ℝ) ≤ sys.B := by exact_mod_cast hg.ℓB
  have : (sys.ℓ n ω t : ℝ) ≤ (sys.B : ℝ) + D.Δ * sys.arrivals n ω t := by
    rw [e]; linarith
  exact_mod_cast this

lemma qInit_zero (hg : Good sys n ω) {c : ℕ} (hc : sys.B < c) : sys.qInit n ω c = 0 :=
  occ_eq_zero hg.occ (show sys.B + 1 ≤ c by omega) hg.qB

lemma col_zero (hg : Good sys n ω) (m : ℕ) :
    ∀ s ∈ Icc 0 D.T, sys.arrivals n ω s ≤ m → ∀ c : ℕ,
      sys.B + D.Δ * sys.arrivals n ω D.T + D.Δ + m < c → sys.q n ω s c = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro s hs hAs c hc
  have e := hg.sol.2.2.2.1 s hs c
  have hq0 := ((hg.sol.2.2.1 s hs).2.1 c).1
  have hqi : sys.qInit n ω c = 0 := qInit_zero hg (by omega)
  have hdep : 0 ≤ sys.departureProc n ω (sys.q n ω) s c := by
    have := dep_eq sys n ω c s
    unfold System.dep at this
    rw [this]; have := hg.one_le; positivity
  have harr : sys.arrivalProc n ω (sys.q n ω) (sys.ℓ n ω) s c = 0 := by
    unfold Primitives.arrivalProc
    rw [if_neg (by omega)]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_Icc.1 hj
    obtain ⟨⟨hτ0, hτs⟩, hbel⟩ := jt_basic (sys := sys) hj'.1 hs hj'.2
    have hτT : sys.jumpTime n ω j ∈ Ioc 0 D.T := ⟨hτ0, hτs.trans hs.2⟩
    obtain ⟨s0, hs0, h⟩ := left_const hg.sol hτT (c - 1)
    obtain ⟨-, -, hqL, hℓL, -⟩ := h s0 ⟨le_rfl, hs0.2⟩
    have hA0 := hbel s0 hs0
    have hs0T : s0 ∈ Icc 0 D.T := ⟨hs0.1, hs0.2.le.trans hτT.2⟩
    have hz : sys.q n ω s0 (c - 1) = 0 :=
      ih _ (by omega) s0 hs0T le_rfl (c - 1) (by omega)
    have hℓ := ell_le hg hs0T
    have hAT : sys.arrivals n ω s0 ≤ sys.arrivals n ω D.T :=
      N_mono sys.toPrimitives n ω hs0.1 hs0T.2 le_rfl
    have hΔ : D.Δ * sys.arrivals n ω s0 ≤ D.Δ * sys.arrivals n ω D.T :=
      Nat.mul_le_mul_left _ hAT
    rw [hℓL] at hℓ
    rw [hqL] at hz
    unfold route
    rw [if_neg (by omega), if_neg (by omega), if_neg]
    rintro ⟨-, hu⟩
    unfold intI at hu
    rw [hz] at hu
    have := (sys.U_mem j ω).2
    linarith [hu.1]
  have e2 : sys.q n ω s c = -(sys.departureProc n ω (sys.q n ω) s c) := by
    rw [e, hqi, harr]; ring
  linarith

lemma col_zero' (hg : Good sys n ω) {s : ℝ} (hs : s ∈ Icc 0 D.T) {c : ℕ}
    (hc : sys.B + D.Δ * sys.arrivals n ω D.T + D.Δ + sys.arrivals n ω D.T < c) :
    sys.q n ω s c = 0 :=
  col_zero hg _ s hs (N_mono sys.toPrimitives n ω hs.1 hs.2 le_rfl) c hc

lemma Dc_zero (hg : Good sys n ω) {c : ℕ}
    (hc : sys.B + D.Δ * sys.arrivals n ω D.T + D.Δ + sys.arrivals n ω D.T < c)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) : Dc sys n ω c s = 0 := by
  unfold Dc
  rw [if_neg (by omega)]
  have : ∫ r in (0 : ℝ)..s, D.mu * c * (sys.q n ω r c - sys.q n ω r (c + 1)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro r hr
      rw [uIcc_of_le hs.1] at hr
      have hr' : r ∈ Icc 0 D.T := ⟨hr.1, hr.2.trans hs.2⟩
      simp only
      rw [col_zero' hg hr' hc, col_zero' hg hr' (by omega)]
      ring
  rw [this, mul_zero, (sys.N c).zero]

end sys

lemma crossT_nonneg (f : ℝ → ℕ) (T : ℝ) (k : ℕ) : 0 ≤ crossT f T k :=
  Real.sInf_nonneg (fun _ hx => hx.1.1)

lemma jump_cross {f : ℝ → ℕ} {T : ℝ} (hf : StepFn f T) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (hj : jumpAt (fun s => (f s : ℝ)) t ≠ 0) : 1 ≤ f t ∧ crossT f T (f t) = t := by
  obtain ⟨s0, hs0, hle, -, hjeq⟩ := jump_eq hf ht
  have hmono := hf.mono s0 t hs0.1 hs0.2.le ht.2
  have hlt : f s0 < f t := by
    rcases lt_or_eq_of_le hmono with h | h
    · exact h
    · exfalso; apply hj; rw [hjeq, h]; ring
  have h1 : 1 ≤ f t := by omega
  exact ⟨h1, cross_at_jump hf (ht.1.le.trans ht.2) ht
    (fun s hs => (hle s hs).trans_lt hlt) h1⟩

lemma mono_indicator (e : ℝ) : Monotone (fun r : ℝ => if e ≤ r then (1 : ℝ) else 0) := by
  intro a b hab
  dsimp only
  by_cases h1 : e ≤ a
  · rw [if_pos h1, if_pos (h1.trans hab)]
  · rw [if_neg h1]; split_ifs <;> norm_num

section sys2

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

open UnknownLoads.Refined.P4 UnknownLoads.Refined.P9 UnknownLoads.Refined.P5

variable (sys n ω) in
/-- The routing indicator of the `k`-th arrival to column `c`, as an integer. -/
noncomputable def rI (k c : ℕ) : ℤ :=
  if route D.Δ (sys.U k ω) (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k))
    (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) c = 1 then 1 else 0

lemma rI_eq (k c : ℕ) : (rI sys n ω k c : ℝ) = route D.Δ (sys.U k ω)
    (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k))
    (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) c := by
  unfold rI
  rcases route_01 D.Δ (sys.U k ω) (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k))
    (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) c with h | h <;> rw [h] <;> norm_num

variable (sys n ω) in
noncomputable def ta (k : ℕ) : ℝ := crossT (sys.arrivals n ω) D.T k

variable (sys n ω) in
noncomputable def td (p : ℕ × ℕ) : ℝ := crossT (Dc sys n ω p.1) D.T p.2

variable (sys ω) in
noncomputable def yp (p : ℕ × ℕ) : ℝ := pt (fun x => (sys.N p.1).count x ω) p.2

lemma nq_rep (hg : Good sys n ω) {c : ℕ} (hc : 1 ≤ c) {s : ℝ} (hs : s ∈ Icc 0 D.T) :
    (n : ℝ) * sys.q n ω s c = (n : ℝ) * sys.qInit n ω c +
      ∑ k ∈ Finset.Icc 1 (sys.arrivals n ω D.T),
        (rI sys n ω k c : ℝ) * (if ta sys n ω k ≤ s then (1 : ℝ) else 0) -
      ∑ j ∈ Finset.Icc 1 (Dc sys n ω c D.T),
        (if td sys n ω (c, j) ≤ s then (1 : ℝ) else 0) := by
  have hT : 0 ≤ D.T := D.T_pos.le
  have hn0 : (n : ℝ) ≠ 0 := by have := hg.one_le; positivity
  have e := hg.sol.2.2.2.1 s hs c
  have ha : (n : ℝ) * sys.arrivalProc n ω (sys.q n ω) (sys.ℓ n ω) s c =
      ∑ k ∈ Finset.Icc 1 (sys.arrivals n ω D.T),
        (rI sys n ω k c : ℝ) * (if ta sys n ω k ≤ s then (1 : ℝ) else 0) := by
    unfold Primitives.arrivalProc
    rw [if_neg (by omega)]
    rw [← mul_assoc, mul_one_div_cancel hn0, one_mul]
    rw [sum_eq (stepA (sys := sys) (n := n) (ω := ω)) hT hs]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [rI_eq]; rfl
  have hd : (n : ℝ) * sys.departureProc n ω (sys.q n ω) s c =
      ∑ j ∈ Finset.Icc 1 (Dc sys n ω c D.T),
        (if td sys n ω (c, j) ≤ s then (1 : ℝ) else 0) := by
    have h1 := dep_eq sys n ω c s
    unfold System.dep at h1
    rw [h1, ← mul_assoc, mul_one_div_cancel hn0, one_mul]
    have h2 := sum_eq (stepD hg c) hT hs (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, one_mul] at h2
    rw [show Dc sys n ω c s + 1 - 1 = Dc sys n ω c s by omega] at h2
    rw [h2]; rfl
  rw [e, mul_sub, mul_add, ha, hd]

variable (sys n ω) in
/-- The kinks of the clock of column `c`. -/
noncomputable def kS (c : ℕ) : Finset (ℕ ⊕ (ℕ ⊕ ℕ)) :=
  (Finset.Icc 1 (sys.arrivals n ω D.T)).disjSum
    ((Finset.Icc 1 (Dc sys n ω c D.T)).disjSum (Finset.Icc 1 (Dc sys n ω (c + 1) D.T)))

variable (sys n ω) in
noncomputable def kE (c : ℕ) : ℕ ⊕ (ℕ ⊕ ℕ) → ℝ
  | Sum.inl k => ta sys n ω k
  | Sum.inr (Sum.inl j) => td sys n ω (c, j)
  | Sum.inr (Sum.inr j) => td sys n ω (c + 1, j)

variable (sys n ω) in
noncomputable def kZ (c : ℕ) : ℕ ⊕ (ℕ ⊕ ℕ) → ℤ
  | Sum.inl k => rI sys n ω k c - rI sys n ω k (c + 1)
  | Sum.inr (Sum.inl _) => -1
  | Sum.inr (Sum.inr _) => 1

lemma kE_nonneg (c : ℕ) (i : ℕ ⊕ (ℕ ⊕ ℕ)) : 0 ≤ kE sys n ω c i := by
  rcases i with k | j | j <;> exact crossT_nonneg _ _ _

lemma clock_rep (hg : Good sys n ω) {c : ℕ} (hc : 1 ≤ c) :
    ∃ Z0 : ℤ, ∀ t ∈ Icc 0 D.T, (n : ℝ) * clk sys n ω c t = D.mu * c *
      ((Z0 : ℝ) * t + ∑ i ∈ kS sys n ω c, (kZ sys n ω c i : ℝ) * max (t - kE sys n ω c i) 0) := by
  obtain ⟨k1, hk1⟩ := hg.integ c
  obtain ⟨k2, hk2⟩ := hg.integ (c + 1)
  refine ⟨(k1 : ℤ) - k2, fun t ht => ?_⟩
  set G : ℝ → ℝ := fun r => ((k1 : ℤ) - k2 : ℤ) + ∑ i ∈ kS sys n ω c,
    (kZ sys n ω c i : ℝ) * (if kE sys n ω c i ≤ r then (1 : ℝ) else 0) with hG
  have hrep : ∀ r ∈ Icc 0 D.T,
      (n : ℝ) * (D.mu * c * (sys.q n ω r c - sys.q n ω r (c + 1))) = D.mu * c * G r := by
    intro r hr
    have e1 := nq_rep hg hc hr
    have e2 := nq_rep hg (show 1 ≤ c + 1 by omega) hr
    have hsplit : ∑ i ∈ kS sys n ω c,
        (kZ sys n ω c i : ℝ) * (if kE sys n ω c i ≤ r then (1 : ℝ) else 0) =
        (∑ k ∈ Finset.Icc 1 (sys.arrivals n ω D.T),
          (rI sys n ω k c : ℝ) * (if ta sys n ω k ≤ r then (1 : ℝ) else 0) -
         ∑ k ∈ Finset.Icc 1 (sys.arrivals n ω D.T),
          (rI sys n ω k (c + 1) : ℝ) * (if ta sys n ω k ≤ r then (1 : ℝ) else 0)) -
        ∑ j ∈ Finset.Icc 1 (Dc sys n ω c D.T),
          (if td sys n ω (c, j) ≤ r then (1 : ℝ) else 0) +
        ∑ j ∈ Finset.Icc 1 (Dc sys n ω (c + 1) D.T),
          (if td sys n ω (c + 1, j) ≤ r then (1 : ℝ) else 0) := by
      rw [kS, Finset.sum_disjSum, Finset.sum_disjSum, ← Finset.sum_sub_distrib]
      simp only [kZ, kE, Int.cast_sub, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_mul,
        Finset.sum_neg_distrib]
      abel
    simp only [hG]
    rw [hsplit]
    simp only [Int.cast_sub, Int.cast_natCast]
    have : (n : ℝ) * (D.mu * c * (sys.q n ω r c - sys.q n ω r (c + 1))) =
        D.mu * c * ((n : ℝ) * sys.q n ω r c - (n : ℝ) * sys.q n ω r (c + 1)) := by ring
    rw [this, e1, e2, hk1, hk2]
    ring
  have hint : ∀ i ∈ kS sys n ω c, IntervalIntegrable
      (fun r => (kZ sys n ω c i : ℝ) * (if kE sys n ω c i ≤ r then (1 : ℝ) else 0))
      volume 0 t := fun i _ =>
    ((mono_indicator _).intervalIntegrable).const_mul _
  unfold clk
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_congr (g := fun r => D.mu * c * G r) (fun r hr => by
    rw [uIcc_of_le ht.1] at hr; exact hrep r ⟨hr.1, hr.2.trans ht.2⟩)]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hsumint : IntervalIntegrable (fun r => ∑ i ∈ kS sys n ω c,
      (kZ sys n ω c i : ℝ) * (if kE sys n ω c i ≤ r then (1 : ℝ) else 0)) volume 0 t := by
    have := IntervalIntegrable.sum (kS sys n ω c) hint
    rw [Finset.sum_fn] at this; exact this
  simp only [hG]
  rw [intervalIntegral.integral_add intervalIntegrable_const hsumint,
    intervalIntegral.integral_const,
    intervalIntegral.integral_finsetSum hint]
  simp only [smul_eq_mul, sub_zero]
  congr 1
  · ring
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_const_mul, int_ind (kE_nonneg c i) ht.1]

variable (sys n) in
def IsDep (ω : Ω) (p : ℕ × ℕ) : Prop := 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ Dc sys n ω p.1 D.T

lemma y_eq (hg : Good sys n ω) {p : ℕ × ℕ} (hp : IsDep sys n ω p) :
    td sys n ω p ∈ Ioc 0 D.T ∧ yp sys ω p = (n : ℝ) * clk sys n ω p.1 (td sys n ω p) ∧
      ∀ s ∈ Ico 0 (td sys n ω p), (n : ℝ) * clk sys n ω p.1 s < yp sys ω p := by
  obtain ⟨hc, hj, hjT⟩ := hp
  have hT : 0 ≤ D.T := D.T_pos.le
  have hc0 : p.1 ≠ 0 := by omega
  obtain ⟨hσ, hiff⟩ := cross_spec (stepD hg p.1) hj hjT hT
  set σ := td sys n ω p with hσdef
  have hσ' : crossT (Dc sys n ω p.1) D.T p.2 = σ := rfl
  rw [hσ'] at hσ hiff
  set x : ℝ → ℝ := fun s => (n : ℝ) * clk sys n ω p.1 s with hx
  have hDx : ∀ s, Dc sys n ω p.1 s = (sys.N p.1).count (x s) ω := fun s => Dc_eq p.1 hc0 s
  have hx0 : ∀ s ∈ Icc 0 D.T, 0 ≤ x s := fun s hs =>
    mul_nonneg n.cast_nonneg (clk_mem hg.sol p.1 hs).1
  have hσT : σ ∈ Icc 0 D.T := ⟨hσ.1.le, hσ.2⟩
  have hjσ : p.2 ≤ (sys.N p.1).count (x σ) ω := by rw [← hDx]; exact (hiff σ hσT).2 le_rfl
  obtain ⟨-, -, hjy, hbel⟩ := pt_spec (cnt := fun x => (sys.N p.1).count x ω) ((sys.N p.1).zero ω)
    (fun a b ha hab => (sys.N p.1).mono ω ha hab) (fun a ha => cnt_right (sys.N p.1) ω a ha)
    hj (hx0 σ hσT) hjσ
  have hyle : yp sys ω p ≤ x σ := csInf_le ⟨0, fun z hz => hz.1⟩ ⟨hx0 σ hσT, hjσ⟩
  have hy0 : 0 ≤ yp sys ω p := Real.sInf_nonneg (fun _ hz => hz.1)
  have hlt : ∀ s ∈ Ico 0 σ, x s < yp sys ω p := by
    intro s hs
    have hsT : s ∈ Icc 0 D.T := ⟨hs.1, hs.2.le.trans hσ.2⟩
    have h1 : Dc sys n ω p.1 s < p.2 := by
      by_contra h; push Not at h; exact absurd ((hiff s hsT).1 h) (not_le.2 hs.2)
    rw [hDx] at h1
    by_contra h; push Not at h
    have := (sys.N p.1).mono ω hy0 h
    exact absurd (hjy.trans this) (not_le.2 h1)
  refine ⟨hσ, le_antisymm hyle ?_, hlt⟩
  by_contra hcon
  push Not at hcon
  have hmi : 0 ≤ (n : ℝ) * (D.mu * p.1) :=
    mul_nonneg n.cast_nonneg (mul_nonneg D.mu_pos.le p.1.cast_nonneg)
  set δ := x σ - yp sys ω p with hδ
  have hδ0 : 0 < δ := by linarith
  set s := max 0 (σ - δ / (2 * ((n : ℝ) * (D.mu * p.1) + 1))) with hs
  have hden : 0 < 2 * ((n : ℝ) * (D.mu * p.1) + 1) := by positivity
  have hs1 : s < σ := max_lt hσ.1 (by have := div_pos hδ0 hden; linarith)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs2 : σ - s ≤ δ / (2 * ((n : ℝ) * (D.mu * p.1) + 1)) := by
    have := le_max_right 0 (σ - δ / (2 * ((n : ℝ) * (D.mu * p.1) + 1))); linarith
  have hd := (clk_diff hg.sol p.1 hs0 hs1.le hσ.2).2
  have hxd : x σ - x s ≤ (n : ℝ) * (D.mu * p.1) * (σ - s) := by
    simp only [hx]
    have := mul_le_mul_of_nonneg_left hd (n.cast_nonneg (α := ℝ))
    nlinarith
  have hb : (n : ℝ) * (D.mu * p.1) * (σ - s) < δ := by
    have h1 : (n : ℝ) * (D.mu * p.1) * (σ - s) ≤
        (n : ℝ) * (D.mu * p.1) * (δ / (2 * ((n : ℝ) * (D.mu * p.1) + 1))) :=
      mul_le_mul_of_nonneg_left hs2 hmi
    have h2 : (n : ℝ) * (D.mu * p.1) * (δ / (2 * ((n : ℝ) * (D.mu * p.1) + 1))) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
    linarith
  have := hlt s ⟨hs0, hs1⟩
  linarith

end sys2

section sys3

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

open UnknownLoads.Refined.P4 UnknownLoads.Refined.P9 UnknownLoads.Refined.P5

variable (sys n ω) in
noncomputable def KK : ℕ := sys.B + D.Δ * sys.arrivals n ω D.T + D.Δ + sys.arrivals n ω D.T

variable (sys n ω) in
noncomputable def Dep : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (KK sys n ω)).biUnion
    (fun c => (Finset.Icc 1 (Dc sys n ω c D.T)).image (fun j => (c, j)))

lemma mem_Dep (hg : Good sys n ω) {p : ℕ × ℕ} : p ∈ Dep sys n ω ↔ IsDep sys n ω p := by
  constructor
  · intro h
    simp only [Dep, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at h
    obtain ⟨c, hc, j, hj, rfl⟩ := h
    exact ⟨hc.1, hj.1, hj.2⟩
  · rintro ⟨h1, h2, h3⟩
    simp only [Dep, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    refine ⟨p.1, ⟨h1, ?_⟩, p.2, ⟨h2, h3⟩, rfl⟩
    by_contra h
    push Not at h
    have := Dc_zero hg (c := p.1) h (s := D.T) ⟨D.T_pos.le, le_rfl⟩
    omega

variable (sys n ω) in
noncomputable def Evs : Finset ℝ :=
  (Finset.Icc 1 (sys.arrivals n ω D.T)).image (ta sys n ω) ∪ (Dep sys n ω).image (td sys n ω)

variable (sys n ω) in
noncomputable def V0 : Submodule ℚ ℝ :=
  Submodule.span ℚ (Set.range fun k => D.mu * ta sys n ω k)

variable (sys n ω) in
noncomputable def Ule (σ : ℝ) : Submodule ℚ ℝ :=
  V0 sys n ω ⊔ Submodule.span ℚ
    (yp sys ω '' ↑((Dep sys n ω).filter (fun p => td sys n ω p ≤ σ)))

variable (sys n ω) in
noncomputable def Ult (σ : ℝ) : Submodule ℚ ℝ :=
  V0 sys n ω ⊔ Submodule.span ℚ
    (yp sys ω '' ↑((Dep sys n ω).filter (fun p => td sys n ω p < σ)))

lemma Ule_le_Ult {e σ : ℝ} (h : e < σ) : Ule sys n ω e ≤ Ult sys n ω σ := by
  apply sup_le_sup_left
  apply Submodule.span_mono
  apply image_mono
  intro p hp
  simp only [Finset.coe_filter, mem_setOf_eq] at hp ⊢
  exact ⟨hp.1, lt_of_le_of_lt hp.2 h⟩

lemma Ult_le_Ule (σ : ℝ) : Ult sys n ω σ ≤ Ule sys n ω σ := by
  apply sup_le_sup_left
  apply Submodule.span_mono
  apply image_mono
  intro p hp
  simp only [Finset.coe_filter, mem_setOf_eq] at hp ⊢
  exact ⟨hp.1, hp.2.le⟩

lemma kink_mem (hg : Good sys n ω) {c : ℕ} (hc : 1 ≤ c) {i : ℕ ⊕ (ℕ ⊕ ℕ)}
    (hi : i ∈ kS sys n ω c) : kE sys n ω c i ∈ Evs sys n ω := by
  unfold Evs
  rcases i with k | j | j
  · simp only [kS, Finset.inl_mem_disjSum] at hi
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  · simp only [kS, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, Finset.mem_Icc] at hi
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((mem_Dep hg).2 ⟨hc, hi.1, hi.2⟩))
  · simp only [kS, Finset.inr_mem_disjSum, Finset.mem_Icc] at hi
    exact Finset.mem_union_right _
      (Finset.mem_image_of_mem _ ((mem_Dep hg).2 ⟨by omega, hi.1, hi.2⟩))

lemma core (hg : Good sys n ω) {p : ℕ × ℕ} (hp : p ∈ Dep sys n ω)
    (IH : ∀ e ∈ Evs sys n ω, e < td sys n ω p → D.mu * e ∈ Ult sys n ω (td sys n ω p)) :
    ∃ W : ℤ, W ≠ 0 ∧
      yp sys ω p - D.mu * p.1 * W * td sys n ω p ∈ Ult sys n ω (td sys n ω p) := by
  have hdep := (mem_Dep hg).1 hp
  obtain ⟨hσ, hyx, hlt⟩ := y_eq hg hdep
  obtain ⟨Z0, hZ⟩ := clock_rep hg hdep.1
  set σ := td sys n ω p with hσdef
  set c := p.1 with hc
  set F : ℝ → ℝ := fun t => (Z0 : ℝ) * t + ∑ i ∈ kS sys n ω c,
    (kZ sys n ω c i : ℝ) * max (t - kE sys n ω c i) 0 with hF
  have hmc : 0 < D.mu * c := mul_pos D.mu_pos (by exact_mod_cast hdep.1)
  have hσT : σ ∈ Icc 0 D.T := ⟨hσ.1.le, hσ.2⟩
  have hFlt : ∀ s ∈ Ico 0 σ, F s < F σ := by
    intro s hs
    have h1 := hlt s hs
    rw [hyx, hZ s ⟨hs.1, hs.2.le.trans hσ.2⟩, hZ σ hσT] at h1
    exact lt_of_mul_lt_mul_left h1 hmc.le
  obtain ⟨hW, hFσ⟩ := pl (kS sys n ω c) (kZ sys n ω c) (kE sys n ω c) Z0 F (T := D.T)
    (fun t _ => rfl) hσ hFlt
  refine ⟨_, hW, ?_⟩
  have key : yp sys ω p - D.mu * c * ((Z0 + ∑ i ∈ (kS sys n ω c).filter
        (fun i => kE sys n ω c i < σ), kZ sys n ω c i : ℤ) : ℝ) * σ =
      ∑ i ∈ (kS sys n ω c).filter (fun i => kE sys n ω c i < σ),
        (((-(c * kZ sys n ω c i) : ℤ) : ℚ) : ℝ) * (D.mu * kE sys n ω c i) := by
    rw [hyx, hZ σ hσT]
    change D.mu * c * F σ - _ = _
    rw [hFσ]
    have : ∑ i ∈ (kS sys n ω c).filter (fun i => kE sys n ω c i < σ),
        (((-(c * kZ sys n ω c i) : ℤ) : ℚ) : ℝ) * (D.mu * kE sys n ω c i) =
        -(D.mu * c) * ∑ i ∈ (kS sys n ω c).filter (fun i => kE sys n ω c i < σ),
          (kZ sys n ω c i : ℝ) * kE sys n ω c i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      push_cast; ring
    rw [this]; ring
  rw [key]
  apply Submodule.sum_mem
  intro i hi
  have hmem := IH _ (kink_mem hg hdep.1 (Finset.mem_filter.1 hi).1) (Finset.mem_filter.1 hi).2
  have := Submodule.smul_mem _ (((-(c * kZ sys n ω c i) : ℤ) : ℚ)) hmem
  rwa [Rat.smul_def] at this

lemma claim (hg : Good sys n ω) : ∀ e ∈ Evs sys n ω, D.mu * e ∈ Ule sys n ω e := by
  suffices h : ∀ m : ℕ, ∀ e ∈ Evs sys n ω,
      ((Evs sys n ω).filter (· < e)).card = m → D.mu * e ∈ Ule sys n ω e from
    fun e he => h _ e he rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro e he hm
  have IH : ∀ e' ∈ Evs sys n ω, e' < e → D.mu * e' ∈ Ult sys n ω e := by
    intro e' he' hlt
    have hcard : ((Evs sys n ω).filter (· < e')).card < m := by
      rw [← hm]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨e', Finset.mem_filter.2 ⟨he', hlt⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2⟩
      · intro x hx
        have := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨this.1, this.2.trans hlt⟩
    exact Ule_le_Ult hlt (ih _ hcard e' he' rfl)
  rcases Finset.mem_union.1 he with h | h
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨k, rfl⟩)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨W, hW, hrel⟩ := core hg hp IH
    have hy : yp sys ω p ∈ Ule sys n ω (td sys n ω p) :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨p, by simp [hp], rfl⟩)
    have hrel' := Ult_le_Ule _ hrel
    have hc : (p.1 : ℝ) ≠ 0 := by have := ((mem_Dep hg).1 hp).1; positivity
    have hW' : (W : ℝ) ≠ 0 := by exact_mod_cast hW
    have hmu : D.mu ≠ 0 := D.mu_pos.ne'
    have : D.mu * td sys n ω p = ((1 : ℚ) / (p.1 * W)) •
        (yp sys ω p - (yp sys ω p - D.mu * p.1 * W * td sys n ω p)) := by
      rw [Rat.smul_def]; push_cast; field_simp; ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hy hrel')

variable (sys n ω) in
/-- The genericity condition at `ω` for the `n`-th system. -/
def Gen2 : Prop :=
  ∀ l : (ℕ × ℕ) →₀ ℚ, l ≠ 0 →
    (∀ p ∈ l.support, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ∃ x : ℝ, 0 ≤ x ∧ p.2 ≤ (sys.N p.1).count x ω) →
    (∑ p ∈ l.support, (l p : ℝ) * sInf {x : ℝ | 0 ≤ x ∧ p.2 ≤ (sys.N p.1).count x ω}) ∉
      Submodule.span ℚ (Set.range fun k : ℕ =>
        D.mu * sInf {t : ℝ | t ∈ Icc 0 D.T ∧ k ≤ sys.arrivals n ω t})

lemma no_rel (hg : Good sys n ω) (hG2 : Gen2 sys n ω) (s : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ s, p ∈ Dep sys n ω) {p' : ℕ × ℕ} (hp' : p' ∈ Dep sys n ω) (hp's : p' ∉ s)
    (h : yp sys ω p' ∈ V0 sys n ω ⊔ Submodule.span ℚ (yp sys ω '' ↑s)) : False := by
  obtain ⟨l, hl0, hsupp, hsum⟩ := extract (yp sys ω) (V0 sys n ω) s hp's h
  refine hG2 l hl0 (fun p hp => ?_) hsum
  have hpD : p ∈ Dep sys n ω := by
    rcases hsupp p hp with h | h
    · rw [h]; exact hp'
    · exact hs p h
  obtain ⟨h1, h2, h3⟩ := (mem_Dep hg).1 hpD
  refine ⟨h1, h2, (n : ℝ) * clk sys n ω p.1 D.T,
    mul_nonneg n.cast_nonneg (clk_mem hg.sol p.1 ⟨D.T_pos.le, le_rfl⟩).1, ?_⟩
  rw [← Dc_eq p.1 (by omega)]; exact h3

lemma IH_of_claim (hg : Good sys n ω) (σ : ℝ) :
    ∀ e ∈ Evs sys n ω, e < σ → D.mu * e ∈ Ult sys n ω σ :=
  fun e he hlt => Ule_le_Ult hlt (claim hg e he)

lemma coll_arr (hg : Good sys n ω) (hG2 : Gen2 sys n ω) {k : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ Dep sys n ω) (h : ta sys n ω k = td sys n ω p) : False := by
  obtain ⟨W, -, hrel⟩ := core hg hp (IH_of_claim hg _)
  have hμ : D.mu * td sys n ω p ∈ Ult sys n ω (td sys n ω p) :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨k, by simp only; rw [h]⟩)
  have hy : yp sys ω p ∈ Ult sys n ω (td sys n ω p) := by
    have : yp sys ω p = (yp sys ω p - D.mu * p.1 * W * td sys n ω p) +
        ((p.1 * W : ℤ) : ℚ) • (D.mu * td sys n ω p) := by
      rw [Rat.smul_def]; push_cast; ring
    rw [this]
    exact Submodule.add_mem _ hrel (Submodule.smul_mem _ _ hμ)
  exact no_rel hg hG2 ((Dep sys n ω).filter (fun q => td sys n ω q < td sys n ω p))
    (fun q hq => (Finset.mem_filter.1 hq).1) hp
    (fun hq => lt_irrefl _ (Finset.mem_filter.1 hq).2) (by simpa [Ult] using hy)

lemma coll_dep (hg : Good sys n ω) (hG2 : Gen2 sys n ω) {p p' : ℕ × ℕ}
    (hp : p ∈ Dep sys n ω) (hp' : p' ∈ Dep sys n ω) (hne : p.1 ≠ p'.1)
    (h : td sys n ω p = td sys n ω p') : False := by
  obtain ⟨W, hW, hrel⟩ := core hg hp (IH_of_claim hg _)
  obtain ⟨W', -, hrel'⟩ := core hg hp' (IH_of_claim hg _)
  rw [← h] at hrel'
  set σ := td sys n ω p with hσ
  set s := insert p ((Dep sys n ω).filter (fun q => td sys n ω q < σ)) with hs
  have hle : Ult sys n ω σ ≤ V0 sys n ω ⊔ Submodule.span ℚ (yp sys ω '' ↑s) := by
    apply sup_le_sup_left
    apply Submodule.span_mono
    apply image_mono
    intro q hq
    simp only [hs, Finset.coe_insert]
    exact Or.inr hq
  have hyp : yp sys ω p ∈ V0 sys n ω ⊔ Submodule.span ℚ (yp sys ω '' ↑s) :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨p, by simp [hs], rfl⟩)
  have hc : (p.1 : ℝ) ≠ 0 := by have := ((mem_Dep hg).1 hp).1; positivity
  have hW0 : (W : ℝ) ≠ 0 := by exact_mod_cast hW
  have hmu : D.mu ≠ 0 := D.mu_pos.ne'
  have : yp sys ω p' = (yp sys ω p' - D.mu * p'.1 * W' * σ) +
      ((p'.1 * W' : ℤ) : ℚ) • (((1 : ℚ) / (p.1 * W)) •
        (yp sys ω p - (yp sys ω p - D.mu * p.1 * W * σ))) := by
    rw [Rat.smul_def, Rat.smul_def]; push_cast; field_simp; ring
  refine no_rel hg hG2 s ?_ hp' ?_ ?_
  · intro q hq
    rcases Finset.mem_insert.1 hq with h | h
    · rw [h]; exact hp
    · exact (Finset.mem_filter.1 h).1
  · intro hq
    rcases Finset.mem_insert.1 hq with h' | h'
    · exact hne (by rw [h'])
    · exact lt_irrefl _ (h ▸ (Finset.mem_filter.1 h').2)
  · rw [this]
    refine Submodule.add_mem _ (hle hrel') (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_))
    exact Submodule.sub_mem _ hyp (hle hrel)

lemma dep_cross (hg : Good sys n ω) {i : ℕ} {t : ℝ} (ht : t ∈ Ioc 0 D.T)
    (hj : jumpAt (fun s => (n : ℝ) * sys.dep n ω s i) t ≠ 0) :
    (i, Dc sys n ω i t) ∈ Dep sys n ω ∧ td sys n ω (i, Dc sys n ω i t) = t := by
  rw [ndep_eq hg] at hj
  obtain ⟨h1, h2⟩ := jump_cross (stepD hg i) ht hj
  have hi : 1 ≤ i := by
    by_contra h0
    have : i = 0 := by omega
    subst this; simp [Dc] at h1
  refine ⟨(mem_Dep hg).2 ⟨hi, h1, Dc_mono hg.sol i ht.1.le ht.2 le_rfl⟩, h2⟩

theorem simple_of_good (hg : Good sys n ω)
    (hG1 : ∀ c : ℕ, ∀ x : ℝ, 0 < x → ∃ y ∈ Ico 0 x,
      (sys.N c).count x ω ≤ (sys.N c).count y ω + 1)
    (hG2 : Gen2 sys n ω) : sys.SimpleEvents n ω := by
  intro t ht
  refine ⟨A_jump_le (hG1 0) ht, fun i => D_jump_le hg i (hG1 i) ht, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨hA, i, hD⟩ := hcon
    obtain ⟨-, hk⟩ := jump_cross (stepA (sys := sys) (n := n) (ω := ω)) ht hA
    obtain ⟨hp, htd⟩ := dep_cross hg ht hD
    exact coll_arr hg hG2 (k := sys.arrivals n ω t) hp (by rw [htd]; exact hk)
  · intro i i' hii'
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    obtain ⟨hp, htd⟩ := dep_cross hg ht h1
    obtain ⟨hp', htd'⟩ := dep_cross hg ht h2
    exact coll_dep hg hG2 hp hp' hii' (htd.trans htd'.symm)

end sys3

end UnknownLoads.Refined.SE


open UnknownLoads.Refined UnknownLoads.Refined.SE in
theorem solution (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → sys.SimpleEvents n ω := by
  have h1 : ∀ᵐ ω ∂P, ∀ c : ℕ, ∀ x : ℝ, 0 < x → ∃ y ∈ Ico 0 x,
      (sys.N c).count x ω ≤ (sys.N c).count y ω + 1 :=
    ae_all_iff.2 (fun c => poisson_unit_jumps (sys.N c))
  filter_upwards [h1, poisson_points_generic D sys.toPrimitives, sys.solves, sys.init_space,
    sys.init_integral, sys.init_bound] with ω h1 h2 hs hq hi hb
  intro n hn
  exact simple_of_good ⟨hn, hs n hn, hq n hn, hi n hn, (hb n hn).1, (hb n hn).2⟩ h1 (h2 n)
