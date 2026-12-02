-- Prove2me | solution 1 for UnknownLoads.Refined.arrival_mass_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:47:27.940898+00:00
-- url     : https://prove2.me/submissions/ec5dee26-c049-4148-a9a6-58b1cf47248a

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System
import Theorems.hex_f0.hex_3e.Thm_UnknownLoads_Refined_route_sum_eq_one

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined.ArrAux

open UnknownLoads.Refined

lemma occ_anti {q : ℕ → ℝ} (hq : q ∈ OccupancySpace) : Antitone q :=
  antitone_nat_of_succ_le hq.2.2

lemma occ_eq_zero {q : ℕ → ℝ} (hq : q ∈ OccupancySpace) {a b : ℕ} (hab : a ≤ b) (ha : q a = 0) :
    q b = 0 :=
  le_antisymm (ha ▸ occ_anti hq hab) (hq.2.1 b).1

/-- A real left limit of an `ℕ`-valued path is attained: near `a⁻` the path equals its left
limit. -/
lemma nat_leftLim {f : ℝ → ℕ} {a L : ℝ} (h : Tendsto (fun t => (f t : ℝ)) (𝓝[<] a) (𝓝 L)) :
    ∀ᶠ t in 𝓝[<] a, f t = Function.leftLim f a := by
  have h1 : ∀ᶠ t in 𝓝[<] a, |(f t : ℝ) - L| < 1 / 2 := by
    have := (Metric.tendsto_nhds.mp h) (1 / 2) (by norm_num)
    simpa [Real.dist_eq] using this
  obtain ⟨t0, ht0⟩ := h1.exists
  have h2 : ∀ᶠ t in 𝓝[<] a, f t = f t0 := by
    filter_upwards [h1] with t ht
    have : |(f t : ℝ) - (f t0 : ℝ)| < 1 := by
      calc |(f t : ℝ) - (f t0 : ℝ)| = |((f t : ℝ) - L) - ((f t0 : ℝ) - L)| := by ring_nf
        _ ≤ |(f t : ℝ) - L| + |(f t0 : ℝ) - L| := abs_sub _ _
        _ < 1 := by linarith
    rw [abs_lt] at this
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h4 | h4
    · have : (f t : ℝ) + 1 ≤ f t0 := by exact_mod_cast h4
      linarith
    · have : (f t0 : ℝ) + 1 ≤ f t := by exact_mod_cast h4
      linarith
  have htend : Tendsto f (𝓝[<] a) (𝓝 (f t0)) := by
    rw [nhds_discrete, tendsto_pure]; exact h2
  rw [leftLim_eq_of_tendsto htend]
  exact h2

lemma cumRate_nonneg (D : LoadData) {s : ℝ} (hs : s ∈ Icc 0 D.T) : 0 ≤ D.cumRate s := by
  unfold LoadData.cumRate
  exact intervalIntegral.integral_nonneg hs.1 (fun x hx => D.lam_nonneg x ⟨hx.1, hx.2.trans hs.2⟩)

lemma cumRate_le (D : LoadData) {s : ℝ} (hs : s ∈ Icc 0 D.T) : D.cumRate s ≤ D.C * s := by
  unfold LoadData.cumRate
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := D.C)
    (f := D.lam) (fun x hx => by
      rw [uIoc_of_le hs.1] at hx
      have h0 := D.lam_nonneg x ⟨hx.1.le, hx.2.trans hs.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact D.lam_le x ⟨hx.1.le, hx.2.trans hs.2⟩)
  rw [sub_zero, abs_of_nonneg hs.1] at this
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact this)

/-- The `j`-th arrival epoch (`j ≥ 1`) of an arrival counted by time `t ∈ [0, T]` lies in
`(0, t]`. -/
lemma jumpTime_mem {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (prim : Primitives D Ω P) (n : ℕ) (ω : Ω) {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∈ Icc 0 D.T) (hjt : j ≤ prim.arrivals n ω t) :
    prim.jumpTime n ω j ∈ Ioc 0 t := by
  have hj0 : j ≠ 0 := by omega
  have hne : ({s : ℝ | 0 ≤ s ∧ j ≤ prim.arrivals n ω s}).Nonempty := ⟨t, ht.1, hjt⟩
  have hbdd : BddBelow {s : ℝ | 0 ≤ s ∧ j ≤ prim.arrivals n ω s} := ⟨0, fun s hs => hs.1⟩
  unfold Primitives.jumpTime
  rw [if_neg hj0]
  refine ⟨?_, csInf_le hbdd ⟨ht.1, hjt⟩⟩
  -- right-continuity of `𝒩₀` at `0`
  have hrc := (prim.N 0).rightContinuous ω 0 le_rfl
  have hev : ∀ᶠ x in 𝓝[≥] (0 : ℝ), (prim.N 0).count x ω = 0 := by
    have : Tendsto (fun s => (prim.N 0).count s ω) (𝓝[≥] 0) (𝓝 ((prim.N 0).count 0 ω)) := hrc
    rw [nhds_discrete, tendsto_pure, (prim.N 0).zero] at this
    exact this
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > (0 : ℝ), ∀ x ∈ Ico (0 : ℝ) δ, (prim.N 0).count x ω = 0 := by
    rcases (mem_nhdsGE_iff_exists_Ico_subset).mp hev with ⟨u, hu, hsub⟩
    exact ⟨u, hu, fun x hx => hsub hx⟩
  set η := min D.T (δ / ((n : ℝ) * D.C + 1)) with hη
  have hC := D.C
  have hC0 : 0 ≤ D.C :=
    (D.lam_nonneg 0 ⟨le_rfl, D.T_pos.le⟩).trans (D.lam_le 0 ⟨le_rfl, D.T_pos.le⟩)
  have hden : 0 < (n : ℝ) * D.C + 1 := by positivity
  have hηpos : 0 < η := lt_min D.T_pos (div_pos hδ hden)
  refine lt_of_lt_of_le hηpos (le_csInf hne ?_)
  rintro s ⟨hs0, hjs⟩
  by_contra hlt
  push Not at hlt
  have hsT : s ∈ Icc 0 D.T := ⟨hs0, hlt.le.trans (min_le_left _ _)⟩
  have hx0 : 0 ≤ (n : ℝ) * D.cumRate s := mul_nonneg (Nat.cast_nonneg n) (cumRate_nonneg D hsT)
  have hx1 : (n : ℝ) * D.cumRate s < δ := by
    have h1 := cumRate_le D hsT
    have h2 : s < δ / ((n : ℝ) * D.C + 1) := hlt.trans_le (min_le_right _ _)
    have h3 : (n : ℝ) * D.cumRate s ≤ (n : ℝ) * D.C * s := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    have h4 : (n : ℝ) * D.C * s ≤ ((n : ℝ) * D.C + 1) * s := by nlinarith
    have h5 : ((n : ℝ) * D.C + 1) * s < δ := by
      rw [lt_div_iff₀ hden] at h2; linarith
    linarith
  have : prim.arrivals n ω s = 0 := hδs _ ⟨hx0, hx1⟩
  omega

/-- Left limits of a solution at an epoch `τ ∈ (0, T]`: `q(τ⁻) ∈ Q`, it vanishes from `BT + 1`
on, and `ℓ(τ⁻) ≤ BT`. -/
lemma left_limits {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (prim : Primitives D Ω P) (α : ℝ) (n : ℕ) (ω : Ω) (q : ℝ → ℕ → ℝ) (ℓ : ℝ → ℕ)
    (hsol : prim.Solves α n ω q ℓ) (BT : ℕ)
    (hB : ∀ t ∈ Icc 0 D.T, q t (BT + 1) = 0 ∧ ℓ t ≤ BT) {τ : ℝ} (hτ : τ ∈ Ioc 0 D.T) :
    Primitives.qLeft q τ ∈ OccupancySpace ∧ Primitives.qLeft q τ (BT + 1) = 0 ∧
      Function.leftLim ℓ τ ≤ BT := by
  obtain ⟨hqc, hℓc, hQ, -, -⟩ := hsol
  have hev : ∀ᶠ s in 𝓝[<] τ, s ∈ Icc 0 D.T := by
    have : Ioo 0 τ ∈ 𝓝[<] τ := Ioo_mem_nhdsLT hτ.1
    filter_upwards [this] with s hs
    exact ⟨hs.1.le, hs.2.le.trans hτ.2⟩
  have hlim : ∀ i, Tendsto (fun s => q s i) (𝓝[<] τ) (𝓝 (Primitives.qLeft q τ i)) := by
    intro i
    obtain ⟨L, hL⟩ := (hqc i).2 τ hτ
    have := leftLim_eq_of_tendsto hL
    unfold Primitives.qLeft
    rw [this]; exact hL
  refine ⟨⟨?_, fun i => ⟨?_, ?_⟩, fun i => ?_⟩, ?_, ?_⟩
  · exact tendsto_nhds_unique (hlim 0) (tendsto_const_nhds.congr' (by
      filter_upwards [hev] with s hs; exact (hQ s hs).1.symm))
  · exact ge_of_tendsto (hlim i) (by filter_upwards [hev] with s hs; exact ((hQ s hs).2.1 i).1)
  · exact le_of_tendsto (hlim i) (by filter_upwards [hev] with s hs; exact ((hQ s hs).2.1 i).2)
  · exact le_of_tendsto_of_tendsto (hlim (i + 1)) (hlim i)
      (by filter_upwards [hev] with s hs; exact (hQ s hs).2.2 i)
  · exact tendsto_nhds_unique (hlim (BT + 1)) (tendsto_const_nhds.congr' (by
      filter_upwards [hev] with s hs; exact (hB s hs).1.symm))
  · obtain ⟨L, hL⟩ := hℓc.2 τ hτ
    have h1 := nat_leftLim hL
    obtain ⟨s, hs1, hs2⟩ := (h1.and hev).exists
    rw [← hs1]; exact (hB s hs2).2

end UnknownLoads.Refined.ArrAux

open UnknownLoads.Refined UnknownLoads.Refined.ArrAux

theorem solution (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α) (ω : Ω) (n : ℕ)
    (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (BT : ℕ)
    (hB : ∀ t ∈ Icc 0 D.T, sys.q n ω t (BT + 1) = 0 ∧ sys.ℓ n ω t ≤ BT) :
    ∀ t ∈ Icc 0 D.T, (∀ i, BT < i → sys.arr n ω t i = 0 ∧ sys.dep n ω t i = 0) ∧
      ∑ i ∈ Finset.Icc 1 BT, sys.arr n ω t i = (1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) := by
  intro t ht
  have hsol' := hsol
  obtain ⟨-, -, hQ, heq, -⟩ := hsol'
  have h0 : (0 : ℝ) ∈ Icc 0 D.T := ⟨le_rfl, D.T_pos.le⟩
  have hzero : ∀ s ∈ Icc 0 D.T, ∀ i, BT < i → sys.q n ω s i = 0 :=
    fun s hs i hi => occ_eq_zero (hQ s hs) (by omega) (hB s hs).1
  have harr0 : sys.arrivals n ω 0 = 0 := by
    simp [Primitives.arrivals, LoadData.cumRate, (sys.N 0).zero]
  have hA0 : ∀ i, sys.arrivalProc n ω (sys.q n ω) (sys.ℓ n ω) 0 i = 0 := by
    intro i
    unfold Primitives.arrivalProc
    split_ifs
    · rfl
    · rw [harr0]; simp
  have hD0 : ∀ i, sys.departureProc n ω (sys.q n ω) 0 i = 0 := by
    intro i
    unfold Primitives.departureProc
    split_ifs
    · rfl
    · simp [(sys.N i).zero]
  have hinit : ∀ i, sys.qInit n ω i = sys.q n ω 0 i := by
    intro i
    have := heq 0 h0 i
    rw [hA0, hD0] at this
    linarith
  have hdep : ∀ i, BT < i → sys.dep n ω t i = 0 := by
    intro i hi
    unfold System.dep Primitives.departureProc
    split_ifs with hi0
    · rfl
    · have : (∫ s in (0 : ℝ)..t, D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1))) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro s hs
          rw [uIcc_of_le ht.1] at hs
          have hsT : s ∈ Icc 0 D.T := ⟨hs.1, hs.2.trans ht.2⟩
          simp [hzero s hsT i hi, hzero s hsT (i + 1) (by omega)]
      rw [this, mul_zero, (sys.N i).zero]; simp
  have harr : ∀ i, BT < i → sys.arr n ω t i = 0 := by
    intro i hi
    have h1 := heq t ht i
    have h2 := hdep i hi
    unfold System.dep at h2
    rw [h2, hinit i, hzero 0 h0 i hi, hzero t ht i hi] at h1
    unfold System.arr; linarith
  refine ⟨fun i hi => ⟨harr i hi, hdep i hi⟩, ?_⟩
  set M := BT + 1 + D.Δ with hM
  have hsub : ∑ i ∈ Finset.Icc 1 BT, sys.arr n ω t i = ∑ i ∈ Finset.Icc 1 M, sys.arr n ω t i := by
    apply Finset.sum_subset
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i hi hni
      simp only [Finset.mem_Icc, not_and, not_le] at hi hni
      exact harr i (hni hi.1)
  rw [hsub]
  have hexp : ∀ i ∈ Finset.Icc 1 M, sys.arr n ω t i = (1 / (n : ℝ)) *
      ∑ j ∈ Finset.Icc 1 (sys.arrivals n ω t),
        route D.Δ (sys.U j ω) (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω j))
          (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω j)) i := by
    intro i hi
    have hi0 : i ≠ 0 := by simp only [Finset.mem_Icc] at hi; omega
    simp [System.arr, Primitives.arrivalProc, hi0]
  rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum, Finset.sum_comm]
  have hone : ∀ j ∈ Finset.Icc 1 (sys.arrivals n ω t),
      ∑ i ∈ Finset.Icc 1 M, route D.Δ (sys.U j ω)
        (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω j))
        (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω j)) i = 1 := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hτ := jumpTime_mem sys.toPrimitives n ω hj.1 ht hj.2
    have hτT : sys.jumpTime n ω j ∈ Ioc 0 D.T := ⟨hτ.1, hτ.2.trans ht.2⟩
    obtain ⟨hq', hqB, hℓB⟩ := left_limits sys.toPrimitives (α n) n ω (sys.q n ω) (sys.ℓ n ω)
      hsol BT hB hτT
    exact route_sum_eq_one D.Δ (sys.U j ω) (sys.U_mem j ω) _ hq' _ (BT + 1) M hqB
      (by omega) (by omega)
  rw [Finset.sum_congr rfl hone]
  simp
