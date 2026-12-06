-- Prove2me | solution 1 for OtterAMM.TwoSided.fact_9
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:51:26.680294+00:00
-- url     : https://prove2.me/submissions/aca4fc00-9715-45dc-bcdb-aa3d4da34042

import Mathlib
import Definitions.hex_d9.hex_f5.Def_OtterAMM_TwoSided_Curve
import Definitions.hex_d0.hex_54.Def_OtterAMM_TwoSided_Model
import Definitions.hex_a2.hex_1a.Def_OtterAMM_TwoSided_VCG
import Definitions.hex_4d.hex_de.Def_OtterAMM_TwoSided_Otter

namespace OtterFact9

open OtterAMM.TwoSided Filter Topology

theorem hasDerivAt_σ0 (C : PricingCurve) : 0 < C.σ0 ∧ HasDerivAt C.F C.σ0 0 := by
  obtain ⟨s, hs, hd⟩ := C.A3
  have : C.σ0 = s := hd.deriv
  rw [this]
  exact ⟨hs, hd⟩

theorem mem_dom (C : PricingCurve) {p : ℝ} (hp : -C.b < p) : p ∈ Set.Ioi (-C.b) := hp

theorem zero_mem (C : PricingCurve) : (0 : ℝ) ∈ Set.Ioi (-C.b) := by
  have := C.b_pos
  simp only [Set.mem_Ioi]
  linarith

/-- The preimage point `F⁻¹(-x)`. -/
noncomputable def P (C : PricingCurve) (x : ℝ) : ℝ := Function.invFunOn C.F (Set.Ioi (-C.b)) (-x)

theorem H_eq (C : PricingCurve) (x : ℝ) : C.H x = -P C x := rfl

theorem exists_pre (C : PricingCurve) {x : ℝ} (hx : 0 ≤ x) :
    ∃ p ∈ Set.Ioi (-C.b), C.F p = -x := by
  have hb := C.b_pos
  have h1 : ∀ᶠ p in 𝓝[>] (-C.b), C.F p < -x := C.A4.eventually (eventually_lt_atBot (-x))
  have h2 : ∀ᶠ p in 𝓝[>] (-C.b), p < 0 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : -C.b < 0))
  have h3 : ∀ᶠ p in 𝓝[>] (-C.b), -C.b < p := self_mem_nhdsWithin
  obtain ⟨p0, hp0, hp0', hp0b⟩ := (h1.and (h2.and h3)).exists
  have hsub : Set.Icc p0 0 ⊆ Set.Ioi (-C.b) := fun p hp => by
    simp only [Set.mem_Ioi]; linarith [hp.1]
  have := intermediate_value_Icc hp0'.le (C.A2_continuous.mono hsub)
  obtain ⟨p, hp, hFp⟩ := this ⟨hp0.le, by rw [C.A1]; linarith⟩
  exact ⟨p, hsub hp, hFp⟩

theorem P_spec (C : PricingCurve) {x : ℝ} (hx : 0 ≤ x) :
    P C x ∈ Set.Ioi (-C.b) ∧ C.F (P C x) = -x ∧ P C x ≤ 0 := by
  obtain ⟨hm, hF⟩ := Function.invFunOn_pos (exists_pre C hx)
  change P C x ∈ _ at hm
  change C.F (P C x) = -x at hF
  refine ⟨hm, hF, ?_⟩
  rw [← C.A2_strictMono.le_iff_le hm (zero_mem C), hF, C.A1]; linarith

theorem P_le_iff (C : PricingCurve) {x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') :
    P C x ≤ P C x' ↔ x' ≤ x := by
  obtain ⟨hm, hF, -⟩ := P_spec C hx
  obtain ⟨hm', hF', -⟩ := P_spec C hx'
  rw [← C.A2_strictMono.le_iff_le hm hm', hF, hF']
  constructor <;> intro h <;> linarith

theorem H_zero (C : PricingCurve) : C.H 0 = 0 := by
  obtain ⟨hm, hF, -⟩ := P_spec C le_rfl
  have : P C 0 = 0 := C.A2_strictMono.injOn hm (zero_mem C) (by rw [hF, C.A1]; simp)
  rw [H_eq, this, neg_zero]

theorem H_strictMono (C : PricingCurve) : StrictMonoOn C.H (Set.Ici 0) := by
  intro x hx x' hx' hlt
  simp only [Set.mem_Ici] at hx hx'
  rw [H_eq, H_eq, neg_lt_neg_iff, ← not_le, P_le_iff C hx hx']
  exact not_le.mpr hlt

/-- Concavity of `F` and `F'(0) = σ0`: increments of `H` on `[0, ∞)` are at most `ρ0` per unit. -/
theorem H_incr_le (C : PricingCurve) {x x' : ℝ} (hx : 0 ≤ x) (hxx : x ≤ x') :
    C.H x' - C.H x ≤ C.ρ0 * (x' - x) := by
  obtain ⟨hσ, hd⟩ := hasDerivAt_σ0 C
  have hx' : 0 ≤ x' := hx.trans hxx
  obtain ⟨hm, hF, hp0⟩ := P_spec C hx
  obtain ⟨hm', hF', -⟩ := P_spec C hx'
  have hpp : P C x' ≤ P C x := (P_le_iff C hx' hx).mpr hxx
  -- σ0 (p - p') ≤ F p - F p'
  have key : C.σ0 * (P C x - P C x') ≤ C.F (P C x) - C.F (P C x') := by
    rcases eq_or_lt_of_le hpp with h | hlt
    · rw [h]; simp
    have hslope : ∀ y ∈ Set.Ioi (-C.b), y < 0 → C.σ0 ≤ (C.F 0 - C.F y) / (0 - y) := by
      intro y hy hy0
      have := C.A2_concave.le_slope_of_hasDerivAt hy (zero_mem C) hy0 hd
      rwa [slope_def_field] at this
    have hs : C.σ0 ≤ (C.F (P C x) - C.F (P C x')) / (P C x - P C x') := by
      rcases eq_or_lt_of_le hp0 with h0 | h0
      · rw [h0]; exact hslope _ hm' (h0 ▸ hlt)
      · exact (hslope _ hm h0).trans
          (C.A2_concave.slope_anti_adjacent hm' (zero_mem C) hlt h0)
    rwa [le_div_iff₀ (sub_pos.mpr hlt)] at hs
  rw [hF, hF'] at key
  rw [H_eq, H_eq, PricingCurve.ρ0]
  rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
  nlinarith

theorem H_concave (C : PricingCurve) : ConcaveOn ℝ (Set.Ici 0) C.H := by
  refine ⟨convex_Ici 0, fun x hx x' hx' θ θ' hθ hθ' hsum => ?_⟩
  simp only [Set.mem_Ici] at hx hx'
  have hc : 0 ≤ θ • x + θ' • x' := by
    simp only [smul_eq_mul]; positivity
  obtain ⟨hm, hF, -⟩ := P_spec C hx
  obtain ⟨hm', hF', -⟩ := P_spec C hx'
  obtain ⟨hmc, hFc, -⟩ := P_spec C hc
  have hconc := C.A2_concave.2 hm hm' hθ hθ' hsum
  have hmix : θ • P C x + θ' • P C x' ∈ Set.Ioi (-C.b) :=
    C.A2_concave.1 hm hm' hθ hθ' hsum
  have hle : P C (θ • x + θ' • x') ≤ θ • P C x + θ' • P C x' := by
    rw [← C.A2_strictMono.le_iff_le hmc hmix]
    refine le_trans ?_ hconc
    rw [hFc, hF, hF']
    simp only [smul_eq_mul]
    nlinarith
  simp only [H_eq, smul_eq_mul] at hle ⊢
  linarith

theorem H_continuous (C : PricingCurve) : ContinuousOn C.H (Set.Ici 0) := by
  refine (LipschitzOnWith.of_dist_le' (K := C.ρ0) fun x hx y hy => ?_).continuousOn
  simp only [Set.mem_Ici] at hx hy
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with h | h
  · have h1 := H_incr_le C hx h
    have h2 := (H_strictMono C).monotoneOn hx hy h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := H_incr_le C hy h
    have h2 := (H_strictMono C).monotoneOn hy hx h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

theorem H_deriv (C : PricingCurve) : HasDerivWithinAt C.H C.ρ0 (Set.Ici 0) 0 := by
  obtain ⟨hσ, hd⟩ := hasDerivAt_σ0 C
  have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext x; simp [lt_iff_le_and_ne, eq_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, hset]
  have hF : Tendsto (slope C.F 0) (𝓝[≠] 0) (𝓝 C.σ0) := hasDerivAt_iff_tendsto_slope.mp hd
  have hcont : Tendsto C.H (𝓝[>] 0) (𝓝 0) := by
    have := (H_continuous C).continuousWithinAt (Set.mem_Ici.mpr le_rfl)
    rw [ContinuousWithinAt, H_zero] at this
    exact this.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have hP : Tendsto (fun x => -C.H x) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using hcont.neg, ?_⟩
    filter_upwards [hpos] with x hx
    have := H_strictMono C (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
    rw [H_zero] at this
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero]
    exact this.ne'
  have hlim := (hF.comp hP).inv₀ hσ.ne'
  rw [PricingCurve.ρ0, one_div]
  refine hlim.congr' ?_
  filter_upwards [hpos] with x hx
  have hHx := H_strictMono C (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  rw [H_zero] at hHx
  obtain ⟨-, hFx, -⟩ := P_spec C hx.le
  simp only [Function.comp, slope_def_field, H_zero, C.A1]
  rw [H_eq, neg_neg, hFx]
  rw [H_eq] at hHx
  rw [sub_zero, sub_zero, sub_zero, sub_zero, inv_div, div_neg, neg_div]

theorem ρ0_pos (C : PricingCurve) : 0 < C.ρ0 := by
  simp [PricingCurve.ρ0, (hasDerivAt_σ0 C).1]

theorem curveX_eq (C : PricingCurve) (M : ℝ) :
    curveX C M = fun x => C.ρ0 * x + (C.H (max x M - M) - C.ρ0 * (max x M - M)) := by
  funext x
  simp only [curveX, spotExtend]
  split_ifs with h
  · rw [max_eq_right h, sub_self, H_zero]; ring
  · rw [max_eq_left (le_of_not_ge h)]; ring

theorem curveX_of_le (C : PricingCurve) {M x : ℝ} (h : x ≤ M) : curveX C M x = C.ρ0 * x := by
  simp [curveX, spotExtend, h]

theorem curveX_strictMono (C : PricingCurve) (M : ℝ) :
    StrictMonoOn (curveX C M) (Set.Ici 0) := by
  have hρ := ρ0_pos C
  intro y hy y' hy' hlt
  simp only [Set.mem_Ici] at hy hy'
  simp only [curveX, spotExtend]
  split_ifs with h1 h2 h2
  · exact mul_lt_mul_of_pos_left hlt hρ
  · have : C.H 0 < C.H (y' - M) :=
      H_strictMono C (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    rw [H_zero] at this
    nlinarith
  · exact absurd (hlt.le.trans h2) h1
  · have : C.H (y - M) < C.H (y' - M) :=
      H_strictMono C (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    linarith

theorem curveX_oneSided (C : PricingCurve) {M : ℝ} (hM : 0 ≤ M) :
    IsOneSidedCurve (curveX C M) := by
  have hρ := ρ0_pos C
  set h : ℝ → ℝ := fun p => C.H p - C.ρ0 * p with hh
  set φ : ℝ → ℝ := fun y => max y M - M with hφ
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => by simp [hφ]
  have heq : curveX C M = fun y => C.ρ0 * y + h (φ y) := curveX_eq C M
  refine ⟨?_, curveX_strictMono C M, ?_, ?_, ?_⟩
  · rw [heq]
    have hcont : ContinuousOn h (Set.Ici 0) :=
      (H_continuous C).sub (continuousOn_const.mul continuousOn_id)
    have hφc : Continuous φ := (continuous_id.max continuous_const).sub continuous_const
    exact (continuousOn_const.mul continuousOn_id).add
      (hcont.comp hφc.continuousOn (fun y _ => hφ0 y))
  · rw [heq]
    have himg : φ '' Set.Ici 0 = Set.Ici 0 := by
      ext p
      simp only [Set.mem_image, Set.mem_Ici]
      constructor
      · rintro ⟨y, -, rfl⟩; exact hφ0 y
      · intro hp
        exact ⟨p + M, by linarith, by simp [hφ, max_eq_left (by linarith : M ≤ p + M)]⟩
    have hlinv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun p : ℝ => C.ρ0 * p) := by
      simpa [smul_eq_mul] using (convexOn_id (convex_Ici (0 : ℝ))).smul hρ.le
    have hcc : ConcaveOn ℝ (Set.Ici 0) h := (H_concave C).sub hlinv
    have hanti : AntitoneOn h (Set.Ici 0) := by
      intro p hp p' hp' hpp
      have := H_incr_le C hp hpp
      simp only [hh]
      linarith
    have hφconv : ConvexOn ℝ (Set.Ici 0) φ :=
      ((convexOn_id (convex_Ici 0)).sup (convexOn_const M (convex_Ici 0))).sub
        (concaveOn_const M (convex_Ici 0))
    have hcomp : ConcaveOn ℝ (Set.Ici 0) (h ∘ φ) := by
      refine ConcaveOn.comp_convexOn ?_ hφconv ?_
      · rw [himg]; exact hcc
      · rw [himg]; exact hanti
    have hlinc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun p : ℝ => C.ρ0 * p) := by
      simpa [smul_eq_mul] using (concaveOn_id (convex_Ici (0 : ℝ))).smul hρ.le
    exact hlinc.add hcomp
  · simp [curveX, spotExtend, hM]
  · refine ⟨C.ρ0, hρ, ?_⟩
    rcases eq_or_lt_of_le hM with rfl | hMpos
    · apply (H_deriv C).congr_of_mem (fun y hy => ?_) (Set.mem_Ici.mpr le_rfl)
      simp only [Set.mem_Ici] at hy
      simp only [curveX, spotExtend]
      split_ifs with h1
      · have : y = 0 := le_antisymm h1 hy
        subst this; simp [H_zero]
      · simp
    · have hlin : HasDerivAt (fun y => C.ρ0 * y) C.ρ0 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul C.ρ0
      apply (hlin.congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [Iio_mem_nhds hMpos] with y hy
      exact curveX_of_le C (le_of_lt hy)

end OtterFact9

open OtterAMM.TwoSided in
theorem solution (C : PricingCurve) (sel : SelRule) (hsel : sel.Admissible)
    (S : Finset Ident) (rep : Ident → Report) (hrep : ValidOn S rep)
    (hdom : ¬ SellYDominated C S rep) :
    C.σ0 * DY C S rep ≤ ∑ j ∈ sellXs S rep, (otter C sel S rep j).1 := by
  have hσ := (OtterFact9.hasDerivAt_σ0 C).1
  have hρ := OtterFact9.ρ0_pos C
  set M := C.σ0 * DY C S rep with hMdef
  set T := sellXs S rep with hT
  set G := curveX C M with hG
  set a := askOf rep with ha
  set q := budgetOf rep with hq
  have hDY : 0 ≤ DY C S rep := by
    unfold DY
    refine Finset.sum_nonneg (fun j hj => ?_)
    have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
    split_ifs
    · exact (hrep j hjS).2
    · exact le_rfl
  have hM : 0 ≤ M := mul_nonneg hσ.le hDY
  have hGc : IsOneSidedCurve G := OtterFact9.curveX_oneSided C hM
  have hTS : ∀ i ∈ T, i ∈ S ∧ (rep i).dir = Dir.sellX := fun i hi => Finset.mem_filter.mp hi
  have haq : ∀ i ∈ T, 0 ≤ a i ∧ 0 ≤ q i := fun i hi => hrep i (hTS i hi).1
  set y := sel G T a q with hy
  have hmax : IsMaxTotalWelfareMax G T a q y := hsel G T a q hGc haq
  have hsum : ∑ i ∈ T, (otter C sel S rep i).1 = ∑ i ∈ T, y i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    obtain ⟨hiS, hdir⟩ := hTS i hi
    simp only [otter, hiS, if_true, hdom, if_false, hdir, vcgAlloc]
    rfl
  rw [hsum]
  by_contra hlt
  push Not at hlt
  set Y := ∑ i ∈ T, y i with hYdef
  have hfeas := hmax.1.1
  have hY0 : 0 ≤ Y := Finset.sum_nonneg (fun i hi => (hfeas i hi).1)
  -- strict domination: σ0·D_Y < D_X
  have hstrict : M < DX C S rep := by
    have h1 : DY C S rep < C.ρ0 * DX C S rep := lt_of_not_ge hdom
    have h2 : C.σ0 * C.ρ0 = 1 := by simp [PricingCurve.ρ0, hσ.ne']
    have := mul_lt_mul_of_pos_left h1 hσ
    rw [← mul_assoc, h2, one_mul] at this
    exact this
  -- some spot-eligible bid is below its budget
  have hex : ∃ i ∈ T, a i ≤ C.ρ0 ∧ y i < q i := by
    by_contra hne
    push Not at hne
    have : DX C S rep ≤ Y := by
      unfold DX
      refine Finset.sum_le_sum (fun i hi => ?_)
      split_ifs with h
      · exact hne i hi h
      · exact (hfeas i hi).1
    linarith
  obtain ⟨i, hiT, hai, hyi⟩ := hex
  set ε := min (q i - y i) (M - Y) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  set y' := Function.update y i (y i + ε) with hy'
  have hY' : ∑ j ∈ T, y' j = Y + ε := by
    rw [hy', Finset.sum_update_of_mem hiT, hYdef, ← Finset.add_sum_erase T y hiT,
      Finset.sdiff_singleton_eq_erase]
    ring
  have hAY' : ∑ j ∈ T, a j * y' j = ∑ j ∈ T, a j * y j + a i * ε := by
    have : ∀ j, a j * y' j = Function.update (fun j => a j * y j) i (a i * (y i + ε)) j := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [hy']
      · simp [hy', hji]
    simp_rw [this]
    rw [Finset.sum_update_of_mem hiT, ← Finset.add_sum_erase T (fun j => a j * y j) hiT,
      Finset.sdiff_singleton_eq_erase]
    ring
  have hfeas' : Feas T q y' := by
    intro j hj
    by_cases hji : j = i
    · subst hji
      simp only [hy', Function.update_self]
      constructor
      · linarith [(hfeas j hj).1]
      · linarith [min_le_left (q j - y j) (M - Y)]
    · simp only [hy', Function.update_of_ne hji]
      exact hfeas j hj
  have hSW : SW G T a y ≤ SW G T a y' := by
    have h1 : G Y = C.ρ0 * Y := OtterFact9.curveX_of_le C (by linarith)
    have h2 : G (Y + ε) = C.ρ0 * (Y + ε) :=
      OtterFact9.curveX_of_le C (by linarith [min_le_right (q i - y i) (M - Y)])
    simp only [SW, hY', hAY', ← hYdef, h1, h2]
    nlinarith
  have hbdd : BddAbove ((SW G T a) '' {z | Feas T q z}) := by
    refine ⟨G (∑ j ∈ T, q j), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 ≤ ∑ j ∈ T, z j := Finset.sum_nonneg (fun j hj => (hz j hj).1)
    have hzq : ∑ j ∈ T, z j ≤ ∑ j ∈ T, q j := Finset.sum_le_sum (fun j hj => (hz j hj).2)
    have hmono : G (∑ j ∈ T, z j) ≤ G (∑ j ∈ T, q j) :=
      hGc.2.1.monotoneOn hz0 (hz0.trans hzq) hzq
    have ha0 : 0 ≤ ∑ j ∈ T, a j * z j :=
      Finset.sum_nonneg (fun j hj => mul_nonneg (haq j hj).1 (hz j hj).1)
    simp only [SW]
    linarith
  have hle : SW G T a y' ≤ W G T a q := le_csSup hbdd ⟨y', hfeas', rfl⟩
  have hwm' : IsWelfareMax G T a q y' :=
    ⟨hfeas', le_antisymm hle (hmax.1.2 ▸ hSW)⟩
  have := hmax.2 y' hwm'
  rw [hY'] at this
  linarith
