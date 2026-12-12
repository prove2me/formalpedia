-- Prove2me | solution 1 for SymBoolFunc.roots_near_minus_one
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:07:11.520309+00:00
-- url     : https://prove2.me/submissions/2c10da91-8344-401d-8264-5b94dc452a94

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore
import Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison
import Theorems.hex_a4.hex_16.Thm_SymBoolFunc_hankel_count_constant
import Theorems.hex_10.hex_ad.Thm_SymBoolFunc_rnm_arith
import Theorems.hex_95.hex_30.Thm_SymBoolFunc_root_count
import Theorems.hex_21.hex_c3.Thm_SymBoolFunc_short_annihilator
import Theorems.hex_a8.hex_a2.Thm_SymBoolFunc_standing_bounds

section

namespace SymBoolFunc

open Filter

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem signWord_eq_one_or {n : ℕ} (F : Profile n) {k : ℤ} (h0 : 0 ≤ k) (hn : k ≤ n) :
    signWord F k = 1 ∨ signWord F k = -1 := by
  have hk : 0 ≤ k ∧ k.toNat ≤ n := ⟨h0, by omega⟩
  simp only [signWord, hk, and_self, dite_true]
  cases F ⟨k.toNat, by omega⟩ <;> simp [boolValue]

/-- For large `Λ`, the central block has length at least `3d - 1`, so a short annihilator
exists (Section 5.1). -/
theorem exists_shortAnnihilator :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S),
      Nonempty (ShortAnnihilator C) := by
  have hc1 : 0 < cOne := by unfold cOne; positivity
  filter_upwards [eventually_ge_atTop (max 1 (3 * CDeg / cOne))] with Λs hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  have hΛ2 : 3 * CDeg / cOne ≤ Λs := le_trans (le_max_right _ _) hΛ
  filter_upwards [eventually_scale_comparison hΛ1] with n hsc
  obtain ⟨hM2, _, _, hΛlo, _, _⟩ := hsc
  intro S C
  have hℓ1 := ellOf_gt_one n
  -- the block is long enough
  have h3d : 3 * C.P.natDegree ≤ C.len := by
    have hdeg := C.degree_le
    have hlen := C.len_ge
    have hu : uZero Λs n = cOne * scaleLam Λs n * (scaleM Λs n : ℝ) ^ 2 * ellOf n := by
      unfold uZero
      rw [show scaleR Λs n = scaleLam Λs n * ellOf n by
        rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp]
      ring
    have hΛd : 3 * CDeg ≤ cOne * Λs := by rw [div_le_iff₀ hc1] at hΛ2; linarith
    have hM0 : (0 : ℝ) ≤ (scaleM Λs n : ℝ) ^ 2 * ellOf n := by positivity
    have h1 : (3 * C.P.natDegree : ℝ) ≤ uZero Λs n := by
      rw [hu]
      calc (3 * C.P.natDegree : ℝ) ≤ 3 * (CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n) := by
            linarith
        _ = 3 * CDeg * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by ring
        _ ≤ cOne * Λs * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ ≤ cOne * scaleLam Λs n * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ = _ := by ring
    exact_mod_cast h1.trans hlen
  have hcent := C.centered
  obtain ⟨A, h1, h2, h3, h4⟩ := short_annihilator C.minimal C.degree_pos C.start (by
    intro i hi
    have hag := C.agree (C.start + i) (by omega) (by omega)
    have hs := signWord_eq_one_or S.F (k := ((C.start + i : ℕ) : ℤ)) (by positivity) (by omega)
    simp only [Standing.Z] at hag
    push_cast at hag hs
    rcases hs with h | h
    · left; rw [h] at hag; exact_mod_cast hag
    · right; rw [h] at hag; exact_mod_cast hag)
  exact ⟨⟨A, h1, h2, h3, h4⟩⟩

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem card_filter_or_le {α : Type*} (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (s : Multiset α) :
    (s.filter fun a ↦ p a ∨ q a).card ≤ (s.filter p).card + (s.filter q).card := by
  have := congrArg Multiset.card (Multiset.filter_add_filter p q s)
  simp only [Multiset.card_add] at this
  omega

theorem standingBoundsHold : StandingBoundsHold standingConsts :=
  Classical.epsilon_spec standing_bounds

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem cOne_pos : 0 < cOne := by unfold cOne; positivity

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

theorem CHank_pos : 0 < CHank := (Classical.epsilon_spec hankel_count_constant).1

theorem card_filter_mono {α : Type*} {s : Multiset α} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ x ∈ s, p x → q x) :
    Multiset.card (s.filter p) ≤ Multiset.card (s.filter q) := by
  have : s.filter p = s.filter (fun x ↦ p x ∧ q x) :=
    Multiset.filter_congr fun x hx ↦ ⟨fun hp ↦ ⟨hp, h x hx hp⟩, And.left⟩
  rw [this]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun x hx ↦ hx.2)

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

/-- An order statistic: if at least `N ≥ 1` elements of `s` are below `β`, some `α < β` has at
least `N` elements of `s` at most `α` and fewer than `N` below `α`. -/
theorem exists_order_stat (s : Multiset ℝ) {N : ℕ} (hN : 1 ≤ N) {β : ℝ}
    (h : N ≤ Multiset.card (s.filter (· < β))) :
    ∃ α, α < β ∧ N ≤ Multiset.card (s.filter (· ≤ α)) ∧
      Multiset.card (s.filter (· < α)) < N := by
  classical
  set F := (s.filter (· < β)).toFinset with hF
  have hFne : F.Nonempty := by
    rw [hF, Multiset.toFinset_nonempty]
    intro h0; rw [h0, Multiset.card_zero] at h; omega
  set G := F.filter (fun θ ↦ N ≤ Multiset.card (s.filter (· ≤ θ))) with hG
  have hGne : G.Nonempty := by
    refine ⟨F.max' hFne, Finset.mem_filter.mpr ⟨F.max'_mem hFne, h.trans ?_⟩⟩
    exact card_filter_mono fun x hx hxβ ↦
      F.le_max' x (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hx, hxβ⟩))
  set α := G.min' hGne with hα
  have hαG : α ∈ G := G.min'_mem hGne
  obtain ⟨hαF, hαN⟩ := Finset.mem_filter.mp hαG
  have hαβ : α < β := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hαF)).2
  refine ⟨α, hαβ, hαN, ?_⟩
  by_contra hcon
  push Not at hcon
  set F' := (s.filter (· < α)).toFinset with hF'
  have hF'ne : F'.Nonempty := by
    rw [hF', Multiset.toFinset_nonempty]
    intro h0; rw [h0, Multiset.card_zero] at hcon; omega
  set θ := F'.max' hF'ne with hθ
  have hθmem := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp (F'.max'_mem hF'ne))
  have hθα : θ < α := hθmem.2
  have hθG : θ ∈ G := by
    refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      (Multiset.mem_filter.mpr ⟨hθmem.1, hθα.trans hαβ⟩), hcon.trans ?_⟩
    exact card_filter_mono fun x hx hxα ↦
      F'.le_max' x (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hx, hxα⟩))
  have := G.min'_le θ hθG
  rw [← hα] at this
  linarith

/-- Lemma `lem:roots-near-minus-one`: for large `Λ`, if `u ≤ n/128` then
`N_all(α_t) ≤ C_N M ℓ`. -/
theorem roots_near_minus_one__sol :
    ∃ CN : ℝ, 0 < CN ∧ ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n)
      (C : CentralData S) (W : WorkingBlock C), (W.u : ℝ) ≤ n / 128 →
      (Nall C.Pc (defectAngle n W.t) : ℝ) ≤ CN * scaleM Λs n * ellOf n := by
  obtain ⟨CL, hCL, hRC⟩ := root_count
  have hCA := standingConsts.CA_pos
  have hCB := standingConsts.CB_pos
  have hCT := standingConsts.CT_pos
  have hCH := CHank_pos
  have hc1 := cOne_pos
  set Cq := max (600 * (standingConsts.CB + 1)) (36 * standingConsts.CA) with hCqdef
  have hCq1 : 600 * (standingConsts.CB + 1) ≤ Cq := le_max_left _ _
  have hCq2 : 36 * standingConsts.CA ≤ Cq := le_max_right _ _
  have hCq0 : 0 < Cq := lt_of_lt_of_le (by positivity) hCq1
  refine ⟨Cq + 2, by positivity, ?_⟩
  filter_upwards [hRC, standingBoundsHold, exists_shortAnnihilator,
    eventually_ge_atTop (max 1 (max (Cq + 3) (max (8 * standingConsts.CT / cOne + 1)
      (max (32 * standingConsts.CT / (cOne * Cq)) (max (2592 * CL * standingConsts.CA ^ 2 / Cq)
        (600 * CHank * standingConsts.CA ^ 2 / Cq ^ 3))))))] with Λs hRC hstb hsa hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  filter_upwards [hRC, hstb, hsa, eventually_scale_comparison hΛ1] with n hRC hstb hsa hsc
  intro S C W hu
  obtain ⟨A⟩ := hsa S C
  obtain ⟨-, ⟨hTb, -⟩, -, hint⟩ := hstb S C W A
  obtain ⟨hM2n, hn1, -, hΛlo, -, hr⟩ := hsc
  by_contra hcon
  push Not at hcon
  have hM2 : (2 : ℝ) ≤ (scaleM Λs n : ℝ) := by exact_mod_cast hM2n
  have hℓ1 : 1 ≤ ellOf n := (ellOf_gt_one n).le
  have hMℓ : 1 ≤ (scaleM Λs n : ℝ) * ellOf n := by nlinarith
  have hΛ' : Λs ≤ scaleLam Λs n := hΛlo
  have hR : scaleR Λs n = scaleLam Λs n * ellOf n := by
    rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]
    field_simp
  set ND : ℕ := ⌈Cq * (scaleM Λs n : ℝ) * ellOf n⌉₊ with hNDdef
  have hND1 : Cq * (scaleM Λs n : ℝ) * ellOf n ≤ ND := Nat.le_ceil _
  have hND2 : (ND : ℝ) < Cq * (scaleM Λs n : ℝ) * ellOf n + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hND1' : 1 ≤ ND := by
    have : (0 : ℝ) < ND := lt_of_lt_of_le (by positivity) hND1
    exact_mod_cast this
  have hNall : ND ≤ Nall C.Pc (defectAngle n W.t) := by
    have : (ND : ℝ) < Nall C.Pc (defectAngle n W.t) := by nlinarith
    exact_mod_cast this.le
  obtain ⟨α₂, hα₂t, hle, hlt⟩ := exists_order_stat (C.Pc.roots.map rootAngle) hND1'
    (β := defectAngle n W.t) (by rw [Multiset.filter_map, Multiset.card_map]; exact hNall)
  rw [Multiset.filter_map, Multiset.card_map] at hle hlt
  have hNα : (Nall C.Pc α₂ : ℝ) < ND := by exact_mod_cast hlt
  -- `α₂ ≥ 0` and the lower bound `ND ≤ A α₂ + 2B`
  have hα₂0 : 0 ≤ α₂ := by
    by_contra h
    push Not at h
    have h0 : Multiset.card (C.Pc.roots.filter ((fun x ↦ x ≤ α₂) ∘ rootAngle)) = 0 := by
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro a _ ha
      have : 0 ≤ rootAngle a := abs_nonneg _
      simp only [Function.comp_apply] at ha
      linarith
    omega
  have hα₂ : (ND : ℝ) ≤ standingConsts.CA * (scaleM Λs n : ℝ) ^ 2 * ellOf n * α₂ +
      2 * (standingConsts.CB * scaleM Λs n * ellOf n) := by
    have h1 := hint 0 α₂ hα₂0
    have h2 : Multiset.card (C.Pc.roots.filter ((fun x ↦ x ≤ α₂) ∘ rootAngle)) ≤
        Multiset.card (C.Pc.roots.filter (fun a ↦ 0 ≤ rootAngle a ∧ rootAngle a ≤ α₂)) :=
      card_filter_mono fun a _ ha ↦ ⟨abs_nonneg _, ha⟩
    have h3 : (ND : ℝ) ≤ Multiset.card
        (C.Pc.roots.filter (fun a ↦ 0 ≤ rootAngle a ∧ rootAngle a ≤ α₂)) := by
      exact_mod_cast hle.trans h2
    linarith
  -- the drift `T ≤ C_T ℓ/(c₁ Λ')`
  have hT0 : 0 ≤ totalDrift C.Pc := Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _
  have hu0 : cOne * (scaleM Λs n : ℝ) ^ 2 * (scaleLam Λs n * ellOf n) ≤ W.u := by
    have := W.long
    rw [uZero, hR] at this
    have hu' : ((n - 2 * W.t : ℕ) : ℝ) = W.u := rfl
    linarith
  have hT : totalDrift C.Pc ≤ standingConsts.CT * ellOf n / (cOne * scaleLam Λs n) := by
    refine hTb.trans ?_
    have hupos : 0 < cOne * (scaleM Λs n : ℝ) ^ 2 * (scaleLam Λs n * ellOf n) := by
      have : 0 < scaleLam Λs n := by linarith
      positivity
    calc standingConsts.CT * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 / W.u
        ≤ standingConsts.CT * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 /
            (cOne * (scaleM Λs n : ℝ) ^ 2 * (scaleLam Λs n * ellOf n)) :=
          div_le_div_of_nonneg_left (by positivity) hupos hu0
      _ = standingConsts.CT * ellOf n / (cOne * scaleLam Λs n) := by
          have : 0 < scaleLam Λs n := by linarith
          field_simp
  have hn : (scaleM Λs n : ℝ) ^ 3 * (scaleLam Λs n * ellOf n) ≤ n := by rw [← hR]; exact hn1
  have hr' : (deficitScale Λs n : ℝ) = scaleLam Λs n * ellOf n * scaleM Λs n := hr
  simp only [max_le_iff] at hΛ
  obtain ⟨-, hΛa, hΛb, hΛc, hΛd, hΛe⟩ := hΛ
  obtain ⟨h1, h2, h3, h4, h5⟩ := rnm_arith hM2 hℓ1 hCA hCB hCH hCL hc1 hCq1 hCq2
    (hΛa.trans hΛ') (hΛb.trans hΛ') (hΛc.trans hΛ') (hΛd.trans hΛ') (hΛe.trans hΛ')
    hND1 hND2 (Nat.cast_nonneg _) hNα hα₂ hn hT0 hT hr'
  have hcount := hRC S C W hu _ α₂ h1 h2 hα₂t.le h3 h4
  set τ := (ND : ℝ) / (36 * (standingConsts.CA * (scaleM Λs n : ℝ) ^ 2 * ellOf n)) with hτ
  have hτ0 : 0 < τ := by
    rw [hτ]
    have : (0 : ℝ) < ND := by exact_mod_cast hND1'
    positivity
  have hsplit : Multiset.card (C.Pc.roots.filter ((fun x ↦ x ≤ α₂) ∘ rootAngle)) ≤
      Multiset.card (C.Pc.roots.filter (fun a ↦ rootAngle a ≤ α₂ - 16 * τ)) +
        Multiset.card (C.Pc.roots.filter
          (fun a ↦ α₂ - 16 * τ ≤ rootAngle a ∧ rootAngle a ≤ α₂)) := by
    refine le_trans (card_filter_mono (q := fun a ↦ rootAngle a ≤ α₂ - 16 * τ ∨
      (α₂ - 16 * τ ≤ rootAngle a ∧ rootAngle a ≤ α₂)) fun a _ ha ↦ ?_)
      (card_filter_or_le _ _ _)
    simp only [Function.comp_apply] at ha
    by_cases h : rootAngle a ≤ α₂ - 16 * τ
    · exact Or.inl h
    · exact Or.inr ⟨(not_le.mp h).le, ha⟩
  have hint2 := hint (α₂ - 16 * τ) α₂ (by linarith)
  have hsplit' : (ND : ℝ) ≤
      Multiset.card (C.Pc.roots.filter (fun a ↦ rootAngle a ≤ α₂ - 16 * τ)) +
        Multiset.card (C.Pc.roots.filter
          (fun a ↦ α₂ - 16 * τ ≤ rootAngle a ∧ rootAngle a ≤ α₂)) := by
    exact_mod_cast hle.trans hsplit
  rw [show α₂ - (α₂ - 16 * τ) = 16 * τ by ring] at hint2
  linarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.roots_near_minus_one__sol := @SymBoolFunc.roots_near_minus_one__sol
