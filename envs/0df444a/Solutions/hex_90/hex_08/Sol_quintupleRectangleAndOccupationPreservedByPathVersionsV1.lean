-- Prove2me | solution 1 for quintupleRectangleAndOccupationPreservedByPathVersionsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:14:56.773229+00:00
-- url     : https://prove2.me/submissions/4b443374-ff0a-42ea-aa13-9d162339be8a

import Mathlib
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped NNReal ENNReal
set_option autoImplicit false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Pi : Measure ℝ)
    (X Xleft Y Yleft : NNReal → Omega → ℝ)
    (hEq : ∀ᵐ w ∂P, (∀ t : NNReal, Y t w = X t w) ∧
      ∀ t : NNReal, 0 < t → Yleft t w = Xleft t w)
    (h0 : ∀ᵐ w ∂P, X 0 w = 0)
    (x : ℝ) (hx : 0 < x) (At As : Set NNReal) (Au Av Ay : Set ℝ)
    (hAu : ∀ u : ℝ, u ∈ Au → 0 < u) :
    let event (A Aleft : NNReal → Omega → ℝ) : Set Omega :=
      {w | let lifetime : Omega → WithTop NNReal := fun _ => ⊤
        let tau := Kyprianou.Ch05.passageFiniteTime A lifetime x w
        let g := lastMaximumContactBeforeUpcrossing A x w
        let high := maximumBeforeUpcrossing A x w
        Kyprianou.Ch05.PassageFinite A lifetime x w ∧
          (tau-g) ∈ At ∧ g ∈ As ∧ (A tau w-x) ∈ Au ∧
          (x-Aleft tau w) ∈ Av ∧ (x-high) ∈ Ay}
    let occ (A Aleft : NNReal → Omega → ℝ) : ENNReal :=
      ∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
        let t := u.toNNReal
        let g := sSup {r : NNReal | r < t ∧ A r w = Kyprianou.Ch06.runningMaximum A r w}
        let high := sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = A r w}
        let d := high - Aleft t w
        if (t-g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
          (x-high) ∈ Ay ∧ (x-high+d) ∈ Av
        then Pi {z : ℝ | 0 < z-(x-high+d) ∧ z-(x-high+d) ∈ Au} else 0 ∂volume ∂P
    P (event X Xleft) = P (event Y Yleft) ∧ occ X Xleft = occ Y Yleft := by
  classical
  dsimp only
  constructor
  · apply measure_congr
    filter_upwards [hEq,h0] with w hw hX0
    obtain ⟨hY,hLeft⟩ := hw
    have hM (r : NNReal) : Kyprianou.Ch06.runningMaximum Y r w =
        Kyprianou.Ch06.runningMaximum X r w := by
      unfold Kyprianou.Ch06.runningMaximum
      simp only [hY]
    let death : Omega → WithTop NNReal := fun _ => ⊤
    let t := Kyprianou.Ch05.passageFiniteTime X death x w
    have hT : Kyprianou.Ch05.strictUpcrossing Y death x w =
        Kyprianou.Ch05.strictUpcrossing X death x w := by
      unfold Kyprianou.Ch05.strictUpcrossing
      simp only [hY]
    have hT' : Kyprianou.Ch05.passageFiniteTime Y death x w = t := by
      unfold Kyprianou.Ch05.passageFiniteTime t
      rw [hT]
      rfl
    have hF : Kyprianou.Ch05.PassageFinite Y death x w ↔
        Kyprianou.Ch05.PassageFinite X death x w := by
      unfold Kyprianou.Ch05.PassageFinite
      rw [hT]
    have hg : lastMaximumContactBeforeUpcrossing Y x w = lastMaximumContactBeforeUpcrossing X x w := by
      unfold lastMaximumContactBeforeUpcrossing
      change sSup {r : NNReal | r < Kyprianou.Ch05.passageFiniteTime Y death x w ∧
        Y r w = Kyprianou.Ch06.runningMaximum Y r w} =
        sSup {r : NNReal | r < t ∧ X r w = Kyprianou.Ch06.runningMaximum X r w}
      simp only [hT',hY,hM]
    have hh : maximumBeforeUpcrossing Y x w = maximumBeforeUpcrossing X x w := by
      unfold maximumBeforeUpcrossing
      change sSup {h : ℝ | ∃ r : NNReal, r < Kyprianou.Ch05.passageFiniteTime Y death x w ∧ h = Y r w} =
        sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}
      simp only [hT',hY]
    let g := lastMaximumContactBeforeUpcrossing X x w
    let H := maximumBeforeUpcrossing X x w
    apply propext
    change (Kyprianou.Ch05.PassageFinite X death x w ∧ (t-g) ∈ At ∧ g ∈ As ∧
        (X t w-x) ∈ Au ∧ (x-Xleft t w) ∈ Av ∧ (x-H) ∈ Ay) ↔
      (Kyprianou.Ch05.PassageFinite Y death x w ∧
        (Kyprianou.Ch05.passageFiniteTime Y death x w-lastMaximumContactBeforeUpcrossing Y x w) ∈ At ∧
        lastMaximumContactBeforeUpcrossing Y x w ∈ As ∧
        (Y (Kyprianou.Ch05.passageFiniteTime Y death x w) w-x) ∈ Au ∧
        (x-Yleft (Kyprianou.Ch05.passageFiniteTime Y death x w) w) ∈ Av ∧
        (x-maximumBeforeUpcrossing Y x w) ∈ Ay)
    rw [hT',hg,hh,hF,hY t]
    by_cases hz : t = 0
    · have hn : (X t w-x) ∉ Au := by
        intro h
        have hp := hAu _ h
        rw [hz,hX0,zero_sub] at hp
        linarith
      simp [hn,g,H]
    · rw [hLeft t (bot_lt_iff_ne_bot.mpr hz)]
  · apply lintegral_congr_ae
    filter_upwards [hEq] with w hw
    obtain ⟨hY,hLeft⟩ := hw
    have hM (r : NNReal) : Kyprianou.Ch06.runningMaximum Y r w =
        Kyprianou.Ch06.runningMaximum X r w := by
      unfold Kyprianou.Ch06.runningMaximum
      simp only [hY]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
    have ht : 0 < u.toNNReal := Real.toNNReal_pos.mpr hu
    simp only [hY,hM,hLeft u.toNNReal ht]
