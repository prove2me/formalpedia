-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockContactMarkedV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T20:54:28.798163+00:00
-- url     : https://prove2.me/submissions/8cf65c3e-a2f3-4da6-a7ac-09c2b0fa20d8

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hIrreg : IsIrregularFor P X 0 (Set.Ici (0 : Real)))
    (s : NNReal) :
    P {w | excursionInverseClockV2 L s w ≠ ⊤ ∧ X ((excursionInverseClockV2 L s w).untopD 0) w ≠ runningMaximum X ((excursionInverseClockV2 L s w).untopD 0) w} = 0 := by
  obtain ⟨hFilt, hFRC, hMeasL, hAE, hNontriv, hRegen, hRegCase, hIrregCase⟩ := hLocal
  obtain ⟨lam, hlam, marks, hMeasMarks, hExpTail, hIndepMarks, hIndepX, hRepr⟩ := hIrregCase hIrreg
  have hNull : ∀ᵐ ω ∂P, ω ∉ {w | excursionInverseClockV2 L s w ≠ ⊤ ∧ X ((excursionInverseClockV2 L s w).untopD 0) w ≠ runningMaximum X ((excursionInverseClockV2 L s w).untopD 0) w} := by
    filter_upwards [hRepr] with ω hLrep
    intro hmem
    obtain ⟨hNe, hNContact⟩ := hmem
    have hInv : excursionInverseClockV2 L s ω = inverseLocalTime L s ω := rfl
    rw [hInv] at hNe hNContact
    obtain ⟨T0, hT0eq⟩ := WithTop.ne_top_iff_exists.mp hNe
    have hT0u : (inverseLocalTime L s ω).untopD 0 = T0 := by
      have h1 : ((T0 : WithTop NNReal)).untopD 0 = T0 := WithTop.untopD_coe _ _
      rw [hT0eq] at h1
      exact h1
    have hInvDef : inverseLocalTime L s ω = sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | s < L t ω}) := rfl
    rw [hInvDef] at hT0eq
    have hT0le : T0 ≤ T0 + 1 := le_add_of_nonneg_right zero_le
    obtain ⟨hGfin, hGL⟩ := hLrep (T0 + 1)
    have hGmem : ∀ x : NNReal, x ∈ hGfin.toFinset ↔ (0 < x ∧ x ≤ T0 + 1 ∧ X x ω = runningMaximum X x ω) := by
      intro x
      exact Set.Finite.mem_toFinset hGfin
    have hLval : ∀ t : NNReal, t ≤ T0 + 1 → L t ω = ∑ i ∈ Finset.range ((hGfin.toFinset.filter (fun g => g ≤ t)).card + 1), marks i ω := by
      intro t ht
      obtain ⟨hfin, hLt⟩ := hLrep t
      have hcard : hfin.toFinset.card = (hGfin.toFinset.filter (fun g => g ≤ t)).card := by
        congr 1
        apply Finset.ext
        intro x
        rw [Set.Finite.mem_toFinset, Finset.mem_filter, hGmem]
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨h0, hle, hc⟩
          exact ⟨⟨h0, le_trans hle ht, hc⟩, hle⟩
        · rintro ⟨⟨h0, _, hc⟩, hle⟩
          exact ⟨h0, hle, hc⟩
      rw [hLt, hcard]
    have hmono : ∀ a b : NNReal, a ≤ b → b ≤ T0 + 1 → L a ω ≤ L b ω := by
      intro a b hab hbt
      rw [hLval a (le_trans hab hbt), hLval b hbt]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · have hsub : (hGfin.toFinset.filter (fun g => g ≤ a)).card ≤ (hGfin.toFinset.filter (fun g => g ≤ b)).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          obtain ⟨hxG, hxle⟩ := hx
          exact ⟨hxG, le_trans hxle hab⟩
        have hrange : Finset.range ((hGfin.toFinset.filter (fun g => g ≤ a)).card + 1) ⊆ Finset.range ((hGfin.toFinset.filter (fun g => g ≤ b)).card + 1) := by
          intro x hx
          rw [Finset.mem_range] at hx ⊢
          omega
        exact hrange
      · intro i _ _
        exact zero_le
    by_cases hT0 : T0 = 0
    · have hcontact : X T0 ω = runningMaximum X T0 ω := by
        rw [hT0]
        unfold runningMaximum
        rw [Set.Icc_self, Set.image_singleton, csSup_singleton]
      rw [hT0u] at hNContact
      exact hNContact hcontact
    · have hT0pos : 0 < T0 := lt_of_le_of_ne' zero_le hT0
      have hL0 : L 0 ω ≤ s := by
        by_contra hcon
        push_neg at hcon
        have hmem0 : ((0 : NNReal) : WithTop NNReal) ∈ (fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | s < L t ω} := ⟨0, hcon, rfl⟩
        have hle : sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | s < L t ω}) ≤ ((0 : NNReal) : WithTop NNReal) := sInf_le hmem0
        rw [←hT0eq] at hle
        have hle2 : T0 ≤ 0 := WithTop.coe_le_coe.mp hle
        exact hT0 (le_antisymm hle2 zero_le)
      have happrox : ∃ t₁ : NNReal, s < L t₁ ω ∧ t₁ < T0 + 1 := by
        by_contra hcon
        push_neg at hcon
        have hle : ((T0 + 1 : NNReal) : WithTop NNReal) ≤ sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | s < L t ω}) := by
          apply le_sInf
          rintro b ⟨t₁, ht₁, rfl⟩
          exact WithTop.coe_le_coe.mpr (hcon t₁ ht₁)
        rw [←hT0eq] at hle
        have hle2 : T0 + 1 ≤ T0 := WithTop.coe_le_coe.mp hle
        exact absurd hle2 (not_le_of_gt (lt_add_of_pos_right _ zero_lt_one))
      have key : ∀ t : NNReal, t ≤ T0 + 1 → s < L t ω → ∃ g ∈ hGfin.toFinset, s < L g ω ∧ g ≤ t := by
        intro t ht hst
        by_cases hfe : (hGfin.toFinset.filter (fun g => g ≤ t)).Nonempty
        · have hmaxG : (hGfin.toFinset.filter (fun g => g ≤ t)).max' hfe ∈ hGfin.toFinset :=
            (Finset.mem_filter.mp (Finset.max'_mem _ hfe)).1
          have hmaxle : (hGfin.toFinset.filter (fun g => g ≤ t)).max' hfe ≤ t :=
            (Finset.mem_filter.mp (Finset.max'_mem _ hfe)).2
          have hLeq : L ((hGfin.toFinset.filter (fun g => g ≤ t)).max' hfe) ω = L t ω := by
            have e1 := hLval _ (le_trans hmaxle ht)
            have e2 := hLval t ht
            have hrange : Finset.range ((hGfin.toFinset.filter (fun g => g ≤ (hGfin.toFinset.filter (fun g => g ≤ t)).max' hfe)).card + 1) = Finset.range ((hGfin.toFinset.filter (fun g => g ≤ t)).card + 1) := by
              congr 1
              congr 1
              congr 1
              apply Finset.ext
              intro x
              rw [Finset.mem_filter, Finset.mem_filter]
              constructor
              · rintro ⟨hxG, hxle⟩
                exact ⟨hxG, le_trans hxle hmaxle⟩
              · rintro ⟨hxG, hxle⟩
                have hxF : x ∈ hGfin.toFinset.filter (fun g => g ≤ t) := Finset.mem_filter.mpr ⟨hxG, hxle⟩
                exact ⟨hxG, Finset.le_max' _ _ hxF⟩
            rw [e1, e2, hrange]
          exact ⟨_, hmaxG, by rw [hLeq]; exact hst, hmaxle⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hfe
          have hLt : L t ω = L 0 ω := by
            have e1 := hLval t ht
            have e2 := hLval 0 (le_trans zero_le hT0le)
            rw [hfe, Finset.card_empty] at e1
            have h0 : (hGfin.toFinset.filter (fun g => g ≤ 0)).card = 0 := by
              have h0empty : hGfin.toFinset.filter (fun g => g ≤ 0) = ∅ := by
                apply Finset.eq_empty_iff_forall_notMem.mpr
                intro x hx
                rw [Finset.mem_filter] at hx
                obtain ⟨hxG, hxle⟩ := hx
                have hx0 : 0 < x := ((hGmem x).mp hxG).1
                exact absurd hxle (not_le_of_gt hx0)
              rw [h0empty, Finset.card_empty]
            rw [e1, e2, h0]
          rw [hLt] at hst
          exact absurd hst (not_lt_of_ge hL0)
      obtain ⟨t₁, ht₁, ht₁lt⟩ := happrox
      obtain ⟨g₀, hg₀G, hg₀s, hg₀le⟩ := key t₁ (le_of_lt ht₁lt) ht₁
      have hG'ne : (hGfin.toFinset.filter (fun g => s < L g ω)).Nonempty :=
        ⟨g₀, Finset.mem_filter.mpr ⟨hg₀G, hg₀s⟩⟩
      have hcG : (hGfin.toFinset.filter (fun g => s < L g ω)).min' hG'ne ∈ hGfin.toFinset :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hG'ne)).1
      have hcs : s < L ((hGfin.toFinset.filter (fun g => s < L g ω)).min' hG'ne) ω :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hG'ne)).2
      have hccon : X ((hGfin.toFinset.filter (fun g => s < L g ω)).min' hG'ne) ω = runningMaximum X ((hGfin.toFinset.filter (fun g => s < L g ω)).min' hG'ne) ω :=
        ((hGmem _).mp hcG).2.2
      have hcT0 : (hGfin.toFinset.filter (fun g => s < L g ω)).min' hG'ne ≤ T0 + 1 :=
        ((hGmem _).mp hcG).2.1
      have hT0lec : T0 ≤ (hGfin.toFinset.filter (fun g => s < L g ω)).min' hG'ne := by
        have hle : sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | s < L t ω}) ≤ (((hGfin.toFinset.filter (fun g => s < L g ω)).min' hG'ne : NNReal) : WithTop NNReal) :=
          sInf_le ⟨_, hcs, rfl⟩
        rw [←hT0eq] at hle
        exact WithTop.coe_le_coe.mp hle
      have hcleT0 : (hGfin.toFinset.filter (fun g => s < L g ω)).min' hG'ne ≤ T0 := by
        have hle : (((hGfin.toFinset.filter (fun g => s < L g ω)).min' hG'ne : NNReal) : WithTop NNReal) ≤ sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | s < L t ω}) := by
          apply le_sInf
          rintro b ⟨t, ht, rfl⟩
          by_cases htle : t ≤ T0 + 1
          · obtain ⟨g, hgG, hgs, hgle⟩ := key t htle ht
            have hgc : (hGfin.toFinset.filter (fun g => s < L g ω)).min' hG'ne ≤ g :=
              Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hgG, hgs⟩)
            exact WithTop.coe_le_coe.mpr (le_trans hgc hgle)
          · exact WithTop.coe_le_coe.mpr (le_trans hcT0 (not_le.mp htle).le)
        rw [←hT0eq] at hle
        exact WithTop.coe_le_coe.mp hle
      have hT0c : T0 = (hGfin.toFinset.filter (fun g => s < L g ω)).min' hG'ne := le_antisymm hT0lec hcleT0
      have hcontact : X T0 ω = runningMaximum X T0 ω := by
        rw [hT0c]
        exact hccon
      rw [hT0u] at hNContact
      exact hNContact hcontact
  exact (MeasureTheory.measure_eq_zero_iff_ae_notMem.mpr hNull)
