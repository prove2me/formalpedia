-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.storage_complementary_clipping_through_first_empty
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:19:43.974889+00:00
-- url     : https://prove2.me/submissions/9a7315c6-bc04-4306-bf4d-75a3d59687c7

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Theorems.hex_9c.hex_ef.Thm_Kyprianou_Ch08_StorageV2_one_sided_stieltjes_envelope
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open MeasureTheory Set Filter Function Kyprianou.Ch08 Kyprianou.Ch08.StorageV2
open scoped NNReal ENNReal Topology

private theorem regulatorStieltjes_eq_stieltjes {Ω : Type} (R : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hm : Monotone (fun t => R t ω))
    (hr : ∀ t, ContinuousWithinAt (fun s => R s ω) (Ici t) t) :
    ∃ f : StieltjesFunction ℝ, (⇑f = fun t => R t.toNNReal ω) ∧
      Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes R ω = f.measure := by
  let r : ℝ → ℝ := fun t => R t.toNNReal ω
  have hm' : Monotone r := fun _ _ hab => hm (Real.toNNReal_mono hab)
  refine ⟨hm'.stieltjesFunction, ?_, ?_⟩
  · funext t
    rw [hm'.stieltjesFunction_eq]
    have ht : ContinuousWithinAt r (Ici t) t :=
      (hr t.toNNReal).comp continuous_real_toNNReal.continuousWithinAt
        (fun _ hs => Real.toNNReal_mono hs)
    rw [← hm'.continuousWithinAt_Ioi_iff_rightLim_eq, continuousWithinAt_Ioi_iff_Ici]
    exact ht
  · unfold Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes
    rw [dif_pos hm']

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (x c : ℝ) (hc : 0 < c)
    (S : MinimalCappedStorage P (fun t ω => -X t ω) x c)
    (ω : Ω) (hω : ω ∈ S.good) (t : ℝ≥0)
    (hL : ∀ s ≤ t, S.lowerRegulator s ω = 0 ∨ S.workload s ω = 0) :
    S.workload t ω - S.lowerRegulator t ω = c - reflectAtInf X (c - x) t ω := by
  obtain ⟨R, hR, hμ⟩ := regulatorStieltjes_eq_stieltjes S.upperRegulator ω
    (S.upperMonotone ω hω) (fun s => ((S.regulatorWorkloadCadlag ω hω).2.2 s).1)
  have hR0 : R 0 = 0 := by simpa [hR] using S.upperInitiallyZero ω hω
  let f : ℝ → ℝ := fun s => x - c - X s.toNNReal ω
  have hbal (s : ℝ) :
      S.workload s.toNNReal ω - S.lowerRegulator s.toNNReal ω =
        x - X s.toNNReal ω - R s := by
    rw [S.balance _ ω hω]
    simp only [hR]
    ring
  have hmajor (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) : f s ≤ R s := by
    have hh := (S.range s.toNNReal ω hω).2
    have hbs := hbal s
    have hlo : 0 ≤ S.lowerRegulator s.toNNReal ω := by
      simpa only [S.lowerInitiallyZero ω hω] using
        S.lowerMonotone ω hω 0 s.toNNReal zero_le
    dsimp [f]
    linarith
  have hcontact : R.measure {s : ℝ | 0 ≤ s ∧ s ≤ (t : ℝ) ∧ f s < R s} = 0 := by
    rw [← hμ]
    apply nonpos_iff_eq_zero.mp
    calc
      _ ≤ storageRegulatorStieltjes S.upperRegulator ω
          {s : ℝ | 0 ≤ s ∧ S.workload s.toNNReal ω < c} :=
        measure_mono (by
          intro s (hs : 0 ≤ s ∧ s ≤ (t : ℝ) ∧ f s < R s)
          refine ⟨hs.1, ?_⟩
          rcases hL s.toNNReal (by simpa using Real.toNNReal_mono hs.2.1) with hz | hz
          · have hb := hbal s
            rw [hz, sub_zero] at hb
            rw [hb]
            have hh := hs.2.2
            dsimp [f] at hh
            linarith
          · exact hz ▸ hc)
      _ = 0 := S.upperPostContact ω hω
  have hRt := one_sided_stieltjes_envelope R f (t : ℝ) t.coe_nonneg hR0 hmajor hcontact
  let E := f '' Icc (0 : ℝ) (t : ℝ)
  let F := {z : ℝ | ∃ u : ℝ≥0, u ≤ t ∧ z = X u ω}
  have hE_ne : E.Nonempty := ⟨f 0, mem_image_of_mem _ ⟨le_rfl, t.coe_nonneg⟩⟩
  have hF_ne : F.Nonempty := ⟨X t ω, t, le_rfl, rfl⟩
  have hE_bd : BddAbove E := ⟨R (t : ℝ), by
    rintro _ ⟨s, hs, rfl⟩
    exact (hmajor s hs).trans (R.mono hs.2)⟩
  have hF_bd : BddBelow F := ⟨x - c - R (t : ℝ), by
    rintro z ⟨u, hu, rfl⟩
    have hf := hmajor (u : ℝ) ⟨u.coe_nonneg, by exact_mod_cast hu⟩
    have hRu := R.mono (show (u : ℝ) ≤ (t : ℝ) by exact_mod_cast hu)
    dsimp [f] at hf
    rw [Real.toNNReal_coe] at hf
    linarith⟩
  have hsSup : sSup E = x - c - sInf F := by
    apply le_antisymm
    · refine csSup_le hE_ne ?_
      rintro _ ⟨u, hu, rfl⟩
      have hF : X u.toNNReal ω ∈ F := ⟨u.toNNReal,
        by simpa using Real.toNNReal_mono hu.2, rfl⟩
      have hh := csInf_le hF_bd hF
      dsimp [f]
      linarith
    · suffices hh : x - c - sSup E ≤ sInf F by linarith
      refine le_csInf hF_ne ?_
      rintro _ ⟨u, hu, rfl⟩
      have hh := le_csSup hE_bd (mem_image_of_mem f
        (show (u : ℝ) ∈ Icc (0 : ℝ) (t : ℝ) from ⟨u.coe_nonneg, by exact_mod_cast hu⟩))
      dsimp [f] at hh
      rw [Real.toNNReal_coe] at hh
      linarith
  change R (t : ℝ) = max 0 (sSup E) at hRt
  rw [hsSup] at hRt
  have hh := hbal (t : ℝ)
  rw [Real.toNNReal_coe, hRt] at hh
  change S.workload t ω - S.lowerRegulator t ω = c - (X t ω - min (sInf F) (-(c - x)))
  rw [hh]
  rcases le_total (sInf F) (x - c) with hi | hi
  · rw [max_eq_right (sub_nonneg.mpr hi), min_eq_left (by linarith)]
    ring
  · rw [max_eq_left (sub_nonpos.mpr hi), min_eq_right (by linarith)]
    ring
