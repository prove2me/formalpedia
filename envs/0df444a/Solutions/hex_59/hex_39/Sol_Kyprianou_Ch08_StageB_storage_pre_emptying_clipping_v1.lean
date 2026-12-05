-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.storage_pre_emptying_clipping_v1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:20:50.30146+00:00
-- url     : https://prove2.me/submissions/bf1f95e8-f86e-4d6b-bfda-297feac45171

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Theorems.hex_4e.hex_52.Thm_Kyprianou_Ch08_StorageV2_storage_complementary_clipping_through_first_empty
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

theorem solution : storage_preEmptying_clippingObligation := by
  intro Ω mΩ P iP D x c hx hxc S
  have hc : 0 < c := hx.trans hxc
  filter_upwards [S.goodAlmostSure] with ω hω
  let τ := cappedEmptyingTime S.toCappedStorage ω
  let E : Set ℝ≥0 := {u | 0 < u ∧ S.workload u ω ≤ 0}
  have hτ : τ = ⨅ u ∈ E, (u : WithTop ℝ≥0) := by
    change sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ S.workload u ω ≤ 0} = _
    apply le_antisymm
    · refine le_iInf fun u => le_iInf fun hu => sInf_le ?_
      exact ⟨u, hu.1, rfl, hu.2⟩
    · refine le_sInf ?_
      rintro _ ⟨u, hu, rfl, hy⟩
      exact iInf_le_of_le u (iInf_le _ (show u ∈ E from ⟨hu, hy⟩))
  have hY0 : S.workload 0 ω = x := by
    rw [S.balance 0 ω hω, S.lowerInitiallyZero ω hω, S.upperInitiallyZero ω hω]
    rw [D.levy.start_zero]
    simp
  have hPosBefore (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < τ) : 0 < S.workload t ω := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with he | hp
    · simpa [← he, hY0] using hx
    · by_contra! hY
      have ht' : τ ≤ (t : WithTop ℝ≥0) := by
        rw [hτ]
        exact iInf_le_of_le t (iInf_le _ (show t ∈ E from ⟨hp, hY⟩))
      exact ht.not_ge ht'
  obtain ⟨L, hL, hμ⟩ := regulatorStieltjes_eq_stieltjes S.lowerRegulator ω
    (S.lowerMonotone ω hω) (fun s => ((S.regulatorWorkloadCadlag ω hω).2.1 s).1)
  have hLower0 (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < τ) :
      S.lowerRegulator t ω = 0 := by
    have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆
        {u : ℝ | 0 ≤ u ∧ 0 < S.workload u.toNNReal ω} := by
      intro u hu
      have hut : u.toNNReal ≤ t := by simpa using Real.toNNReal_mono hu.2
      exact ⟨hu.1.le, hPosBefore u.toNNReal ((WithTop.coe_le_coe.mpr hut).trans_lt ht)⟩
    have hm := measure_mono (μ := storageRegulatorStieltjes S.lowerRegulator ω) hsub
    rw [S.lowerPostContact ω hω, hμ, L.measure_Ioc, hL] at hm
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, S.lowerInitiallyZero ω hω,
      sub_zero] at hm
    have hnon : 0 ≤ S.lowerRegulator t ω := by
      simpa only [S.lowerInitiallyZero ω hω] using S.lowerMonotone ω hω 0 t zero_le
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hm)) hnon
  have hBefore (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < τ) :
      S.workload t ω = c - reflectAtInf D.X (c - x) t ω := by
    have hh := storage_complementary_clipping_through_first_empty P D.X x c hc S ω hω t
      (fun s hs => Or.inl (hLower0 s ((WithTop.coe_le_coe.mpr hs).trans_lt ht)))
    rwa [hLower0 t ht, sub_zero] at hh
  refine ⟨le_antisymm ?_ ?_, hBefore⟩
  · unfold tauWeakAbove
    refine le_sInf ?_
    rintro _ ⟨t, _, rfl, hy⟩
    by_contra! hlt
    have hpos := hPosBefore t hlt
    rw [hBefore t hlt] at hpos
    linarith
  · change tauWeakAbove (reflectAtInf D.X (c - x)) c ω ≤ τ
    by_cases htop : τ = ⊤
    · rw [htop]
      exact le_top
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp htop
    have hne : E.Nonempty := by
      have h : (⨅ u ∈ E, (u : WithTop ℝ≥0)) < ⊤ := by rw [← hτ, ← ha]; exact WithTop.coe_lt_top a
      obtain ⟨u, hu⟩ := iInf_lt_iff.mp h
      obtain ⟨huE, _⟩ := iInf_lt_iff.mp hu
      exact ⟨u, huE⟩
    have hbd : BddBelow E := ⟨0, fun _ _ => zero_le⟩
    have hinf : sInf E = a := WithTop.coe_injective <| calc
      (↑(sInf E) : WithTop ℝ≥0) = ⨅ u ∈ E, (u : WithTop ℝ≥0) := WithTop.coe_sInf hne hbd
      _ = τ := hτ.symm
      _ = ↑a := ha.symm
    have hsub : E ⊆ Ici a := fun u hu => hinf ▸ csInf_le hbd hu
    have hcl : a ∈ closure E := hinf ▸ csInf_mem_closure hne hbd
    have hhit : S.workload a ω ≤ 0 := by
      have hrc := ((S.regulatorWorkloadCadlag ω hω).1 a).1
      have hh := (hrc.mono hsub).mem_closure hcl (t := Iic 0) (fun _ hu => hu.2)
      simpa [isClosed_Iic.closure_eq] using hh
    have he : S.workload a ω = 0 := le_antisymm hhit (S.range a ω hω).1
    have ha0 : 0 < a := by
      by_contra! h
      have h0 : a = 0 := le_antisymm h zero_le
      rw [h0, hY0] at he
      exact hx.ne' he
    have hh := storage_complementary_clipping_through_first_empty P D.X x c hc S ω hω a
      (by
        intro s hs
        rcases eq_or_lt_of_le hs with h | h
        · exact Or.inr (h ▸ he)
        · exact Or.inl (hLower0 s (ha ▸ WithTop.coe_lt_coe.mpr h)))
    have hlo : 0 ≤ S.lowerRegulator a ω := by
      simpa only [S.lowerInitiallyZero ω hω] using S.lowerMonotone ω hω 0 a zero_le
    have hhitRef : c ≤ reflectAtInf D.X (c - x) a ω := by linarith
    rw [← ha]
    exact sInf_le ⟨a, ha0, rfl, hhitRef⟩
