-- Prove2me | solution 1 for Kyprianou.Ch06.earlierStoppedClockEvaluationObservableVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:52:12.421138+00:00
-- url     : https://prove2.me/submissions/173fc4bf-f174-4a89-8622-76f5a14fa749

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- An adapted continuous increasing clock at an earlier stopping epoch has
an observable version in the ambient stopped information of the later epoch. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega)
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (L : NNReal → Omega → NNReal)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hpath : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧ Continuous (fun t => L t w))
    (S T : Omega → WithTop NNReal) (hS : IsStopTime F S)
    (hT : IsStopTime F T) (hST : ∀ w, S w ≤ T w) :
    ∃ V : Omega → NNReal,
      @Measurable Omega NNReal (InformationAtStop F T ⊓ m) inferInstance V ∧
      ∀ᵐ w ∂P, S w ≠ ⊤ → V w = L ((S w).untopD 0) w := by
  classical
  have hstrict (q : NNReal) : @MeasurableSet Omega (F q) {w | S w < (q:WithTop NNReal)} := by
    have he : {w | S w < (q:WithTop NNReal)} =
        ⋃ a : ℚ, {w | (Real.toNNReal (a:ℝ)) < q ∧
          S w ≤ ((Real.toNNReal (a:ℝ)):WithTop NNReal)} := by
      ext w
      simp only [mem_ofPred_eq,mem_iUnion]
      constructor
      · intro hw
        obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hw.trans_le le_top))
        rw [← hu] at hw
        have huq : (u:ℝ) < (q:ℝ) := NNReal.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp hw)
        obtain ⟨a,hua,haq⟩ := exists_rat_btwn huq
        have ha : 0 ≤ (a:ℝ) := (NNReal.coe_nonneg u).trans hua.le
        refine ⟨a,?_,?_⟩
        · apply NNReal.coe_lt_coe.mp
          rw [Real.coe_toNNReal _ ha]
          exact haq
        · rw [← hu]
          apply WithTop.coe_le_coe.mpr
          apply NNReal.coe_le_coe.mp
          rw [Real.coe_toNNReal _ ha]
          exact hua.le
      · rintro ⟨a,ha,hs⟩
        exact hs.trans_lt (WithTop.coe_lt_coe.mpr ha)
    rw [he]
    apply MeasurableSet.iUnion
    intro a
    by_cases ha : Real.toNNReal (a:ℝ) < q
    · simp only [ha,true_and]
      exact hF.1 ha.le _ (hS _)
    · simp [ha]
  let G := InformationAtStop F T ⊓ m
  let qtime (a : ℚ) := Real.toNNReal (a:ℝ)
  let f (a : ℚ) (w : Omega) : ENNReal :=
    if (qtime a:WithTop NNReal) ≤ S w then (L (qtime a) w:ENNReal) else 0
  have hf (a : ℚ) : @Measurable Omega ENNReal G inferInstance (f a) := by
    intro B hB
    let q := qtime a
    have he : @MeasurableSet Omega m ((f a) ⁻¹' B) := by
      have hm : @Measurable Omega ENNReal m inferInstance (f a) := by
        apply Measurable.ite
        · have hle : @MeasurableSet Omega (F q) {w | (q:WithTop NNReal) ≤ S w} := by
            have hs := (hstrict q).compl
            convert hs using 1
            ext w
            simp only [mem_ofPred_eq,mem_compl_iff,not_lt]
          exact hF.2 q _ hle
        · exact ((hA q).mono (hF.2 q) le_rfl).coe_nnreal_ennreal
        · exact measurable_const
      exact hm hB
    apply MeasurableSpace.measurableSet_inf.mpr
    refine ⟨?_,he⟩
    apply MeasurableSpace.measurableSet_generateFrom
    intro t
    by_cases hqt : q ≤ t
    · have hfm : @Measurable Omega ENNReal (F t) inferInstance (f a) := by
        apply Measurable.ite
        · have hle : @MeasurableSet Omega (F q)
              {w | (q:WithTop NNReal) ≤ S w} := by
            have hs := (hstrict q).compl
            convert hs using 1
            ext w
            simp only [mem_ofPred_eq,mem_compl_iff,not_lt]
          exact hF.1 hqt _ hle
        · exact ((hA q).mono (hF.1 hqt) le_rfl).coe_nnreal_ennreal
        · exact measurable_const
      exact (hfm hB).inter (hT t)
    · have he' : (f a) ⁻¹' B ∩ {w | T w ≤ (t:WithTop NNReal)} =
          if (0:ENNReal) ∈ B then {w | T w ≤ (t:WithTop NNReal)} else ∅ := by
        ext w
        have hnot (ht : T w ≤ (t:WithTop NNReal)) : ¬ (q:WithTop NNReal) ≤ S w := by
          intro h
          exact hqt (WithTop.coe_le_coe.mp (h.trans ((hST w).trans ht)))
        by_cases ht : T w ≤ (t:WithTop NNReal)
        · have hzero : f a w = 0 := if_neg (hnot ht)
          by_cases hb : (0:ENNReal) ∈ B
          · rw [if_pos hb]
            change (f a w ∈ B ∧ T w ≤ (t:WithTop NNReal)) ↔ T w ≤ (t:WithTop NNReal)
            rw [hzero]
            exact ⟨fun h => h.2,fun h => ⟨hb,h⟩⟩
          · rw [if_neg hb]
            change (f a w ∈ B ∧ T w ≤ (t:WithTop NNReal)) ↔ False
            rw [hzero]
            exact iff_false_intro (fun h => hb h.1)
        · by_cases hb : (0:ENNReal) ∈ B
          · rw [if_pos hb]
            change (f a w ∈ B ∧ T w ≤ (t:WithTop NNReal)) ↔ T w ≤ (t:WithTop NNReal)
            exact ⟨fun h => h.2,fun h => (ht h).elim⟩
          · rw [if_neg hb]
            change (f a w ∈ B ∧ T w ≤ (t:WithTop NNReal)) ↔ False
            exact iff_false_intro (fun h => ht h.2)
      rw [he']
      split_ifs
      · exact hT t
      · exact @MeasurableSet.empty Omega (F t)
  let V (w : Omega) := (⨆ a : ℚ, f a w).toNNReal
  have hVm : @Measurable Omega NNReal G inferInstance V :=
    (Measurable.iSup hf).ennreal_toNNReal
  refine ⟨V,hVm,?_⟩
  filter_upwards [hpath] with w hw
  intro hs
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hs
  have hsup : (⨆ a : ℚ, f a w) = (L u w:ENNReal) := by
    apply le_antisymm
    · apply iSup_le
      intro a
      change (if (qtime a:WithTop NNReal) ≤ S w then (L (qtime a) w:ENNReal) else 0) ≤ _
      split_ifs with ha
      · rw [← hu] at ha
        exact_mod_cast hw.1 (WithTop.coe_le_coe.mp ha)
      · exact bot_le
    · by_contra! h
      let b := ⨆ a : ℚ, f a w
      have hbig : b < (L u w:ENNReal) := h
      have hcont : Continuous (fun t => (L t w:ENNReal)) :=
        ENNReal.continuous_coe.comp hw.2
      have hopen : IsOpen {t : NNReal | b < (L t w:ENNReal)} :=
        isOpen_lt continuous_const hcont
      obtain ⟨eps,heps,hsub⟩ := Metric.isOpen_iff.mp hopen u hbig
      have hq : ∃ a : ℚ, qtime a ≤ u ∧ dist (qtime a) u < eps := by
        by_cases hu0 : u = 0
        · refine ⟨0,?_,?_⟩ <;> simp [qtime,hu0,heps]
        · have hup : 0 < (u:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu0)
          obtain ⟨a,ha,hau⟩ := exists_rat_btwn (show max 0 ((u:ℝ)-eps) < (u:ℝ) from
            max_lt hup (by linarith))
          have ha0 : 0 ≤ (a:ℝ) := ((le_max_left _ _).trans ha.le)
          have hcoe : (qtime a:ℝ) = (a:ℝ) := Real.coe_toNNReal _ ha0
          refine ⟨a,?_,?_⟩
          · apply NNReal.coe_le_coe.mp
            rw [hcoe]
            exact hau.le
          · rw [NNReal.dist_eq,hcoe,abs_of_neg (sub_neg.mpr hau)]
            linarith [le_max_right (0:ℝ) ((u:ℝ)-eps)]
      obtain ⟨a,ha,had⟩ := hq
      have hv : b < (L (qtime a) w:ENNReal) := hsub had
      have hfa : f a w = (L (qtime a) w:ENNReal) := by
        dsimp only [f]
        rw [if_pos (hu ▸ WithTop.coe_le_coe.mpr ha)]
      exact (not_lt_of_ge (hfa ▸ le_iSup (fun a => f a w) a)) hv
  change (⨆ a : ℚ, f a w).toNNReal = L ((S w).untopD 0) w
  rw [hsup,ENNReal.toNNReal_coe,← hu,WithTop.untopD_coe]
