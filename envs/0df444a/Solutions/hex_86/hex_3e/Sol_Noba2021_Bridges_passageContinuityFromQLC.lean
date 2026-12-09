-- Prove2me | solution 1 for Noba2021.Bridges.passageContinuityFromQLC
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:15:26.873047+00:00
-- url     : https://prove2.me/submissions/623b0e24-1d7a-405d-b9bb-8b38cde3dbf8

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_60.hex_ab.Thm_Noba2021_Bridges_passageLeftSequenceCriterion
import Theorems.hex_15.hex_4f.Thm_Noba2021_Bridges_passageRightContinuousInLevel
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Theorems.hex_27.hex_8b.Thm_Noba2021_Bridges_strictPassageContact
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_42.hex_38.Thm_Noba2021_Bridges_immediateAfterContactPassage
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (Y : ℝ≥0 → Ω → ℝ) (hYa : Adapted F Y)
    (hYr : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t)
    (hQL : ∀ (T : Ω → WithTop ℝ≥0) (Tn : ℕ → Ω → WithTop ℝ≥0),
      IsStoppingTime F T → (∀ n, IsStoppingTime F (Tn n)) →
      (∀ ω, Monotone (fun n => Tn n ω)) →
      (∀ ω, Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω))) →
      ∀ᵐ ω ∂P, T ω ≠ ⊤ →
        Tendsto (fun n => Y ((Tn n ω).untopD 0) ω) atTop (𝓝 (Y ((T ω).untopD 0) ω)))
    (hRest : ∀ T : Ω → WithTop ℝ≥0, IsStoppingTime F T →
      ∀ᵐ ω ∂P, T ω ≠ ⊤ →
        firstAbove (fun t (_ : Unit) => Y ((T ω).untopD 0 + t) ω - Y ((T ω).untopD 0) ω) 0 () = 0)
    (a : ℝ) :
    ∀ᵐ ω ∂P, @ContinuousAt ℝ ℝ≥0∞ _ _ (fun b => firstAbove Y b ω) a := by
  let b (n : ℕ) : ℝ := a - ((n:ℝ)+1)⁻¹
  have hb (n : ℕ) : b n < a := sub_lt_self _ (by positivity)
  have hc : Tendsto b atTop (𝓝 a) := by
    have H : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    simpa only [b,sub_zero] using tendsto_const_nhds.sub H (a:=a)
  have hm : Monotone b := by
    intro i j hij
    apply sub_le_sub_left
    exact inv_anti₀ (by positivity) (add_le_add (show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast hij) le_rfl)
  let Tn (n : ℕ) := firstAbove Y (b n)
  let T (ω : Ω) : ℝ≥0∞ := ⨆ n, (Tn n ω : ℝ≥0∞)
  have hTn (n : ℕ) : IsStoppingTime F (Tn n) :=
    Noba2021.Bridges.adaptedStrictPassageStopping M Y _ hYa hYr
  have hT : IsStoppingTime F T := by
    intro t
    have he : {ω | T ω ≤ (t:ℝ≥0∞)} = ⋂ n : ℕ, {ω | Tn n ω ≤ (t:WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_setOf_eq,mem_iInter]
      change (⨆ n, (Tn n ω : ℝ≥0∞)) ≤ (t:ℝ≥0∞) ↔ ∀ n, (Tn n ω : ℝ≥0∞) ≤ (t:ℝ≥0∞)
      exact iSup_le_iff
    change MeasurableSet[F t] {ω | T ω ≤ (t:ℝ≥0∞)}
    rw [he]
    exact MeasurableSet.iInter (fun n => hTn n t)
  have hmo (ω : Ω) : Monotone (fun n => Tn n ω) := by
    intro i j hij
    exact (Noba2021.Bridges.strictPassageOrder Y Y ω _ _ (hm hij) (fun _ => le_rfl)).1
  have hlim (ω : Ω) : Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω)) :=
    tendsto_atTop_iSup (hmo ω)
  filter_upwards [hYr,hQL T Tn hT hTn hmo hlim,hRest T hT] with ω hr hq hR
  let Q (c : ℝ) : ℝ≥0∞ := firstAbove Y c ω
  have hM : Monotone Q := by
    intro x y hxy
    exact (Noba2021.Bridges.strictPassageOrder Y Y ω x y hxy (fun _ => le_rfl)).1
  have hle : T ω ≤ Q a := iSup_le (fun n => hM (hb n).le)
  have hv : T ω = Q a := by
    refine le_antisymm hle ?_
    by_cases hfin : T ω = ⊤
    · rw [hfin]; exact le_top
    · let s := (T ω).untopD 0
      have witness (u : WithTop ℝ≥0) (hu : u ≠ ⊤) :
          u = ((u.untopD (0:ℝ≥0):ℝ≥0):WithTop ℝ≥0) := by
        cases u with
        | top => exact (hu rfl).elim
        | coe r => simp only [WithTop.untopD_coe]
      have hY (n : ℕ) : b n ≤ Y ((Tn n ω).untopD 0) ω := by
        have hn : Tn n ω ≠ ⊤ := ne_top_of_le_ne_top hfin (le_iSup (fun n => Tn n ω) n)
        exact (Noba2021.Bridges.strictPassageContact Y ω (b n) hr).2 _ (witness _ hn)
      have ha : a ≤ Y s ω := le_of_tendsto_of_tendsto hc (hq hfin) (Eventually.of_forall hY)
      have H := Noba2021.Bridges.immediateAfterContactPassage (fun t => Y t ω) s a ha (hR hfin)
      rw [witness _ hfin]
      exact H
  have hLeft := Noba2021.Bridges.passageLeftSequenceCriterion Q hM a b hb hc hv
  have hRight := Noba2021.Bridges.passageRightContinuousInLevel (fun t => Y t ω) a
  change ContinuousAt Q a
  rw [← continuousWithinAt_univ,show (univ:Set ℝ) = Iio a ∪ Ioi a ∪ {a} from by
    ext x
    simp only [mem_univ,mem_union,mem_Ioi,mem_Iio,mem_singleton_iff,true_iff]
    rcases lt_trichotomy x a with hl | he | hg
    · exact Or.inl (Or.inl hl)
    · exact Or.inr he
    · exact Or.inl (Or.inr hg)]
  have hl : ContinuousWithinAt Q (Iio a) a := hLeft
  have hr' : ContinuousWithinAt Q (Ioi a) a := hRight
  exact (hl.union hr').union continuousWithinAt_singleton
