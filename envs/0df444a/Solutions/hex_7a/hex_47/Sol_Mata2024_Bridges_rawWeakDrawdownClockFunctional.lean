-- Prove2me | solution 1 for Mata2024.Bridges.rawWeakDrawdownClockFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:18.424476+00:00
-- url     : https://prove2.me/submissions/2c1754eb-760a-46a9-a932-11a4df3b5242

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_de.hex_e6.Thm_Mata2024_Bridges_positiveLeftApproximationSequence
import Theorems.hex_8b.hex_bd.Thm_Mata2024_Bridges_candidateWeakDrawdownData
import Theorems.hex_8a.hex_ef.Thm_Mata2024_Bridges_rawMeasurableDrawdownEvaluation
import Theorems.hex_a9.hex_6d.Thm_Noba2021_Bridges_measurableReflectedExitFunctional
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_9f.hex_1d.Thm_Kyprianou_Ch09_AppellLane_finiteWeakContact
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b : ℝ) (hb : 0 < b) :
    ∃ (T : (ℝ≥0→ℝ)→ℝ≥0∞) (E : Set (ℝ≥0→ℝ)), Measurable T ∧ MeasurableSet E ∧
      (∀ᵐ ω ∂P, (fun t => M.X t ω) ∈ E) ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 → p∈E →
        T p = sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0,
          b ≤ LevyExtrema.SBA.runSup p s-p s ∧ t=(s:WithTop ℝ≥0)} := by
  obtain ⟨bs,_,hbL,hbM,hbT⟩ := Mata2024.Bridges.positiveLeftApproximationSequence b hb
  obtain ⟨D,S,_,_,_,hS,_,_,hW,hStrict⟩ :=
    Mata2024.Bridges.candidateWeakDrawdownData M b hb bs hbM hbL hbT
  let G (n : ℕ) := Classical.choose
    (Noba2021.Bridges.measurableReflectedExitFunctional 0 (bs n) le_rfl)
  let T (p : ℝ≥0→ℝ) := ⨆ n, G n p
  have hmT : Measurable T := Measurable.iSup fun n => (Classical.choose_spec
    (Noba2021.Bridges.measurableReflectedExitFunctional 0 (bs n) le_rfl)).1
  have hG (p : ℝ≥0→ℝ) (hP : IsCadlag p) (h0 : p 0=0) (n : ℕ) :
      G n p = Noba2021.firstAbove (fun s (_ : Unit) => LevyExtrema.SBA.runSup p s-p s) (bs n) () := by
    have H (s : ℝ≥0) : 0 ≤ LevyExtrema.SBA.runSup p s :=
      ((Noba2021.Bridges.runningSupForCadlag p hP h0).2.1 s).2
    simpa only [max_eq_right (H _)] using (Classical.choose_spec
      (Noba2021.Bridges.measurableReflectedExitFunctional 0 (bs n) le_rfl)).2 p hP h0
  obtain ⟨A,hmA,hA⟩ := Mata2024.Bridges.rawMeasurableDrawdownEvaluation
  let E := {p : ℝ≥0→ℝ | T p = ⊤ ∨ b ≤ A (p,(T p).toNNReal)}
  have hE : MeasurableSet E := (measurableSet_eq_fun hmT measurable_const).union
    (measurableSet_le measurable_const (hmA.comp (measurable_id.prodMk
      (ENNReal.measurable_toNNReal.comp hmT))))
  refine ⟨T,E,hmT,hE,?_,?_⟩
  · filter_upwards [hW,hStrict,M.levy.cadlag_ae] with ω ho hs hp
    let p : ℝ≥0→ℝ := fun t => M.X t ω
    let R (t : ℝ≥0) := LevyExtrema.SBA.runSup p t-p t
    have h0 : p 0=0 := congrFun M.levy.start_zero ω
    have hR (t : ℝ≥0) : D t ω=R t := by
      have H := ((Noba2021.Bridges.runningSupForCadlag p hp h0).2.1 t).2
      have he := (hs b hb.le).1 t
      simp only [upper,Kyprianou.Ch03.reflectedSup,sub_self] at he
      change b-(max 0 (LevyExtrema.SBA.runSup p t)-p t)=b-D t ω at he
      rw [max_eq_right H] at he
      dsimp [R]
      linarith
    have he (n : ℕ) : G n p = Noba2021.firstAbove D (bs n) ω := by
      rw [hG p hp h0]
      unfold Noba2021.firstAbove
      congr 1; ext s
      simp only [hR,R]
    have hM : Monotone (fun n => G n p) := by
      intro i j hij
      change G i p ≤ G j p
      rw [hG p hp h0,hG p hp h0]
      apply sInf_le_sInf
      rintro s ⟨u,hu,hh,rfl⟩
      exact ⟨u,hu,(hbM hij).trans_lt hh,rfl⟩
    have hEq : T p = S ω := tendsto_nhds_unique (tendsto_atTop_iSup hM)
      ((hS ω).congr (fun n => (he n).symm))
    have hW' : S ω = sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, b ≤ R s ∧ t=(s:WithTop ℝ≥0)} := by
      rw [← ho.2,weakBelow]
      congr 1
      ext t
      simp only [ho.1,hR,sub_nonpos]
    change T p=⊤ ∨ b ≤ A (p,(T p).toNNReal)
    by_cases hfin : T p = ⊤
    · exact Or.inl hfin
    · right
      rw [hA p hp h0]
      have hRc (t : ℝ≥0) : ContinuousWithinAt R (Ici t) t :=
        ((Noba2021.Bridges.runningSupForCadlag p hp h0).2.2 t).sub (hp t).1
      have hT : (T p : WithTop ℝ≥0) = ((T p).toNNReal : WithTop ℝ≥0) := by
        cases hh : (T p : WithTop ℝ≥0)
        · exact (hfin hh).elim
        · rfl
      exact Kyprianou.Ch09.AppellLane.finiteWeakContact R b (T p).toNNReal
        (hRc _) (hW'.symm.trans (hEq.symm.trans hT))
  · intro p hp h0 he
    let R (t : ℝ≥0) := LevyExtrema.SBA.runSup p t-p t
    let W : Set (WithTop ℝ≥0) := {t | ∃ s : ℝ≥0, b ≤ R s ∧ t=(s:WithTop ℝ≥0)}
    have hn (s : ℝ≥0) (hs : b ≤ R s) : 0 < s := by
      by_contra hn
      have hz : s=0 := le_antisymm (not_lt.mp hn) bot_le
      rw [hz] at hs
      have E : R 0=0 := by
        dsimp [R,LevyExtrema.SBA.runSup]
        rw [Icc_self,image_singleton,csSup_singleton,sub_self]
      exact hb.not_ge (E ▸ hs)
    have hle : (T p : WithTop ℝ≥0) ≤ sInf W := by
      apply iSup_le
      intro n
      rw [hG p hp h0 n]
      apply le_sInf
      rintro t ⟨s,hs,rfl⟩
      exact sInf_le ⟨s,hn s hs,(hbL n).trans_le hs,rfl⟩
    apply le_antisymm hle
    rcases he with he|he
    · rw [he]; exact le_top
    · rw [hA p hp h0] at he
      by_cases htop : T p=⊤
      · rw [htop]; exact le_top
      · have ht : (T p : WithTop ℝ≥0) = ((T p).toNNReal : WithTop ℝ≥0) := by
          cases hh : (T p : WithTop ℝ≥0)
          · exact (htop hh).elim
          · rfl
        exact sInf_le ⟨_,he,ht⟩
