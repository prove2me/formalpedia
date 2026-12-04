-- Prove2me | solution 1 for coupledLethalFirstOccurrenceV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:13:34.228146+00:00
-- url     : https://prove2.me/submissions/10538f2e-37a4-4d74-9ee2-a3d0b5f2b157

import Theorems.hex_df.hex_63.Thm_normalizeLethalAtomicRepresentationOffMeasurableNullSetV9
import Theorems.hex_6f.hex_62.Thm_firstLethalAtomMeasurableFromBoundedWindowHitTestsV9
import Theorems.hex_54.hex_1a.Thm_measurableFirstAtomOfFiniteLethalPointRepresentationV9
import Theorems.hex_46.hex_d5.Thm_firstLethalTailMarkEventFactorsThroughRestrictedMeasureV9
import Theorems.hex_4f.hex_73.Thm_locallyFiniteFirstAtomMatchesMarkedPoissonInfimumV9
import Theorems.hex_8d.hex_87.Thm_finiteLethalTimeMarkPoissonRectangleLawV9
import Theorems.hex_e6.hex_3f.Thm_positiveKillingFirstPointMatchesEveryTerminalMarkTestV9
import Theorems.hex_7f.hex_19.Thm_finiteRateLethalFirstPointTailMarkFactorisationV9
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Theorems.hex_18.hex_48.Thm_Kyprianou_Ch06_markedPoissonFirstArrivalSurvivalAndRestriction
import Theorems.hex_c7.hex_e3.Thm_Kyprianou_Ch06_markedPoissonPositiveRateFirstMarkIndependence
import Theorems.hex_8d.hex_42.Thm_abstractPoissonFiniteDisjointCountsV9
import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Theorems.hex_79.hex_62.Thm_finiteAtomicRectangleCountsAreMarkedPoissonV9
import Theorems.hex_a4.hex_9d.Thm_firstLocallyFiniteMarkDetectedByCountableRacesV9
import Theorems.hex_5b.hex_90.Thm_zeroExcursionKillingGivesEternalLifeAndNoTerminalMarkV9
open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
private theorem atomicMeasureMeasurableCountEncardV10
    {E : Type} [MeasurableSpace E] (A S : Set E) (hS : MeasurableSet S)
    :
    (Measure.sum (fun a : A => Measure.dirac a.val)) S = ((A ∩ S).encard : ENNReal) := by
  classical
  rw [Measure.sum_apply _ hS]
  have hD (a : A) : Measure.dirac a.val S =
      {a : A | a.val ∈ S}.indicator (fun _ => (1 : ENNReal)) a := by
    rw [Measure.dirac_apply' _ hS]
    by_cases hk : a.val ∈ S <;> simp [hk]
  simp_rw [hD]
  rw [← tsum_subtype]
  let e : {a : A // a.val ∈ S} ≃ ↑(A ∩ S) := {
    toFun a := ⟨a.val.val,a.val.property,a.property⟩
    invFun a := ⟨⟨a.val,a.property.1⟩,a.property.2⟩
    left_inv a := rfl
    right_inv a := rfl }
  calc
    (∑' (_ : {a : A // a.val ∈ S}), (1 : ENNReal)) =
        ∑' (_ : ↑(A ∩ S)), (1 : ENNReal) := e.tsum_eq (fun _ : ↑(A ∩ S) => (1 : ENNReal))
    _ = _ := ENNReal.tsum_set_one _
private theorem finiteAtomicCountsAndHitsOnHalfOpenRectanglesV9
    {E : Type} [MeasurableSpace E] (S : Set (NNReal × E)) (M : Measure (NNReal × E))
    (hp : ∀ a ∈ S, 0 < a.1) (hf : ∀ t, {a ∈ S | a.1 ≤ t}.Finite)
    (hM : M = Measure.sum (fun a : S => Measure.dirac a.val)) :
    (∀ s t (B : Set E), MeasurableSet B →
      M (Ioc s t ×ˢ B) = ((S ∩ (Ioc s t ×ˢ B)).ncard : ENNReal)) ∧
    (∀ t (B : Set E), MeasurableSet B →
      (M (Ioc 0 t ×ˢ B) ≠ 0 ↔ ∃ a ∈ S, a.1 ≤ t ∧ a.2 ∈ B)) := by
  classical
  have ff (s t) (B : Set E) : (S ∩ (Ioc s t ×ˢ B)).Finite :=
    (hf t).subset (fun a ha => ⟨ha.1,ha.2.1.2⟩)
  have h (s t) (B : Set E) (hB : MeasurableSet B) :
      M (Ioc s t ×ˢ B) = ((S ∩ (Ioc s t ×ˢ B)).ncard : ENNReal) := by
    rw [hM,atomicMeasureMeasurableCountEncardV10 S _ (measurableSet_Ioc.prod hB),← (ff s t B).cast_ncard_eq]
    rfl
  refine ⟨h,?_⟩
  intro t B hB
  rw [h _ _ _ hB,Nat.cast_ne_zero,Nat.pos_iff_ne_zero.symm,Set.ncard_pos (ff _ _ _)]
  exact ⟨fun ⟨a,ha,⟨_,ht⟩,hb⟩ => ⟨a,ha,ht,hb⟩,fun ⟨a,ha,ht,hb⟩ => ⟨a,ha,⟨hp a ha,ht⟩,hb⟩⟩
private theorem completeLethalRacesForSelectedAtomV9
    (S : Set (NNReal × ExcursionMarkV2)) (M : Measure (NNReal × ExcursionMarkV2))
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I) (hs : ∀ a ∈ S, a.2 ∈ I)
    (hf : ∀ t, {a ∈ S | a.1 ≤ t}.Finite)
    (hi : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b)
    (hh : ∀ t : NNReal, ∀ B : Set ExcursionMarkV2, MeasurableSet B →
      (M (Ioc 0 t ×ˢ B) ≠ 0 ↔ ∃ a ∈ S, a.1 ≤ t ∧ a.2 ∈ B))
    (F : Option (NNReal × ExcursionMarkV2)) (he : F = none ↔ S = ∅)
    (hm : ∀ a, F = some a → a ∈ S ∧ ∀ b ∈ S, a.1 ≤ b.1)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l) :
    let L := F.elim (⊤:WithTop NNReal) (fun a => (a.1 : WithTop NNReal))
    let J := F.map Prod.snd
    (∀ t : NNReal, (t:WithTop NNReal) < L ↔ M (Ioc 0 t ×ˢ I) = 0) ∧
    (J = none ↔ L = ⊤) ∧
    (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J ∈ Option.some '' B ↔ ∃ k,
      M (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ M (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0)) := by
  classical
  dsimp only
  have hB (t : NNReal) (B : Set ExcursionMarkV2) (mb : MeasurableSet B) :
      M (Ioc 0 t ×ˢ (I ∩ B)) ≠ 0 ↔ ∃ a ∈ S, a.1 ≤ t ∧ a.2 ∈ B := by
    rw [hh t _ (hI.inter mb)]
    exact ⟨fun ⟨a,ha,ht,_,hb⟩ => ⟨a,ha,ht,hb⟩,fun ⟨a,ha,ht,hb⟩ => ⟨a,ha,ht,hs a ha,hb⟩⟩
  have hZ (t : NNReal) : M (Ioc 0 t ×ˢ I) = 0 ↔ ¬∃ a ∈ S, a.1 ≤ t := by
    have H := not_congr (hh t I hI)
    simp only [not_ne_iff] at H
    rw [H]
    exact not_congr ⟨fun ⟨a,ha,ht,_⟩ => ⟨a,ha,ht⟩,fun ⟨a,ha,ht⟩ => ⟨a,ha,ht,hs a ha⟩⟩
  have hBZ (t : NNReal) (B : Set ExcursionMarkV2) (mb : MeasurableSet B) :
      M (Ioc 0 t ×ˢ (I ∩ Bᶜ)) = 0 ↔ ¬∃ a ∈ S, a.1 ≤ t ∧ a.2 ∉ B := by
    simpa only [not_ne_iff,mem_compl_iff] using not_congr (hB t Bᶜ mb.compl)
  cases F with
  | none =>
    have emp := he.mp rfl
    refine ⟨fun t => ?_,iff_of_true rfl rfl,fun B mb => ?_⟩
    · rw [hZ]
      simp [emp]
      exact WithTop.coe_lt_top _
    · simp [hB _ _ mb,emp]
  | some a =>
    obtain ⟨ha,hmn⟩ := hm a rfl
    refine ⟨fun t => ?_,iff_of_false (by simp) WithTop.coe_ne_top,fun B mb => ?_⟩
    · change (t:WithTop NNReal) < (a.1:WithTop NNReal) ↔ _
      rw [WithTop.coe_lt_coe,hZ]
      exact ⟨fun h ⟨b,hb,hbt⟩ => (not_le_of_gt h) ((hmn b hb).trans hbt),
        fun h => lt_of_not_ge fun h' => h ⟨a,ha,h'⟩⟩
    · have eb : Option.some a.2 ∈ Option.some '' B ↔ a.2 ∈ B := by simp
      change Option.some a.2 ∈ _ ↔ _
      simpa only [eb,hB _ _ mb,hBZ _ _ mb] using
        firstLocallyFiniteMarkDetectedByCountableRacesV9 S hf hi a ha hmn v hv B
theorem solution
    {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] (term : Ω → Option ExcursionMarkV2)
    (hTerm : Measurable term)
    (q : ℝ) (hq : 0 ≤ q) (hZero : q = 0 → ∀ᵐ w ∂P, term w = none)
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (ν : Measure ExcursionMarkV2) [IsFiniteMeasure ν]
    (hMass : ν univ = ENNReal.ofReal q)
    (hν : ∀ B : Set ExcursionMarkV2, MeasurableSet B →
      ν B = ENNReal.ofReal q * P {w | term w ∈ Option.some '' B})
    (τ : Measure NNReal) [SFinite τ] (hτ : ∀ s t : NNReal, s ≤ t → τ (Ioc s t) = (↑(t-s):ENNReal))
    (R : Measure W) [IsProbabilityMeasure R] (N : W → Measure (NNReal × ExcursionMarkV2))
    (hN : Measurable N) (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 R (τ.prod ν) N)
    (hAtoms : ∀ᵐ w ∂ R, ∃ A : Set (NNReal × ExcursionMarkV2),
      (∀ a ∈ A, 0 < a.1 ∧ a.2 ∈ I) ∧ (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      (∀ t : NNReal, {a ∈ A | a.1 ≤ t}.Finite) ∧ N w = Measure.sum (fun a : A => Measure.dirac a.val))
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l) :
    ∃ (L : W → WithTop NNReal) (J : W → Option ExcursionMarkV2), Measurable L ∧ Measurable J ∧
      (∀ᵐ w ∂ R, (∀ t : NNReal, (t : WithTop NNReal) < L w ↔ N w (Ioc 0 t ×ˢ I) = 0) ∧
        (J w = none ↔ L w = ⊤) ∧
        (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J w ∈ Option.some '' B ↔ ∃ k,
          N w (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ N w (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0))) ∧
      (∀ (t : NNReal) (C : Set (Option ExcursionMarkV2)), MeasurableSet C →
        ∃ H : Set (Measure (NNReal × ExcursionMarkV2)), MeasurableSet H ∧
          {w | (t:WithTop NNReal) < L w ∧ J w ∈ C} =ᵐ[R] N ⁻¹' H) ∧
      (∀ (t : NNReal) (C : Set (Option ExcursionMarkV2)), MeasurableSet C →
        R {w | (t : WithTop NNReal) < L w ∧ J w ∈ C} =
          ENNReal.ofReal (Real.exp (-q*(t:ℝ))) * P {w | term w ∈ C}) := by
  classical
  obtain ⟨M,S,hM,heq,hs⟩ := normalizeLethalAtomicRepresentationOffMeasurableNullSetV9 R N hN I hAtoms
  have cnt (w : W) := finiteAtomicCountsAndHitsOnHalfOpenRectanglesV9 (S w) (M w)
    (fun a ha => ((hs w).1 a ha).1) (hs w).2.2.1 (hs w).2.2.2
  have hit (t : NNReal) (B : Set ExcursionMarkV2) (hB : MeasurableSet B) :
      MeasurableSet {w | ∃ a ∈ S w, a.1 ≤ t ∧ a.2 ∈ B} := by
    have e : {w | ∃ a ∈ S w, a.1 ≤ t ∧ a.2 ∈ B} = {w | M w (Ioc 0 t ×ˢ B) = 0}ᶜ := by
      ext w
      exact ((cnt w).2 t B hB).symm
    rw [e]
    exact (((Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp hM) (measurableSet_singleton _)).compl
  obtain ⟨F,fe,fm,hT,hJ⟩ := measurableFirstAtomOfFiniteLethalPointRepresentationV9 S
    (fun w => (hs w).2.2.1) (fun w => (hs w).2.1) hit v hv
  let T (w : W) : WithTop NNReal := match F w with | none => ⊤ | some a => a.1
  let J (w : W) := (F w).map Prod.snd
  have hmT : Measurable T := hT
  have hmJ : Measurable J := hJ
  have cert (w : W) :=
    completeLethalRacesForSelectedAtomV9 (S w) (M w) I hI (fun a h => ((hs w).1 a h).2)
      (hs w).2.2.1 (hs w).2.1 (cnt w).2 (F w) (fe w) (fm w) v hv
  have Te (w : W) : (F w).elim (⊤:WithTop NNReal) (fun a => (a.1:WithTop NNReal)) = T w := by
    cases H : F w <;> unfold T <;> rw [H] <;> rfl
  have hw : ∀ᵐ w ∂ R, (∀ t : NNReal, (t : WithTop NNReal) < T w ↔ N w (Ioc 0 t ×ˢ I) = 0) ∧
      (J w = none ↔ T w = ⊤) ∧
      (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J w ∈ Option.some '' B ↔ ∃ k,
          N w (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ N w (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0)) := by
    filter_upwards [heq] with w ew
    rw [←ew,←Te w]
    exact cert w
  refine ⟨T,J,hmT,hmJ,hw,firstLethalTailMarkEventFactorsThroughRestrictedMeasureV9 R N T J I hI v
    (hw.mono (fun w h => ⟨h.1,h.2.2⟩)),?_⟩
  let C (w : W) (t : NNReal) (B : Set ExcursionMarkV2) := {a ∈ S w | a.1 ≤ t ∧ a.2 ∈ B}.ncard
  have hC : IsMarkedPoissonPointProcess R ν C := by
    apply finiteAtomicRectangleCountsAreMarkedPoissonV9 R ν M S hM
      (fun w a ha => ((hs w).1 a ha).1) (fun w => (hs w).2.2.1) (fun w => (cnt w).1)
    intro k a b B c hB hd
    have h := finiteLethalTimeMarkPoissonRectangleLawV9 R ν τ hτ N hPRM k a b B c hB hd
    apply Eq.trans _ h
    apply measure_congr
    filter_upwards [heq] with w ew
    exact congrArg (fun μ : Measure (NNReal × ExcursionMarkV2) => ∀ i, μ (Ioc (a i) (b i) ×ˢ B i) = (c i : ENNReal)) ew
  have fs (w : W) := locallyFiniteFirstAtomMatchesMarkedPoissonInfimumV9 (S w) (F w)
    (fun a ha => ((hs w).1 a ha).1) (hs w).2.2.1 (fe w) (fm w)
  have hσ (w : W) : T w = sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | 0 < t ∧ 0 < C w t univ}) := by
    have g (x : Option (NNReal × ExcursionMarkV2)) (h0 : x = none ↔ S w = ∅)
        (h1 : ∀ a, x = some a → a ∈ S w ∧ ∀ b ∈ S w, a.1 ≤ b.1) :
        x.elim (⊤:WithTop NNReal) (fun a => (a.1:WithTop NNReal)) =
          sInf ((fun t : NNReal => (t:WithTop NNReal)) '' {t | 0 < t ∧ 0 < C w t univ}) := by
      cases x with
      | none => exact (locallyFiniteFirstAtomMatchesMarkedPoissonInfimumV9 (S w) none
          (fun a ha => ((hs w).1 a ha).1) (hs w).2.2.1 h0 h1).1.symm
      | some a => exact (locallyFiniteFirstAtomMatchesMarkedPoissonInfimumV9 (S w) (some a)
          (fun a ha => ((hs w).1 a ha).1) (hs w).2.2.1 h0 h1).1.symm
    exact (Te w).symm.trans (g (F w) (fe w) (fm w))
  have hfirst : ∀ᵐ w ∂ R, (T w = ⊤ → J w = none) ∧
      (T w ≠ ⊤ → ∃ e : ExcursionMarkV2, J w = some e ∧ 0 < C w ((T w).untopD 0) {e}) := by
    exact Eventually.of_forall fun w => by
      rw [hσ w]
      refine ⟨(fs w).2.1,fun h => ?_⟩
      obtain ⟨e,he,_,hc⟩ := (fs w).2.2 h
      exact ⟨e,he,hc⟩
  by_cases hz : q = 0
  · have surv : SurvivalLaw R T 0 := by
      have hr : ∀ᵐ w ∂ R,
          let σ := sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | 0 < t ∧ 0 < C w t univ})
          (σ = ⊤ → J w = none) ∧ (σ ≠ ⊤ → ∃ x, J w = some x ∧ x ∈ (univ : Set ExcursionMarkV2) ∧
            0 < C w (σ.untopD 0) {x}) := by
        filter_upwards [hfirst] with w h
        dsimp only
        rw [← hσ w]
        simpa using h
      intro t
      have e := (markedPoissonFirstArrivalSurvivalAndRestriction R ν C univ J hC
        MeasurableSet.univ (measure_lt_top _ _) hr).1 t
      have e' : (fun w => sInf ((fun u : NNReal => (u:WithTop NNReal)) '' {u | 0 < u ∧ 0 < C w u univ})) = T :=
        funext fun w => (hσ w).symm
      change R {w | (t:WithTop NNReal) < (fun w => sInf ((fun u : NNReal => (u:WithTop NNReal)) ''
        {u | 0 < u ∧ 0 < C w u univ})) w} = _ at e
      rw [e'] at e
      simpa only [hMass,hz,ENNReal.ofReal_zero,ENNReal.toReal_zero,zero_mul,neg_zero] using e
    have ht0 := zeroExcursionKillingGivesEternalLifeAndNoTerminalMarkV9 R T J hmT surv
      (hw.mono (fun w h => h.2.1.mpr))
    intro t B hB
    have er : {w | (t:WithTop NNReal) < T w ∧ J w ∈ B} =ᵐ[R] {w : W | (none:Option ExcursionMarkV2) ∈ B} := by
      filter_upwards [ht0] with w h
      apply propext
      change (_ ∧ _) ↔ _
      rw [h.1,h.2]
      exact and_iff_right (WithTop.coe_lt_top t)
    have ep : {w | term w ∈ B} =ᵐ[P] {w : Ω | (none:Option ExcursionMarkV2) ∈ B} := by
      filter_upwards [hZero hz] with w h
      exact congrArg (fun x : Option ExcursionMarkV2 => x ∈ B) h
    rw [measure_congr er,measure_congr ep,hz]
    by_cases h : (none : Option ExcursionMarkV2) ∈ B <;> simp [h]
  · have pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    have masspos : 0 < ν univ := by rw [hMass]; exact ENNReal.ofReal_pos.mpr pos
    apply positiveKillingFirstPointMatchesEveryTerminalMarkTestV9 P R term J T hTerm hmJ q pos ν hMass hν
    intro t B hB
    have hr := finiteRateLethalFirstPointTailMarkFactorisationV9 R ν C T J hC hσ hfirst masspos t B hB
    simpa only [hMass,ENNReal.toReal_ofReal hq] using hr
