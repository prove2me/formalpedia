-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P73.information_spectrum_complement
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T22:11:30.097106+00:00
-- url     : https://prove2.me/submissions/30e44ca6-85c5-490f-b932-17066d7ce688

import Mathlib
import Definitions.hex_38.hex_db.Def_QAlgorithms_Papers_Independent_Intake100_P73

set_option autoImplicit false

open Filter
open scoped BigOperators ENNReal Topology

namespace SpectrumBridge3783

open QAlgorithms.Papers.Independent.Intake100.P73
attribute [local instance] Classical.propDecidable Classical.decEq

/-! ## Step 0: jointEvent total mass and pair split. -/

private lemma jointEvent_add_compl {X Y : Type*} (W : X → Y → ℝ≥0∞)
    (hW : IsDiscreteStochastic W) (p : PMF X) (A : X → Y → Prop) :
    (jointEvent W (⇑p) A) + (jointEvent W (⇑p) (fun x y => ¬ A x y)) = 1 := by
  classical
  unfold jointEvent
  have hterm : ∀ x : X, ∀ y : Y,
      (if A x y then p x * W x y else 0)
        + (if (fun x y => ¬ A x y) x y then p x * W x y else 0) = p x * W x y := by
    intro x y
    by_cases h : A x y <;> simp [h]
  rw [← ENNReal.tsum_add]
  refine Eq.trans (tsum_congr ?_) p.tsum_coe
  intro x
  rw [← ENNReal.tsum_add]
  refine Eq.trans (tsum_congr (g := fun y => p x * W x y) ?_) ?_
  · intro y
    by_cases h : A x y <;> simp [h]
  · rw [ENNReal.tsum_mul_left, hW x, mul_one]

private lemma jointEvent_le_one {X Y : Type*} (W : X → Y → ℝ≥0∞)
    (hW : IsDiscreteStochastic W) (p : PMF X) (A : X → Y → Prop) :
    jointEvent W (⇑p) A ≤ 1 := by
  have h := jointEvent_add_compl W hW p A
  rw [← h]
  exact le_self_add

private lemma jointEvent_ne_top {X Y : Type*} (W : X → Y → ℝ≥0∞)
    (hW : IsDiscreteStochastic W) (p : PMF X) (A : X → Y → Prop) :
    jointEvent W (⇑p) A ≠ ∞ := by
  have h := jointEvent_le_one W hW p A
  exact ne_top_of_le_ne_top (by simp) h

/-! ## Step 1: per-k complement. -/

private lemma spectralLow_eq {X Y : ℕ → Type*}
    (W : (k : ℕ) → X k → Y k → ℝ≥0∞) (hW : ∀ k, IsDiscreteStochastic (W k))
    (p : (k : ℕ) → PMF (X k)) (a : ℝ) (k : ℕ) :
    spectralLow W p a k = 1 - informationTailProbability W p a k := by
  classical
  set q : X k → Y k → Prop := fun x y =>
    (a : EReal) < logLikelihood (W k x y) (discreteOutputMixture (W k) (p k) y) / (length k : EReal) with hqdef
  have hcomp : (fun x y => logLikelihood (W k x y) (discreteOutputMixture (W k) (p k) y)
        / (length k : EReal) ≤ (a : EReal)) = (fun x y => ¬ q x y) := by
    funext x y
    simp only [hqdef]
    exact propext not_lt.symm
  have hsum := jointEvent_add_compl (W k) (hW k) (p k) q
  have hlow : spectralLow W p a k = (jointEvent (W k) (p k) (fun x y => ¬ q x y)).toReal := by
    unfold spectralLow
    rw [hcomp]
  have htail : informationTailProbability W p a k = (jointEvent (W k) (p k) q).toReal := rfl
  have hfin1 : jointEvent (W k) (p k) q ≠ ∞ := jointEvent_ne_top _ (hW k) _ _
  have hfin2 : jointEvent (W k) (p k) (fun x y => ¬ q x y) ≠ ∞ :=
    jointEvent_ne_top _ (hW k) _ _
  rw [hlow, htail]
  have htoReal : ((jointEvent (W k) (p k) (fun x y => ¬ q x y)).toReal)
      + (jointEvent (W k) (p k) q).toReal = 1 := by
    rw [← ENNReal.toReal_add hfin2 hfin1, add_comm, hsum]
    simp
  linarith

private lemma tail_bounds {X Y : ℕ → Type*}
    (W : (k : ℕ) → X k → Y k → ℝ≥0∞) (hW : ∀ k, IsDiscreteStochastic (W k))
    (p : (k : ℕ) → PMF (X k)) (a : ℝ) :
    (∀ k, 0 ≤ informationTailProbability W p a k)
      ∧ (∀ k, informationTailProbability W p a k ≤ 1)
      ∧ (∀ k, 0 ≤ spectralLow W p a k)
      ∧ (∀ k, spectralLow W p a k ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; exact ENNReal.toReal_nonneg
  · intro k
    have h := jointEvent_le_one (W k) (hW k) (p k) (fun x y => (a : EReal) < logLikelihood (W k x y) (discreteOutputMixture (W k) (p k) y) / (length k : EReal))
    unfold informationTailProbability
    have h2 : (jointEvent (W k) (p k) _).toReal ≤ (1 : ℝ≥0∞).toReal :=
      ENNReal.toReal_mono (by simp) h
    simpa using h2
  · intro k
    rw [spectralLow_eq W hW p a k]
    have hle : informationTailProbability W p a k ≤ 1 := by
      have h := jointEvent_le_one (W k) (hW k) (p k) (fun x y => (a : EReal) < logLikelihood (W k x y) (discreteOutputMixture (W k) (p k) y) / (length k : EReal))
      unfold informationTailProbability
      have h2 : (jointEvent (W k) (p k) _).toReal ≤ (1 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono (by simp) h
      simpa using h2
    linarith
  · intro k
    rw [spectralLow_eq W hW p a k]
    have hnn : 0 ≤ informationTailProbability W p a k := ENNReal.toReal_nonneg
    linarith

/-! ## Step 2: boundedness helpers (values in [0,1]). -/

private lemma bddAbove_aux {u : ℕ → ℝ} (h0 : ∀ k, 0 ≤ u k) (h1 : ∀ k, u k ≤ 1) :
    (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) u :=
  isBoundedUnder_of_eventually_le (Filter.Eventually.of_forall h1)

private lemma bddBelow_aux {u : ℕ → ℝ} (h0 : ∀ k, 0 ≤ u k) (h1 : ∀ k, u k ≤ 1) :
    (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) u :=
  isBoundedUnder_of_eventually_ge (Filter.Eventually.of_forall h0)

private lemma cobddAbove_aux {u : ℕ → ℝ} (h0 : ∀ k, 0 ≤ u k) (h1 : ∀ k, u k ≤ 1) :
    (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·) u :=
  isCoboundedUnder_le_of_eventually_le _ (Filter.Eventually.of_forall h0)

private lemma cobddBelow_aux {u : ℕ → ℝ} (h0 : ∀ k, 0 ≤ u k) (h1 : ∀ k, u k ≤ 1) :
    (atTop : Filter ℕ).IsCoboundedUnder (· ≥ ·) u :=
  IsBoundedUnder.isCoboundedUnder_ge (isBoundedUnder_of_eventually_le (Filter.Eventually.of_forall h1))

/-! ## Step 3: limsup/liminf duality. -/

private lemma limsup_tail {X Y : ℕ → Type*}
    (W : (k : ℕ) → X k → Y k → ℝ≥0∞) (hW : ∀ k, IsDiscreteStochastic (W k))
    (p : (k : ℕ) → PMF (X k)) (a : ℝ) :
    Filter.limsup (informationTailProbability W p a) atTop
      = 1 - Filter.liminf (spectralLow W p a) atTop := by
  have hb := tail_bounds W hW p a
  have hfun : (fun k => (1:ℝ) - spectralLow W p a k) = informationTailProbability W p a := by
    funext k
    rw [spectralLow_eq W hW p a k]
    ring
  have h := limsup_const_sub (atTop : Filter ℕ) (spectralLow W p a) (1:ℝ)
    (cobddBelow_aux hb.2.2.1 hb.2.2.2) (bddBelow_aux hb.2.2.1 hb.2.2.2)
  rw [hfun] at h
  exact h

private lemma liminf_tail {X Y : ℕ → Type*}
    (W : (k : ℕ) → X k → Y k → ℝ≥0∞) (hW : ∀ k, IsDiscreteStochastic (W k))
    (p : (k : ℕ) → PMF (X k)) (a : ℝ) :
    Filter.liminf (informationTailProbability W p a) atTop
      = 1 - Filter.limsup (spectralLow W p a) atTop := by
  have hb := tail_bounds W hW p a
  have hfun : (fun k => (1:ℝ) - spectralLow W p a k) = informationTailProbability W p a := by
    funext k
    rw [spectralLow_eq W hW p a k]
    ring
  have h := liminf_const_sub (atTop : Filter ℕ) (spectralLow W p a) (1:ℝ)
    (bddAbove_aux hb.2.2.1 hb.2.2.2) (cobddAbove_aux hb.2.2.1 hb.2.2.2)
  rw [hfun] at h
  exact h


/-! ## Step 4: monotonicity of tail/lowL in the threshold. -/

private lemma jointEvent_mono {X Y : Type*} {W : X → Y → ℝ≥0∞} {p : PMF X}
    {A B : X → Y → Prop}
    (h : ∀ x y, A x y → B x y) :
    jointEvent W (⇑p) A ≤ jointEvent W (⇑p) B := by
  classical
  unfold jointEvent
  apply ENNReal.tsum_le_tsum
  intro x
  apply ENNReal.tsum_le_tsum
  intro y
  by_cases hA : A x y
  · have hB : B x y := h x y hA
    simp [hA, hB]
  · simp [hA]

private lemma tail_anti {X Y : ℕ → Type*}
    (W : (k : ℕ) → X k → Y k → ℝ≥0∞) (hW : ∀ k, IsDiscreteStochastic (W k))
    (p : (k : ℕ) → PMF (X k)) (upper : Bool) {a b : ℝ} (hab : a ≤ b) :
    (if upper then Filter.limsup (informationTailProbability W p b) atTop
      else Filter.liminf (informationTailProbability W p b) atTop)
    ≤ (if upper then Filter.limsup (informationTailProbability W p a) atTop
      else Filter.liminf (informationTailProbability W p a) atTop) := by
  classical
  have hpt : ∀ k, informationTailProbability W p b k ≤ informationTailProbability W p a k := by
    intro k
    unfold informationTailProbability
    apply ENNReal.toReal_mono (jointEvent_ne_top _ (hW k) _ _)
    apply jointEvent_mono
    intro x y hy
    exact lt_of_le_of_lt (by exact_mod_cast hab) hy
  have hbA := tail_bounds W hW p a
  have hbB := tail_bounds W hW p b
  cases upper with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    exact liminf_le_liminf (Filter.Eventually.of_forall hpt)
      (bddBelow_aux hbB.1 hbB.2.1) (cobddBelow_aux hbA.1 hbA.2.1)
  | true =>
    simp only [if_true]
    exact limsup_le_limsup (Filter.Eventually.of_forall hpt)
      (cobddAbove_aux hbB.1 hbB.2.1) (bddAbove_aux hbA.1 hbA.2.1)

private lemma lowL_mono {X Y : ℕ → Type*}
    (W : (k : ℕ) → X k → Y k → ℝ≥0∞) (hW : ∀ k, IsDiscreteStochastic (W k))
    (p : (k : ℕ) → PMF (X k)) (upper : Bool) {a b : ℝ} (hab : a ≤ b) :
    (if upper then Filter.liminf (spectralLow W p a) atTop
      else Filter.limsup (spectralLow W p a) atTop)
    ≤ (if upper then Filter.liminf (spectralLow W p b) atTop
      else Filter.limsup (spectralLow W p b) atTop) := by
  classical
  have hpt : ∀ k, spectralLow W p a k ≤ spectralLow W p b k := by
    intro k
    unfold spectralLow
    apply ENNReal.toReal_mono (jointEvent_ne_top _ (hW k) _ _)
    apply jointEvent_mono
    intro x y hy
    exact le_trans hy (by exact_mod_cast hab)
  have hbA := tail_bounds W hW p a
  have hbB := tail_bounds W hW p b
  cases upper with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    exact limsup_le_limsup (Filter.Eventually.of_forall hpt)
      (cobddAbove_aux hbA.2.2.1 hbA.2.2.2) (bddAbove_aux hbB.2.2.1 hbB.2.2.2)
  | true =>
    simp only [if_true]
    exact liminf_le_liminf (Filter.Eventually.of_forall hpt)
      (bddBelow_aux hbA.2.2.1 hbA.2.2.2) (cobddBelow_aux hbB.2.2.1 hbB.2.2.2)

/-! ## Step 5: spectrum equality (one boolean), uniform partition argument. -/

private lemma spectrum_eq {X Y : ℕ → Type*}
    (W : (k : ℕ) → X k → Y k → ℝ≥0∞) (hW : ∀ k, IsDiscreteStochastic (W k))
    (p : (k : ℕ) → PMF (X k)) (eps : ℝ) (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (upper : Bool) :
    epsilonInformationSpectrum upper W p eps = complementarySpectrum upper W p eps := by
  classical
  -- tail/low limit abbreviations (as plain expressions matching the defs).
  set tailOf : ℝ → ℝ := fun a => if upper then Filter.limsup (informationTailProbability W p a) atTop
    else Filter.liminf (informationTailProbability W p a) atTop with htailOfdef
  set lowOf : ℝ → ℝ := fun a => if upper then Filter.liminf (spectralLow W p a) atTop
    else Filter.limsup (spectralLow W p a) atTop with hlowOfdef
  have hdual : ∀ a : ℝ, tailOf a = 1 - lowOf a := by
    intro a
    cases upper with
    | false => exact liminf_tail W hW p a
    | true => exact limsup_tail W hW p a
  have hanti : ∀ a b : ℝ, a ≤ b → tailOf b ≤ tailOf a := by
    intro a b hab
    cases upper with
    | false => exact tail_anti W hW p false hab
    | true => exact tail_anti W hW p true hab
  unfold epsilonInformationSpectrum complementarySpectrum
  -- Membership predicate conversions (let-unfolding is definitional).
  have hmemE : ∀ a : ℝ, ((a : EReal) ∈ {v : EReal | ∃ a : ℝ, v = (a : EReal) ∧
        let tail := if upper then Filter.limsup (informationTailProbability W p a) atTop
          else Filter.liminf (informationTailProbability W p a) atTop
        if eps = 1 then tail < 1 else tail ≤ eps})
      ↔ (if eps = 1 then tailOf a < 1 else tailOf a ≤ eps) := by
    intro a
    constructor
    · rintro ⟨a', ha', hcond⟩
      have h1 : a' = a := by exact_mod_cast (EReal.coe_eq_coe_iff.mp ha').symm
      subst h1
      exact hcond
    · intro hcond
      exact ⟨a, rfl, hcond⟩
  have hmemC : ∀ a : ℝ, ((a : EReal) ∈ {v : EReal | ∃ a : ℝ, v = (a : EReal) ∧
        let low := if upper then Filter.liminf (spectralLow W p a) atTop
          else Filter.limsup (spectralLow W p a) atTop
        if eps = 1 then low ≤ 0 else low < 1 - eps})
      ↔ (if eps = 1 then lowOf a ≤ 0 else lowOf a < 1 - eps) := by
    intro a
    constructor
    · rintro ⟨a', ha', hcond⟩
      have h1 : a' = a := by exact_mod_cast (EReal.coe_eq_coe_iff.mp ha').symm
      subst h1
      exact hcond
    · intro hcond
      exact ⟨a, rfl, hcond⟩
  apply le_antisymm
  · -- sInf E ≤ sSup C, by EReal density + partition.
    by_contra hnot
    have hlt : sSup {v : EReal | ∃ a : ℝ, v = (a : EReal) ∧
        let low := if upper then Filter.liminf (spectralLow W p a) atTop
          else Filter.limsup (spectralLow W p a) atTop
        if eps = 1 then low ≤ 0 else low < 1 - eps}
      < sInf {v : EReal | ∃ a : ℝ, v = (a : EReal) ∧
        let tail := if upper then Filter.limsup (informationTailProbability W p a) atTop
          else Filter.liminf (informationTailProbability W p a) atTop
        if eps = 1 then tail < 1 else tail ≤ eps} := not_le.mp hnot
    obtain ⟨d, hd1, hd2⟩ := EReal.exists_between_coe_real hlt
    have hdC : (d : EReal) ∉ {v : EReal | ∃ a : ℝ, v = (a : EReal) ∧
        let low := if upper then Filter.liminf (spectralLow W p a) atTop
          else Filter.limsup (spectralLow W p a) atTop
        if eps = 1 then low ≤ 0 else low < 1 - eps} := by
      intro hd
      exact absurd (le_sSup hd) (not_le.mpr hd1)
    have hdE : (d : EReal) ∉ {v : EReal | ∃ a : ℝ, v = (a : EReal) ∧
        let tail := if upper then Filter.limsup (informationTailProbability W p a) atTop
          else Filter.liminf (informationTailProbability W p a) atTop
        if eps = 1 then tail < 1 else tail ≤ eps} := by
      intro hd
      exact absurd (sInf_le hd) (not_le.mpr hd2)
    -- Partition: d is in C or in E.
    by_cases he : eps = 1
    · by_cases ht : tailOf d < 1
      · apply hdE
        rw [(hmemE d)]
        rw [if_pos he]
        exact ht
      · have hge : (1:ℝ) ≤ tailOf d := le_of_not_gt ht
        apply hdC
        rw [(hmemC d)]
        rw [if_pos he]
        rw [hdual d] at hge
        linarith
    · by_cases ht : tailOf d ≤ eps
      · apply hdE
        rw [(hmemE d)]
        rw [if_neg he]
        exact ht
      · have hgt : eps < tailOf d := lt_of_not_ge ht
        apply hdC
        rw [(hmemC d)]
        rw [if_neg he]
        rw [hdual d] at hgt
        linarith
  · -- sSup C ≤ sInf E: every C-member ≤ every E-member (anti-monotonicity).
    apply sSup_le
    rintro c ⟨a, rfl, ha⟩
    have ha : (if eps = 1 then lowOf a ≤ 0 else lowOf a < 1 - eps) := ha
    apply le_sInf
    rintro e ⟨b, rfl, hb⟩
    have hb : (if eps = 1 then tailOf b < 1 else tailOf b ≤ eps) := hb
    -- goal: (a:EReal) ≤ (b:EReal)
    rw [EReal.coe_le_coe_iff]
    by_contra hba
    have hlt : b < a := lt_of_not_ge hba
    have hle := hanti b a hlt.le
    by_cases he : eps = 1
    · rw [if_pos he] at ha hb
      have hda := hdual a
      linarith
    · rw [if_neg he] at ha hb
      have hda := hdual a
      linarith

theorem information_spectrum_complement_main {X Y : ℕ → Type*}
    (W : (k : ℕ) → X k → Y k → ℝ≥0∞) (hW : ∀ k, IsDiscreteStochastic (W k))
    (p : (k : ℕ) → PMF (X k)) (eps : ℝ) (heps : 0 ≤ eps) (heps1 : eps ≤ 1) :
    epsilonInformationSpectrum false W p eps = complementarySpectrum false W p eps ∧
    epsilonInformationSpectrum true W p eps = complementarySpectrum true W p eps :=
  ⟨spectrum_eq W hW p eps heps heps1 false, spectrum_eq W hW p eps heps heps1 true⟩

end SpectrumBridge3783

theorem solution {X Y : ℕ → Type*}
    (W : (k : ℕ) → X k → Y k → ℝ≥0∞)
    (hW : ∀ k, QAlgorithms.Papers.Independent.Intake100.P73.IsDiscreteStochastic (W k))
    (p : (k : ℕ) → PMF (X k)) (eps : ℝ) (heps : 0 ≤ eps) (heps1 : eps ≤ 1) :
    QAlgorithms.Papers.Independent.Intake100.P73.epsilonInformationSpectrum false W p eps
      = QAlgorithms.Papers.Independent.Intake100.P73.complementarySpectrum false W p eps ∧
    QAlgorithms.Papers.Independent.Intake100.P73.epsilonInformationSpectrum true W p eps
      = QAlgorithms.Papers.Independent.Intake100.P73.complementarySpectrum true W p eps :=
  SpectrumBridge3783.information_spectrum_complement_main W hW p eps heps heps1

#print axioms solution
