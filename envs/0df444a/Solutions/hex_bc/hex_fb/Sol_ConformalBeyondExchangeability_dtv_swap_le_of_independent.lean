-- Prove2me | solution 1 for ConformalBeyondExchangeability.dtv_swap_le_of_independent
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:44:57.514843+00:00
-- url     : https://prove2.me/submissions/96d9c66f-eeb2-41eb-b799-fdae74b3eb37

import Mathlib
import Definitions.hex_7e.hex_3e.Def_ConformalBeyondExchangeability_Basic

open MeasureTheory

namespace ConformalBeyondExchangeability

theorem _root_.solution {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Fin (n + 1) → Measure (X × ℝ)) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n) :
    tvDist (Measure.pi μ) ((Measure.pi μ).map (swapData i.castSucc)) ≤
        2 * tvDist (μ i.castSucc) (μ (Fin.last n)) - tvDist (μ i.castSucc) (μ (Fin.last n)) ^ 2 ∧
      2 * tvDist (μ i.castSucc) (μ (Fin.last n)) - tvDist (μ i.castSucc) (μ (Fin.last n)) ^ 2 ≤
        2 * tvDist (μ i.castSucc) (μ (Fin.last n)) := by
  classical
  have common_bound {E : Type _} [MeasurableSpace E] (P Q C : Measure E)
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsFiniteMeasure C]
      (hP : C ≤ P) (hQ : C ≤ Q) : tvDist P Q ≤ 1 - C.real Set.univ := by
    unfold tvDist
    refine csSup_le ?_ ?_
    · exact ⟨|P.real ∅ - Q.real ∅|, ∅, MeasurableSet.empty, rfl⟩
    rintro _ ⟨A, hA, rfl⟩
    have mono {U V : Measure E} [IsFiniteMeasure V] (h : U ≤ V) (s : Set E) :
        U.real s ≤ V.real s := ENNReal.toReal_mono (measure_ne_top _ _) (h s)
    have h1 := mono hP A
    have h2 := mono hQ A
    have h3 := mono hP Aᶜ
    have h4 := mono hQ Aᶜ
    simp only [measureReal_compl hA, probReal_univ (μ := P), probReal_univ (μ := Q)] at h3 h4
    rw [abs_le]
    constructor <;> linarith
  let u := i.castSucc
  let v := Fin.last n
  have huv : u ≠ v := Fin.castSucc_ne_last i
  let P := μ u
  let Q := μ v
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  let C := P.restrict s + Q.restrict sᶜ
  have cp : C ≤ P := by
    calc
      _ ≤ P.restrict s + P.restrict sᶜ := add_le_add le_rfl hs.ge_on_compl
      _ = P := Measure.restrict_add_restrict_compl hs.measurableSet
  have cq : C ≤ Q := by
    calc
      _ ≤ Q.restrict s + Q.restrict sᶜ := add_le_add hs.le_on le_rfl
      _ = Q := Measure.restrict_add_restrict_compl hs.measurableSet
  let d := tvDist P Q
  have mass : C.real Set.univ = 1 - d := by
    have h := common_bound P Q C cp cq
    have hb : BddAbove {r | ∃ A : Set (X × ℝ), MeasurableSet A ∧ r = |P.real A - Q.real A|} := by
      refine ⟨1, ?_⟩
      rintro _ ⟨A, _, rfl⟩
      rw [abs_le]
      constructor <;> linarith [measureReal_le_one (μ := P) (s := A), measureReal_le_one (μ := Q) (s := A), measureReal_nonneg (μ := P) (s := A), measureReal_nonneg (μ := Q) (s := A)]
    have hd : |P.real s - Q.real s| ≤ d := le_csSup hb ⟨s, hs.measurableSet, rfl⟩
    have hc : C.real Set.univ = P.real s + Q.real sᶜ := by
      simp [C, Measure.real, ENNReal.toReal_add]
    rw [measureReal_compl hs.measurableSet, probReal_univ (μ := Q)] at hc
    change d ≤ _ at h
    linarith [neg_abs_le (P.real s - Q.real s)]
  let F := fun j : Fin (n+1) => if j = u ∨ j = v then C else μ j
  haveI : ∀ j, IsFiniteMeasure (F j) := by
    intro j
    dsimp [F]
    split <;> infer_instance
  have hF : ∀ j, F j ≤ μ j := by
    intro j
    by_cases hj : j = u ∨ j = v
    · rcases hj with rfl | rfl <;> simp [F, cp, cq, P, Q] at *
    · simp [F, hj]
  let G := fun j => μ (Equiv.swap u v j)
  have hG : ∀ j, F j ≤ G j := by
    intro j
    by_cases h : j = u
    · subst j
      simpa [G, F] using cq
    by_cases h' : j = v
    · subst j
      simpa [G, F] using cp
    simp [G, F, h, h', Equiv.swap_apply_of_ne_of_ne h h']
  have monoPi (N : Fin (n+1) → Measure (X × ℝ)) (hh : ∀ j, F j ≤ N j) :
      Measure.pi F ≤ Measure.pi N := by
    apply Measure.le_iff.mpr
    intro A hA
    have hh' : (Measure.pi F).toOuterMeasure ≤ OuterMeasure.pi (fun j => (N j).toOuterMeasure) := by
      apply OuterMeasure.le_pi.mpr
      intro s _
      change Measure.pi F _ ≤ ∏ j, N j (s j)
      rw [Measure.pi_pi]
      exact Finset.prod_le_prod' fun j _ => hh j _
    conv_rhs => rw [Measure.pi, toMeasure_apply _ _ hA]
    exact hh' A
  have map_eq : (Measure.pi μ).map (swapData u) = Measure.pi G := by
    have he := Measure.pi_map_piCongrLeft (β := fun _ : Fin (n+1) => X × ℝ) (Equiv.swap u v) G
    have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => X × ℝ) (Equiv.swap u v)) = swapData u := by
      funext z j
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, swapData, swapIdx, v]
    rw [e] at he
    simpa [G] using he
  have prodmass : (Measure.pi F).real Set.univ = (C.real Set.univ)^2 := by
    rw [Measure.real, Measure.pi_univ]
    have eqf : (fun j => F j Set.univ) = fun j => (if j = u then C Set.univ else 1) * (if j = v then C Set.univ else 1) := by
      funext j
      by_cases h : j = u <;> by_cases h' : j = v <;> simp_all [F]
    change (∏ j, (fun j => F j Set.univ) j).toReal = _
    rw [eqf, Finset.prod_mul_distrib]
    simp [Measure.real, pow_two]
  refine ⟨?_, sub_le_self _ (sq_nonneg _)⟩
  rw [map_eq]
  have hh := common_bound (Measure.pi μ) (Measure.pi G) (Measure.pi F) (monoPi μ hF) (monoPi G hG)
  rw [prodmass, mass] at hh
  change _ ≤ 2*d - d^2
  linarith

end ConformalBeyondExchangeability
