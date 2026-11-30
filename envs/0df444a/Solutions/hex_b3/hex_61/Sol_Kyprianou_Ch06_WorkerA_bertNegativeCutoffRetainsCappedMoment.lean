-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertNegativeCutoffRetainsCappedMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:53:16.582547+00:00
-- url     : https://prove2.me/submissions/c4215b39-bf30-415f-86e6-85f7ec87bd85

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- A sufficiently fine negative cutoff retains half the full capped moment uniformly above a larger cutoff. -/
theorem solution (mu : Measure Real) (e d : Real) (he : 0 < e)
    (hd : 0 < d) (hde : d ≤ e)
    (hfin : ∀ x > 0, (∫⁻ u in Ioi (0 : Real),
      ENNReal.ofReal (min x u) ∂mu) < ⊤)
    (hsmall : (∫⁻ u in Ioo (0 : Real) d, ENNReal.ofReal u ∂mu).toReal ≤
      (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min e u) ∂mu).toReal / 2) :
    ∀ x ≥ e,
      (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu).toReal / 2 ≤
        (∫⁻ u in Ici d, ENNReal.ofReal (min x u) ∂mu).toReal := by
  intro x hx
  let A (x : Real) := ∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu
  let B := ∫⁻ u in Ici d, ENNReal.ofReal (min x u) ∂mu
  let C := ∫⁻ u in Ioo (0 : Real) d, ENNReal.ofReal u ∂mu
  have hdisj : Disjoint (Ioo (0 : Real) d) (Ici d) := by
    exact Set.disjoint_left.mpr fun u hu hu' => (not_le_of_gt hu.2) hu'
  have hunion : Ioo (0 : Real) d ∪ Ici d = Ioi 0 := by
    ext u
    simp only [mem_union,mem_Ioo,mem_Ici,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hd.trans_le h
    · intro hu
      rcases lt_or_ge u d with h|h
      · exact Or.inl ⟨hu,h⟩
      · exact Or.inr h
  have hsum : A x = C+B := by
    dsimp [A,B,C]
    rw [← hunion,lintegral_union measurableSet_Ici hdisj]
    congr 1
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro u hu
    change ENNReal.ofReal (min x u) = ENNReal.ofReal u
    rw [min_eq_right (hu.2.le.trans (hde.trans hx))]
  have hA : A e ≤ A x :=
    lintegral_mono (fun u => ENNReal.ofReal_le_ofReal (min_le_min_right u hx))
  have hBfin : B ≠ ⊤ := by
    have h := hfin x (he.trans_le hx)
    change A x < ⊤ at h
    rw [hsum] at h
    exact (ENNReal.add_lt_top.mp h).2.ne
  have hCfin : C ≠ ⊤ := by
    have h := hfin x (he.trans_le hx)
    change A x < ⊤ at h
    rw [hsum] at h
    exact (ENNReal.add_lt_top.mp h).1.ne
  have hAe : (A e).toReal ≤ (A x).toReal :=
    (ENNReal.toReal_le_toReal (hfin e he).ne (hfin x (he.trans_le hx)).ne).2 hA
  have hreal : (A x).toReal = C.toReal+B.toReal := by
    rw [hsum,ENNReal.toReal_add hCfin hBfin]
  change C.toReal ≤ (A e).toReal/2 at hsmall
  change (A x).toReal/2 ≤ B.toReal
  linarith
