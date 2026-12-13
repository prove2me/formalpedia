-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvBandOccupationAboveRaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:06:20.006376+00:00
-- url     : https://prove2.me/submissions/afdbbe65-4fe6-4b93-a5f5-e23929490fa0

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_89.hex_34.Thm_RefractedLevy2010_Bridges_bvBandOccupationShifted
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 < q)
    (hb : 0 ≤ b) (hba : b < a) (hbx : b ≤ x) (hxa : x ≤ a)
    (V : ℝ → ℝ) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (B : Set ℝ) (hB : MeasurableSet B) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (p : ℝ → ℝ)
    (hp : occupation P U q (fun ω => min (lower U 0 ω) (upper U a ω)) B = ENNReal.ofReal (p x))
    (hRestart : ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A →
        (∀ ω, T ω < min (lower U 0 ω) (upper U a ω) → ω ∈ A) →
        (∀ ω ∈ A, T ω ≤ min (lower U 0 ω) (upper U a ω) ∧ T ω < ⊤) →
        let K := fun ω => min (lower U 0 ω) (upper U a ω)
        occupation P U q K B = occupation P U q (fun ω => min (T ω) (K ω)) B +
          ENNReal.ofReal (∫ ω in A, Real.exp (-q*(T ω).toReal)*p (U (T ω).toNNReal ω) ∂P)) :
    ENNReal.ofReal (p x) =
      (∫⁻ y in B, ENNReal.ofReal (baseDensity V (a-b) (x-b) (y-b))) +
        ENNReal.ofReal (∫ ω in {ω | lower U b ω < upper U a ω},
          Real.exp (-q*(lower U b ω).toReal)*p (U (lower U b ω).toNNReal ω) ∂P) := by
  let T := lower U b
  let H := upper U a
  let A := {ω | T ω < H ω}
  let L := lower U 0
  have hTs : IsStoppingTime 𝓕 T := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 b).2
  have hHs : IsStoppingTime 𝓕 H := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 a).1
  have hAm : MeasurableSet[hTs.measurableSpace] A := by
    have he : A = ({ω | T ω ≤ H ω} : Set Ω) \ {ω | T ω = H ω} := by
      ext ω; change T ω < H ω ↔ T ω ≤ H ω ∧ T ω ≠ H ω; exact lt_iff_le_and_ne
    rw [he]
    exact (hTs.measurableSet_le_stopping_time hHs).diff (hTs.measurableSet_eq_stopping_time hHs)
  have hTL (ω : Ω) : T ω ≤ L ω := by
    apply le_iInf₂
    intro t ht
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht.1,ht.2.trans_le hb⟩)
  have ha (ω : Ω) (H : T ω < min (L ω) (upper U a ω)) : ω ∈ A := (lt_min_iff.mp H).2
  have hb' (ω : Ω) (Hw : ω ∈ A) : T ω ≤ min (L ω) (H ω) ∧ T ω < ⊤ :=
    ⟨le_min (hTL ω) (show T ω ≤ H ω from (show T ω < H ω from Hw).le),
      (show T ω < H ω from Hw).trans_le le_top⟩
  have hcut := hRestart T hTs A hAm ha hb'
  have hcutoff : (fun ω => min (T ω) (min (L ω) (H ω))) = fun ω => min (T ω) (H ω) := by
    funext ω; rw [← min_assoc,min_eq_left (hTL ω)]
  change occupation P U q (fun ω => min (L ω) (H ω)) B =
      occupation P U q (fun ω => min (T ω) (min (L ω) (H ω))) B + _ at hcut
  rw [hcutoff,Bridges.bvBandOccupationShifted X δ b q a x hδ hBV hq.le hba hbx hxa V hV B hB U hU] at hcut
  exact hp.symm.trans hcut
