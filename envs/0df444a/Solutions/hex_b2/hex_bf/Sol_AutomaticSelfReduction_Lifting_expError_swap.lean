-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.expError_swap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:12:00.620359+00:00
-- url     : https://prove2.me/submissions/482a6a9e-e5b6-4d72-b1a7-707261abc06f

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local
open MeasureTheory
namespace SWPAux
open AutomaticSelfReduction.Lifting
variable {S : Type} {n Δ δ : ℕ}
def swapω (G : Instance n Δ δ) (ω : Rand S G) : Rand S G.swap := (ω.1, (ω.2.2, ω.2.1))
theorem states_swap (G : Instance n Δ δ) (ω : Rand S G) (t : ℕ) :
    states G.swap (swapω G ω) t = ((states G ω t).2, (states G ω t).1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show (_, _) = (_, _)
    rw [states, ih]
    rfl
variable [MeasurableSpace S]
noncomputable def swapE (G : Instance n Δ δ) : Rand S G ≃ᵐ Rand S G.swap :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl S) MeasurableEquiv.prodComm
theorem swapE_apply (G : Instance n Δ δ) (ω : Rand S G) : swapE G ω = swapω G ω := rfl
theorem map_swap (μ : Measure S) (G : Instance n Δ δ) :
    (randMeasure μ G).map (swapE G) = randMeasure μ G.swap := by
  ext s hs
  rw [Measure.map_apply (swapE G).measurable hs]
  unfold randMeasure
  rw [Measure.prod_apply ((swapE G).measurable hs), Measure.prod_apply hs]
  apply lintegral_congr
  intro x
  have hm : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
  have h := (Measure.prod_swap (μ := Measure.pi fun _ : Fin G.nW => privateMeasure Δ)
    (ν := Measure.pi fun _ : Fin G.nB => privateMeasure δ))
  refine Eq.trans ?_ (congrArg (fun m => m (Prod.mk x ⁻¹' s)) h)
  exact (Measure.map_apply measurable_swap hm).symm
end SWPAux
open AutomaticSelfReduction.Lifting SWPAux in
theorem solution {S : Type} [MeasurableSpace S] (μ : Measure S)
    {L : Type} [DecidableEq L] {n Δ δ T : ℕ} (P' : Problem L δ Δ) (A' : Algorithm S L δ Δ T)
    (G : Instance n Δ δ) :
    expError P' μ A' G.swap =
      ∫⁻ ω, ((whiteError P' G.swap (fun e : Fin G.nB × Fin δ =>
                A'.rule ω.1 ((states G ω T).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) +
              blackError P' G.swap (fun e : Fin G.nB × Fin δ =>
                A'.rule ω.1 ((states G ω T).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) : ℕ) : ENNReal)
        ∂(randMeasure μ G) := by
  unfold expError
  rw [← map_swap μ G, lintegral_map_equiv]
  apply lintegral_congr
  intro ω
  rw [swapE_apply]
  unfold output
  rw [states_swap]
  rfl
