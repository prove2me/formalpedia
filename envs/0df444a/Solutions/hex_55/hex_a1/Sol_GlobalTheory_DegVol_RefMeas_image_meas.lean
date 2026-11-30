-- Prove2me | solution 1 for GlobalTheory.DegVol.RefMeas.image_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:32:31.427531+00:00
-- url     : https://prove2.me/submissions/cc28a5bc-777a-4c61-b8a3-73bd9daa618d

import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMap
import Definitions.hex_e0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureCommonStabilizerCoordsBoxImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory.DegVol.RefCov
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.RefMeas
namespace GlobalTheory.DegVol.RefMeas
theorem _root_.solution {ι X Y Z : Type} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    (μ : Measure X) [SigmaFinite μ] (ν : Measure Z) (c : X → Y) (hc : Measurable c) (hi : Function.Injective c)
    (a : Z → ι → X) (ha : MeasurePreserving a ν (Measure.pi fun _ : ι => μ)) (hai : Function.Injective a)
    (S : Set Z) (hS : MeasurableSet S) :
    MeasurableSet ((fun p v => c (a p v)) '' S) ∧
      Measure.pi (fun _ : ι => μ.map c) ((fun p v => c (a p v)) '' S) = ν S := by
  have he : MeasurableEmbedding c := hc.measurableEmbedding hi
  haveI : SigmaFinite (μ.map c) := he.sigmaFinite_map
  have h1 : MeasurePreserving (fun (q : ι → X) (v : ι) => c (q v)) (Measure.pi fun _ : ι => μ)
      (Measure.pi fun _ : ι => μ.map c) :=
    measurePreserving_pi _ _ fun _ => ⟨hc, rfl⟩
  have h2 : MeasurePreserving (fun (p : Z) (v : ι) => c (a p v)) ν (Measure.pi fun _ : ι => μ.map c) := h1.comp ha
  have hinj : Function.Injective (fun (p : Z) (v : ι) => c (a p v)) := fun p q h =>
    hai (funext fun v => hi (congrFun h v))
  have hm : MeasurableSet ((fun p v => c (a p v)) '' S) := hS.image_of_measurable_injOn h2.measurable hinj.injOn
  refine ⟨hm, ?_⟩
  rw [← h2.measure_preimage hm.nullMeasurableSet, Set.preimage_image_eq _ hinj]
end GlobalTheory.DegVol.RefMeas
