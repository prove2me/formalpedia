-- Prove2me | solution 2 for GlobalTheory.T.height_bounded_of_bounded_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:30.860739+00:00
-- url     : https://prove2.me/submissions/942cc3a2-d01d-4988-80b3-34f2bbd29b23

import Mathlib
import Definitions.hex_6f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntries
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_3f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntriesStatement
import Theorems.hex_51.hex_12.Thm_GlobalTheory_QhtUnip_HeightBound_heightGL_bdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (ι : Type) (g : ι → GL (Fin n) (AE F E)),
    (∀ i j, (fun t => (g t : Matrix (Fin n) (Fin n) (AE F E)) i j) ∈ Bdd F E ι) →
    (∀ i j, (fun t => (((g t)⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) i j) ∈ Bdd F E ι) →
    ∃ K : ℝ≥0, ∀ t, heightGL F (g t) ≤ K := by
  first | exact @GlobalTheory.QhtUnip.HeightBound.heightGL_bdd | exact GlobalTheory.QhtUnip.HeightBound.heightGL_bdd | (intros; apply GlobalTheory.QhtUnip.HeightBound.heightGL_bdd <;> assumption)
end _root_.GlobalTheory.T
