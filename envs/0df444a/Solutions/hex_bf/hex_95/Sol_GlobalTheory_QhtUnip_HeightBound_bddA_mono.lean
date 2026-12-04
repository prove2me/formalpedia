-- Prove2me | solution 1 for GlobalTheory.QhtUnip.HeightBound.bddA_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:30:54.733795+00:00
-- url     : https://prove2.me/submissions/baf42924-12b4-42db-9622-a9d999e6f5b0

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ConjTransposeBoostMulSignatureMulBoost
import Definitions.hex_6f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntries
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip GlobalTheory.QhtUnip.HeightBound
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.QhtUnip.HeightBound
theorem _root_.solution {S S' : Finset (Pl F)} {c c' : ℝ≥0} (hS : S ⊆ S') (hc : c ≤ c') (h1 : 1 ≤ c') {z : AE F E}
    (hz : z ∈ bddA E S c) : z ∈ bddA E S' c' := by
  refine ⟨fun v => ?_, fun w τ => (hz.2 w τ).trans hc⟩
  have h := hz.1 v
  by_cases hv : v ∈ S
  · rw [if_pos hv] at h; rw [if_pos (hS hv)]; exact h.trans hc
  · rw [if_neg hv] at h
    by_cases hv' : v ∈ S'
    · rw [if_pos hv']; exact h.trans h1
    · rw [if_neg hv']; exact h
end GlobalTheory.QhtUnip.HeightBound
