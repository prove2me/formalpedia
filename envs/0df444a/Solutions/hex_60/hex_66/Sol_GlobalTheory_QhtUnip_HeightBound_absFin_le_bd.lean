-- Prove2me | solution 1 for GlobalTheory.QhtUnip.HeightBound.absFin_le_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:30:50.421901+00:00
-- url     : https://prove2.me/submissions/307ef5b2-00d2-45c0-92b0-455295d894c5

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
theorem _root_.solution {S : Finset (Pl F)} {c : ℝ≥0} (hc : 1 ≤ c) {z : AE F E} (hz : z ∈ bddA E S c)
    (v : Pl F) : absFin F v (compFin F E v z) ≤ c := by
  have h := hz.1 v
  by_cases hv : v ∈ S
  · rwa [if_pos hv] at h
  · rw [if_neg hv] at h; exact h.trans hc
end GlobalTheory.QhtUnip.HeightBound
