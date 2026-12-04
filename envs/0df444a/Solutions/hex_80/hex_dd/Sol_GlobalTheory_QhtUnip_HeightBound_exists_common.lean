-- Prove2me | solution 1 for GlobalTheory.QhtUnip.HeightBound.exists_common
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:26:31.891693+00:00
-- url     : https://prove2.me/submissions/c6e827ab-c954-4242-b09f-23a514ffe2b0

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ConjTransposeBoostMulSignatureMulBoost
import Definitions.hex_6f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntries
import Theorems.hex_bf.hex_95.Thm_GlobalTheory_QhtUnip_HeightBound_bddA_mono
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
theorem _root_.solution {κ ι : Type} [Fintype κ] (f : κ → ι → AE F E) (hf : ∀ k, f k ∈ Bdd F E ι) :
    ∃ (S : Finset (Pl F)) (c : ℝ≥0), 1 ≤ c ∧ ∀ k t, f k t ∈ bddA E S c := by
  classical
  have hf' : ∀ k, ∃ (S : Finset (Pl F)) (c : ℝ≥0), ∀ t, f k t ∈ bddA E S c := hf
  choose S c h using hf'
  exact ⟨Finset.univ.biUnion S, max 1 (Finset.univ.sup c), le_max_left _ _, fun k t =>
    bddA_mono (Finset.subset_biUnion_of_mem S (Finset.mem_univ k))
      ((Finset.le_sup (f := c) (Finset.mem_univ k)).trans (le_max_right _ _)) (le_max_left _ _) (h k t)⟩
end GlobalTheory.QhtUnip.HeightBound
