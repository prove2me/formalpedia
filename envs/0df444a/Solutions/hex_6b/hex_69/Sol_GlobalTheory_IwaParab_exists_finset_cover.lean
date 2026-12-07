-- Prove2me | solution 1 for GlobalTheory.IwaParab.exists_finset_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:17:38.257534+00:00
-- url     : https://prove2.me/submissions/172ae2fa-ccb3-4a4b-9cf7-d6c60967588e

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_c1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolic
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaDecompositionFiniteAdelesGL
import Definitions.hex_91.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompactIntegralGLFiniteAdeles
import Definitions.hex_96.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIwasawaMaximalParabolicFiniteReps
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_0a.hex_b7.Thm_GlobalTheory_Per_IsFact_smul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_61.hex_04.Thm_GlobalTheory_isCompact_KGL
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.IwaParab
open scoped Pointwise
namespace GlobalTheory.IwaParab
theorem _root_.solution (E : Type) [Field E] [NumberField E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E)))
    (hL : IsOpen (L : Set (GL (Fin a) (Af E)))) :
    ∃ T : Finset (GL (Fin a) (Af E)), ∀ k ∈ PIW.ClassFinD.KGL E a, ∃ t ∈ T, ∃ l ∈ L, k = t * l := by
  classical
  have hK := GlobalTheory.isCompact_KGL E a
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun t : PIW.ClassFinD.KGL E a => (t : GL (Fin a) (Af E)) • (L : Set (GL (Fin a) (Af E))))
    (fun t => hL.smul _)
    (fun k hk => Set.mem_iUnion.2 ⟨⟨k, hk⟩, ⟨1, L.one_mem, mul_one k⟩⟩)
  refine ⟨s.image Subtype.val, fun k hk => ?_⟩
  obtain ⟨t, ht, hkt⟩ := Set.mem_iUnion₂.1 (hs hk)
  obtain ⟨l, hl, hlk⟩ := hkt
  exact ⟨t, Finset.mem_image_of_mem _ ht, l, hl, hlk.symm⟩
end GlobalTheory.IwaParab
