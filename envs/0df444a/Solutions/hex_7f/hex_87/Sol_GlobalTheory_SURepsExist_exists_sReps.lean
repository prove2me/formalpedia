-- Prove2me | solution 1 for GlobalTheory.SURepsExist.exists_sReps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T20:38:41.464229+00:00
-- url     : https://prove2.me/submissions/612b6cf4-caa4-4c7d-bfbf-564710413a07

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_2b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryRepresentativesExist
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SURepsExist
open Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
  (G : Matrix (Fin r) (Fin r) E) (L : Set (Fin r → E))
namespace GlobalTheory.SURepsExist
theorem _root_.solution : ∃ (J : Type) (s : J → Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)),
    IsSReps G L 1 s := by
  letI := sSetoid G L
  refine ⟨Quotient (sSetoid G L), fun q => q.out.1, fun q => q.out.2, fun i j h => ?_, fun g hg => ?_⟩
  · rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound h
  · exact ⟨⟦⟨g, hg⟩⟧, Quotient.mk_out (s := sSetoid G L) ⟨g, hg⟩⟩
end GlobalTheory.SURepsExist
