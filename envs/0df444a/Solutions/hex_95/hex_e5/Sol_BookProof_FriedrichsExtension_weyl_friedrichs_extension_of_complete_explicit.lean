-- Prove2me | solution 1 for BookProof.FriedrichsExtension.weyl_friedrichs_extension_of_complete_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:07:51.13537+00:00
-- url     : https://prove2.me/submissions/866673e8-e62f-437e-badc-367ffd61c28a

-- Corrected statement of BookProof.FriedrichsExtension.weyl_friedrichs_extension_unconditional.
-- The retired node's target silently dropped the hypothesis this statement needs
-- (see its description); here the hypothesis is an explicit binder of the theorem
-- below, so a re-export cannot lose it.  Source of record:
-- timepiece/BookProof/Toolbox/ChapterFriedrichsExtension.lean (Lean 4.28) and timepiece331/BookProof/ChapterFriedrichsExtension/Part2.lean (Lean 4.33.1).
import Mathlib
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Theorems.hex_21.hex_3d.Thm_BookProof_FriedrichsExtension_friedrichs_extension_exists_complete
import Theorems.hex_55.hex_b1.Thm_BookProof_YangMillsFriedrichs_weylOpDom_symmetricOn_inc
import Theorems.hex_9f.hex_7f.Thm_BookProof_YangMillsFriedrichs_weylOpDom_quadForm_nonneg_inc
open BookProof.FriedrichsExtension



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.HermiteGalerkin

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
theorem solution {D : Submodule ℂ F} [CompleteSpace F] {n m : ℕ} {pi : Fin n → D →ₗ[ℂ] D} {Bf : Fin m → D →ₗ[ℂ] D} (hdense : Dense (D : Set F)) (hpi : ∀ i, SymmetricOn D (D.subtype.comp (pi i))) (hB : ∀ a, SymmetricOn D (D.subtype.comp (Bf a))) : ∃ (Dom : Submodule ℂ F) (A : Dom →ₗ[ℂ] F), IsPositiveSelfAdjointExtension (weylOp pi Bf) A := by
  exact BookProof.FriedrichsExtension.friedrichs_extension_exists_complete
    { dom := D
      op := weylOp pi Bf
      sym := BookProof.YangMillsFriedrichs.weylOpDom_symmetricOn_inc hpi hB
      pos := BookProof.YangMillsFriedrichs.weylOpDom_quadForm_nonneg_inc hpi hB } hdense
