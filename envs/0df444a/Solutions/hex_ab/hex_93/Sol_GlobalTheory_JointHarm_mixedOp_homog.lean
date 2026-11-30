-- Prove2me | solution 1 for GlobalTheory.JointHarm.mixedOp_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:58:33.155133+00:00
-- url     : https://prove2.me/submissions/9bf482d0-f847-4e79-97ea-d589904f3f27

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulMinorPoly
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowColWeightsAgree
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
import Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthAddLeOfDisjoint
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_Capelli_mixedOp_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
namespace GlobalTheory.JointHarm
theorem _root_.solution {σ : Type} {k l n : ℕ} (z : Fin k × Fin n → σ) (y : Fin l × Fin n → σ)
    (a b : Fin n) {d : ℕ} {P : MvPolynomial σ ℂ} (hP : P ∈ homog σ d) :
    mixedOp ℂ z y a b P ∈ homog σ d := by
  have h : ∀ u v : σ, X u * pderiv v P ∈ homog σ d := by
    intro u v
    rcases d with _ | d
    · rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hP), pderiv_C,
        mul_zero]
      exact Submodule.zero_mem _
    · have := (isHomogeneous_X ℂ u).mul (IsHomogeneous.pderiv (i := v) hP)
      rwa [Nat.add_sub_cancel, add_comm] at this
  rw [mixedOp_apply]
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun _ _ => h _ _)
    (Submodule.sum_mem _ fun _ _ => h _ _)
end GlobalTheory.JointHarm
