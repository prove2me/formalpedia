-- Prove2me | solution 1 for GlobalTheory.T.torsion_left_exact_functor_kernel_square_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:28:34.237134+00:00
-- url     : https://prove2.me/submissions/b50bd7a5-09b0-441c-94ac-ccb2ddbe0665

import Mathlib
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionLeftExactFunctorKernelSquareMatrix
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_cc.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionLeftExactFunctorKernelSquareMatrixStatement
import Theorems.hex_2c.hex_89.Thm_GlobalTheory_KRep_kernelRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : KernelRep := by
  first | exact @GlobalTheory.KRep.kernelRep | exact GlobalTheory.KRep.kernelRep | (intros; apply GlobalTheory.KRep.kernelRep <;> assumption)
end _root_.GlobalTheory.T
