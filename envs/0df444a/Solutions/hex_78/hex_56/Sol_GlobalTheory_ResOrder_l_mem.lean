-- Prove2me | solution 1 for GlobalTheory.ResOrder.l_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:49:44.263673+00:00
-- url     : https://prove2.me/submissions/b4c5dffb-ced2-4528-a6f6-fe4250030974

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_80.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotXPowSuccDvdDetOfFirstOrderKernelEqZeroStatement
import Definitions.hex_b1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNotXPowDvdAdjugateOfFirstOrderKernelStatement
import Definitions.hex_0f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LaurentDegenerationFirstOrderKernelStatement
import Definitions.hex_d9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankKerMapLeOfFirstOrderKernelExtStatement
import Definitions.hex_dd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitCoeffOfNotXPowDvdLineStatement
import Definitions.hex_36.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameLocalRelationDualNumberCocycleStatement
import Definitions.hex_ad.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAndResidualTrivComplexConjStatement
import Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelaxedResidualSelmerMemUnrelaxedStatement
import Definitions.hex_a9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixComputesTwistedSelmerResidualTransferStatement
import Definitions.hex_0e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerDeterminantOrderBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.ResOrder
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i)
namespace GlobalTheory.ResOrder
theorem _root_.solution : ((X.l i : ℕ) : X.O0 i) ∈ IsLocalRing.maximalIdeal (X.O0 i) := by
  intro h
  have := h.map (algebraMap (X.O0 i) (X.O i))
  rw [map_natCast] at this
  exact X.O_l i this
end GlobalTheory.ResOrder
