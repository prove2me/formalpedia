-- Prove2me | solution 1 for GlobalTheory.Cyc.GradedTorsion.act_zC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:11:12.402695+00:00
-- url     : https://prove2.me/submissions/cd883691-8731-441a-8a10-480aeb038dee

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_89.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAdicModuleIff
import Definitions.hex_23.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHodgeTateBasisOfCrystallineOverKsStatement
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateBasisOfIsDecompletionAtLevelStatement
import Definitions.hex_07.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleTwistCoboundaryOnBallStatement
import Definitions.hex_2a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompletionFrameOfLatticeStatement
import Definitions.hex_7b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegralStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiGradedPieceIsoTwistedOCStatement
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordEquivariant
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_Cyc_GradedTorsion_algebraMap_eq
import Theorems.hex_06.hex_58.Thm_GlobalTheory_Cyc_FrameTorsion_algebraMap_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Topology Filter TensorProduct Matrix
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.GradedTorsion
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.GradedTorsion
theorem _root_.solution {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} (ha : IsActC act)
    (g : GQ l) (z : ℤ_[l]) : act g (zC z) = zC z := by
  rw [zC, algebraMap_eq, ha.1, AlgEquiv.commutes]
end GlobalTheory.Cyc.GradedTorsion
