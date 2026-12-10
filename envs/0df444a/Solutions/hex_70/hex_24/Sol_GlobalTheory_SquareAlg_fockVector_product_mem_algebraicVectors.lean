-- Prove2me | solution 1 for GlobalTheory.SquareAlg.fockVector_product_mem_algebraicVectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T13:18:17.150608+00:00
-- url     : https://prove2.me/submissions/79ea13b2-0409-4516-887d-8b3941a4f823

import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_03.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPolynomialFockThetaVectorOrthogonalBoxProduct
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijection
import Definitions.hex_e4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFockPureTensorMapNegFormSpaceEq
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_2c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeFockMapThetaVectors
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RouteDatumMemAlgebraicVectorsGridFrames
import Theorems.hex_60.hex_74.Thm_GlobalTheory_SquareAlg_isVacF_boxT
import Theorems.hex_ee.hex_56.Thm_GlobalTheory_SquareAlg_exists_boxT_ptF
import Theorems.hex_d5.hex_37.Thm_GlobalTheory_SquareAlg_qA_cart_frSum
import Theorems.hex_22.hex_40.Thm_GlobalTheory_SquareAlg_qB_cart_frSum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_SeesawSumTarget_boxT_sumDec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.SquareAlg
open GlobalTheory.MixModel GlobalTheory.FockAdjoint
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
namespace GlobalTheory.SquareAlg
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (ε : Bool) {S V H : HSp D} (A : Fr S) (BV : Fr V)
    (BH : Fr H) {f : WO (GlobalTheory.Grid.sgn ε S) V → ℂ} {g : WO (GlobalTheory.Grid.sgn ε S) H → ℂ} (hf : IsVacF ψ θ (GlobalTheory.SquareComm.frSgn ε A) BV f)
    (hg : IsVacF ψ θ (GlobalTheory.SquareComm.frSgn ε A) BH g) (P : PolF D V.rank S.rank) (Q : PolF D H.rank S.rank) :
    box2 (S := GlobalTheory.Grid.sgn ε S) (A := V) (B := H) (ptF ψ θ (GlobalTheory.SquareComm.frSgn ε A) BV f P) (ptF ψ θ (GlobalTheory.SquareComm.frSgn ε A) BH g Q) ∈
      GlobalTheory.SquareComm.algF ψ θ ε A (GlobalTheory.SquareComm.frSum BV BH) := by
  obtain ⟨R, hR⟩ := exists_boxT_ptF (GlobalTheory.BiTransfer.sumDec V H) (GlobalTheory.SquareComm.frSgn ε A) (GlobalTheory.SquareComm.frSum BV BH) BV BH
    hψ hθ (qA_cart_frSum BV BH) (qB_cart_frSum BV BH) hf.1 hg.1 P Q
  have hv := isVacF_boxT (GlobalTheory.BiTransfer.sumDec V H) (GlobalTheory.SquareComm.frSgn ε A) (GlobalTheory.SquareComm.frSum BV BH) BV BH
    hψ hθ (qA_cart_frSum BV BH) (qB_cart_frSum BV BH) hf hg
  rw [GlobalTheory.SeesawSumTarget.boxT_sumDec] at hR
  exact Submodule.subset_span ⟨_, R, hv, hR⟩
end GlobalTheory.SquareAlg
