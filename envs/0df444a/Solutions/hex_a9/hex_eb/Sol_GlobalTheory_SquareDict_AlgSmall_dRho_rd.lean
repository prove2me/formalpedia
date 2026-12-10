-- Prove2me | solution 1 for GlobalTheory.SquareDict.AlgSmall.dRho_rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T09:48:34.696646+00:00
-- url     : https://prove2.me/submissions/1e3cfcc4-9274-4119-ba73-978c5553c2db

import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijection
import Definitions.hex_03.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPolynomialFockThetaVectorOrthogonalBoxProduct
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_3e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSquareProductRouteBEqExternalProduct
import Definitions.hex_b6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallRouteCombinationMulLiftByDegree
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_e7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteDatumMemAlgebraicVectorsGridFrames
import Theorems.hex_70.hex_6a.Thm_GlobalTheory_SquareDict_AlgSmall_rd_eq
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_a9.hex_11.Thm_GlobalTheory_AdjLawPf_adjLaw
import Theorems.hex_83.hex_51.Thm_GlobalTheory_FockAdjoint_lineAt_adjO
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_35.hex_5c.Thm_P2M_GlobalTheory_CjNeg_heis_negT__461d0876804a
import Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_FinWeilO_IsLatRep_Heisenberg__2f799c0405e1
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.SquareDict GlobalTheory.SquareDict.AlgSmall
open GlobalTheory.FockAdjoint GlobalTheory.PairLift
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {S V : HSp D}
namespace GlobalTheory.SquareDict.AlgSmall
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (τ : D.what₂.Tau)
    (w : Matrix (Fin V.rank) (Fin S.rank) ℂ) (g : WO (negSp V) S → ℂ) :
    Formalism.IndefR.Datum.dRho (heisO ψ S V) θ τ w (rd S V g) =
      rd S V (Formalism.IndefR.Datum.dRho (heisO ψ (negSp V) S) θ τ (cdag (negSp V) S τ w) g) := by
  have L := GlobalTheory.AdjLawPf.adjLaw D ψ hψ (negSp V) S
  funext x
  show deriv (fun t : ℝ => heisO ψ S V (lineAt θ τ w t) (rd S V g) x) 0 =
    deriv (fun t : ℝ => heisO ψ (negSp V) S (lineAt θ τ (cdag (negSp V) S τ w) t) g (adjO (negSp V) S x)) 0
  congr 1
  funext t
  rw [rd_eq, GlobalTheory.CjNeg.heis_negT' hψ, L.Heisenberg₂, ← rd_eq, lineAt_adjO hθ L]
  rfl
end GlobalTheory.SquareDict.AlgSmall
