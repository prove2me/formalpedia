-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.functional_lower_bound_of_conditions_numeric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:32:22.557619+00:00
-- url     : https://prove2.me/submissions/b011eacd-e70e-4dd6-9be3-034a721a4ab9

import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Definitions.hex_70.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlobIncl
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Theorems.hex_99.hex_42.Thm_Formalism_L2_Indef_Tree_functional_lower_bound_of_conditions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw meanLog matLat)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs}
namespace Formalism.L2.Indef.Tree
theorem _root_.solution [IsTotallyComplex K] (wf : Df.WF) (S : IndefData Df) (Z : IndefScale Bs) (C₀ CH : ℝ)
    (O : FunData K Df) (C : ℝ)
    (hD : 0 < S.D) (hH0 : S.H0) (hl1a : S.BaseTypeSubspacesMapOntoBothSides) (hl1c : S.RowLatticeBoundForBasis) (hXE : ∀ v, IsUnit (S.XE v).det)
    (hRR : Submodule.IsLattice K S.RR)
    (hRRw : ∀ w : Pl K, Formalism.HermitianLatticesTheory.localization₂ w.asIdeal S.RR =
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (matLat (S.ι (S.μ w)) (Df.abelian₂ (S.μ w))))
    (hC : 1 ≤ C) (hx : 1 ≤ Z.x) (hL1 : 1 ≤ Real.log Z.b) (hLx : Real.log Z.b + Real.log Z.x ≤ 3 * Real.log Z.b)
    (hMM : LeafMM O C) (hCc : LeafC S O) (hKer : LeafKer O) (hFP : LeafFP O S.μ C Z.b) (hIP : LeafIP S O C Z.b)
    (hSq : LeafOneSquare O S.μ C Z.b) (hN0 : PrimeCountingSumBound O C Z.x Z.b) (hINT : LeafINT O C Z.b)
    (hARCH : LeafARCH O C Z.b) (hTHB : LeafTHB O C Z.x Z.b) (hH1 : leafHypothesesConst O) (hH7 : LatticeConstantBound O Z.b)
    (hB5 : DegreeAndSizeBounds O C Z.b) (hB7 : PrimePowerModuliSumBound O C Z.b) (hCS : LeafCS O Z.b) (hWt : LeafWt O C Z.b)
    (hPol : LeafPol O C Z.x CH Z.b) :
    S.FUN (Z.num C₀ CH) :=
  functional_lower_bound_of_conditions wf S (Z.num C₀ CH) O C Z.x CH Z.b hD hH0 hl1a hl1c hXE hRR hRRw hC hx hL1 hLx rfl
    hMM hCc hKer hFP hIP hSq hN0 hINT hARCH hTHB hH1 hH7 hB5 hB7 hCS hWt hPol
end Formalism.L2.Indef.Tree
