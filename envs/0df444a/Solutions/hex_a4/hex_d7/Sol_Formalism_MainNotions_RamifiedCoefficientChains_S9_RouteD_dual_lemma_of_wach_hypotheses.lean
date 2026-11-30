-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.RouteD.dual_lemma_of_wach_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:40:28.905262+00:00
-- url     : https://prove2.me/submissions/9d73cb1a-8d4b-4779-b33c-26d240ec097b

import Mathlib
import Definitions.hex_29.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsInLetterOfEvenIndex
import Definitions.hex_6a.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_At0HomApply
import Definitions.hex_da.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DlOfQp
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_47.hex_b8.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfWachHypotheses
import Theorems.hex_85.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetA_detAlg_of
import Theorems.hex_cc.hex_2e.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetS_lemmaDN_of_S1E
import Theorems.hex_6b.hex_bf.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_GCoord_gCoord_holds
import Theorems.hex_4b.hex_7f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_GM_gMem_of
import Theorems.hex_b6.hex_0f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_basTool_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.RouteD
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.RouteD
theorem _root_.solution [IsDomain O] [IsFractionRing O LL] (W : LocWach PD LL O v n)
    (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hRu : Formalism.MainNotions.RamifiedCoefficientChains.Sh.ExpRules W) (hEC : Formalism.MainNotions.RamifiedCoefficientChains.Sh.ExpCrit W) (hDT : 11 ≤ PD.p → Formalism.MainNotions.RamifiedCoefficientChains.Sh.DetTool W)
    (hZ : Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZTool W) (hA : Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB.AdaptBas W) : LemmaDN W :=
  Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS.lemmaDN_of_S1E W hZ hA
    (Formalism.MainNotions.RamifiedCoefficientChains.S9.GM.gMem_of W hE hC hQ h5 h9 hRu hEC)
    (Formalism.MainNotions.RamifiedCoefficientChains.S9.DetA.detAlg_of W hE hC hQ h5 h9 (Formalism.MainNotions.RamifiedCoefficientChains.Sh.basTool_of W h9) hDT
      (Formalism.MainNotions.RamifiedCoefficientChains.S9.GCoord.gCoord_holds W))
end Formalism.MainNotions.RamifiedCoefficientChains.S9.RouteD
