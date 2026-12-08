-- Prove2me | solution 1 for GlobalTheory.RealMove.oneP_eq_brg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:02:38.132406+00:00
-- url     : https://prove2.me/submissions/dbb56f3a-a6b0-4b5a-b76c-508babee9534

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_5b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupTwoModelsRationalRealUnipotentDictio
import Definitions.hex_c1.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelADef
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_6e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdMapMulSingleApply
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LipschitzBoundRealUnipotentAction
import Theorems.hex_8f.hex_24.Thm_GlobalTheory_RealMove_isAtTau_unique
import Theorems.hex_04.hex_3d.Thm_GlobalTheory_RealMove_isAtTau_brg
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.RealMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Eqv
variable {D : D7}
open Classical
namespace GlobalTheory.RealMove
theorem _root_.solution (θ : InfFam D) (hθ : IsInfFam θ) {V : HSp D} (fr : UI.Frames D V) (v : InfinitePlace D.host.F)
    (X : Matrix (Fin V.rank) (Fin V.rank) ℂ) (a : Formalism.REAL.UJ (fr.ε v))
    (ha : NormedSpace.exp X = fr.P v * Formalism.MainNotions.S.uMat a * (fr.P v)⁻¹) :
    oneP θ V ((Formalism.L2.Host.tauPl D).symm v) X 1 = UI.brg fr ((Pi.mulSingle v a : (UI.instV fr).Ginf), 1) := by
  have hc := isAtTau_brg θ hθ fr v a
  rw [← ha, ← one_smul ℝ X] at hc
  have hex : ∃ x, IsAtTau θ V ((Formalism.L2.Host.tauPl D).symm v) (NormedSpace.exp ((1 : ℝ) • X)) x := ⟨_, hc⟩
  unfold oneP atTau
  rw [dif_pos hex]
  exact isAtTau_unique θ hθ fr hex.choose_spec hc
end GlobalTheory.RealMove
