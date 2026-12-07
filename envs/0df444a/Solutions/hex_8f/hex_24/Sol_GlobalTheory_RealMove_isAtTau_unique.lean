-- Prove2me | solution 1 for GlobalTheory.RealMove.isAtTau_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:38:27.656526+00:00
-- url     : https://prove2.me/submissions/d2d0a7be-48b8-4d46-ac26-c5669b94a36d

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_5b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupTwoModelsRationalRealUnipotentDictio
import Definitions.hex_c1.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelADef
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_6e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdMapMulSingleApply
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LipschitzBoundRealUnipotentAction
import Theorems.hex_cf.hex_3f.Thm_GlobalTheory_RealMove_conj_cancel
import Theorems.hex_d3.hex_d6.Thm_Formalism_IndefR_Eqv_brg_mem_GinfC
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_74.hex_4b.Thm_GlobalTheory_BridgeDict_bridge_dict
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
namespace GlobalTheory.RealMove
theorem _root_.solution (θ : InfFam D) (hθ : IsInfFam θ) {V : HSp D} (fr : UI.Frames D V) {τ : D.what₂.Tau}
    {g : Matrix (Fin V.rank) (Fin V.rank) ℂ} {h h' : GA D V} (hh : IsAtTau θ V τ g h) (hh' : IsAtTau θ V τ g h') :
    h = h' := by
  obtain ⟨-, h2, -⟩ := GlobalTheory.BridgeDict.bridge_dict D θ hθ V fr
  have he : ∀ τ', infMat D.sp.cm.sig V.gram (θ τ') h = infMat D.sp.cm.sig V.gram (θ τ') h' := fun τ' => by
    by_cases e : τ' = τ
    · subst e; rw [hh.2.1, hh'.2.1]
    · rw [hh.2.2 τ' e, hh'.2.2 τ' e]
  have hx : UI.brg fr ((UI.brg fr).symm h) = h := (UI.brg fr).apply_symm_apply h
  have hx' : UI.brg fr ((UI.brg fr).symm h') = h' := (UI.brg fr).apply_symm_apply h'
  have hxx : (UI.brg fr).symm h = (UI.brg fr).symm h' := by
    refine Prod.ext (funext fun (v : InfinitePlace D.host.F) => ?_) ?_
    · have a := h2 ((UI.brg fr).symm h) ((Formalism.L2.Host.tauPl D).symm v) _ rfl
      have a' := h2 ((UI.brg fr).symm h') ((Formalism.L2.Host.tauPl D).symm v) _ rfl
      rw [Equiv.apply_symm_apply] at a a'
      rw [hx] at a
      rw [hx'] at a'
      have e2 := a.symm.trans ((he _).trans a')
      exact Subtype.ext (Units.ext (conj_cancel (fr.unit v) e2))
    · rw [(brg_mem_GinfC fr _).1 (by rw [hx]; exact hh.1), (brg_mem_GinfC fr _).1 (by rw [hx']; exact hh'.1)]
  rw [← hx, ← hx', hxx]
end GlobalTheory.RealMove
