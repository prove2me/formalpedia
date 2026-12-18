-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.SetupRel.realPin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T06:28:06.505186+00:00
-- url     : https://prove2.me/submissions/31ddc284-e3fe-4dc8-ad68-ff7772b18933

import Mathlib
import Definitions.hex_75.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSetup
import Definitions.hex_78.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClassSystem
import Definitions.hex_c0.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSameData
import Definitions.hex_92.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetupRelIffSameData
import Theorems.hex_f2.hex_66.Thm_GlobalTheory_TwInputs_Move_val_move
import Theorems.hex_75.hex_47.Thm_GlobalTheory_TwInputs_Move_mem_move
import Theorems.hex_fb.hex_d9.Thm_GlobalTheory_TwInputs_Move_grp_move
import Theorems.hex_df.hex_5b.Thm_GlobalTheory_TwInputs_Move_heq_app
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_92.hex_99.Thm_Formalism_L2_Indef_LevelLink_Tw_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_67.Thm_GlobalTheory_TwInputs_Move_CopyTw_sameGeo
import Theorems.hex_95.hex_a4.Thm_GlobalTheory_TwInputs_Move_SameGeo_chrEq
import Theorems.hex_d9.hex_1f.Thm_GlobalTheory_TwInputs_Move_SameGeo_spaces
import Theorems.hex_0b.hex_bd.Thm_GlobalTheory_TwInputs_Move_SameGeo_symm
import Theorems.hex_a4.hex_7e.Thm_GlobalTheory_TwInputs_Move_SameModel_cart_onb
import Theorems.hex_5f.hex_52.Thm_GlobalTheory_TwInputs_Move_SameTwist_symm
import Theorems.hex_43.hex_88.Thm_GlobalTheory_TwInputs_Move_SameTwist_trans
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
variable {D D' : D7}
variable {ι : D.what₂.LL →+* D'.what₂.LL} {e : ↥D'.LL0 ≃+* ↥D.LL0}
namespace GlobalTheory.TwInputs.Move
namespace SetupRel
theorem _root_.solution (h : CopyTw D D' ι e) {X : RealSide D} {X' : RealSide D'} (m : RealMove X X' ι) {ρ : Setup D.ntw}
    {ρ' : Setup D'.ntw} (r : SetupRel ρ ρ') (p : RealPin X.R X.cG ρ) : RealPin X'.R X'.cG ρ' := by
  have G := h.sameGeo
  have back : ∀ (i' : D'.ntw.Tw) (j' : Fin D'.R.m), ∃ i : D.ntw.Tw, ∃ j : Fin D.R.m, HEq i i' ∧ (j : ℕ) = j' :=
    fun i' j' => ⟨cast h.Tw_eq.symm i', Fin.cast (congrArg Ranks.m h.gal.R).symm j', cast_heq _ _, rfl⟩
  have chain : ∀ {A A' : Type} {a c : A} {a' c' : A'}, HEq a a' → a = c → HEq c c' → a' = c' :=
    fun h1 h2 h3 => eq_of_heq (h1.symm.trans ((heq_of_eq h2).trans h3))
  constructor
  case deltaPl =>
    intro i' t' P' h1 h2
    obtain ⟨t, P, h3, h4⟩ := m.Q i' t' P' h1 h2
    exact mem_move h.gal.R h.gal.host h.Tw_eq h.set.pD r.ch (cast_heq h.Tw_eq.symm i') h4 (p.deltaPl _ t P h3) h2
  all_goals
    intro i' j' b
    obtain ⟨i, j, hi, hj⟩ := back i' j'
    have q := r.B i i' hi j j' hj b
    obtain ⟨hV, hW, rV, rW, hp, hm⟩ := G.spaces hj
  · exact chain q.F.ψ (p.psi i j b) m.ψ
  · exact chain q.F.θ (p.inf i j b) m.θ
  · exact chain q.F.sT (p.cartT i j b) ((m.MW j j' hj).cart_onb G hW).1
  · exact val_move h.Tau rV q.F.BS (m.BV j j' hj) (p.onbS i j b)
  · exact chain q.F.BT (p.onbT i j b) ((m.MW j j' hj).cart_onb G hW).2
  · exact chain q.F.ΛS (p.latS i j b) (m.ΛV j j' hj)
  · exact chain q.F.ΛT (p.latT i j b) (m.ΛW j j' hj)
  · exact chain q.F.βS (p.frS i j b) (m.βV j j' hj)
  · exact chain q.F.βT (p.frT i j b) (m.βW j j' hj)
  · exact chain q.F.f₀ (p.vac i j b) (m.vacP j j' hj)
  · exact chain q.G.Pg (p.Pg i j b) m.Pg
  · exact grp_move h.gal.R h.gal.host (eq_of_heq h.gal.PlG) (FWT.rank_Wc j) (FWT.rank_Wc j') q.G.Pg m.Pg
      (r.eG i i' hi j j' hj b) m.cG (p.grp i j b)
  · exact chain q.mu0 (p.mu0 i j b) (hj ▸ m.mu0 j)
  · exact chain q.eta (p.eta i j b) m.eta
  · exact G.chrEq q.de.chi (heq_app h.Tw_eq h.set.l hi ▸ m.delAt _) (p.delta i j b)
  · exact congrFun (chain q.w.ap (funext (p.ap i j b)) hp)
  · exact congrFun (chain q.w.am (funext (p.am i j b)) hm)
end SetupRel
end GlobalTheory.TwInputs.Move
