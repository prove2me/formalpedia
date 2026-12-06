-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.SameData.eq_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:57.170952+00:00
-- url     : https://prove2.me/submissions/94d73dfe-4539-4f42-9507-b1450a46d8a3

import Mathlib
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_c0.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSameData
import Theorems.hex_13.hex_68.Thm_GlobalTheory_TwInputs_Move_SameTwist_refl
import Theorems.hex_d4.hex_b0.Thm_GlobalTheory_TwInputs_Move_SameTwist_eq
import Theorems.hex_f5.hex_d1.Thm_GlobalTheory_TwInputs_Move_SameBase_refl
import Theorems.hex_8c.hex_16.Thm_GlobalTheory_TwInputs_Move_SameBase_eq
import Theorems.hex_77.hex_82.Thm_GlobalTheory_TwInputs_Move_SameData_refl
import Theorems.hex_90.hex_4e.Thm_GlobalTheory_TwInputs_Move_SameData_eq
import Theorems.hex_1b.hex_44.Thm_GlobalTheory_TwInputs_Move_sameData_up
import Theorems.hex_5f.hex_52.Thm_GlobalTheory_TwInputs_Move_SameTwist_symm
import Theorems.hex_43.hex_88.Thm_GlobalTheory_TwInputs_Move_SameTwist_trans
import Theorems.hex_4a.hex_db.Thm_GlobalTheory_TwInputs_Move_SameBase_eq_of
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6e.hex_d5.Thm_GlobalTheory_SeriesTie_HeckeTie_eq
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_e5.hex_65.Thm_GlobalTheory_TwistChoice_SameExport_refl
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_TwistChoice_SameField_refl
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
variable {D D' : D7}
namespace GlobalTheory.TwInputs.Move
namespace SameData
theorem _root_.solution (r : Rest D) {ρ : Setup D.ntw} {ρ' : Setup (overD D r).ntw} (h : SameData ρ ρ') : ρ' = setupUp r ρ := by
  have u := sameData_up r ρ
  refine SameData.eq ⟨h.κ.symm.trans u.κ, h.art.symm.trans u.art, h.ch.symm.trans u.ch, h.bad.symm.trans u.bad, h.e.symm.trans u.e, h.ek.symm.trans u.ek, fun i i' hi j j' hj b => ?_,
    h.om.symm.trans u.om, fun i i' hi j j' hj b t t' ht => ?_, h.β.symm.trans u.β, fun i i' hi j j' hj b => ?_⟩
  · cases hi; cases Fin.ext hj
    exact (h.B ((i)) i ((HEq.refl i)) ((j)) j ((@Eq.refl Nat (@Fin.val (overD D r).R.m j))) b).eq_of
      (u.B ((i)) i ((HEq.refl i)) ((j)) j ((@Eq.refl Nat (@Fin.val (overD D r).R.m j))) b)
  · cases hi; cases Fin.ext hj; cases ht.eq
    have s : SameTwist (twistDn r t) t := ⟨(HEq.refl t.Q), (HEq.refl t.chi), (HEq.refl t.res)⟩
    have a := h.Cl ((i)) i ((HEq.refl i)) ((j)) j ((@Eq.refl Nat (@Fin.val (overD D r).R.m j))) b _ t s
    have c := u.Cl ((i)) i ((HEq.refl i)) ((j)) j ((@Eq.refl Nat (@Fin.val (overD D r).R.m j))) b _ t s
    exact ⟨a.1.symm.trans c.1, a.2.symm.trans c.2⟩
  · cases hi; cases Fin.ext hj
    exact (h.eG ((i)) i ((HEq.refl i)) ((j)) j ((@Eq.refl Nat (@Fin.val (overD D r).R.m j))) b).symm.trans
      (u.eG ((i)) i ((HEq.refl i)) ((j)) j ((@Eq.refl Nat (@Fin.val (overD D r).R.m j))) b)
end SameData
end GlobalTheory.TwInputs.Move
