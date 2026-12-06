-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.SameBase.eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:30:25.003435+00:00
-- url     : https://prove2.me/submissions/b2de3f65-91ba-4f24-9f38-3de8955eea52

import Mathlib
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_c0.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSameData
import Theorems.hex_5f.hex_52.Thm_GlobalTheory_TwInputs_Move_SameTwist_symm
import Theorems.hex_43.hex_88.Thm_GlobalTheory_TwInputs_Move_SameTwist_trans
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
namespace SameBase
theorem _root_.solution {S T : HSp D} {S' T' : HSp D'} {B : Base S T} {B₁ B₂ : Base S' T'} (h : SameBase B B₁) (h' : SameBase B B₂) :
    SameBase B₁ B₂ :=
  ⟨h.ψ.symm.trans h'.ψ, h.θ.symm.trans h'.θ, h.sT.symm.trans h'.sT, h.BS.symm.trans h'.BS, h.BT.symm.trans h'.BT, h.ΛS.symm.trans h'.ΛS, h.ΛT.symm.trans h'.ΛT, h.βS.symm.trans h'.βS, h.βT.symm.trans h'.βT, h.f₀.symm.trans h'.f₀, h.Pg.symm.trans h'.Pg, h.P.symm.trans h'.P, h.mu.symm.trans h'.mu, h.de.symm.trans h'.de, h.p.symm.trans h'.p, h.q.symm.trans h'.q, h.ap.symm.trans h'.ap, h.am.symm.trans h'.am, h.c.symm.trans h'.c, h.lam.symm.trans h'.lam, h.mu0.symm.trans h'.mu0, h.eta.symm.trans h'.eta⟩
end SameBase
end GlobalTheory.TwInputs.Move
