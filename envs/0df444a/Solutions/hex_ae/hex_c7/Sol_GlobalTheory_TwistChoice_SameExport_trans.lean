-- Prove2me | solution 1 for GlobalTheory.TwistChoice.SameExport.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:28:55.881703+00:00
-- url     : https://prove2.me/submissions/ac8fbc32-0b64-4f63-ab95-5b4ee9996b24

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
import Definitions.hex_69.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
namespace GlobalTheory.TwistChoice
namespace SameExport
theorem _root_.solution {D D' D'' : D7} (h : SameExport D D') (h' : SameExport D' D'') : SameExport D D'' :=
  ⟨⟨h.gal.R.trans h'.gal.R, h.gal.host.trans h'.gal.host, h.gal.loc.trans h'.gal.loc, h.gal.Om.trans h'.gal.Om, h.gal.instOm.trans h'.gal.instOm, h.gal.algOm.trans h'.gal.algOm, h.gal.plOm.trans h'.gal.plOm, h.gal.PlG.trans h'.gal.PlG⟩,
    ⟨h.set.cc.trans h'.set.cc, h.set.Tw.trans h'.set.Tw, h.set.l.trans h'.set.l, h.set.O0.trans h'.set.O0, h.set.crO0.trans h'.set.crO0, h.set.algO0.trans h'.set.algO0, h.set.topO0.trans h'.set.topO0, h.set.O.trans h'.set.O, h.set.crO.trans h'.set.crO, h.set.algO.trans h'.set.algO, h.set.Ok.trans h'.set.Ok, h.set.crOk.trans h'.set.crOk, h.set.algOk.trans h'.set.algOk, h.set.zk.trans h'.set.zk, h.set.pD.trans h'.set.pD, h.set.chi1.trans h'.set.chi1, h.set.Sig.trans h'.set.Sig, h.set.finSig.trans h'.set.finSig, h.set.jS.trans h'.set.jS, h.set.side.trans h'.set.side, h.set.rhoS.trans h'.set.rhoS, h.set.S0.trans h'.set.S0, h.set.hEig.trans h'.set.hEig, h.set.abelian₂.trans h'.set.abelian₂, h.set.sideL.trans h'.set.sideL, h.set.RCG.trans h'.set.RCG, h.set.grpRCG.trans h'.set.grpRCG, h.set.finRCG.trans h'.set.finRCG, h.set.art.trans h'.set.art, h.set.th.trans h'.set.th⟩,
    ⟨h.frm.Fm.trans h'.frm.Fm, h.frm.acgFm.trans h'.frm.acgFm, h.frm.modFmK.trans h'.frm.modFmK, h.frm.modFmO.trans h'.frm.modFmO, h.frm.actG.trans h'.frm.actG, h.frm.U.trans h'.frm.U, h.frm.psiU.trans h'.frm.psiU, h.frm.eAlg.trans h'.frm.eAlg, h.frm.Dat.trans h'.frm.Dat, h.frm.th.trans h'.frm.th, h.frm.lev.trans h'.frm.lev, h.frm.thPsi.trans h'.frm.thPsi, h.frm.MtV.trans h'.frm.MtV, h.frm.acgMt.trans h'.frm.acgMt, h.frm.modMtK.trans h'.frm.modMtK, h.frm.modMtO.trans h'.frm.modMtO, h.frm.MtLat.trans h'.frm.MtLat, h.frm.thP.trans h'.frm.thP, h.frm.hkF.trans h'.frm.hkF⟩,
    h.br.trans h'.br, h.av.trans h'.av⟩
end SameExport
end GlobalTheory.TwistChoice
