-- Prove2me | solution 1 for GlobalTheory.T.finrank_frobeniusDual_add_finrank_ker_verschiebung
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T23:21:23.117591+00:00
-- url     : https://prove2.me/submissions/24637a82-1a6d-4e86-acc9-cf6fc0309794

import Mathlib
import Definitions.hex_e2.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFrobeniusDualAddFinrankKerVerschiebung
import Mathlib
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_2d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFrobeniusDualAddFinrankKerVerschiebungStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_e2.hex_a1.Thm_GlobalTheory_PDivGroup_finrank_range_relFrob_dual_add_finrank_ker_verschiebung
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (h : (p : k) = 0) (G : PDivGroup p k), Module.finrank k (LinearMap.range ((relFrob h G.dual).app 1 : (frobTwist h G.dual).A 1 →ₐ[k] G.dual.A 1).toLinearMap) + Module.finrank k (LinearMap.ker ((verschiebung h G).app 1 : G.A 1 →ₐ[k] (frobTwist h G).A 1).toLinearMap) = Module.finrank k (G.A 1) := by
  first | exact @GlobalTheory.PDivGroup.finrank_range_relFrob_dual_add_finrank_ker_verschiebung | exact GlobalTheory.PDivGroup.finrank_range_relFrob_dual_add_finrank_ker_verschiebung | (intros; apply GlobalTheory.PDivGroup.finrank_range_relFrob_dual_add_finrank_ker_verschiebung <;> assumption)
end _root_.GlobalTheory.T
