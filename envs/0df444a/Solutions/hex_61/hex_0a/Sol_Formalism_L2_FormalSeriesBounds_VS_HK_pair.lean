-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.HK_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:09:07.87983+00:00
-- url     : https://prove2.me/submissions/8ed7f7f3-bbc8-4d53-b411-13d3533b773b

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_dc.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_addR
import Theorems.hex_cb.hex_38.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_sy
import Theorems.hex_96.hex_76.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_ad
import Theorems.hex_ef.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_VS_lamAct_tr
import Theorems.hex_bc.hex_94.Thm_Formalism_BaseCaseIdentities_HasWt_add
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_3d.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_EqOn_refl
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_a8.hex_27.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_act
import Theorems.hex_e1.hex_8d.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_add
import Theorems.hex_94.hex_83.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_add
import Theorems.hex_ba.hex_2a.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_refl
import Theorems.hex_11.hex_fd.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_symm
import Theorems.hex_84.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_trans
import Theorems.hex_35.hex_ff.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_act
import Theorems.hex_85.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_add
import Theorems.hex_3b.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_add
import Theorems.hex_9f.hex_82.Thm_Formalism_L2_FormalSeriesBounds_VS_cc_HK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution {a b : WVO (IS I0) → C} (ha : GK Y p a) (hb : GK Y p b) :
    Cg V (AA Y p) (HK Y p a (lamAct Y p Y.w0 * b) + HK Y p b (lamAct Y p Y.w0 * a)) (HK Y p a b) := by
  have hA := cc_AA Y p
  have e1 : Cg V (AA Y p) (HK Y p b (lamAct Y p Y.w0 * a)) (HK Y p a (lamAct Y p (star Y.w0) * b)) :=
    Cg.trans hA (HK_sy Y p (GK.act Y p Y.w0 ha) hb) (HK_ad Y p Y.w0 ha hb)
  have e3 := HK_addR Y p ha (GK.act Y p Y.w0 hb) (GK.act Y p (star Y.w0) hb)
  have e4 : lamAct Y p Y.w0 * b + lamAct Y p (star Y.w0) * b = b := by
    rw [← add_mul, lamAct_tr, one_mul]
  rw [e4] at e3
  exact Cg.trans hA (Cg.add hA (Cg.refl hA (cc_HK Y p _ _)) e1) (Cg.symm hA e3)
end Formalism.L2.FormalSeriesBounds.VS
