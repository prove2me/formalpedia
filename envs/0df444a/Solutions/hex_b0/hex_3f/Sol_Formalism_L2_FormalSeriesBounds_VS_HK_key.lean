-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.HK_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:52:54.247202+00:00
-- url     : https://prove2.me/submissions/3b716de5-eda6-4de7-a94f-9f3f583a50d8

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_34.hex_72.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_sumR
import Theorems.hex_fb.hex_41.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_adj
import Theorems.hex_df.hex_bb.Thm_Formalism_BaseCaseIdentities_HasWt_sum
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_20.hex_b4.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_sum
import Theorems.hex_11.hex_fd.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_symm
import Theorems.hex_84.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_trans
import Theorems.hex_b8.hex_83.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_mulG
import Theorems.hex_7b.hex_78.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_sum
import Theorems.hex_cf.hex_aa.Thm_P2M_Formalism_L2_FormalSeriesBounds_VS_GK_mulG__7a414d241a6e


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
variable {Y p} {γ γ' : Orb → Fin 2 → Fin 2 → Pt C 1 dd} (hs : SelfSep Y p) (hG : ∀ o, GmPack Y (p o) (γ o) (γ' o))
include hs hG
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution (o o' : Orb) (g g' : Fin 2) {κ κ' : WVO (IS I0) → C} (h : GK Y p κ) (h' : GK Y p κ') :
    Cg V (AA Y p) (∑ col, HK Y p (lamG Y p o col g * κ) (lamG Y p o' col g' * κ'))
      (HK Y p κ (∑ col, lamG' Y p o col g * (lamG Y p o' col g' * κ'))) := by
  have hA := cc_AA Y p
  refine Cg.trans hA (Cg.sum hA Finset.univ fun col _ =>
    HK_adj hs hG o col g h (GK.mulG hs hG o' col g' h')) ?_
  exact Cg.symm hA (HK_sumR Y p Finset.univ
    (fun col _ => GK.mulG' hs hG o col g (GK.mulG hs hG o' col g' h')) h)
end Formalism.L2.FormalSeriesBounds.VS
