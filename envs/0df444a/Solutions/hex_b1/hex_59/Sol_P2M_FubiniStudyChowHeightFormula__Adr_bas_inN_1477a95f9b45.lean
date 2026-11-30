-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_bas_inN_1477a95f9b45
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:39:01.610009+00:00
-- url     : https://prove2.me/submissions/9f2e8939-3759-4d2d-9206-04e03491c11a

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_70.hex_bb.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ExtDP_of_eq_17840e5d4891
import Theorems.hex_d6.hex_7e.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93
import Theorems.hex_a3.hex_86.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3
import Theorems.hex_b3.hex_32.Thm_P2M_FubiniStudyChowHeightFormula__Adr_flatExt_9cac0443187c
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93
attribute [local simp] P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (U : Chart s) : InN κ (bas s U.1) := by
  haveI : Module.Flat R (Sec s U.1.1) := U.2.1
  obtain ⟨δ, hδ⟩ := flatExt R (Sec s U.1.1) I κ
  refine ExtDP.of_eq (κ := κ) δ (bot_sup_eq _).symm ⟨by simp, fun {n} a ha => ?_⟩ hδ
  rw [Ideal.mem_bot] at ha
  subst ha
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [RingHom.id_apply, RingHom.id_apply, DividedPowers.dpow_zero _ (Ideal.zero_mem _),
      DividedPowers.dpow_zero _ (Ideal.zero_mem _)]
  · rw [RingHom.id_apply, RingHom.id_apply, DividedPowers.dpow_eval_zero _ hn.ne',
      DividedPowers.dpow_eval_zero _ hn.ne']
end FubiniStudyChowHeightFormula₂.Adr
