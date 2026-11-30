-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.DictPf.cls_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:30.775821+00:00
-- url     : https://prove2.me/submissions/913a835f-33f6-4c62-8eee-069dc12ef186

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Theorems.hex_c3.hex_29.Thm_LateralTheory_CohomologicalPurity_DictPf_res_pair
import Theorems.hex_27.hex_c8.Thm_LateralTheory_CohomologicalPurity_DictPf_sres_sub
import Theorems.hex_7a.hex_9b.Thm_LateralTheory_CohomologicalPurity_DictPf_smap_sub
import Theorems.hex_b6.hex_f9.Thm_LateralTheory_CohomologicalPurity_DictPf_clD_ker
import Theorems.hex_05.hex_12.Thm_LateralTheory_CohomologicalPurity_DictPf_pinv_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
variable (hD : Cl.LeafDisc) (hE : LeafEv) (hP : LeafPair) (hB : LeafDbl) (q : ℕ) (n i : ℤ)
include hD hE hP hB
namespace LateralTheory.CohomologicalPurity.DictPf
theorem _root_.solution {X : Scheme.{0}} (U : X.Opens) (a : Cl.Zc (KK q i) U n) :
    cls hD hE hP hB q n i U a = 0 ↔ Cl.Bd (KK q i) U n a.1 := by
  rw [Subtype.ext_iff]
  change clsV hD hP hB q n i U a = 0 ↔ _
  unfold clsV
  rw [pinv_eq_zero hB q n i U, clD_ker hD q n i _ _ (Mz_coc hE hP q n i a)]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨ev ((free _).map (pushout.inl _ _) ≫ b) - ev ((free _).map (pushout.inr _ _) ≫ b),
      by rw [sres_sub, res_pair hE b, sub_self], ?_⟩
    rw [smap_sub, ← ev_comp, ← ev_comp, Category.assoc, Category.assoc, hb]
    unfold Mz; rw [mk_l, mk_r, sub_zero]
  · rintro ⟨c, hc0, hc⟩
    refine ⟨mk hP U c 0 (by rw [hc0, sres_zero]), ?_⟩
    apply ext_ev hE hP
    · rw [← Category.assoc, ev_comp, mk_l, hc]; unfold Mz; rw [mk_l]
    · rw [← Category.assoc, ev_comp, mk_r, smap_zero]; unfold Mz; rw [mk_r]
end LateralTheory.CohomologicalPurity.DictPf
