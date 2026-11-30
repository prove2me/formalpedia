-- Prove2me | solution 1 for LateralTheory.KummerTheory.ConeAlgPf.coneAlg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:45:48.813082+00:00
-- url     : https://prove2.me/submissions/6c0b2f17-aada-4b79-a1d3-590a3aba1f18

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_a3.hex_52.Def_Development_EtaleCohomology_KummerTheory_ConeAlgPf
import Theorems.hex_63.hex_27.Thm_LateralTheory_KummerTheory_ConeAlgPf_sres_comp
import Theorems.hex_ad.hex_f8.Thm_LateralTheory_KummerTheory_ConeAlgPf_smap_res
import Theorems.hex_62.hex_a1.Thm_LateralTheory_KummerTheory_ConeAlgPf_dd
import Theorems.hex_29.hex_1f.Thm_LateralTheory_KummerTheory_ConeAlgPf_rst_comp
import Theorems.hex_4f.hex_55.Thm_LateralTheory_KummerTheory_ConeAlgPf_smap_add
import Theorems.hex_e7.hex_90.Thm_LateralTheory_KummerTheory_ConeAlgPf_smap_sub
import Theorems.hex_a0.hex_d3.Thm_LateralTheory_KummerTheory_ConeAlgPf_smap_smul
import Theorems.hex_c9.hex_64.Thm_LateralTheory_KummerTheory_ConeAlgPf_sres_sub
import Theorems.hex_6e.hex_a8.Thm_LateralTheory_KummerTheory_ConeAlgPf_usmul_res
import Theorems.hex_bc.hex_66.Thm_LateralTheory_KummerTheory_ConeAlgPf_dS_add
import Theorems.hex_03.hex_f9.Thm_LateralTheory_KummerTheory_ConeAlgPf_dS_smul
import Theorems.hex_69.hex_41.Thm_LateralTheory_KummerTheory_ConeAlgPf_dS_dS
import Theorems.hex_e0.hex_8b.Thm_LateralTheory_KummerTheory_ConeAlgPf_Phi_add
import Theorems.hex_c5.hex_2d.Thm_LateralTheory_KummerTheory_ConeAlgPf_Phi_smul
import Theorems.hex_6a.hex_97.Thm_LateralTheory_KummerTheory_ConeAlgPf_d_Phi
import Theorems.hex_95.hex_8a.Thm_LateralTheory_KummerTheory_ConeAlgPf_Phi_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ConeAlgPf
open LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ]
namespace LateralTheory.KummerTheory.ConeAlgPf
theorem _root_.solution : ConeAlg := by
  intro Λ _ I J K μ X S p r M γ hγ j j' h U
  refine ⟨⟨fun x y => ?_, fun c x => ?_⟩, fun j'' h' x => ?_, fun V g => ⟨⟨fun x y => ?_, fun c x => ?_⟩, fun x => ?_,
    fun W g' x => ?_⟩⟩
  · refine Prod.ext (dS_add _ _ _ _) ?_
    show Phi μ p γ _ _ h U (x.1 + y.1) - Sec.map (K.d j j') (x.2 + y.2) = _
    rw [Phi_add, smap_add, add_sub_add_comm]; rfl
  · refine Prod.ext (dS_smul _ _ _ _) ?_
    show Phi μ p γ _ _ h U (c • x.1) - Sec.map (K.d j j') (c • x.2) = _
    rw [Phi_smul, smap_smul, ← smul_sub]; rfl
  · refine Prod.ext (dS_dS _ _ _ _) ?_
    show Phi μ p γ _ _ h' U (dS _ _ x.1) - Sec.map (K.d j' j'') (Phi μ p γ _ _ h U x.1 - Sec.map (K.d j j') x.2) = 0
    rw [smap_sub, d_Phi μ p γ hγ (j + 1) j' h (j' + 1) j'' (by omega) h', dd, sub_zero, sub_self]
  · refine Prod.ext ?_ (map_add _ _ _)
    funext a s; exact map_add _ _ _
  · refine Prod.ext ?_ (map_smul _ _ _)
    funext a s; exact map_smul _ _ _
  · refine Prod.ext ?_ ?_
    · funext a s
      show Sec.res g.left (_ • Sec.map _ _) = _ • Sec.map _ (Sec.res g.left _)
      rw [usmul_res, smap_res]
    · show Sec.res (rst p g) (Phi μ p γ _ _ h U x.1 - Sec.map (K.d j j') x.2) =
        Phi μ p γ _ _ h V (fun a s => Sec.res g.left (x.1 a s)) - Sec.map (K.d j j') (Sec.res (rst p g) x.2)
      rw [sres_sub, Phi_res, smap_res]
  · refine Prod.ext ?_ ?_
    · funext a s
      show Sec.res (g' ≫ g).left _ = Sec.res g'.left (Sec.res g.left _)
      rw [Over.comp_left, sres_comp]
    · show Sec.res (rst p (g' ≫ g)) x.2 = Sec.res (rst p g') (Sec.res (rst p g) x.2)
      rw [rst_comp, sres_comp]
end LateralTheory.KummerTheory.ConeAlgPf
