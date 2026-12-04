-- Prove2me | solution 1 for GlobalTheory.Vanishing.ker_stalkMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:16:17.149595+00:00
-- url     : https://prove2.me/submissions/dc7b3340-80e3-4bcb-b736-7361abeb8736

import Mathlib
import Definitions.hex_3d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ChainRuleAndJacobianCriterion
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommGroupMulMulEqMulInvMulMulMul
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Theorems.hex_e8.hex_cb.Thm_GlobalTheory_Vanishing_exists_affine
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map mem_support_iff_stalkId)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
open GlobalTheory.Adelic (cutIdeal ideal_cutIdeal mem_support_cutIdeal)
open H0
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable (I : Y.IdealSheafData)
namespace GlobalTheory.Vanishing
theorem _root_.solution (z : I.subscheme) :
    RingHom.ker (I.subschemeι.stalkMap z).hom = stalkId I (I.subschemeι z) := by
  have key (W : Y.affineOpens) (hW : I.subschemeι z ∈ W.1) (a : Γ(Y, W.1)) :
      (I.subschemeι.stalkMap z).hom (ger _ hW a) =
        ger (U := I.subschemeι ⁻¹ᵁ W.1) z hW ((I.subschemeι.app W.1).hom a) :=
    Scheme.Hom.germ_stalkMap_apply _ _ z hW a
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨U, hU, a, rfl⟩ := Y.presheaf.germ_exist x
    have h₀ : ger (U := I.subschemeι ⁻¹ᵁ U) z hU ((I.subschemeι.app U).hom a) =
        ger (U := I.subschemeι ⁻¹ᵁ U) z hU 0 :=
      (Scheme.Hom.germ_stalkMap_apply _ _ z hU a).symm.trans (hx.trans (map_zero _).symm)
    obtain ⟨V, hV, i₁, i₂, e⟩ := I.subscheme.presheaf.germ_eq z hU hU _ _ h₀
    obtain ⟨V', hV', hVV⟩ := I.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.1 V.2
    obtain ⟨W, hW, hle⟩ := exists_affine (U := U ⊓ ⟨V', hV'⟩) (y := I.subschemeι z)
      ⟨hU, hVV.ge hV⟩
    have hWV : I.subschemeι ⁻¹ᵁ W.1 ≤ V := fun w hw => hVV.le (hle hw).2
    have hm : resG Y (hle.trans inf_le_left) a ∈ I.ideal W := by
      rw [← I.ker_subschemeι_app W, RingHom.mem_ker, Scheme.Hom.app_eq_appLE, LB.appLE_resG,
        ← resG_app, ← resG_resG i₁.le hWV]
      exact (congrArg (resG _ hWV) (e.trans (map_zero _))).trans (map_zero _)
    rw [ds_stalkId_eq_map I W _ hW]
    exact ger_resG (hle.trans inf_le_left) _ hW a ▸ Ideal.mem_map_of_mem _ hm
  · obtain ⟨W, hW, -⟩ := exists_affine (U := ⊤) (y := I.subschemeι z) trivial
    rw [ds_stalkId_eq_map I W _ hW, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [← I.ker_subschemeι_app W, RingHom.mem_ker] at ha
    exact (key W hW a).trans ((congrArg _ ha).trans (map_zero _))
end GlobalTheory.Vanishing
