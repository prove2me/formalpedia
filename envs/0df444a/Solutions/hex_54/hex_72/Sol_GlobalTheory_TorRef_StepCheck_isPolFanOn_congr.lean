-- Prove2me | solution 1 for GlobalTheory.TorRef.StepCheck.isPolFanOn_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:53:07.031693+00:00
-- url     : https://prove2.me/submissions/de113c7c-e164-48be-93b0-0279066d3d19

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_8c.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormAtIdOfIsMonomial
import Theorems.hex_de.hex_7d.Thm_GlobalTheory_TorRef_StepCheck_isCone_congr
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_24.Thm_GlobalTheory_CubeFace_face
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_1d.hex_77.Thm_GlobalTheory_PolFan_nonneg_of_mem_psdCone
import Theorems.hex_a8.hex_be.Thm_GlobalTheory_PolFan_smul_mem_psdCone
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.StepCheck
variable {O : Type} [CommRing O]
variable {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
variable {bar : O → O} {φ φ' : InvFun O}
namespace GlobalTheory.TorRef.StepCheck
theorem _root_.solution (h : ∀ B : X → X → ℝ, (∀ y, 0 ≤ B y y) → φ.eval X B = φ'.eval X B)
    (hφ : IsPolFanOn bar φ X) : IsPolFanOn bar φ' X := by
  have h' : ∀ B : X → X → ℝ, (∀ y, 0 ≤ B y y) → φ'.eval X B = φ.eval X B := fun B hB => (h B hB).symm
  have hR : ∀ B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ, (∀ y, 0 ≤ B y y) → evalR φ' B = evalR φ B := fun B hB => h' _ hB
  have hZ : ∀ β : LinearMap.BilinForm ℤ X, (∀ y, 0 ≤ β y y) → φ'.evalZ β = φ.evalZ β := fun β hβ =>
    h' _ fun y => by exact_mod_cast hβ y
  refine ⟨fun B hB t ht => ?_, fun B hB B' hB' => ?_, fun β hβ hp => ?_, fun β hβ hp h0 => ?_,
    fun m m' γ s hγ => isCone_congr h (hφ.face m m' γ s (isCone_congr h' hγ)), fun B hB => ?_, ?_⟩
  · rw [hR _ (nonneg_of_mem_psdCone hB), hR _ (nonneg_of_mem_psdCone (smul_mem_psdCone hB ht)), hφ.homog B hB t ht]
  · rw [hR _ (nonneg_of_mem_psdCone hB), hR _ (nonneg_of_mem_psdCone hB'),
      hR _ fun y => add_nonneg (nonneg_of_mem_psdCone hB y) (nonneg_of_mem_psdCone hB' y)]
    exact hφ.superadd B hB B' hB'
  · rw [hZ _ hp]; exact hφ.integral β hβ hp
  · rw [hZ _ hp]; exact hφ.pos β hβ hp h0
  · obtain ⟨m, γ, c, h1, h2⟩ := hφ.cover B hB
    exact ⟨m, γ, c, isCone_congr h h1, h2⟩
  · obtain ⟨S, hS, h1⟩ := hφ.finite
    exact ⟨S, hS, fun m γ hγ => h1 m γ (isCone_congr h' hγ)⟩
end GlobalTheory.TorRef.StepCheck
