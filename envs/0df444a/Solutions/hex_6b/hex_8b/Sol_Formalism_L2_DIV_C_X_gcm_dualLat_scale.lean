-- Prove2me | solution 1 for Formalism.L2.DIV.C.X.gcm_dualLat_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:13:12.978317+00:00
-- url     : https://prove2.me/submissions/ea60b5c2-e9a8-4c75-bcf7-66bf89f2d496

import Definitions.hex_f1.hex_a3.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_PlaceSeriesJetsOneLetterOrbits
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_e0.hex_37.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_ScaledNorms_GcmHostPf
import Theorems.hex_ba.hex_34.Thm_Formalism_L2_DIV_C_X_gcm_mem_map_smul
import Theorems.hex_5f.hex_59.Thm_Formalism_L2_DIV_C_X_gcm_altE_scale
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_0e.hex_1e.Thm_Formalism_L2_Th1_Top_frameExistsH
import Theorems.hex_d7.hex_05.Thm_Formalism_L2_Th1_Top_kappa_integral
import Theorems.hex_f3.hex_a8.Thm_Formalism_L2_Th1_Top_local_kappa_shape_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators ComplexConjugate
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.C Formalism.L2.DIV.C.X
open Formalism.L2.DIV Formalism.L2.DIV.C
open Formalism.L2.Th1.H (Sesq IsHerm IsSemiChar altE opU alphaQ qOf fixedBy dualLat IsReps sumU inter relIdx imgLat pow4
  slice stdH stdLat matH blk4 F0 prodFn kernel4 tens4 Th IsSelfDual IsIsom cmL)
open Formalism.L2.Th1.F (scalePair)
open Formalism.L2.Th1.Top (kappa_integral local_kappa_shape_holds frameExistsH)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {c : ℂ}
variable {H H' : Sesq V}
namespace Formalism.L2.DIV.C.X
theorem _root_.solution (hc : c ≠ 0) (hH' : ∀ u v, H' u v = H (c⁻¹ • u) (c⁻¹ • v)) (Λ : AddSubgroup V) :
    dualLat H' (Λ.map (DistribSMul.toAddMonoidHom V c)) = (dualLat H Λ).map (DistribSMul.toAddMonoidHom V c) := by
  ext x
  rw [gcm_mem_map_smul hc]
  show (∀ y ∈ Λ.map (DistribSMul.toAddMonoidHom V c), ∃ m : ℤ, altE H' x y = (m : ℝ)) ↔
    (∀ y ∈ Λ, ∃ m : ℤ, altE H (c⁻¹ • x) y = (m : ℝ))
  constructor
  · intro hx y hy
    have := hx (c • y) ((gcm_mem_map_smul hc Λ _).2 (by rw [inv_smul_smul₀ hc]; exact hy))
    rwa [gcm_altE_scale hH', inv_smul_smul₀ hc] at this
  · intro hx y hy
    rw [gcm_altE_scale hH']
    exact hx _ ((gcm_mem_map_smul hc Λ y).1 hy)
end Formalism.L2.DIV.C.X
