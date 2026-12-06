-- Prove2me | solution 1 for GlobalTheory.LieVB.isTorsionFree_of_mono_toBidual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:27:31.983137+00:00
-- url     : https://prove2.me/submissions/12b64998-e95d-4f83-a966-f0ce3bab37e4

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEquivariantToBidual
import Definitions.hex_2c.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualDualMapEigenImageInclusion
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC structureModule)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.LieVB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {O : Type} [CommRing O]
namespace GlobalTheory.LieVB
theorem _root_.solution [IsIntegral X] [Mono (cartierDualToBidual F)] : IsTorsionFree F := by
  refine IsTorsionFree.of_mono (fun V hV l hl => dual_ext fun W h s => ?_) (cartierDualToBidual F)
  rcases eq_or_ne W ⊥ with rfl | hW'
  · exact Subsingleton.elim _ _
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hW'
  have hW := genericPoint_mem hx
  obtain ⟨T, hT, i₁, i₂, e⟩ := (dual (dual F)).presheaf.germ_eq _ hW hW (resM _ h l) 0
    (by rw [Twist.germ_resM, hl, map_zero])
  have : Nonempty T := ⟨⟨_, hT⟩⟩
  refine map_injective_of_isIntegral X i₁ ?_
  have e' : resM _ i₁.le (resM _ h l) = 0 := e.trans (map_zero _)
  have := congrArg (fun m => dualApp m le_rfl (resM _ i₁.le s)) e'
  exact (dualApp_resM l h i₁.le s).symm.trans (this.trans (map_zero _).symm)
end GlobalTheory.LieVB
