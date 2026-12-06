-- Prove2me | solution 1 for P2M_GlobalTheory_LieVB_eigenIm__app_eq_zero_iff_ae7da60d163e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:40:37.827269+00:00
-- url     : https://prove2.me/submissions/1f8806b0-408f-42e7-8c95-9f7b68952851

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
import Theorems.hex_2a.hex_80.Thm_GlobalTheory_VB_Sub_incl_app_mem
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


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
variable (ρ : O →+* End F) (σ : O →+* Γ(X, ⊤))
namespace GlobalTheory.LieVB
theorem _root_.solution {V : X.Opens} {s : Γ(F, V)} : (eigenImπ ρ σ).app V s = 0 ↔
    ∀ (W : X.Opens) (h : W ≤ V) (l : Γ(dual F, W)), l ∈ (eigenSub (dualAct ρ) σ).sec W →
      dualApp l le_rfl (resM F h s) = 0 := by
  have e : (eigenImι ρ σ).app V ((eigenImπ ρ σ).app V s) = (eigenEval ρ σ).app V s :=
    congr(($(eigenImπ_ι ρ σ)).app V s)
  rw [← map_eq_zero_iff _ (QCoh.injective_app_of_mono (eigenImι ρ σ) V), e]
  exact ⟨fun H W h l hl => congrArg (dualApp · h ((eigenSub _ σ).mkSec l hl)) H,
    fun H => dual_ext fun W h l => H W h _ ((eigenSub _ σ).incl_app_mem l)⟩
end GlobalTheory.LieVB
