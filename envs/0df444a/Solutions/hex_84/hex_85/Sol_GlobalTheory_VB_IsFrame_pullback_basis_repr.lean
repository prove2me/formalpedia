-- Prove2me | solution 1 for GlobalTheory.VB.IsFrame.pullback_basis_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:30:17.689717+00:00
-- url     : https://prove2.me/submissions/377639dc-87d8-4cd1-ab72-18078cfb725b

import Mathlib
import Definitions.hex_3c.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFrameOfForallExists
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_0f.hex_63.Thm_GlobalTheory_QCoh_pullbackSections_res
import Theorems.hex_7e.hex_c0.Thm_GlobalTheory_QCoh_pullbackSections_smul
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_52.hex_d5.Thm_GlobalTheory_VB_IsFrame_coe_basis
import Theorems.hex_dc.hex_47.Thm_GlobalTheory_VB_IsFrame_comp_equiv
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
namespace GlobalTheory.VB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {ι : Type} [Fintype ι]
namespace IsFrame
variable {e : ι → Γ(F, U)}
end IsFrame
variable {r : ℕ}
namespace IsFrame
variable [DecidableEq ι] {U' U'' : X.Opens} {e : ι → Γ(F, U)} {e' : ι → Γ(F, U')}
  {e'' : ι → Γ(F, U'')}
private theorem pullbackSections_resM [F.IsQuasicoherent] (f : Y ⟶ X) (h : V ≤ U) {T : Y.Opens}
    (hT : T ≤ f ⁻¹ᵁ V) (x : Γ(F, U)) :
    QCoh.pullbackSections f F hT (resM F h x) =
      resM _ (hT.trans (f.preimage_mono h)) (QCoh.pullbackSections f F (le_refl (f ⁻¹ᵁ U)) x) := by
  rw [QCoh.pullbackSections_res f F hT h x,
    QCoh.res_pullbackSections f F (le_refl (f ⁻¹ᵁ U)) (hT.trans (f.preimage_mono h)) x]
end IsFrame
example {e : Fin 2 → Γ(F, U)} (he : IsFrame e) :
    (he.detUnit (he.comp_equiv (Equiv.swap 0 1)) le_rfl le_rfl : Γ(X, U)) = -1 := by
  rw [IsFrame.val_detUnit]
  have := (he.basis le_rfl).det.map_swap (he.basis le_rfl) (i := 0) (j := 1) (by decide)
  rw [Module.Basis.det_self, he.coe_basis] at this
  exact this
end GlobalTheory.VB
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
open GlobalTheory GlobalTheory.VB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {ι : Type} [Fintype ι]
variable {r : ℕ}
open GlobalTheory.VB.IsFrame
variable [DecidableEq ι] {U' U'' : X.Opens} {e : ι → Γ(F, U)} {e' : ι → Γ(F, U')}
  {e'' : ι → Γ(F, U'')}
omit [DecidableEq ι]
namespace GlobalTheory.VB.IsFrame
theorem _root_.solution [F.IsQuasicoherent] (he : IsFrame e) (f : Y ⟶ X) (h : V ≤ U)
    {T : Y.Opens} (hT : T ≤ f ⁻¹ᵁ V) (s : Γ(F, V)) (i : ι) :
    ((he.pullback f).basis (hT.trans (f.preimage_mono h))).repr
      (QCoh.pullbackSections f F hT s) i = f.appLE V T hT ((he.basis h).repr s i) := by
  have key : QCoh.pullbackSections f F hT s = ∑ j, f.appLE V T hT ((he.basis h).repr s j) •
      ((he.pullback f).basis (hT.trans (f.preimage_mono h))) j := by
    conv_lhs => rw [← (he.basis h).sum_repr s]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [QCoh.pullbackSections_smul, IsFrame.basis_apply, IsFrame.basis_apply, pullbackSections_resM]
  rw [key, Module.Basis.repr_sum_self]
end GlobalTheory.VB.IsFrame
