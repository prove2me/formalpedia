-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericWt.hasWt_single_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:34:07.654226+00:00
-- url     : https://prove2.me/submissions/00cc7b6b-de47-481a-b312-ee6e0b13e2bb

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusStableWeightsGenericFibre
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ GlobalTheory.ZJ.SplitPull
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericWt
variable {S : Scheme.{0}} {H : Over S} [GrpObj H] {C : Charts H.left} {a a' : {i // C.wt i = C.c₀}} {d : ℕ}
  {j : Fin d → C.I} {i : splitTorus S (Fin d → ℤ) ⟶ H} (hi : C.KerIs a j i)
include hi
namespace GlobalTheory.ZJ.GenericWt
theorem _root_.solution {c : Fin d → C.Cl} (hb : C.Based c a j) (n : Fin d) (v : Γ(H.left, C.W a')) :
    HasWt i (C.W a') v (Pi.single n 1) ↔ ∀ Y, Idn C a a' (C.r a (j n)) v Y := by
  constructor
  · intro h Y k g hk h₁ h₂ h₃ h₄
    obtain ⟨t, rfl⟩ := (hi.2.1 Y k).1 hk
    rw [h Y t g h₃ h₄, hi.2.2 Y t n h₁ h₂]
    ring
  · intro h Y t g h₃ h₄
    obtain ⟨h₁, h₂, w⟩ := (hi.2.1 Y _).2 ⟨t, rfl⟩
    have := h Y _ g ⟨h₁, h₂, w⟩ h₁ h₂ h₃ h₄
    rw [hi.2.2 Y t n h₁ h₂] at this
    have hu : IsUnit (((1 : Y ⟶ H).left.appLE _ ⊤ h₂).hom (C.r a (j n))) := by
      refine Y.left.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => (Y.left.mem_basicOpen _ y hy).1 ?_
      exact (Scheme.basicOpen_appLE (1 : Y ⟶ H).left ⊤ _ h₂ (C.r a (j n))).ge
        ⟨hy, (toUnit Y).left.preimage_mono (hb.2 n).2 hy⟩
    refine hu.mul_right_cancel (this.trans ?_)
    ring
end GlobalTheory.ZJ.GenericWt
