-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericTorus.Rel.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:33:05.324381+00:00
-- url     : https://prove2.me/submissions/529be1e6-1c8f-4236-827d-072a94dde922

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusKernelGenericFibre
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_79.hex_2d.Thm_GlobalTheory_splitTorusPointsEquiv_val
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericTorus
open GlobalTheory.ZJ.SplitPull
variable {S : Scheme.{0}} {H : Over S} [GrpObj H] (C : Charts H.left) {d : ℕ} (a : {i // C.wt i = C.c₀})
  (j : Fin d → C.I)
variable {C a j}
namespace GlobalTheory.ZJ.GenericTorus
namespace Rel
theorem _root_.solution {c : Fin d → C.Cl} (hb : C.Based c a j) {Y : Over S} {k : Y ⟶ H} (hk : C.InK a k)
    {s s' : Y ⟶ splitTorus S (Fin d → ℤ)} (hs : Rel C a j k s) (hs' : Rel C a j k s') : s = s' := by
  obtain ⟨h, h₁, -⟩ := hk
  apply (splitTorusPointsEquiv S (Fin d → ℤ) Y).injective
  have key : ∀ n, splitTorusPointsEquiv S (Fin d → ℤ) Y s (Multiplicative.ofAdd (Pi.single n 1)) =
      splitTorusPointsEquiv S (Fin d → ℤ) Y s' (Multiplicative.ofAdd (Pi.single n 1)) := by
    intro n
    have hu : IsUnit (((1 : Y ⟶ H).left.appLE _ ⊤ h₁).hom (C.r a (j n))) := by
      have b := Scheme.basicOpen_appLE (1 : Y ⟶ H).left ⊤ _ h₁ (C.r a (j n))
      refine RingedSpace.isUnit_of_isUnit_germ _ _ _ fun y hy => ?_
      refine (Scheme.mem_basicOpen _ _ y hy).1 (b.ge ⟨hy, ?_⟩)
      rw [one_left_eq]
      exact (hb.2 n).2 (Set.mem_univ _)
    apply Units.ext
    rw [splitTorusPointsEquiv_val, splitTorusPointsEquiv_val]
    exact hu.mul_right_cancel ((hs n h h₁).symm.trans (hs' n h h₁))
  apply MonoidHom.toAdditiveRight.injective
  refine AddMonoidHom.functions_ext' _ _ _ fun n => AddMonoidHom.ext_int ?_
  exact congrArg Additive.ofMul (key n)
end Rel
end GlobalTheory.ZJ.GenericTorus
