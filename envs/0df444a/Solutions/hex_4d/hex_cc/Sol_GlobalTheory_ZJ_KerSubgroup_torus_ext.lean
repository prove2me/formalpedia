-- Prove2me | solution 1 for GlobalTheory.ZJ.KerSubgroup.torus_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:34:39.665139+00:00
-- url     : https://prove2.me/submissions/a1a432a7-c7df-430e-8efb-16314ba612bf

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_52.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosFieldStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMonHomGenericFibreKernelTorus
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
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.KerSubgroup
open SplitPull
variable {S : Scheme.{0}} {H : Over S} [GrpObj H]
namespace GlobalTheory.ZJ.KerSubgroup
theorem _root_.solution {d : ℕ} {Y : Over S} (t₁ t₂ : Y ⟶ splitTorus S (Fin d → ℤ))
    (h : ∀ n, t₁.left.appTop.hom (charUnit S _ (Pi.single n 1)).val =
      t₂.left.appTop.hom (charUnit S _ (Pi.single n 1)).val) : t₁ = t₂ := by
  apply (splitTorusPointsEquiv S _ Y).injective
  apply MonoidHom.toAdditiveRight.injective
  refine AddMonoidHom.toIntLinearMap_injective ((Pi.basisFun ℤ (Fin d)).ext fun n => ?_)
  rw [Pi.basisFun_apply]
  refine congrArg Additive.ofMul (Units.ext ?_)
  exact (splitTorusPointsEquiv_val S _ Y t₁ _).trans ((h n).trans (splitTorusPointsEquiv_val S _ Y t₂ _).symm)
end GlobalTheory.ZJ.KerSubgroup
