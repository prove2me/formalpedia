-- Prove2me | solution 1 for GlobalTheory.SelfUnif.exists_spread_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:35:05.615489+00:00
-- url     : https://prove2.me/submissions/0db58342-118d-4df8-b3ab-6903b877d114

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_2c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGt
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalOfPointwise
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_0c.hex_14.Thm_GlobalTheory_SecSpread_exists_spread
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SelfUnif
variable {X X' : Scheme.{0}} {L : LB X}
namespace GlobalTheory.SelfUnif
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {p : X ⟶ Sp R} {φ : X' ⟶ X} {π : X' ⟶ Sp K}
    (H : IsPullback φ π p (spMap (algebraMap R K))) [Flat p] [QuasiCompact p] (hL : L.IsLB) (k : ℤ)
    (s : LB.Sec (LB.LinComb L (fun _ : Fin 1 => φ) (fun _ => k))) :
    ∃ d : R, d ≠ 0 ∧ ∃ θ : LB.Sec (LB.LinComb L (fun _ : Fin 1 => 𝟙 X) (fun _ => k)),
      ∀ y J, Good L y J → sval θ φ y J = cst (φ ≫ p) y d * sval s (𝟙 _) y J := by
  let N := LB.LinComb L (fun _ : Fin 1 => 𝟙 X) (fun _ => k)
  have le : ∀ J : PUnit → N.ι, (N.pull φ).U J ≤ LB.wchart L (fun _ : Fin 1 => φ) (J PUnit.unit) :=
    fun J y hy => Set.mem_iInter.2 fun a => Set.mem_iInter.1 (mem_pull.1 hy) a
  let s' : (N.pull φ).Sec :=
    { f := fun J => resG X' (le J) (s.f (J PUnit.unit))
      compat := fun J J' => fn_ext fun y hy => by
        have hy' : (𝟙 X' : X' ⟶ X') y ∈ (N.pull φ).U J ⊓ (N.pull φ).U J' := hy
        rw [gs_mul _ y _ hy', gs_res _ y _ hy', gs_res _ y _ hy', gs_unit _ y _ hy']
        refine (gs_res (𝟙 X') y (le J) hy'.1 _).trans (Eq.trans ?_ (congrArg _ (gs_res (𝟙 X') y (le J') hy'.2 _)).symm)
        refine (sec_trans s (𝟙 X') y (le J hy.1) (le J' hy.2)).trans (congrArg (fun u => Units.val u * _) ?_)
        refine Eq.trans ?_ (gm_linComb N _ _ (𝟙 X') y J J' hy.1 hy.2).symm
        rw [Fintype.prod_unique, zpow_one]
        refine Eq.trans ?_ (gm_linComb L _ _ (𝟙 X' ≫ φ) y (J PUnit.unit) (J' PUnit.unit) (mem_pull.1 hy.1)
          (mem_pull.1 hy.2)).symm
        rfl }
  obtain ⟨d, hd, θ, hθ⟩ := SecSpread.exists_spread H (DVR.linComb_isLB L hL _ _) s'
  refine ⟨d, hd, θ, fun y J hJ => ?_⟩
  have hm := hJ.mem (fun _ : Fin 1 => 𝟙 X) φ
  refine (hθ _ y hm).trans (congrArg _ ?_)
  exact gs_res (𝟙 X') y (le fun _ _ => J φ) (mem_pull (L := N) (F := φ) (x := y).2 hm) _
end GlobalTheory.SelfUnif
