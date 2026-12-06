-- Prove2me | solution 1 for GlobalTheory.RaynaudPDiv.exists_tateEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:05:43.466248+00:00
-- url     : https://prove2.me/submissions/8c71feff-9cf7-4d4b-abf6-a4c28c8465e3

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
import Definitions.hex_82.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueTangent
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_90.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionPointsDivisible
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPoint
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_98.hex_1a.Thm_GlobalTheory_PDivGroup_TorsionTower_mulP_y
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.KernelNoTorsion
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RaynaudPDiv
namespace GlobalTheory.RaynaudPDiv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (A : Over (Sp O)) [GrpObj A] [IsCommMonObj A] (G : PDivGroup p O) (t : G.TorsionTower A), ∃ e : G.Tate ≃ₗ[ℤ_[p]] GlobalTheory.HTLat.Tate p (specO O O ⟶ A), ∀ (s : G.Tate) (n : ℕ), (e s).lev n = spOver (s.pt n) ≫ t.y n := by
  intro p _ O _ A _ _ G t
  have hc : ∀ (n : ℕ) (φ : G.A (n + 1) →ₐ[O] O), spOver (φ.comp (G.mulP n : G.A n →ₐ[O] G.A (n + 1))) ≫ t.y n =
      (spOver φ ≫ t.y (n + 1)) ^ p := fun n φ => by
    rw [← spOver_comp, Category.assoc, t.mulP_y, MonObj.comp_pow]
  let f : G.Tate →ₗ[ℤ_[p]] GlobalTheory.HTLat.Tate p (specO O O ⟶ A) :=
    { toFun := fun s => Tate.mk (fun n => spOver (s.pt n) ≫ t.y n) fun n =>
        ⟨(t.exists_iff n _).1 ⟨_, rfl⟩, (hc n _).symm.trans (by rw [s.compat])⟩
      map_add' := fun s s' => Tate.ext fun n => map_mul (t.pts n O) (s.conv n) (s'.conv n)
      map_smul' := fun a s => Tate.ext fun n => map_pow (t.pts n O) (s.conv n) _ }
  refine ⟨.ofBijective f ⟨fun s s' h => TateOver.ext (funext fun n => t.inj n O _ _ (congrArg (·.lev n) h)),
    fun z => ⟨⟨fun n => t.lift n (z.lev n) (z.lev_pow n), fun n => t.inj n O _ _ ?_⟩,
      Tate.ext fun n => t.lift_y n _ (z.lev_pow n)⟩⟩, fun _ _ => rfl⟩
  rw [hc, t.lift_y, t.lift_y]
  exact z.lev_succ n
end GlobalTheory.RaynaudPDiv
