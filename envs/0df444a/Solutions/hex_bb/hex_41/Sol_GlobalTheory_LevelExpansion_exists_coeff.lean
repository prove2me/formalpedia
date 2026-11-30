-- Prove2me | solution 1 for GlobalTheory.LevelExpansion.exists_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:54:42.57568+00:00
-- url     : https://prove2.me/submissions/dbc45be2-2828-47cd-b344-bfbf35653505

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Theorems.hex_ba.hex_2d.Thm_GlobalTheory_LevelExpansion_exists_descent
import Theorems.hex_57.hex_7b.Thm_GlobalTheory_LevelExpansion_formEq
import Theorems.hex_50.hex_fa.Thm_GlobalTheory_LinDescent_exists_descent
import Theorems.hex_d1.hex_42.Thm_GlobalTheory_TorusCoord_val_torus_point_and_translate
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv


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
open GlobalTheory.UU
noncomputable section
open GlobalTheory
open GlobalTheory.LevelExpansion
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G)
namespace GlobalTheory.LevelExpansion
theorem _root_.solution (k : ℕ) (α : D.X)
    (τ : LB.Sec (LB.LinComb D.P.L (K := Fin 1) (fun _ => g.pG.left) (fun _ => (k : ℤ))))
    (hτ : ∀ (Z : Over _) (t : Z ⟶ splitTorus _ D.X) (y : Z ⟶ thickObj R I e G) (z : Z.left) (J), Good D.P.L z J →
      sval τ ((t ≫ g.i) * y).left z J = gs t.left z ⊤ (charUnit _ D.X α).val * sval τ y.left z J) :
    ∃ f : LB.Sec (LB.LinComb D.P.L (fun i => (D.prBe I e).left ≫ D.famφB α i) (DegPre.famε k)),
      ∀ (z : (thickObj R I e G).left) (J), Good D.P.L z J →
        sval τ (𝟙 (thickObj R I e G).left) z J =
          sval f g.q.left z J * (val (g.t α) (𝟙 (thickObj R I e G).left) z J).val := by
  have := g.q_hom
  have := g.i_hom
  have := g.q_flat
  have := g.q_surj
  have := g.q_affine
  obtain ⟨s, hs⟩ := exists_sec D.P.isLB (formEq g k α)
    (pullMulSec τ (𝟙 _) (LB.invGen D.P.L _ _ (g.t α)) (DVR.invGen_isGen _ _ _ _ (g.t_gen α)))
  have hs' : ∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e G).left) (z : Z) (J), Good D.P.L z J →
      sval s r z J = sval τ r z J * ((val (g.t α) r z J)⁻¹).val := fun Z r z J hJ => by
    refine (hs Z r z J hJ).trans ((sval_pullMulSec _ _ _ _ r z hJ).trans ?_)
    exact congrArg₂ (· * ·) (congrArg (sval τ · z J) (Category.comp_id r)) (congrArg Units.val (val_inv _ r))
  obtain ⟨d, hd⟩ := exists_descent (q := g.q) (i := g.i) (φ := fun i => (D.prBe I e).left ≫ D.famφB α i) (ε := DegPre.famε k)
    g.isKernel D.P.isLB s (fun Z t y z J hJ => by
      refine (hs' _ _ z J hJ).trans (Eq.trans ?_ (hs' _ _ z J hJ).symm)
      rw [hτ Z t y z J hJ, (TorusCoord.val_torus_point_and_translate R I D e G g Z t y z J hJ α).2,
        gs_unit t.left z ⊤ trivial, mul_inv, Units.val_mul, _root_.mul_mul_mul_comm, Units.mul_inv, _root_.one_mul])
  refine ⟨d, fun z J hJ => ?_⟩
  have E := (hd _ (𝟙 _) z J hJ).trans (hs' _ (𝟙 _) z J hJ)
  rw [Category.id_comp] at E
  exact ((congrArg (· * _) E).trans (Units.inv_mul_cancel_right _ _)).symm
end GlobalTheory.LevelExpansion
