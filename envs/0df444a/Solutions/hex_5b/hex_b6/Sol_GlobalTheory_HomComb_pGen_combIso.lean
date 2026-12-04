-- Prove2me | solution 1 for GlobalTheory.HomComb.pGen_combIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:42:22.746745+00:00
-- url     : https://prove2.me/submissions/6414e2d1-c1c2-498e-8496-c3f47aed2ecc

import Mathlib
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullRigIsSymmetric
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLeftInverse
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_HomComb_gw_combIso
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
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
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Serre GlobalTheory.CechPic GlobalTheory.HermTensorLB GlobalTheory.HomComb
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.HomComb
open ReciprocityTheory.ChartRestriction.G.Out
variable {X X' W W' Y Y' Y₀ Y₀' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {Φ : W' ⟶ W}
  {J K : Type} [Fintype J] [Fintype K] {u : J → (W ⟶ X)} {u' : J → (W' ⟶ X')}
namespace GlobalTheory.HomComb
theorem _root_.solution (hu : ∀ i, u' i ≫ F = Φ ≫ u i) (δ : J → ℤ) {w : LB.Iso L' (L.pull F)} (hw : PGen w) :
    PGen (L := LB.LinComb L u δ) (L' := LB.LinComb L' u' δ) (combIso hu δ w) := by
  intro Z f z j j' k k' hj hj' hk hk'
  rw [gw_combIso hu δ w f z j k hj hk, gw_combIso hu δ w f z j' k' hj' hk']
  refine Eq.trans ?_ (congrArg (· * _) (congrArg₂ (fun a b => a * b⁻¹) (gm_linComb L u δ (f ≫ Φ) z j j' hj hj')
    (gm_linComb L' u' δ f z k k' hk hk'))).symm
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hw Z (f ≫ u' i) z (j i) (j' i) (k i) (k' i) (mem_of_comm (hu i).symm (f z) (Set.mem_iInter.1 hj i))
    (mem_of_comm (hu i).symm (f z) (Set.mem_iInter.1 hj' i)) (Set.mem_iInter.1 hk i) (Set.mem_iInter.1 hk' i),
    mul_zpow, mul_zpow, inv_zpow, Category.assoc, Category.assoc, hu]
end GlobalTheory.HomComb
