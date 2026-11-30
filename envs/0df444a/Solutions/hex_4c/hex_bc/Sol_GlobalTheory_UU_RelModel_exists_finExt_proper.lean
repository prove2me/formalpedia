-- Prove2me | solution 1 for GlobalTheory.UU.RelModel.exists_finExt_proper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:10.803681+00:00
-- url     : https://prove2.me/submissions/e9b29510-d823-4b27-9e0a-ad3d7797a3a6

import Mathlib
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecEqOfSecConst
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_3a.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePtRight
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ed.hex_f9.Thm_GlobalTheory_exists_complete_dvr_finite_subalgebra
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.RelModel
namespace GlobalTheory.UU.RelModel
theorem _root_.solution (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (h : CDVR V) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsLocalRing W) (_ : Algebra V W), FinExt V W ∧
      ¬ Function.Surjective (algebraMap V W) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap V (Kbar V) p) two_pos
  have inj : Function.Injective (algebraMap V (Kbar V)) := by
    rw [IsScalarTower.algebraMap_eq V (FractionRing V) (Kbar V)]
    exact (algebraMap (FractionRing V) (Kbar V)).injective.comp (IsFractionRing.injective V _)
  have : FaithfulSMul V (Kbar V) := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have : Algebra.IsAlgebraic V (FractionRing V) := IsLocalization.isAlgebraic _ (nonZeroDivisors V)
  have : Algebra.IsAlgebraic V (Kbar V) := Algebra.IsAlgebraic.trans V (FractionRing V) (Kbar V)
  obtain ⟨W, hW, -, c, f, fr, l, -, hi⟩ := GlobalTheory.exists_complete_dvr_finite_subalgebra V (Kbar V) {x}
  have xi : IsIntegral V x := IsIntegral.of_pow two_pos (hx ▸ isIntegral_algebraMap)
  refine ⟨W, inferInstance, inferInstance, inferInstance, ⟨f, fr, inferInstance, l, c⟩, fun s => ?_⟩
  obtain ⟨a, ha⟩ := s ⟨x, hi x (Finset.mem_singleton_self x) xi⟩
  have e : algebraMap V (Kbar V) a = x := congrArg Subtype.val ha
  have e2 : p = a * a := inj (by rw [← hx, map_mul, e, pow_two])
  exact hp.not_isUnit (e2 ▸ ((hp.isUnit_or_isUnit e2).elim (fun u => u.mul u) fun u => u.mul u))
end GlobalTheory.UU.RelModel
