-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.ngs_T_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:03:58.098139+00:00
-- url     : https://prove2.me/submissions/c5fabc24-64e1-49fe-aa78-f26ddfd89bbe

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_62.hex_0a.Thm_Formalism_MainNotions_KappaEndpoints_ngs_add_right
import Theorems.hex_c5.hex_e3.Thm_Formalism_MainNotions_KappaEndpoints_ngs_perp_span
import Theorems.hex_93.hex_d3.Thm_Formalism_MainNotions_KappaEndpoints_ngsT_apply
import Theorems.hex_8f.hex_6d.Thm_Formalism_MainNotions_KappaEndpoints_ngs_pi
import Theorems.hex_14.hex_a2.Thm_P2M_Formalism_MainNotions_KappaEndpoints_ngs_pi__e424941e3862
import Theorems.hex_c2.hex_0a.Thm_Formalism_MainNotions_KappaEndpoints_ngs_perp
import Theorems.hex_c0.hex_eb.Thm_Formalism_MainNotions_BridgeLemma_h_sum_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (m m' : ι → V) (hu : IsUnit (H.gram m).det) (hg : H.gram m' = H.gram m)
    (h1 : ∀ i, m' i ∈ Submodule.span E (Set.range m)) (v w : V) :
    H.h (ngsT H m m' v) (ngsT H m m' w) = H.h v w := by
  have hsp : ∀ x : V, ∑ i, ngsC H m x i • m' i ∈ Submodule.span E (Set.range m) := fun x =>
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (h1 i))
  have hsp0 : ∀ x : V, ∑ i, ngsC H m x i • m i ∈ Submodule.span E (Set.range m) := fun x =>
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have z1 : ∀ x y p : V, p ∈ Submodule.span E (Set.range m) →
      H.h (x - ∑ i, ngsC H m x i • m i) p = 0 := fun x _ p hp => ngs_perp_span m (ngs_perp m hu x) hp
  have z2 : ∀ x p : V, p ∈ Submodule.span E (Set.range m) → H.h p (x - ∑ i, ngsC H m x i • m i) = 0 := fun x p hp => by
    rw [H.h_herm _ p, z1 x x p hp, map_zero]
  have e1 : H.h (∑ i, ngsC H m v i • m' i) (∑ i, ngsC H m w i • m' i) =
      H.h (∑ i, ngsC H m v i • m i) (∑ i, ngsC H m w i • m i) := by
    rw [h_sum_left, h_sum_left]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [H.h_herm _ (m' i), ngs_pi' m m' hu hg, H.h_herm _ (m i), ngs_pi m hu]
  have e2 : H.h v w = H.h (v - ∑ i, ngsC H m v i • m i) (w - ∑ i, ngsC H m w i • m i) +
      H.h (∑ i, ngsC H m v i • m i) (∑ i, ngsC H m w i • m i) := by
    have hv : v = (v - ∑ i, ngsC H m v i • m i) + ∑ i, ngsC H m v i • m i := by abel
    have hw : w = (w - ∑ i, ngsC H m w i • m i) + ∑ i, ngsC H m w i • m i := by abel
    conv_lhs => rw [hv, hw]
    rw [H.h_add_left, ngs_add_right, ngs_add_right, z1 v v _ (hsp0 w), z2 w _ (hsp0 v)]
    ring
  rw [ngsT_apply, ngsT_apply, H.h_add_left, ngs_add_right, ngs_add_right, z1 v v _ (hsp w), z2 w _ (hsp v), e1, e2]
  ring
end Formalism.MainNotions.KappaEndpoints
