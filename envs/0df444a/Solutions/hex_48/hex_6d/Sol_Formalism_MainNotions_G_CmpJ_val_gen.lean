-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.val_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:09:36.174317+00:00
-- url     : https://prove2.me/submissions/38a4b92e-69df-4748-b8ab-81a09bb3d005

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Theorems.hex_5f.hex_ee.Thm_Formalism_MainNotions_G_CmpJ_val_quot_nonneg
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp
variable {LL Kf O V W ι : Type} [Field LL] [Field Kf] [CommRing O] [Algebra O Kf] [AddCommGroup V] [Module LL V]
  [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W] {e : LL →+* Kf}
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (f : V →ₛₗ[e] W) (A : Subring LL) (val : AddValuation LL (WithTop ℤ)) (hval : ∀ a, a ∈ A ↔ 0 ≤ val a)
    (b : Module.Basis ι LL V) (hli : LinearIndependent Kf fun i => f (b i)) (N : Submodule O W)
    (hN : N ≤ Submodule.span O (Set.range fun i => f (b i))) (t : Kf) (y : V) (hy : f y ∈ scale t N) :
    ∃ (a : LL) (z : V), z ∈ Submodule.span A (Set.range b) ∧ y = a • z ∧
      (a = 0 ∨ ∃ o : O, e a = t * algebraMap O Kf o) := by
  obtain ⟨F, hF, hFy⟩ := hy
  change t • F = f y at hFy
  obtain ⟨l, hl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (hN hF)
  by_cases hy0 : y = 0
  · exact ⟨0, 0, Submodule.zero_mem _, by rw [hy0, smul_zero], Or.inl rfl⟩
  have hsupp : (b.repr y).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    exact hy0 (b.repr.map_eq_zero_iff.1 h0)
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image _ (fun i => val (b.repr y i)) hsupp
  have ha : b.repr y i0 ≠ 0 := Finsupp.mem_support_iff.1 hi0
  have hyy : y = ∑ i ∈ (b.repr y).support, (b.repr y) i • b i := by
    have h1 := (b.linearCombination_repr y).symm
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h1
  have e1 : f y = Finsupp.linearCombination Kf (fun i => f (b i)) ((b.repr y).mapRange e (map_zero e)) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (h := fun i (a : Kf) => a • f (b i)) (fun i => zero_smul _ _)]
    have h1 := congrArg f hyy
    rw [map_sum] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => LinearMap.map_smulₛₗ f _ _
  have e2 : t • F = Finsupp.linearCombination Kf (fun i => f (b i))
      (l.mapRange (fun o => t * algebraMap O Kf o) (by rw [map_zero, mul_zero])) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (h := fun i (a : Kf) => a • f (b i)) (fun i => zero_smul _ _), ← hl, Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show t • (l i • f (b i)) = (t * algebraMap O Kf (l i)) • f (b i)
    rw [mul_smul, algebraMap_smul]
  have h3 := hli (e1.symm.trans (hFy.symm.trans e2))
  have h4 : e (b.repr y i0) = t * algebraMap O Kf (l i0) := by
    have := DFunLike.congr_fun h3 i0
    rwa [Finsupp.mapRange_apply, Finsupp.mapRange_apply] at this
  refine ⟨b.repr y i0, (b.repr y i0)⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ ha, one_smul], Or.inr ⟨l i0, h4⟩⟩
  have hz : (b.repr y i0)⁻¹ • y = ∑ i ∈ (b.repr y).support, ((b.repr y i0)⁻¹ * (b.repr y) i) • b i := by
    calc (b.repr y i0)⁻¹ • y = (b.repr y i0)⁻¹ • ∑ i ∈ (b.repr y).support, (b.repr y) i • b i := by rw [← hyy]
      _ = _ := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
  rw [hz]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hc : (b.repr y i0)⁻¹ * (b.repr y) i ∈ A := (hval _).2 (val_quot_nonneg val ha (hmin i hi))
  exact Submodule.smul_mem (Submodule.span A (Set.range b)) ⟨_, hc⟩ (Submodule.subset_span ⟨i, rfl⟩)
end Formalism.MainNotions.G.CmpJ
