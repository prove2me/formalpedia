-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.affinePoint_add_constMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:02:15.125595+00:00
-- url     : https://prove2.me/submissions/0bf20734-236a-487e-98a3-4ea06a48536e

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
import Theorems.hex_3f.hex_1b.Thm_GroundTheory_Global_Elliptic_ne_algebraMap_of_transcendental
import Theorems.hex_74.hex_b5.Thm_GroundTheory_Global_Elliptic_add_some_germ
import Theorems.hex_77.hex_92.Thm_GroundTheory_Global_Elliptic_transcendental_germ_weierstrassP_affine
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_11.hex_af.Thm_GroundTheory_Global_Elliptic_equation_weierstrassP
import Theorems.hex_76.hex_e9.Thm_GroundTheory_Global_Elliptic_isPeriodic_derivWeierstrassP
import Theorems.hex_8c.hex_3c.Thm_GroundTheory_Global_Elliptic_isPeriodic_weierstrassP
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk



set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L : PeriodPair)
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (t s c : ℂ) (ht : t ≠ 0) :
    affinePoint L t s ht + constMap (weierstrassCurve L) MeroField (toPoint L c) =
      affinePoint L t (s + c) ht := by
  by_cases hc : c ∈ L.lattice
  · rw [toPoint_of_mem hc, map_zero, add_zero]
    simp only [affinePoint, Point.some.injEq]
    have e : ∀ z : ℂ, t * z + (s + c) = t * z + s + c := fun z ↦ by ring
    simp only [e, isPeriodic_weierstrassP _ c hc, isPeriodic_derivWeierstrassP _ c hc, and_self]
  · have hcp : constMap (weierstrassCurve L) MeroField (toPoint L c) =
        .some (germ fun _ ↦ ℘[L] c) (germ fun _ ↦ ℘'[L] c / 2)
          (equation_iff_nonsingular.1 (equation_germ (Meromorphic.const _) (Meromorphic.const _)
            (Eventually.of_forall fun _ ↦ equation_weierstrassP L hc))) := by
      rw [toPoint_of_notMem hc]
      show Point.some _ _ _ = Point.some _ _ _
      rw [Point.some.injEq]
      exact ⟨(germ_const _).symm, (germ_const _).symm⟩
    rw [hcp]
    apply add_some_germ (meromorphic_weierstrassP_affine L _ _)
      (meromorphic_derivWeierstrassP_half_affine L _ _) (Meromorphic.const _) (Meromorphic.const _)
      (meromorphic_weierstrassP_affine L _ _) (meromorphic_derivWeierstrassP_half_affine L _ _)
    · rw [germ_const]
      exact ne_algebraMap_of_transcendental (transcendental_germ_weierstrassP_affine L t s ht) _
    filter_upwards [eventually_affine (eventually_notMem_lattice L) ht s,
      eventually_affine (eventually_notMem_lattice L) ht (s + c)] with z hz1 hz3
    have e : t * z + s + c = t * z + (s + c) := by ring
    refine ⟨equation_iff_nonsingular.1 (equation_weierstrassP L hz1),
      equation_iff_nonsingular.1 (equation_weierstrassP L hc),
      equation_iff_nonsingular.1 (equation_weierstrassP L hz3), ?_⟩
    have h := toPoint_add (L := L) (t * z + s) c
    rw [toPoint_of_notMem hz1, toPoint_of_notMem hc, e, toPoint_of_notMem hz3] at h
    exact h.symm
end GroundTheory.Global.Elliptic
