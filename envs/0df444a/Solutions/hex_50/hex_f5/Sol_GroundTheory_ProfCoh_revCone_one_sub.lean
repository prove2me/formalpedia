-- Prove2me | solution 1 for GroundTheory.ProfCoh.revCone_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T00:58:39.572241+00:00
-- url     : https://prove2.me/submissions/1bfeb428-eee9-4e89-90b8-62991c103596

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
import Theorems.hex_09.hex_eb.Thm_GroundTheory_ProfCoh_cochainOf_revLC
import Theorems.hex_83.hex_74.Thm_GroundTheory_ProfCoh_revCochain_zero
import Theorems.hex_80.hex_c9.Thm_P2M_GroundTheory_ProfCoh_cochainOf_sub__0c366fc000e4
import Theorems.hex_ab.hex_b6.Thm_GroundTheory_ProfCoh_revLC_one_sub
import Theorems.hex_d2.hex_11.Thm_GroundTheory_ProfCoh_revHtpyTwoLC_zero
import Theorems.hex_94.hex_45.Thm_GroundTheory_ProfCoh_compactMkSucc_sub
import Theorems.hex_69.hex_70.Thm_GroundTheory_ProfCoh_compactMkSucc_eq_iff
import Theorems.hex_b2.hex_58.Thm_GroundTheory_ProfCoh_d_compactMkZero
import Theorems.hex_a3.hex_da.Thm_GroundTheory_ProfCoh_revCone_f_compactMkSucc
import Theorems.hex_c9.hex_41.Thm_GroundTheory_ProfCoh_cochainOf_localRes_one_apply
import Theorems.hex_95.hex_4d.Thm_GroundTheory_ProfCoh_cochainOf_d_zero_one_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G) (A : Rep.{u} k G) [IsDiscreteRep A]
  (Aᵥ : ∀ v, Rep.{u} k (H v)) [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : (cochainsComplex A).X (0 + 1))
    (y : (piComplex fun v => cochainsComplex (Aᵥ v)).X 0)
    (hx : ((cochainsComplex A).d (0 + 1) (0 + 1 + 1)).hom x = 0)
    (hy : ((localRes φ A Aᵥ a).f (0 + 1)).hom x -
      ((piComplex fun v => cochainsComplex (Aᵥ v)).d 0 (0 + 1)).hom y = 0) :
    ((revCone φ A Aᵥ a).f (0 + 1)).hom (compactMkSucc φ A Aᵥ a x y) - compactMkSucc φ A Aᵥ a x y =
      ((compactCochains φ A Aᵥ a).d 0 (0 + 1)).hom (compactMkZero φ A Aᵥ a (revHtpyOneLC x)) := by
  rw [revCone_f_compactMkSucc, compactMkSucc_sub, d_compactMkZero, compactMkSucc_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [revLC_one_sub, hx, revHtpyTwoLC_zero, add_zero]
  · funext v
    apply cochainOf_injective
    funext t
    have hv := congrArg (fun w => cochainOf (Aᵥ v) (w v) ![1]) hy
    change cochainOf (Aᵥ v) (((localRes φ A Aᵥ a).f 1).hom x v) ![1] -
      cochainOf (Aᵥ v) (((piComplex fun v => cochainsComplex (Aᵥ v)).d 0 1).hom y v) ![1] = 0 at hv
    rw [cochainOf_localRes_one_apply, piComplex_d_hom_apply', cochainOf_d_zero_one_apply, sub_zero] at hv
    change cochainOf (Aᵥ v) (((revLC (Aᵥ v)).f 0).hom (y v) - y v) t =
      (a v).hom (cochainOf A x ![1])
    rw [hv, cochainOf_sub', cochainOf_revLC, revCochain_zero, sub_self]
    rfl
end GroundTheory.ProfCoh
