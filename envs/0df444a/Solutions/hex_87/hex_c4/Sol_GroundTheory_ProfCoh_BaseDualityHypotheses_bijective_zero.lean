-- Prove2me | solution 1 for GroundTheory.ProfCoh.BaseDualityHypotheses.bijective_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:53:41.677819+00:00
-- url     : https://prove2.me/submissions/01dbfa5a-51e7-40b3-b0fd-427a548b3b65

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
import Theorems.hex_aa.hex_af.Thm_GroundTheory_ProfCoh_compactZmodDualityMap_apply
import Theorems.hex_eb.hex_98.Thm_GroundTheory_ProfCoh_BaseDualityHypotheses_T_compactCupRes_zmodH0Class
import Theorems.hex_39.hex_fa.Thm_GroundTheory_ProfCoh_zmodH0Class_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {ι : Type u} [Fintype ι] [Nonempty ι] {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] [∀ v, CompactSpace (H v)] [∀ v, TotallyDisconnectedSpace (H v)]
  {φ : ∀ v, H v →ₜ* G} {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {hD : ∀ d : D, n • d = 0} {t : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ ZMod n}
  {T : compactCohomologyRes φ D 3 →+ ZMod n}
open GroundTheory.ProfCoh.BaseDualityHypotheses
variable (hyp : BaseDualityHypotheses φ D hD t T)
include hyp
omit [CompactSpace G] [TotallyDisconnectedSpace G] [∀ v, CompactSpace (H v)]
  [∀ v, TotallyDisconnectedSpace (H v)] [Nonempty ι]
namespace GroundTheory.ProfCoh.BaseDualityHypotheses
theorem _root_.solution (h : 0 + 3 = 3) : Function.Bijective (compactZmodDualityMap φ D hD T h) := by
  have key : ∀ (a : ZMod n) (y : compactCohomologyRes φ D 3),
      compactZmodDualityMap φ D hD T h (zmodH0Class a) y = a * T y := fun a y => by
    rw [compactZmodDualityMap_apply, hyp.T_compactCupRes_zmodH0Class, nsmul_eq_mul, ZMod.natCast_zmod_val]
  obtain ⟨y₁, hy₁⟩ := hyp.bijective_alt.2 1
  refine ⟨fun x x' hxx' => ?_, fun χ => ⟨zmodH0Class (χ y₁), AddMonoidHom.ext fun y => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := zmodH0Class_surjective (H := G) (n := n) x
    obtain ⟨a', rfl⟩ := zmodH0Class_surjective (H := G) (n := n) x'
    have e := DFunLike.congr_fun hxx' y₁
    rw [key, key, hy₁, mul_one, mul_one] at e
    rw [e]
  · have hy : y = (T y).val • y₁ := hyp.bijective_alt.1 (by
      rw [map_nsmul, hy₁, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val])
    rw [key]
    conv_rhs => rw [hy]
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
end GroundTheory.ProfCoh.BaseDualityHypotheses
