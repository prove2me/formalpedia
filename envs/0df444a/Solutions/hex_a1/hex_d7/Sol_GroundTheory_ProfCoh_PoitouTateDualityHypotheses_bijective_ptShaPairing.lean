-- Prove2me | solution 1 for GroundTheory.ProfCoh.PoitouTateDualityHypotheses.bijective_ptShaPairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:11:41.673483+00:00
-- url     : https://prove2.me/submissions/bb54e239-85d7-4f3f-860a-bb5de12b6820

import Mathlib
import Definitions.hex_ac.hex_dd.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Abstract
import Definitions.hex_d8.hex_4b.Def_GroundTheory_ProfiniteCohomology_PoitouTate_General
import Theorems.hex_f3.hex_0f.Thm_GroundTheory_ProfCoh_PoitouTateDualityHypotheses_ptCompactDualMap_ptLocalToCompact
import Theorems.hex_c0.hex_55.Thm_GroundTheory_ProfCoh_PoitouTateHypotheses_ptCompactDualMap_ptLocalToCompact
import Theorems.hex_89.hex_f0.Thm_GroundTheory_ProfCoh_QZ_exists_comp_eq_of_injective
import Theorems.hex_d4.hex_dc.Thm_GroundTheory_ProfCoh_QZ_exists_comp_eq_of_ker_le
import Theorems.hex_53.hex_78.Thm_GroundTheory_ProfCoh_finite_of_nonempty_addEquiv
import Theorems.hex_4a.hex_da.Thm_GroundTheory_ProfCoh_nsmul_dualRep_eq_zero
import Theorems.hex_31.hex_f0.Thm_GroundTheory_ProfCoh_ptLocalDualMap_apply
import Theorems.hex_33.hex_85.Thm_GroundTheory_ProfCoh_ptShaPairing_apply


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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G) [Fintype ι]
  {n : ℕ} [NeZero n] (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  (t : compactCohomologyRes φ D 3 →+ ZMod n)
  (inv : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ QZ)
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
open GroundTheory.ProfCoh.PoitouTateDualityHypotheses
variable {φ D t inv} (P : PoitouTateDualityHypotheses φ D t inv)
include P
namespace GroundTheory.ProfCoh.PoitouTateDualityHypotheses
theorem _root_.solution (hM : ∀ m : M, n • m = 0) :
    Function.Bijective (ptShaPairing φ D M t) := by
  classical
  have hnD := nsmul_eq_zero_of_nonempty_addEquiv P.nonempty_addEquiv
  have hMD : ∀ f : dualRep D M, n • f = 0 := nsmul_dualRep_eq_zero hnD
  have : Finite D := finite_of_nonempty_addEquiv P.nonempty_addEquiv
  have : Finite (dualRep D M) := finite_dualRep
  have hψ := P.bijective_ptCompactDualMap M hM (show 1 + 2 = 3 from rfl)
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun χ => ?_⟩
  ·
    set f := ptCompactDualMap φ D M t (show 1 + 2 = 3 from rfl) (ptShaLift φ M x)
    have hker : (ptGlobalToLocal φ (dualRep D M) 2).hom.toAddMonoidHom.ker ≤ f.ker := fun y hy =>
      AddMonoidHom.mem_ker.2 (DFunLike.congr_fun hx ⟨y, hy⟩)
    obtain ⟨g, hg⟩ := QZ.exists_comp_eq_of_ker_le
      (ptGlobalToLocal φ (dualRep D M) 2).hom.toAddMonoidHom f hker
    have hloc : ∀ v, ∃ ξv, ptLocalPairing φ D M inv v (show 0 + 2 = 2 from rfl) ξv =
        g.comp (AddMonoidHom.single (fun w => cohomology (Rep.res (φ w).toMonoidHom (dualRep D M)) 2) v) :=
      fun v => P.surjective_localPairing M hM v _
    choose ξ hξ using hloc
    have hf : ptLocalDualMap φ D M inv (show 0 + 2 = 2 from rfl) ξ = f := by
      refine AddMonoidHom.ext fun y => ?_
      rw [ptLocalDualMap_apply, ← hg, AddMonoidHom.comp_apply]
      simp_rw [hξ, AddMonoidHom.comp_apply, AddMonoidHom.single_apply]
      rw [← map_sum, Finset.univ_sum_single]
      rfl
    rw [← P.ptCompactDualMap_ptLocalToCompact M _ (show 0 + 1 + 2 = 3 from rfl)] at hf
    have hx' : (ptLocalToCompact φ M 0).hom ξ = ptShaLift φ M x := hψ.1 hf
    apply Subtype.ext
    rw [← ptCompactToGlobal_ptShaLift φ M x, ← hx']
    exact (ptExact_compact φ M 0 _).2 ⟨ξ, rfl⟩
  · obtain ⟨f, hf⟩ := QZ.exists_comp_eq_of_injective (ptSha φ (dualRep D M) 2).subtype
      Subtype.val_injective χ
    obtain ⟨x, hx⟩ := hψ.2 f
    refine ⟨⟨_, ptCompactToGlobal_mem_ptSha φ M x⟩, AddMonoidHom.ext fun y => ?_⟩
    rw [ptShaPairing_apply, hx, ← hf]
    rfl
end GroundTheory.ProfCoh.PoitouTateDualityHypotheses
