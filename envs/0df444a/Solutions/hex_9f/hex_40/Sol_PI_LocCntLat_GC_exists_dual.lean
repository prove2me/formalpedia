-- Prove2me | solution 1 for PI.LocCntLat.GC.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:28:23.629111+00:00
-- url     : https://prove2.me/submissions/0f6ec26b-63b4-45e7-9830-bbc968d45aae

import Definitions.hex_88.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueEtaPf
import Definitions.hex_52.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvA
import Theorems.hex_d9.hex_14.Thm_PI_LocCntLat_GC_gram_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Matrix
open PI PI.LocCntLat PI.LocCntLat.GC
open PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace PI.LocCntLat.GC
theorem _root_.solution (H : HermSp M V) (g : ι → V) (hG : IsUnit (H.gram g).det) (j : ι) :
    ∃ u ∈ Submodule.span E (Set.range g), ∀ i, H.h u (g i) = if i = j then 1 else 0 := by
  refine ⟨∑ k, ((H.gram g)⁻¹ *ᵥ Pi.single j 1) k • g k, ?_, fun i => ?_⟩
  · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [gram_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec, Pi.single_apply]
end PI.LocCntLat.GC
