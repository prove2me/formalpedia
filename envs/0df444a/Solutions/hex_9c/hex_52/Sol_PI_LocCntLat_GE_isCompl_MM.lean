-- Prove2me | solution 1 for PI.LocCntLat.GE.isCompl_MM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:25:28.791641+00:00
-- url     : https://prove2.me/submissions/c1461dab-5b11-467f-81cc-b924378a6b41

import Definitions.hex_59.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGlueCut
import Definitions.hex_66.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlue
import Definitions.hex_88.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueEtaPf
import Theorems.hex_22.hex_94.Thm_PI_LocCntLat_GE_span_MMfam
import Theorems.hex_18.hex_95.Thm_PI_LocCntLat_GE_hermSp_W0_eq_perp_span_range_MMfam
import Theorems.hex_ee.hex_7b.Thm_Formalism_L2_SG_LsDatumA_isCompl_span_frames_W0
import Theorems.hex_ce.hex_99.Thm_Formalism_L2_SG_LsDatumA_isUnit_Gdet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open PI PI.LocCntLat PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace PI.LocCntLat.GE
theorem _root_.solution (H : HermSp M V) {r : ℕ} (t : Term V M r) (hg : H.IsGeneric t) :
    IsCompl (Submodule.span E (Set.range (H.MMfam t))) (H.perp (Submodule.span E (Set.range (H.MMfam t)))) := by
  have hT := hg.1
  have hF : Formalism.MainNotions.ThinScalesBound.FrameK H t.f t.T := ⟨hT.2.1.2.1, hT.2.1.2.2.1⟩
  have hF' : Formalism.MainNotions.ThinScalesBound.FrameK H t.f' t.T' := ⟨hT.2.2.1.2.1, hT.2.2.1.2.2.1⟩
  have h := isCompl_span_frames_W0 (H := H) t.f t.f' t.T t.T' hF hF' hT.2.2.2.1
    (isUnit_Gdet (H := H) t.f t.f' t.T t.T' hT.2.2.2.2.1)
  rw [← hermSp_W0_eq_perp_span_range_MMfam H t, span_MMfam H t]
  exact h
end PI.LocCntLat.GE
