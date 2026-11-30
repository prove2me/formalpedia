-- Prove2me | solution 1 for PI.LocCntLat.GE.prM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:43:16.912574+00:00
-- url     : https://prove2.me/submissions/74cddea8-a437-479d-a58e-435fa08d3dac

import Definitions.hex_59.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGlueCut
import Definitions.hex_66.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlue
import Definitions.hex_88.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueEtaPf
import Theorems.hex_18.hex_95.Thm_PI_LocCntLat_GE_hermSp_W0_eq_perp_span_range_MMfam
import Theorems.hex_9c.hex_52.Thm_PI_LocCntLat_GE_isCompl_MM
import Theorems.hex_50.hex_98.Thm_PI_LocHerm_Glue_sub_proj_mem
import Theorems.hex_24.hex_9d.Thm_local_hermitian_glue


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
theorem _root_.solution (hOK : M.OK) (H : HermSp M V) {r : ℕ} (t : Term V M r) (hg : H.IsGeneric t)
    (u : V) (hu : u ∈ MMsharp H t) : ∃ n ∈ H.W0 t.f t.f', u + n ∈ t.abelian₂ := by
  have hU := isCompl_MM H t hg
  obtain ⟨h1, -⟩ := local_hermitian_glue F E M hOK V H t.abelian₂ hg.1.1 _ hU
  obtain ⟨x, hx, hxu⟩ := (h1 u hu.1).2 (fun y hy hyU => hu.2 y (hg.2.2.2 y hy hyU))
  refine ⟨x - u, ?_, by convert hx using 1; abel⟩
  rw [hermSp_W0_eq_perp_span_range_MMfam H t, ← hxu]
  exact PI.LocHerm.Glue.sub_proj_mem hU x
end PI.LocCntLat.GE
