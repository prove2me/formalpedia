-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.n_move_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:37:56.110214+00:00
-- url     : https://prove2.me/submissions/55a632f2-b9ec-43b3-b27a-b1cd176f1fbf

import Mathlib
import Definitions.hex_0a.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFwd
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Theorems.hex_d1.hex_1f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_exists_move
import Theorems.hex_77.hex_fc.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_fvecC
import Theorems.hex_d4.hex_e6.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_fvecL
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open NMoveP
theorem solution (D : Formalism.BasicNotions.D7) : NMove D := by
  intro T T' F0 F'₂ F' hZ hG hO
  obtain ⟨n, hiso, hf, hp, horth⟩ := exists_move (VS D) F0 F'₂.fl F'.fl hZ hG hO
  have hfe : ∀ a, n (F0.e a) = F0.e a := fun a => by rw [← fvecC F0 a]; exact hf _
  refine ⟨n, ⟨hiso, ?_, horth, hfe, by rw [← fvecL F0]; exact hf _⟩,
    fun a => by rw [← fvecC F'₂.fl a, ← fvecC F'.fl a]; exact hp _,
    by rw [← fvecL F'₂.fl, ← fvecL F'.fl]; exact hp _⟩
  intro j x hx
  have hle : Xflag (lf D F0) (j + 1) ≤ LinearMap.ker ((n : (VS D).V →ₗ[D.host.E] (VS D).V) - LinearMap.id) := by
    show Submodule.span _ _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨i, _, rfl⟩
    simp [hfe]
  have h := hle hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply] at h
  rw [show n x - x = 0 from h]
  exact Submodule.zero_mem _
