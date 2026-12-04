-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IndexCocycleOrbits.CU.mono_ptMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:18:22.866328+00:00
-- url     : https://prove2.me/submissions/072d60af-463c-4410-8180-6a1f146cb7c7

import Mathlib
import Definitions.hex_38.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_OrbStabZ
import Definitions.hex_c4.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_PtEntryExists
import Theorems.hex_3d.hex_ee.Thm_Formalism_L2_SG_Pf_IndexCocycleOrbits_CU_ptEntry_symm
import Theorems.hex_d8.hex_08.Thm_Formalism_L2_SG_Pf_IndexCocycleOrbits_CU_ptEntry_lt
import Theorems.hex_79.hex_b8.Thm_Formalism_L2_SG_Pf_IndexCocycleOrbits_CU_ptEntry_uniq
import Theorems.hex_66.hex_10.Thm_Formalism_L2_SG_Pf_IndexCocycleOrbits_CU_ptEntry_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IndexCocycleOrbits Formalism.L2.SG.Pf.IndexCocycleOrbits.CU
open Formalism.MainNotions.S Matrix
namespace Formalism.L2.SG.Pf.IndexCocycleOrbits.CU
theorem _root_.solution {K : Type*} [Zero K] {N : ℕ} (p : Point K N) : Mono (ptMat p) where
  ex i := by
    obtain ⟨j, hj⟩ := ptEntry_exists p.1 (fun b hb => (p.2.1 b hb).1) i.val (by rw [p.2.2]; exact i.2)
    have hjN : j < N := by have := ptEntry_lt p.1 _ _ hj; rwa [p.2.2] at this
    exact ⟨⟨j, hjN⟩, hj⟩
  row i j j' h h' := Fin.ext (ptEntry_uniq p.1 i.val _ _ h h')
  col i i' j h h' := by
    apply Fin.ext
    apply ptEntry_uniq p.1 j.val
    · rw [ptEntry_symm]; exact h
    · rw [ptEntry_symm]; exact h'
end Formalism.L2.SG.Pf.IndexCocycleOrbits.CU
