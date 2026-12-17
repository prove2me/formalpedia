-- Prove2me | solution 1 for GlobalTheory.T.step_map_section_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:46:51.251182+00:00
-- url     : https://prove2.me/submissions/1dfb7fb1-4162-4c22-8f52-61a517998036

import Mathlib
import Definitions.hex_1c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepMapSectionRange
import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_35.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecSecCol
import Definitions.hex_2d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepMapSectionRangeStatement
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a9.hex_fe.Thm_GlobalTheory_FlagZ_TautUniq_vecSec_mem_range_stepMap_iff
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.FlagZ GlobalTheory.FlagZ.TautUniq
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (N : ℕ)
    (fl : ∀ _ : ι, Vert.Flag ((Scheme.Modules.pullback (flStr ι N)).obj (Taut.stdE N)) N), Taut.IsTaut ι N fl →
    ∀ (A : Type) [CommRing A] (h : ι → GL (Fin N) A) (y : Sp A ⟶ Sp ℤ)
      (hy : flagPt (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd h ≫ flStr ι N = y) (a : ι) (l : Fin (N + 1))
      (v : Fin N → A),
    vecSec y v ∈ Set.range ((stepMap ι N fl (flagPt (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd h) y hy a l).app ⊤) ↔
      v ∈ Submodule.span A (Set.range fun j : Fin l => fun i => (h a).1 i (Fin.castLE l.is_le j)) := by
  first | exact @GlobalTheory.FlagZ.TautUniq.vecSec_mem_range_stepMap_iff | exact GlobalTheory.FlagZ.TautUniq.vecSec_mem_range_stepMap_iff | (intros; apply GlobalTheory.FlagZ.TautUniq.vecSec_mem_range_stepMap_iff <;> assumption)
end _root_.GlobalTheory.T
