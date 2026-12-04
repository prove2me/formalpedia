-- Prove2me | solution 2 for Formalism.L2.SG.Pf.LocOrbCut.isZO_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:54:06.660741+00:00
-- url     : https://prove2.me/submissions/3fba3152-f473-42d8-8560-79de9e70a5bb

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Theorems.hex_28.hex_45.Thm_Formalism_L2_SG_Pf_LocOrbCut_int_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.Pf.LocOrbCut
theorem _root_.solution (M : Loc.Model F E) {m : ℕ} {a : Loc.Pt E (m + 1)} {O : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) E)}
    (hO : IsZO M a O) {Z : Matrix (Fin (m + 1)) (Fin (m + 1)) E} (hZ : Z ∈ O) : ∀ i j, Z i j ∈ M.R := by
  obtain ⟨xy, hi, rfl⟩ := hO
  exact int_of_mem M hi hZ
end Formalism.L2.SG.Pf.LocOrbCut
