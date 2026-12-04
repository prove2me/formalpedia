-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbCut.isZO_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:02:51.788551+00:00
-- url     : https://prove2.me/submissions/05a9ef72-faed-42f6-bc24-c0558fd772d1

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Theorems.hex_71.hex_f2.Thm_Formalism_L2_SG_Pf_LocOrbCut_orbR_eq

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
    (hO : IsZO M a O) {Z : Matrix (Fin (m + 1)) (Fin (m + 1)) E} (hZ : Z ∈ O) : orbR M Z = O := by
  obtain ⟨xy, _, rfl⟩ := hO
  exact orbR_eq M hZ
end Formalism.L2.SG.Pf.LocOrbCut
