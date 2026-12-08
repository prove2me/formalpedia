-- Prove2me | solution 1 for GlobalTheory.LocMod.Place.up_chg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:38:02.372594+00:00
-- url     : https://prove2.me/submissions/a221963e-9e19-4a4c-9da6-49b3af62e166

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_64.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsModelChg
import Theorems.hex_ef.hex_4e.Thm_GlobalTheory_LocMod_FrameChange_frame_sandwich
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod
noncomputable section
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.Place
open GlobalTheory.LocMod.FrameChange
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (p : Place D k)
namespace GlobalTheory.LocMod.Place
theorem _root_.solution {Y Y' Z Z' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] {S T : HSp D}
    (FS : Frame k S.rank Y') (FT : Frame k T.rank Y) (GS : Frame k S.rank Z') (GT : Frame k T.rank Z)
    (x : Matrix Y Y' k) : p.up GS GT (chg FS FT GS GT x) = p.up FS FT x := by
  unfold up
  rw [frame_sandwich]
end GlobalTheory.LocMod.Place
