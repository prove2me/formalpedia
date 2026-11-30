-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JL.rowLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:02:27.696584+00:00
-- url     : https://prove2.me/submissions/fdb26da7-e1fc-474f-b201-4c34092bb391

import Definitions.hex_5e.hex_64.Def_Formalism_WachLatticeTwists_SplitLocalLifts_Cocycles1MapOfEquivariant
import Definitions.hex_37.hex_05.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SelmerInjColumnPlace
import Definitions.hex_93.hex_cc.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_RowCol
import Definitions.hex_3d.hex_86.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_LocLift
import Theorems.hex_4b.hex_4f.Thm_Formalism_RepresentationBoundsCohomology_rowColength


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JL
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.JL
theorem _root_.solution : StatRowLift := by
  intro O _ _ _ H₁ Cs _ _ _ _ Hf₁ Fs g ℓ e' hL
  have h1 : ∀ x : Fs, ((ℓ : O) ^ e') • x ∈ (Hf₁.map g).comap Fs.subtype := by
    intro x
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_smul]
    exact hL _ x.2
  refine ⟨h1, ?_⟩
  intro hfin
  exact Formalism.RepresentationBoundsCohomology.rowColength O Fs _ ℓ e' h1
end Formalism.RepresentationBoundsCohomology.JL
