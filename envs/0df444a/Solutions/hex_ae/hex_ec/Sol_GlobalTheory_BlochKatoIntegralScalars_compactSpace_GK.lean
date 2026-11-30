-- Prove2me | solution 1 for GlobalTheory.BlochKatoIntegralScalars.compactSpace_GK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:28:11.617726+00:00
-- url     : https://prove2.me/submissions/e390dead-8c2f-45fb-adbb-8cd6b91310e3

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.BlochKatoIntegralScalars
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.BlochKatoIntegralScalars
theorem _root_.solution (K : Loc.FinExt l) : CompactSpace ↥(Loc.GK K) := by
  haveI := K.2
  have h : IsClosed ((Loc.GK K : Subgroup (Loc.GQ l)) : Set (Loc.GQ l)) :=
    IntermediateField.fixingSubgroup_isClosed K.1
  exact isCompact_iff_compactSpace.1 h.isCompact
end GlobalTheory.BlochKatoIntegralScalars
