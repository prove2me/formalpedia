-- Prove2me | solution 1 for Formalism.L2.PT.hasLabelO_of_repIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:08:54.655174+00:00
-- url     : https://prove2.me/submissions/eb386edd-cdc7-4628-ab48-c790e856c2f5

import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_33.hex_9b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_IntertwiningIsomorphisms_IsoIffIntertwiningHolds
import Definitions.hex_1c.hex_57.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie
import Theorems.hex_31.hex_d0.Thm_Formalism_L2_PT_isConstituent_of_repIso_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory
open Formalism Formalism.L2 Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
variable {Γ : Type} [Group Γ] [Fintype Γ]
variable {g : ℕ} [Fact g.Prime] {C : LabelConv (ZMod g)} {O : LabelMap (ZMod g) C} {L : LzData g}
namespace Formalism.L2.PT
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {τ τ' : FDRep ℂ (GL ι (ZMod g))}
    {f : (ZMod g)[X]} (h : HasLabelO O τ f) (e : RepIso τ.ρ τ'.ρ) : HasLabelO O τ' f := by
  obtain ⟨s, b, lam, hb, hl, hcons, rfl⟩ := h
  exact ⟨s, b, lam, hb, hl, isConstituent_of_repIso_left hcons e, rfl⟩
end Formalism.L2.PT
