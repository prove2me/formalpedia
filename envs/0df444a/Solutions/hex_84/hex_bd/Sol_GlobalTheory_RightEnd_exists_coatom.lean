-- Prove2me | solution 1 for GlobalTheory.RightEnd.exists_coatom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:47:55.818354+00:00
-- url     : https://prove2.me/submissions/c03581c8-1731-42c4-a01e-bdd8dc79c786

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.RightEnd
theorem _root_.solution {ρ : Representation ℂ G V} [Nontrivial V] (h : HasFiniteLength ρ) :
    ∃ M : Subrepresentation ρ, IsCoatom M := by
  have φ := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  have hN := (isFiniteLength_iff_isNoetherian_isArtinian.1 h).1
  have : IsCoatomic (Subrepresentation ρ) := φ.isCoatomic_iff.2 inferInstance
  refine ((eq_top_or_exists_le_coatom (⊥ : Subrepresentation ρ)).resolve_left fun hb => ?_).imp
    fun _ h => h.1
  exact bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule hb)
end GlobalTheory.RightEnd
