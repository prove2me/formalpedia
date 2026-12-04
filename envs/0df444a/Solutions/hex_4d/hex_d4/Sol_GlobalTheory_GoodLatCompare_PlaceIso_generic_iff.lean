-- Prove2me | solution 1 for GlobalTheory.GoodLatCompare.PlaceIso.generic_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:12:32.538944+00:00
-- url     : https://prove2.me/submissions/ae229295-ef7b-4852-aa1d-65793bd90332

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLatCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.UnipotentLatticeMembership
open GlobalTheory.GoodLatCompare.PlaceIso
variable {D : D7} {Pg : Finset (Pl D.host.E)} (P : PlaceIso D Pg) {LL : Type} [Field LL]
namespace GlobalTheory.GoodLatCompare.PlaceIso
theorem _root_.solution (ψ : ∀ PP : Pl D.host.E, AddChar (kP PP) LL) : IsGenericPsi Pg ψ ↔ ∀ v, P.pullPsi ψ v ≠ 1 := by
  have key : ∀ v, P.pullPsi ψ v = 1 ↔ ψ (P.pl v).1 = 1 := fun v =>
    ⟨fun h => AddChar.ext _ _ fun x => by
      obtain ⟨y, rfl⟩ := (P.iso v).surjective x
      exact DFunLike.congr_fun h y, fun h => by unfold pullPsi; rw [h]; rfl⟩
  constructor
  · exact fun h v hv => h _ (P.pl v).2 ((key v).1 hv)
  · intro h PP hP h1
    obtain ⟨v, hv⟩ := P.pl.surjective ⟨PP, hP⟩
    obtain rfl : (P.pl v).1 = PP := congrArg Subtype.val hv
    exact h v ((key v).2 h1)
end GlobalTheory.GoodLatCompare.PlaceIso
