-- Prove2me | solution 1 for GlobalTheory.GoodLatCompare.isKappa_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:20:55.991667+00:00
-- url     : https://prove2.me/submissions/4e2593c9-309b-4adf-8468-bddd9f174b49

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent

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
namespace GlobalTheory.GoodLatCompare
theorem _root_.solution {D : D7} {j : ℕ} {w w' : WeightFamilies.Wt D j} (h : IsKappa D j w) (h' : IsKappa D j w') : w = w' := by
  obtain ⟨aP, aM, _, _, n, _⟩ := w
  obtain ⟨aP', aM', _, _, n', _⟩ := w'
  obtain rfl : n = n' := h.1.trans h'.1.symm
  obtain rfl : aP = aP' := funext fun τ => funext fun i => by
    exact_mod_cast ((h.2 τ).1 i).trans ((h'.2 τ).1 i).symm
  obtain rfl : aM = aM' := funext fun τ => funext fun i => by
    have := ((h.2 τ).2 i.rev).trans ((h'.2 τ).2 i.rev).symm
    rw [Fin.rev_rev] at this
    exact_mod_cast this
  rfl
end GlobalTheory.GoodLatCompare
