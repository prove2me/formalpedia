-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbitCount.out_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:17:36.009009+00:00
-- url     : https://prove2.me/submissions/cb515c07-87f8-46e8-855a-c989db9f86aa

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_35.hex_3b.Thm_GlobalTheory_CompanionTheory_OrbitCount_mk_eq_iff
import Theorems.hex_aa.hex_1a.Thm_GlobalTheory_InfAdeleCM_mk_eq_iff
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
variable {Z L : Subgroup H} {Δ M : Subgroup (H × H)}
namespace GlobalTheory.CompanionTheory.OrbitCount
theorem _root_.solution {α : Type} (hΔ : ∀ g, g ∈ Δ ↔ g.1 = g.2 ∧ g.1 ∈ Z)
    (hM : ∀ g, g ∈ M ↔ g.1 ∈ L ∧ g.2 ∈ L) (G : H × H → α)
    (hG : ∀ t ∈ Z, ∀ l ∈ L, ∀ l' ∈ L, ∀ x h, G (t * x * l, t * h * l') = G (x, h)) (y : H × H) :
    G (Quotient.out (DoubleCoset.mk Δ M y)) = G y := by
  obtain ⟨t, ht, l, hl, l', hl', e1, e2⟩ :=
    (mk_eq_iff hΔ hM y (Quotient.out (DoubleCoset.mk Δ M y))).1
      (DoubleCoset.out_eq' Δ M (DoubleCoset.mk Δ M y)).symm
  have e : Quotient.out (DoubleCoset.mk Δ M y) = (t * y.1 * l, t * y.2 * l') := Prod.ext e1 e2
  rw [e]
  exact hG t ht l hl l' hl' y.1 y.2
end GlobalTheory.CompanionTheory.OrbitCount
