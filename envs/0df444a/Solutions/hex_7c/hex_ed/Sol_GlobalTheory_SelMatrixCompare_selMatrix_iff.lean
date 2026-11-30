-- Prove2me | solution 1 for GlobalTheory.SelMatrixCompare.selMatrix_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:18:38.609173+00:00
-- url     : https://prove2.me/submissions/a921b332-016a-4e5b-b29e-bb6aca931fa3

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualLatticeSetting
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerIffSelmerMatrixAtPrimes
import Theorems.hex_d4.hex_cb.Thm_GlobalTheory_SelMatrixCompare_isSelMatrix_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting
open GlobalTheory GlobalTheory.SelMatrixCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X} (bkP : BKPh X)
namespace GlobalTheory.SelMatrixCompare
theorem _root_.solution : SelMatrix bkP ↔
    ∀ (i : X.Tw) (s : X.Sig i), TripleHyp bkP i s → ∀ (M : ℕ) (ι : Type) [Fintype ι] (P : ι → PlE D.host) d
      (Q : Finset (PlE D.host)), HidaSetting X i M P Q d →
      ∃ (a : ℕ) (Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M ι)), Computes bkP i s M d Q Φ ∧ ∀ b c, ¬ IsUnit (Φ b c) := by
  constructor
  · intro h i s hG M ι _ P d Q hS
    obtain ⟨a, Φ, hΦ⟩ := h i s hG M ι P Q d hS
    exact ⟨a, Φ, (isSelMatrix_iff bkP i s M d Q a Φ).1 hΦ⟩
  · intro h i s hG M ι _ P Q d hS
    obtain ⟨a, Φ, hΦ⟩ := h i s hG M ι P d Q hS
    exact ⟨a, Φ, (isSelMatrix_iff bkP i s M d Q a Φ).2 hΦ⟩
end GlobalTheory.SelMatrixCompare
