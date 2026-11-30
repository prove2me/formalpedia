-- Prove2me | solution 1 for GlobalTheory.TwSys.ResidualCompare.not_goodChar_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:54:54.398847+00:00
-- url     : https://prove2.me/submissions/e83f4d6d-b81a-4556-a448-accafa62cfd4

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory.IndefiniteRowSideFullHecke.ResidualBoundAdmissible
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.ResidualCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace GlobalTheory.TwSys.ResidualCompare
theorem _root_.solution (i : X.Tw) {M : ℕ} (hM : 1 ≤ M) (P : PlE D.host) : ¬ GoodChar X i M P 1 := by
  intro h
  have : Fact (1 < X.l i ^ M) := ⟨Nat.one_lt_pow (by omega) (X.lPrime i).out.one_lt⟩
  obtain ⟨σ, -, hσ⟩ := h.2.2.2.2 P (Or.inl rfl) _ (N.plOm.2 P) (Multiplicative.ofAdd 1)
  have h1 : (0 : ZMod (X.l i ^ M)) = 1 := congrArg Multiplicative.toAdd hσ
  exact zero_ne_one h1
end GlobalTheory.TwSys.ResidualCompare
