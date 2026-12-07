-- Prove2me | solution 2 for GlobalTheory.TrEll.Hasse.isometric_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:27:11.109821+00:00
-- url     : https://prove2.me/submissions/15f5294b-5a58-49ef-94fd-19c39c8f3817

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_4d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalNormClassesEqLocalUnramifiedCM
import Theorems.hex_9a.hex_73.Thm_GlobalTheory_TrEll_Hasse_hform_eq
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Polynomial NumberField IsDedekindDomain
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.Hasse
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
  (P : PPol (IsCMField.complexConj E).toAlgHom r)
variable (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k]
namespace GlobalTheory.TrEll.Hasse
theorem _root_.solution (J : Matrix (Fin r) (Fin r) E) (a) :
    (∃ φ, IsIsom P k J (incl P k a) φ) ↔ GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField.Isometric (toSR P) k Jᵀ a := by
  constructor
  · rintro ⟨φ, h⟩
    exact ⟨φ.toAddEquiv, fun e y => φ.map_smul e y, fun y y' => (hform_eq k J _ _).symm.trans (h y y')⟩
  · rintro ⟨φ, h1, h2⟩
    exact ⟨{ φ with map_smul' := h1 }, fun y y' => (hform_eq k J _ _).trans (h2 y y')⟩
end GlobalTheory.TrEll.Hasse
