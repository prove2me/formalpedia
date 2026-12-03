-- Prove2me | solution 1 for GlobalTheory.ToricFactor.ne_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:28:14.271156+00:00
-- url     : https://prove2.me/submissions/4bf7424a-3d43-46b8-acca-346bb7c4cded

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
import Theorems.hex_af.hex_17.Thm_GlobalTheory_ToricFactor_exists_conj_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
variable {R : Ranks} {H : Host R}
namespace GlobalTheory.ToricFactor
theorem _root_.solution {P P' : PlE H} (hs : IsSplitPl H P) (h : IsConjPl H P P') : P ≠ P' := by
  rintro rfl
  obtain ⟨x, hx, hx'⟩ := hs
  obtain ⟨y, hy⟩ := exists_conj_int x
  exact hx' y hy ((h x y hy).1 hx)
end GlobalTheory.ToricFactor
