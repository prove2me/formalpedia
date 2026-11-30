-- Prove2me | solution 1 for GlobalTheory.ToricFactor.isConjPl_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:59:28.755962+00:00
-- url     : https://prove2.me/submissions/35c9a955-3f5d-4735-8969-83ca7e0704f1

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
import Theorems.hex_ec.hex_18.Thm_GlobalTheory_ToricFactor_conj_conj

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
theorem _root_.solution {P P' : PlE H} (h : IsConjPl H P P') : IsConjPl H P' P :=
  fun x y hy => (h y x (by rw [hy, conj_conj])).symm
end GlobalTheory.ToricFactor
