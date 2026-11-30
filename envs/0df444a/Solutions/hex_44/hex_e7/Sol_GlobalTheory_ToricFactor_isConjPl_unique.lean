-- Prove2me | solution 1 for GlobalTheory.ToricFactor.isConjPl_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:01:47.725553+00:00
-- url     : https://prove2.me/submissions/f872a17d-25fd-44ae-82cd-16e9c085257b

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
import Theorems.hex_ec.hex_18.Thm_GlobalTheory_ToricFactor_conj_conj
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
theorem _root_.solution {P P' P'' : PlE H} (h : IsConjPl H P P') (h' : IsConjPl H P P'') : P' = P'' := by
  ext y
  obtain ⟨x, hx⟩ := exists_conj_int y
  have : (y : H.E) = H.conj (x : H.E) := by rw [hx, conj_conj]
  rw [← h x y this, h' x y this]
end GlobalTheory.ToricFactor
