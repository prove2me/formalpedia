-- Prove2me | solution 2 for GlobalTheory.T.spherical_coefficient_elementary_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:27:00.98348+00:00
-- url     : https://prove2.me/submissions/62395565-8a53-4c24-9537-5195de333c07

import Mathlib
import Definitions.hex_ed.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalCoefficientElementarySymm
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalCoefficientElementarySymmStatement
import Theorems.hex_79.hex_42.Thm_GlobalTheory_SphPar_parGL_dualLab_splitLab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) (lab : List ℤ → Prop) (c : List ℤ → ℂ) (s : Multiset ℂ) (k : ℕ), ParGL P n lab c s → k ≤ n → lab (dualLab (splitLab n k)) → c (dualLab (splitLab n k)) = (qV E P : ℂ) ^ (((k : ℂ) * ((n : ℂ) - k)) / 2) * s.esymm k := by
  first | exact @GlobalTheory.SphPar.parGL_dualLab_splitLab | exact GlobalTheory.SphPar.parGL_dualLab_splitLab | (intros; apply GlobalTheory.SphPar.parGL_dualLab_splitLab <;> assumption)
end _root_.GlobalTheory.T
