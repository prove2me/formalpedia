-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.HomD.sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:03:12.697709+00:00
-- url     : https://prove2.me/submissions/2f00b7b9-61b5-4e73-9f93-35c3af640f19

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_15.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnMultidegree
import Theorems.hex_bd.hex_de.Thm_Formalism_MainNotions_LemmaBAlt_HomD_mul
import Theorems.hex_0b.hex_b9.Thm_Formalism_MainNotions_LemmaBAlt_HomD_one
import Theorems.hex_f1.hex_9f.Thm_Formalism_MainNotions_LemmaBAlt_HomD_pow
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R : Type*} [CommRing R] {N k : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
namespace HomD
theorem _root_.solution {d : Fin N → ℕ} {F : MvPolynomial (Fin N × Fin k) R} (hF : HomD d F) (n : ℕ) :
    HomD d ((-1) ^ n * F) := by
  have h1 : HomD (0 : Fin N → ℕ) (-1 : MvPolynomial (Fin N × Fin k) R) := by
    intro m hm
    rw [MvPolynomial.support_neg] at hm
    exact HomD.one m hm
  have h2 := (h1.pow n).mul hF
  rwa [smul_zero, zero_add] at h2
end HomD
end Formalism.MainNotions.LemmaBAlt
