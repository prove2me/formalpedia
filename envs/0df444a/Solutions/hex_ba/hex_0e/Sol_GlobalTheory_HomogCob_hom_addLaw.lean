-- Prove2me | solution 1 for GlobalTheory.HomogCob.hom_addLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:42:55.872252+00:00
-- url     : https://prove2.me/submissions/9f279fe7-458b-45c0-86ad-79a86721e75a

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
import Theorems.hex_23.hex_0f.Thm_GlobalTheory_HomogCob_hom_X
import Theorems.hex_71.hex_ed.Thm_GlobalTheory_HomogCob_hom_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HomogCob
variable {R : Type} [CommRing R]
namespace GlobalTheory.HomogCob
theorem _root_.solution (d : ℕ) (i : Fin d) :
    ∀ e : Fin d ⊕ Fin d →₀ ℕ, e.degree ≠ 1 → coeff e (addLaw R d i) = 0 :=
  hom_add (hom_X _) (hom_X _)
end GlobalTheory.HomogCob
