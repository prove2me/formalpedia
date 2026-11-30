-- Prove2me | solution 1 for LateralTheory.KummerTheory.AW.face_sub_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:22:10.973508+00:00
-- url     : https://prove2.me/submissions/8061fb9c-e717-4eaf-901a-f4dd7a8286b0

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Theorems.hex_cd.hex_2b.Thm_LateralTheory_KummerTheory_AW_along_comp
import Theorems.hex_e6.hex_8e.Thm_LateralTheory_KummerTheory_AW_val_succAbove

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
namespace LateralTheory.KummerTheory.AW
theorem _root_.solution {U : Scheme.{0}} {N : ℕ} (x : Sx E (N + 1) U) (i : Fin (N + 2)) (j l : ℕ) (h : j + l ≤ N)
    (i' : Fin (l + 2)) (hi : (i : ℕ) = j + i') : (x.face i).sub j l h = (x.sub j (l + 1) (by omega)).face i' := by
  refine (along_comp x _ _).trans (Eq.trans (congrArg x.along ?_) (along_comp x _ _).symm)
  ext a
  refine (val_succAbove i ⟨a.1 + j, _⟩).trans ?_
  change (if a.1 + j < i.1 then a.1 + j else a.1 + j + 1) = (i'.succAbove a).1 + j
  rw [val_succAbove]
  split_ifs <;> omega
end LateralTheory.KummerTheory.AW
