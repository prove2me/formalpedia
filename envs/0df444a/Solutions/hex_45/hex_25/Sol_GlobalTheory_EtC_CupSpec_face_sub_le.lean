-- Prove2me | solution 1 for GlobalTheory.EtC.CupSpec.face_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:48:31.260241+00:00
-- url     : https://prove2.me/submissions/e0aaf43e-de4e-430a-984b-58c5dfe81c5e

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Theorems.hex_f8.hex_15.Thm_GlobalTheory_EtC_CupSpec_along_along
import Theorems.hex_21.hex_1f.Thm_GlobalTheory_EtC_CupSpec_hom_ext_val
import Theorems.hex_7c.hex_7b.Thm_P2M_GlobalTheory_EtC_CupSpec_sub___val_e555091f7cc0
import Theorems.hex_d0.hex_4e.Thm_GlobalTheory_EtC_CupSpec_sub_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
variable {N : ℕ} (x : Sx E (N + 1) U) (i : Fin (N + 2)) (j l : ℕ) (h : j + l ≤ N)
namespace GlobalTheory.EtC.CupSpec
theorem _root_.solution (hi : (i : ℕ) ≤ j) : (x.face i).sub j l h = x.sub (j + 1) l (by omega) := by
  refine (along_along x _ _).trans (congrArg x.along (hom_ext_val _ _ fun v => ?_))
  rw [sub_δ_val, sub_val]
  split_ifs <;> omega
end GlobalTheory.EtC.CupSpec
