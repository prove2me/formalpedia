-- Prove2me | solution 1 for GlobalTheory.GLq.LabelUnique.pow_sub_one_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:03:11.88606+00:00
-- url     : https://prove2.me/submissions/c2ed031f-7914-4561-a519-7fe5b7b17d85

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_01.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeCardMulCardSupport
import Definitions.hex_f0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardProperSubfieldElementsLt
import Definitions.hex_20.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIrreducibleCharpolyMemRootsBar
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLn
import Theorems.hex_ae.hex_c0.Thm_GlobalTheory_GLq_LabelUnique_minpoly_eq_of_mem
import Theorems.hex_d3.hex_c8.Thm_GlobalTheory_GLq_LabelUnique_ne_zero_of_mem
import Theorems.hex_40.hex_3c.Thm_GlobalTheory_GLm_SubfieldCount_natDegree_dvd_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.LabelUnique
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.LabelUnique
theorem _root_.solution {d : ℕ} {P : (ZMod g)[X]} (hP : IsPrimeLab d P) {x : Formalism.CyclotomicNorms.Fbar g}
    (hx : x ∈ Formalism.CyclotomicNorms.rootsBar P) : x ^ (g ^ d - 1) = 1 := by
  have h0 := ne_zero_of_mem hP hx
  have hfix : x ^ (g ^ d) = x :=
    (GlobalTheory.GLm.SubfieldCount.natDegree_dvd_iff x d).1 (by rw [minpoly_eq_of_mem hP hx, hP.2.2.2])
  have hpos : 0 < g ^ d := pow_pos (Fact.out : g.Prime).pos d
  apply mul_right_cancel₀ h0
  rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul, hfix]
end GlobalTheory.GLq.LabelUnique
