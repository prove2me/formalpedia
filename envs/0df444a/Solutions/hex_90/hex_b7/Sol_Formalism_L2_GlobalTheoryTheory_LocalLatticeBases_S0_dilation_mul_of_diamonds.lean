-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.dilation_mul_of_diamonds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:40:35.113132+00:00
-- url     : https://prove2.me/submissions/f2c851ed-7a87-471e-96ab-6502d43ee623

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_52.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_EqOneOfCoprimeTorsionTwoPrimes
import Theorems.hex_1e.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_is_diamond_mul_mult
import Theorems.hex_3a.hex_82.Thm_P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_conj_mem_level__ef958b420304
import Theorems.hex_13.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_class_mul_right_of_normalises
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (Tf : Forms0 D u) (v : (D.mem u).A.vT) (a b : ((D.mem u).A.Fv v)ˣ)
    (ka kb : ℤ) (hka : (ka : (D.mem u).A.Fv v) = a) (hkb : (kb : (D.mem u).A.Fv v) = b)
    (δa δb : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (ha : IsDia (Tf.cls 0 (Nat.zero_le _) rfl).lev (Tf.atT.eV v).1 (Tf.atT.eV v).2 ka δa)
    (hb : IsDia (Tf.cls 0 (Nat.zero_le _) rfl).lev (Tf.atT.eV v).1 (Tf.atT.eV v).2 kb δb) (c : (D.mem u).C.cls 0) :
    (D.fm u).dil 0 v a ((D.fm u).dil 0 v b c) = (D.fm u).dil 0 v (b * a) c := by
  have W := Tf.val 0 (Nat.zero_le _) rfl
  have h1 := W.dil v a ka hka ((D.fm u).dil 0 v b c) δa ha
  have h2 := W.dil v b kb hkb c δb hb
  have h3 := class_mul_right_of_normalises _ _ _ _ δa (fun κ hκ => diamond_conj_mem_level' _ _ _ ha ⟨κ, hκ⟩) h2
  have hab : ((kb * ka : ℤ) : (D.mem u).A.Fv v) = ((b * a : ((D.mem u).A.Fv v)ˣ) : (D.mem u).A.Fv v) := by
    rw [Int.cast_mul, hka, hkb, Units.val_mul]
  have h4 := W.dil v (b * a) (kb * ka) hab c (δb * δa) (is_diamond_mul_mult _ _ _ hb ha)
  have h5 : (Quotient.mk'' ((Tf.cls 0 (Nat.zero_le _) rfl).y c * δb * δa) : Cls (Tf.cls 0 (Nat.zero_le _) rfl).lev) =
      Quotient.mk'' ((Tf.cls 0 (Nat.zero_le _) rfl).y c * (δb * δa)) := by rw [mul_assoc]
  exact (Tf.cls 0 (Nat.zero_le _) rfl).y_bij.1 (h1.trans (h3.trans (h5.trans h4.symm)))
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
