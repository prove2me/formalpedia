-- Prove2me | solution 1 for GlobalTheory.CharPair.GradR.embR_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:28:27.095797+00:00
-- url     : https://prove2.me/submissions/3cc7fea3-e6fe-4c69-a81a-3c7a38a0f94c

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_36.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousComponentInRangeEmbedding
import Theorems.hex_18.hex_c4.Thm_GlobalTheory_CharPair_GradR_mR_isHomogeneous
import Theorems.hex_5e.hex_ef.Thm_GlobalTheory_CharPair_GradR_detR_isHomogeneous
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.GradR
namespace GlobalTheory.CharPair.GradR
theorem _root_.solution (P Q R : ℕ) (h : P ≤ R) (k : ℕ) {G : Mdl P Q} {m : ℕ} (hG : G.IsHomogeneous m) :
    (embR P Q R h k G).IsHomogeneous (2 * m + P * k) :=
  (hG.aeval _ fun ab => mR_isHomogeneous P Q R ab.1 ab.2).mul ((detR_isHomogeneous P Q R h).pow k)
end GlobalTheory.CharPair.GradR
