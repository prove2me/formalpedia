-- Prove2me | solution 1 for Formalism.L2.Col.conjugate_identity_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:16:52.42549+00:00
-- url     : https://prove2.me/submissions/c89eff0a-8a3e-488c-a290-a40f79c51fd8

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_68.hex_ca.Thm_Formalism_L2_Col_ob2rConj_zero
import Theorems.hex_5a.hex_62.Thm_Formalism_L2_Col_ob2rConj_diag
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n c : ℕ} (hq0 : (q : E) ≠ 0) {L : Matrix (Fin (n + c)) (Fin (n + c)) E} {R : Matrix (Fin (n + c)) (Fin (n + c)) (𝓞 E ⧸ P.asIdeal)}
    (hL0 : ∀ l s, R l s = 0 → L l s = 0) (hL1 : ∀ l s, R l s = 1 → L l s = 1) {l s : Fin (n + c)}
    (h : R l s = if l.1 = s.1 then 1 else 0) : ob2rConj q n c L l s = if l.1 = s.1 then 1 else 0 := by
  by_cases he : l.1 = s.1
  · rw [if_pos he] at h ⊢
    have hls : l = s := Fin.ext he
    subst hls
    exact ob2rConj_diag hq0 (hL1 _ _ h)
  · rw [if_neg he] at h ⊢
    exact ob2rConj_zero (hL0 _ _ h)
end Formalism.L2.Col
