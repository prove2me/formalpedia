-- Prove2me | solution 1 for Formalism.L2.Col.rlc_mem_idS_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:27:56.176269+00:00
-- url     : https://prove2.me/submissions/47dafba5-029f-4bd6-8ab7-cb91c4121cea

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_46.hex_fc.Thm_Formalism_L2_Col_rlc_mem_I
import Theorems.hex_9c.hex_f4.Thm_Formalism_L2_Col_rlc_I_ne_bot
import Theorems.hex_73.hex_2c.Thm_Formalism_L2_Col_rlc_resS_of_mem
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution {t : Formalism.L2.Herm.intAf F E} (h : ∀ P ∈ ST, Formalism.L2.DIV.resS F P t = 0) :
    t ∈ Formalism.L2.DIV.idS F (rlc_I ST) := by
  obtain ⟨q, hq⟩ := Formalism.L2.DIV.cmpS_surj (F := F) (rlc_I ST) (rlc_I_ne_bot ST) (Ideal.Quotient.mk _ t)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hq' : Ideal.Quotient.mk (Formalism.L2.DIV.idS F (rlc_I ST)) (Formalism.L2.DIV.oToS F E a) = Ideal.Quotient.mk _ t := hq
  have hd : Formalism.L2.DIV.oToS F E a - t ∈ Formalism.L2.DIV.idS F (rlc_I ST) := Ideal.Quotient.eq.1 hq'
  have ha : a ∈ rlc_I ST := by
    rw [rlc_mem_I]
    intro P hP
    have hle : Formalism.L2.DIV.idS F (rlc_I ST) ≤ Formalism.L2.DIV.idS F P.asIdeal :=
      Ideal.map_mono (Finset.inf_le (f := fun P : Pl E => P.asIdeal) hP)
    have h1 := rlc_resS_of_mem (hle hd)
    rw [map_sub, h P hP, sub_zero, Formalism.L2.DIV.resS_oToS] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1
  have h2 : Formalism.L2.DIV.oToS F E a ∈ Formalism.L2.DIV.idS F (rlc_I ST) := Ideal.mem_map_of_mem _ ha
  have : t = Formalism.L2.DIV.oToS F E a - (Formalism.L2.DIV.oToS F E a - t) := by ring
  rw [this]
  exact Ideal.sub_mem _ h2 hd
end Formalism.L2.Col
