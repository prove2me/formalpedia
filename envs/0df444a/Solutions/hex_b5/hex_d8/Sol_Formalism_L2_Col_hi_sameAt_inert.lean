-- Prove2me | solution 1 for Formalism.L2.Col.hi_sameAt_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:47:17.630181+00:00
-- url     : https://prove2.me/submissions/1aee5392-f248-4e6c-88f8-1933ff1f81b1

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_f9.hex_47.Thm_Formalism_L2_Col_hi_exists_not_mem
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_dd.hex_86.Thm_Formalism_L2_Col_IsInertNbr_smul_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {P R : HeightOneSpectrum (𝓞 E)} (hRP : R ≠ P) {s : List ℕ}
    {N N' : Submodule (𝓞 E) (Sp E n)} (h : IsInertNbr P.asIdeal s N N') : SameAt R N N' := by
  obtain ⟨h1, h2⟩ := h.smul_le
  have hnle : ¬ P.asIdeal ^ s.sum ≤ R.asIdeal := by
    intro hle
    have hPR : P.asIdeal ≤ R.asIdeal := Ideal.IsPrime.le_of_pow_le hle
    exact hRP (HeightOneSpectrum.ext ((P.isMaximal.eq_of_le R.isPrime.ne_top hPR).symm))
  obtain ⟨b, hb, hbR⟩ := hi_exists_not_mem hnle
  exact ⟨b, hbR, b, hbR, fun x hx => h2 (Submodule.smul_mem_smul hb hx),
    fun x hx => h1 (Submodule.smul_mem_smul hb hx)⟩
end Formalism.L2.Col
