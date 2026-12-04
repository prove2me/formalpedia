-- Prove2me | solution 1 for Formalism.L2.Col.hi_sameAt_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:01:55.840365+00:00
-- url     : https://prove2.me/submissions/ab797e95-1a49-4e3f-a57e-e03e027f80a6

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_38.hex_f8.Thm_Formalism_L2_Col_IsHeckeNbr_mul_smul_le
import Theorems.hex_f9.hex_47.Thm_Formalism_L2_Col_hi_exists_not_mem
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm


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
theorem _root_.solution {P R : HeightOneSpectrum (𝓞 E)} (hRP : R ≠ P) (hRP' : R ≠ conjPrime₂ P) {i : ℕ}
    {N N' : Submodule (𝓞 E) (Sp E n)} (h : IsHeckeNbr P.asIdeal i N N') : SameAt R N N' := by
  obtain ⟨h1, h2⟩ := IsHeckeNbr.mul_smul_le h
  have hnle : ¬ P.asIdeal * (conjPrime₂ P).asIdeal ≤ R.asIdeal := by
    intro hle
    rcases (R.isPrime.mul_le).1 hle with hPR | hPR
    · exact hRP (HeightOneSpectrum.ext ((P.isMaximal.eq_of_le R.isPrime.ne_top hPR).symm))
    · exact hRP' (HeightOneSpectrum.ext (((conjPrime₂ P).isMaximal.eq_of_le R.isPrime.ne_top hPR).symm))
  obtain ⟨b, hb, hbR⟩ := hi_exists_not_mem hnle
  exact ⟨b, hbR, b, hbR, fun x hx => h2 (Submodule.smul_mem_smul hb hx),
    fun x hx => h1 (Submodule.smul_mem_smul hb hx)⟩
end Formalism.L2.Col
