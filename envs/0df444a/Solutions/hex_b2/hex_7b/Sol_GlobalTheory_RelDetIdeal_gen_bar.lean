-- Prove2me | solution 1 for GlobalTheory.RelDetIdeal.gen_bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:51.579477+00:00
-- url     : https://prove2.me/submissions/9066aff7-be5c-46b0-9bf1-6dc690d66d76

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_d4.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetIdNormOneMul
import Theorems.hex_18.hex_0d.Thm_GlobalTheory_RelDetIdeal_val_pos
import Theorems.hex_05.hex_41.Thm_GlobalTheory_CharValCompare_conjP_conjP
import Theorems.hex_77.hex_c9.Thm_GlobalTheory_CharValCompare_gen_of
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_b0.hex_03.Thm_GlobalTheory_CharValCompare_intAt_star
import Theorems.hex_7c.hex_3c.Thm_GlobalTheory_ThetaMove_mem_localization_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.RelDetIdeal
open GlobalTheory.CharValCompare GlobalTheory.Survey.StandardDeterminantUnits
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace GlobalTheory.RelDetIdeal
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {I : Submodule (𝓞 E) E} {a : E} (ha : Gen (conjPrime₂ P) I a) :
    Gen P (barI I) (star a) := by
  have h0 : star a ≠ 0 := star_ne_zero.2 ha.1
  refine gen_of h0 ?_ fun x hx => ?_
  · obtain ⟨s, hs, h1⟩ := (ha.2 a).2 le_rfl
    refine ⟨cO E s, hs, ?_⟩
    show star (cO E s • star a) ∈ I
    rwa [Algebra.smul_def, algebraMap_cO, star_mul', star_star, star_star, ← Algebra.smul_def]
  · have h2 := (ha.2 (star x)).1 (ThetaMove.mem_localization_of_mem _ hx)
    have h3 : IntAt (conjPrime₂ P) (star x / a) := by
      rw [intAt_iff, map_div₀]
      exact div_le_one_of_le₀ h2 zero_le
    have h4 := intAt_iff.1 (intAt_star h3)
    rwa [conjP_conjP, star_div₀, star_star, map_div₀, div_le_one₀ (val_pos h0)] at h4
end GlobalTheory.RelDetIdeal
