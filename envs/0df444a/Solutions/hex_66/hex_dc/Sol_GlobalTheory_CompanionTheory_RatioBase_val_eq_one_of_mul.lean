-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.val_eq_one_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:56.902573+00:00
-- url     : https://prove2.me/submissions/64143b36-7057-4349-becd-7ef233db6178

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {a b : Fv F v} (hab : a * b = 1)
    (ha : a ∈ v.adicCompletionIntegers F) (hb : b ∈ v.adicCompletionIntegers F) : Valued.v a = 1 := by
  have ha' : Valued.v a ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 F) F v).1 ha
  have hb' : Valued.v b ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 F) F v).1 hb
  have h1 : Valued.v a * Valued.v b = 1 := by rw [← map_mul, hab, map_one]
  refine le_antisymm ha' ?_
  calc (1 : _) = Valued.v a * Valued.v b := h1.symm
    _ ≤ Valued.v a * 1 := mul_le_mul_right hb' _
    _ = Valued.v a := mul_one _
end GlobalTheory.CompanionTheory.RatioBase
