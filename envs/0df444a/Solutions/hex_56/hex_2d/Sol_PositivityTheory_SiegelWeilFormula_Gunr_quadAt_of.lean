-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Gunr.quadAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:34.086768+00:00
-- url     : https://prove2.me/submissions/6be5d2ad-813c-45eb-8e71-2e233e7bfd9c

import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gunr
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.Gunr
theorem _root_.solution (h1 : Q1) (h2 : Q2) (h3 : Q3) (h4 : Q4) (h5 : Q5) : QuadAt := by
  intro F E _ _ _ _ _ σ hσ d bs v hB S σS hcar hsig ϖ hϖ0 hϖ1 hϖd hϖc hϖ ε hε
  have hH : QuadHyp σ bs v S σS ϖ := ⟨hσ, hB, hcar, hsig, hϖ0, hϖ1, hϖd, hϖc⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 F E σ d bs v S σS ϖ hH hϖ
  obtain ⟨b1, b2⟩ := h2 F E σ d bs v S σS ϖ hH hϖ
  obtain ⟨c1, c2⟩ := h4 F E σ d bs v S σS ϖ hH hϖ
  have e5 := h5 F E σ d bs v S σS ϖ hH hϖ
  refine ⟨a1, a2, a3, a4, b1, b2, c1, c2, a5, h3 F E σ d bs v S σS ϖ hH hϖ, ?_⟩
  by_cases hf : IsField (Fv F v ⊗[F] E)
  · left
    refine ⟨?_, e5.1 hf⟩
    have : (ε : ℂ) = -1 := by rw [hε, eSp, if_pos hf]
    exact_mod_cast this
  · right
    refine ⟨?_, fun h => hf (e5.2 h)⟩
    have : (ε : ℂ) = 1 := by rw [hε, eSp, if_neg hf]
    exact_mod_cast this
end PositivityTheory.SiegelWeilFormula.Gunr
