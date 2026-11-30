-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.exists_smul_mem_intPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:08:42.298684+00:00
-- url     : https://prove2.me/submissions/dd7b132f-1757-4796-a61c-a936345864b8

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_5d.hex_21.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_integral_poly_iff_coeff
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {σ : Type} (F : MvPolynomial σ (KK O)) : ∃ d : O, d ≠ 0 ∧ d • F ∈ IntPol O σ := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O) (F.support.image F.coeff)
  refine ⟨b, nonZeroDivisors.ne_zero b.2, ?_⟩
  rw [mem_integral_poly_iff_coeff]
  intro m
  by_cases hm : m ∈ F.support
  · obtain ⟨o, ho⟩ := hb (F.coeff m) (Finset.mem_image_of_mem _ hm)
    refine ⟨o, ?_⟩
    rw [MvPolynomial.coeff_smul, ho]
  · refine ⟨0, ?_⟩
    rw [MvPolynomial.coeff_smul, MvPolynomial.notMem_support_iff.1 hm, smul_zero, map_zero]
end Formalism.MainNotions.G.CountingStatementReduction
