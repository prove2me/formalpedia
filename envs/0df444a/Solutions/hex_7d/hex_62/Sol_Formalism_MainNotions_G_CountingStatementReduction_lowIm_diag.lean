-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.lowIm_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:11:32.973928+00:00
-- url     : https://prove2.me/submissions/8fb8d933-e00f-41c6-bf7f-520c16fe46bf

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_84.hex_a1.Thm_Formalism_MainNotions_G_CountingStatementReduction_range_le_lowIm
import Theorems.hex_32.hex_ce.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_commutation_apply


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
variable {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {E : GLOps n K V} (hE : IsGLRep E) (c : Fin n) : ∀ x ∈ lowIm E, E c c x ∈ lowIm E := by
  have : lowIm E ≤ (lowIm E).comap (E c c) := by
    refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap, gl_commutation_apply hE c c a b y]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (range_le_lowIm E hab ⟨_, rfl⟩) ?_) ?_
    · split_ifs with h
      · subst h; exact range_le_lowIm E hab ⟨_, rfl⟩
      · exact Submodule.zero_mem _
    · split_ifs with h
      · subst h; exact range_le_lowIm E hab ⟨_, rfl⟩
      · exact Submodule.zero_mem _
  exact fun x hx => this hx
end Formalism.MainNotions.G.CountingStatementReduction
