-- Prove2me | solution 1 for GlobalTheory.SplitFlag.flagChain_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:37:30.452617+00:00
-- url     : https://prove2.me/submissions/ffe783a4-b944-45ee-88f4-3087d5d4969f

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_de.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TotallyIsotropicDimBoundsOddRank
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitFlag
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {V : Formalism.BasicNotions.HSpace E} {v : HeightOneSpectrum (𝓞 F)}
variable (𝔉 : IsoFlag V) (τ : E →ₐ[F] Fv F v)
namespace GlobalTheory.SplitFlag
theorem _root_.solution {j : Fin (2 * 𝔉.k + 2)} (hj : 𝔉.k < (j : ℕ)) :
    flagChain 𝔉 τ j = wPart τ (perp V (𝔉.X ⟨2 * 𝔉.k + 1 - j, by omega⟩)) := dif_neg (not_le.2 hj)
end GlobalTheory.SplitFlag
