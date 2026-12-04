-- Prove2me | solution 1 for GlobalTheory.SplitFlag.flagChain_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:53:16.669864+00:00
-- url     : https://prove2.me/submissions/5919b488-a564-46ad-a3d4-0dffed14ad50

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_de.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TotallyIsotropicDimBoundsOddRank
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Theorems.hex_d0.hex_8f.Thm_GlobalTheory_SplitFlag_wPart_mono
import Theorems.hex_ff.hex_a2.Thm_GlobalTheory_SplitFlag_flagChain_of_le
import Theorems.hex_7d.hex_da.Thm_GlobalTheory_SplitFlag_flagChain_of_lt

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
theorem _root_.solution : Monotone (flagChain 𝔉 τ) := by
  intro i j hij
  have hij' : (i : ℕ) ≤ j := hij
  rcases le_or_gt (i : ℕ) 𝔉.k with hi | hi <;> rcases le_or_gt (j : ℕ) 𝔉.k with hj | hj
  · rw [flagChain_of_le 𝔉 τ hi, flagChain_of_le 𝔉 τ hj]
    exact wPart_mono τ (𝔉.strictMono.monotone (Fin.mk_le_mk.2 hij'))
  · rw [flagChain_of_le 𝔉 τ hi, flagChain_of_lt 𝔉 τ hj]
    exact wPart_mono τ (𝔉.le_perp _ _)
  · omega
  · rw [flagChain_of_lt 𝔉 τ hi, flagChain_of_lt 𝔉 τ hj]
    exact wPart_mono τ (GlobalTheory.Cusp.perp_anti (𝔉.strictMono.monotone (Fin.mk_le_mk.2 (by omega))))
end GlobalTheory.SplitFlag
