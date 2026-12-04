-- Prove2me | solution 1 for GlobalTheory.SplitFlag.flagChain_eq_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:02:41.505516+00:00
-- url     : https://prove2.me/submissions/ce36e4a2-5045-4c0d-a94c-d3027940e977

import Mathlib
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Definitions.hex_5c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIsotropicFlagParabolicIffSplitPlaceChain
import Theorems.hex_ff.hex_a2.Thm_GlobalTheory_SplitFlag_flagChain_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitFlag
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {V : Formalism.BasicNotions.HSpace E} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.SplitFlag
theorem _root_.solution (𝔉 : GlobalTheory.Cusp.IsoFlag V) (τ : E →ₐ[F] Fv F v) (i : Fin (𝔉.k + 1)) :
    flagChain 𝔉 τ ⟨i, by omega⟩ = wPart τ (𝔉.X i) := by
  rw [flagChain_of_le 𝔉 τ (show (i : ℕ) ≤ 𝔉.k by omega)]
end GlobalTheory.SplitFlag
