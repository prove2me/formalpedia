-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.VolV.diag_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:10:09.967264+00:00
-- url     : https://prove2.me/submissions/43f83d60-1dd7-4042-a5da-e43468a91140

import Mathlib
import Definitions.hex_29.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_AbsVDetBigL
import Definitions.hex_5a.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_ThetaExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.VolV
open Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open scoped ENNReal TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F))
variable (r : ℕ)
namespace Formalism.L2.SG.Pf.NcVal.VolV
theorem _root_.solution
    (htr : ∀ w : Fv F v ⊗[F] E, algebraMap (Fv F v) (Fv F v ⊗[F] E) (Algebra.trace (Fv F v) (Fv F v ⊗[F] E) w) =
      w + sigR (Fv F v) σ w)
    {θ : Fv F v ⊗[F] E} (hθ : Algebra.trace (Fv F v) (Fv F v ⊗[F] E) θ = 1) (c y : Fv F v ⊗[F] E)
    (hc : sigR (Fv F v) σ c = c) :
    (y - c * θ) + sigR (Fv F v) σ (y - c * θ) = y + sigR (Fv F v) σ y - c := by
  have h1 : θ + sigR (Fv F v) σ θ = 1 := by rw [← htr, hθ, map_one]
  rw [map_sub, map_mul, hc]
  linear_combination (-c) * h1
end Formalism.L2.SG.Pf.NcVal.VolV
