-- Prove2me | solution 1 for GlobalTheory.T.hasSum_taylorSeries_derivAtOrigin_coordinateSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T02:36:26.698707+00:00
-- url     : https://prove2.me/submissions/b35a9905-a734-4040-9946-3a81cf32d377

import Mathlib
import Definitions.hex_51.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTaylorSeriesDerivAtOriginCoordinateSpace
import Mathlib
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_36.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTaylorSeriesDerivAtOriginCoordinateSpaceStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b9.hex_6d.Thm_GlobalTheory_FockTaylor_hasSum_derivAt0
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (a b : ℕ) (G : VCx ι a b → ℂ), Differentiable ℂ G → ∀ z₀ : VCx ι a b, HasSum (fun m : DVar ι a b →₀ ℕ => (m.prod fun k n => z₀ k.1 k.2.1 k.2.2 ^ n / (n.factorial : ℂ)) * derivAt0 G m) (G z₀) := by
  first | exact @GlobalTheory.FockTaylor.hasSum_derivAt0 | exact GlobalTheory.FockTaylor.hasSum_derivAt0 | (intros; apply GlobalTheory.FockTaylor.hasSum_derivAt0 <;> assumption)
end _root_.GlobalTheory.T
