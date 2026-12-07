-- Prove2me | solution 1 for GlobalTheory.MixPer.Check.moveT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:52:07.524711+00:00
-- url     : https://prove2.me/submissions/9147b81b-a7c9-4f64-99e8-eb216f9bb340

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Check
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (n : GA D T) (β : Mx D ρ T₀.rank)
  (y : Mx D S.rank ρ)
namespace GlobalTheory.MixPer.Check
theorem _root_.solution (h2 : mt T n⁻¹ ⬝ d.j0 = d.j0 + d.jX ⬝ β) (w₀ : WO S T₀) :
    mt T n⁻¹ ⬝ d.inc0 S w₀ = d.inc0 S w₀ + d.incX S (β ⬝ w₀) := by
  rw [d.wittDecomp_inclAnisotropicHom_apply, d.incX_apply, cancel₂ h2, Matrix.add_mul, Matrix.mul_assoc]
end GlobalTheory.MixPer.Check
