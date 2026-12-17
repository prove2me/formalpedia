-- Prove2me | solution 1 for GlobalTheory.ShFam.GalCarry.AnyFrame.grNorm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:38:33.255174+00:00
-- url     : https://prove2.me/submissions/717b2f10-c329-46b6-8929-84ad3b0f68bd

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentOfCutSec
import Definitions.hex_80.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriEquationLogIndependent
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b3.hex_cc.Thm_GlobalTheory_ShFam_Pad_HTBound_htBound
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.AnyFrame
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.ShFam.GalCarry.AnyFrame
theorem _root_.solution {Z : Model Xo c (algebraMap (𝓞 c.F) c.F)} (p : ℕ) [Fact p.Prime] (x : Sp ℂ_[p] ⟶ Z.X) {m : ℕ}
    {u : Fin m → (Sp (DualNumber ℂ_[p]) ⟶ Z.t.G.left)} (hu : ∀ k, IsTanAtG Z.t x (u k)) (hi : Guard.Indep Z.t x u)
    (b : Bool) (i : Fin m) : 0 < grNorm Z.t x (lat Z.t p x b) u i := by
  cases b
  · exact (Guard.grNorm_latDR_pos Z x hu hi i).2
  · exact (Guard.grNorm_latHT_pos Z HTBound.htBound p x hu hi i).2
end GlobalTheory.ShFam.GalCarry.AnyFrame
