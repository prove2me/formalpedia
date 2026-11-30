-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.secZ_dlt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:49:05.432753+00:00
-- url     : https://prove2.me/submissions/5a605a01-ab54-4223-b4b3-4fbc4f911c09

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Theorems.hex_18.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_Coc_secZ_fst
import Theorems.hex_45.hex_9a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Coc_spMap_to__63be8b293e1d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0)
namespace GlobalTheory.CompanionTheory.Ar.Coc
theorem _root_.solution (m : ℕ) : ((secZ G x m).appTop).hom (dlt G x m) = 0 := by
  have e := congrArg (fun q => (q.appTop).hom (toΓ (Jet k Unit m) (Ideal.Quotient.mk _ (MvPolynomial.X ())))) (secZ_fst G x m)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at e
  rw [dlt, e, spMap_toΓ]
  have : ((jetAug : Jet k Unit m →ₐ[k] k) : Jet k Unit m →+* k) (Ideal.Quotient.mk _ (MvPolynomial.X ())) = 0 := by
    simp [jetAug, liftJet]
  rw [this, map_zero, map_zero]
end GlobalTheory.CompanionTheory.Ar.Coc
