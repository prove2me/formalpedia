-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TempRes.resF_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:36.235478+00:00
-- url     : https://prove2.me/submissions/c85154b1-5a01-464b-8f0e-0ad08930ad7e

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne Module
open PositivityTheory.Pf1.CLGD.DescRes LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TempRes
variable {E E' Ω : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Field Ω]
  [Algebra E E'] [Algebra E Ω] [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {w' : HeightOneSpectrum (𝓞 E')}
  (h : IsPlaceOver A w) (h' : IsPlaceOver A w')
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GlobalTheory.CompanionTheory.TempRes
theorem _root_.solution : resF h h' ≠ 0 := by
  intro h0
  have e := normV_eq_pow_resF h h'
  rw [h0, pow_zero] at e
  exact (one_lt_normV w').ne' e
end GlobalTheory.CompanionTheory.TempRes
