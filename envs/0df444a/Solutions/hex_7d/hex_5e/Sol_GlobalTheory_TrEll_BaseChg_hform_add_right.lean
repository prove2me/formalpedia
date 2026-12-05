-- Prove2me | solution 1 for GlobalTheory.TrEll.BaseChg.hform_add_right
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:01:21.4689+00:00
-- url     : https://prove2.me/submissions/f4ab1b06-12cb-49f6-b08c-8ecc5aa06962

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.BaseChg
variable {F : Type} [Field F] {k k' : Type} [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k']
  (ψ : k →ₐ[F] k')
variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] (s : A →+* A) (G : Matrix ι ι A)
theorem solution (u v v' : ι → A) :
    Formalism.UG.hform s G u (v + v') = Formalism.UG.hform s G u v + Formalism.UG.hform s G u v' := by
  simp only [Formalism.UG.hform, Pi.add_apply, mul_add, Finset.sum_add_distrib]
