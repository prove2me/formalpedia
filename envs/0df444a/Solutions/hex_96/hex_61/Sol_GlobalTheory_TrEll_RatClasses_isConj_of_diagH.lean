-- Prove2me | solution 1 for GlobalTheory.TrEll.RatClasses.isConj_of_diagH
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:40:20.160484+00:00
-- url     : https://prove2.me/submissions/9a8be8df-08df-4234-abdc-856d20aa3ed8

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_db.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyUnitaryTorusOrbitalClassTrivialLocalStatement
import Definitions.hex_d3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChangeStatement
import Definitions.hex_5b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElementsStatement
import Definitions.hex_60.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalNormClassesEqLocalUnramifiedCMStatement
import Definitions.hex_0f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTorusClassOfIrreducibleCharpolyUnitaryStatement
import Definitions.hex_92.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusElementCharpolyRegularCentralizerStatement
import Definitions.hex_45.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalUnitaryClassesIffLocalClassFamilies
import Theorems.hex_ab.hex_89.Thm_GlobalTheory_T_exists_torusClass_of_irreducible_charpoly_unitary
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.RatClasses
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} {P : PPol σ r}
  {J : Matrix (Fin n) (Fin n) E} {k k' : Type} [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k']
variable [NumberField F] [NumberField E] (hc : IsCMExt F E σ) (hJ : IsHermND σ J)
include hc hJ
theorem solution {γ γ' : GRat σ J} (h : IsConj (diagH σ J F γ) (diagH σ J F γ')) : IsConj γ γ' := by
  have hb := (GlobalTheory.T.exists_torusClass_of_irreducible_charpoly_unitary F E σ hc n J hJ).1
  obtain ⟨g, e⟩ := isConj_iff.1 h
  obtain ⟨g, rfl⟩ := hb.2 g
  exact isConj_iff.2 ⟨g, hb.1 (by simpa only [map_mul, map_inv] using e)⟩
