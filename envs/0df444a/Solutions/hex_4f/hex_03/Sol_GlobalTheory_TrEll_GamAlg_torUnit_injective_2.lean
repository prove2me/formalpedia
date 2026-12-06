-- Prove2me | solution 2 for GlobalTheory.TrEll.GamAlg.torUnit_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:24:39.490638+00:00
-- url     : https://prove2.me/submissions/52f38984-9f7c-47fd-88ae-86ef26e4605a

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_32.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusElementCharpolyRegularCentralizer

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
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.GamAlg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k] {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.TrEll.GamAlg
theorem _root_.solution : Function.Injective (torUnit (P := P) (k := k)) := fun t s e => by
  have e' : (t.1.1).det = (s.1.1).det := congrArg Units.val e
  rw [Matrix.det_fin_one, Matrix.det_fin_one] at e'
  apply Subtype.ext
  apply Units.ext
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact e'
end GlobalTheory.TrEll.GamAlg
