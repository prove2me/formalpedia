-- Prove2me | solution 2 for GlobalTheory.TrEll.GamAlg.charpoly_lmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:03:52.324655+00:00
-- url     : https://prove2.me/submissions/3f7a0834-de64-4a58-a367-636e78642081

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_32.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusElementCharpolyRegularCentralizer
import Theorems.hex_e2.hex_9a.Thm_GlobalTheory_TrEll_GamAlg_pb_gen
import Theorems.hex_9d.hex_fe.Thm_GlobalTheory_TrEll_GamAlg_minpoly_gen
import Theorems.hex_58.hex_3b.Thm_GlobalTheory_TrEll_GamAlg_toMatrix_lmul
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
  (k : Type) [CommRing k] [Algebra F k]
namespace GlobalTheory.TrEll.GamAlg
theorem _root_.solution :
    (Algebra.lmul (k ⊗[F] E) (k ⊗[F] Fld P) ((1 : k) ⊗ₜ[F] alpha P)).charpoly = P.1.map (inclR k) := by
  rw [← LinearMap.charpoly_toMatrix _ (bb P k (pb P).basis), toMatrix_lmul, Matrix.charpoly_map, ← pb_gen,
    charpoly_leftMulMatrix, minpoly_gen]
end GlobalTheory.TrEll.GamAlg
