-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_dehomAt_of_isHomogeneous_9ebe6ac1a0de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:46:19.531734+00:00
-- url     : https://prove2.me/submissions/bb5b3f0b-28de-4e4f-8d3f-859491279929

import Mathlib
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Definitions.hex_46.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
import Theorems.hex_24.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_cone_of_isHomogeneous_046c5887f5b7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
variable {S : Type u} [CommRing S] {K : Type w} [Field K] [Algebra S K] {N : ℕ} {y : Fin (N + 1) → K}
namespace GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
theorem _root_.solution (j : Fin (N + 1)) {f : Poly S N} {e : ℕ} (hf : f.IsHomogeneous e) :
    dehomAt S y j f = aeval y f / y j ^ e := by
  change ((Polynomial.aeval (y j)⁻¹ : Polynomial K →ₐ[K] K).restrictScalars S) (cone (S := S) y f) = _
  rw [cone_of_isHomogeneous y hf, AlgHom.restrictScalars_apply, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply, inv_pow, div_eq_mul_inv]
end GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
