-- Prove2me | solution 1 for GlobalTheory.SphTheta.locH_antiG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:31:36.9605+00:00
-- url     : https://prove2.me/submissions/ddc6960b-44e5-4eb9-ad85-af1cf9030db9

import Mathlib
import Definitions.hex_ad.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalThetaInertPlace
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHeisTrivial
import Definitions.hex_18.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGl1UnitValuation
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Theorems.hex_4f.hex_8b.Thm_GlobalTheory_SphTheta_antiJ_mul_apply
import Theorems.hex_86.hex_bc.Thm_GlobalTheory_SphTheta_mul_antiJ_apply
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SphTheta
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
variable {M : Type} [AddCommGroup M] [Module ℂ M]
omit [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.SphTheta
theorem _root_.solution (σ : L →+* L) (δ : L) {n n' : ℕ} (x y : Matrix (Fin n') (Fin n) L) :
    locH σ δ (antiG L n) (antiG L n') x y = δ * ∑ i, ∑ j, x i j * σ (y i.rev j.rev) := by
  show δ * Matrix.trace (antiJ L n * (y.map σ)ᵀ * antiJ L n' * x) = _
  congr 1
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_antiJ_apply, antiJ_mul_apply, mul_comm]
  rfl
end GlobalTheory.SphTheta
