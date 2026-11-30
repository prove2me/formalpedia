-- Prove2me | solution 1 for PositivityTheory.EqVol.det_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:18.801326+00:00
-- url     : https://prove2.me/submissions/9ed5ff68-8093-4393-838a-dbf26e84eb95

import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexNeZeroOfIsCompactOfRelOpen
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InclAdInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
namespace PositivityTheory.EqVol
theorem _root_.solution {R : Type} [CommRing R] {N : ℕ} {σ : R →+* R} {J : Matrix (Fin N) (Fin N) R}
    (hJ : IsUnit J.det) {g : GL (Fin N) R} (hg : g ∈ uGrp σ J) :
    (g : Matrix (Fin N) (Fin N) R).det * σ (g : Matrix (Fin N) (Fin N) R).det = 1 := by
  have h : (g : Matrix (Fin N) (Fin N) R)ᵀ * J * (g : Matrix (Fin N) (Fin N) R).map σ = J := hg
  have h2 := congrArg Matrix.det h
  rw [det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h2
  apply hJ.mul_left_cancel
  linear_combination h2
end PositivityTheory.EqVol
