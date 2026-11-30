-- Prove2me | solution 1 for PI.LocMassTypW.WSatP.leftInv_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:23:09.335141+00:00
-- url     : https://prove2.me/submissions/7a3c4b70-7811-4db2-b5df-239d1d3e6575

import Definitions.hex_a9.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SatSplit
import Definitions.hex_5f.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SaturatedSplitLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW PI.LocMassTypW.WSatP
open Matrix
namespace PI.LocMassTypW.WSatP
theorem _root_.solution {O : Type*} [CommRing O] [IsLocalRing O] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) O)
    (h : ∃ L : Matrix (Fin m) (Fin n) (IsLocalRing.ResidueField O),
      L * A.map (IsLocalRing.residue O) = 1) :
    ∃ L : Matrix (Fin m) (Fin n) O, L * A = 1 := by
  obtain ⟨Lb, hLb⟩ := h
  let L0 : Matrix (Fin m) (Fin n) O :=
    Matrix.of fun i j => Classical.choose (IsLocalRing.residue_surjective (Lb i j))
  have hL0 : L0.map (IsLocalRing.residue O) = Lb :=
    Matrix.ext fun i j => Classical.choose_spec (IsLocalRing.residue_surjective (Lb i j))
  have hdet : IsUnit (L0 * A).det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply,
      Matrix.map_mul, hL0, hLb, Matrix.det_one]
    exact one_ne_zero
  refine ⟨(L0 * A)⁻¹ * L0, ?_⟩
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
end PI.LocMassTypW.WSatP
