-- Prove2me | solution 1 for HKOT23.BHH.two_qubit_hamiltonian_gap_one
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:23.977805+00:00
-- url     : https://prove2.me/submissions/ebe59f4a-9e87-4897-90e0-f2fa87006f09

import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_ac.hex_ac.Thm_HKOT23_BHH_localEmbeddedUnitary_two
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder

namespace HKOT23.BHH













/-- On two qubits the local Haar projector is the global Haar projector. -/
theorem placedHaarProjector_two (k : ℕ) :
    placedHaarProjector (b := 2) (by decide) 0 k=canonicalHaarMomentMatrix 4 k := by
  have he : placedHaarMoment (b := 2) (by decide) 0 k=
      HKOT23.averagedMoment 4 k (QAlgorithms.Schur.unitaryHaar 4) := by
    unfold placedHaarMoment
    simp_rw [localEmbeddedUnitary_two]
    rfl
  exact congrArg (Matrix.toEuclideanCLM (n := HKOT23.MomentIndex 4 k) (𝕜 := ℂ)).symm he

/-- The two-qubit base Hamiltonian is exactly the complementary global
Haar projection, giving the source short-chain gap-one base case. -/
theorem localMomentHamiltonian_two (k : ℕ) :
    localMomentHamiltonian (b := 2) (by decide) k=1-canonicalHaarMomentMatrix 4 k := by
  change (∑ edge : Fin 1, (1-placedHaarProjector (b := 2) (by decide) edge k))=_
  rw [Fin.sum_univ_one,placedHaarProjector_two]



end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution (k : ℕ) :
    (HKOT23.BHH.localMomentHamiltonian (b := 2) (by decide) k-(1-HKOT23.BHH.canonicalHaarMomentMatrix 4 k)).PosSemidef := by
  rw [HKOT23.BHH.localMomentHamiltonian_two,sub_self]
  exact Matrix.PosSemidef.zero
