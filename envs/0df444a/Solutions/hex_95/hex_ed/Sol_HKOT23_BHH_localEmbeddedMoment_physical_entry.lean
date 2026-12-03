-- Prove2me | solution 1 for HKOT23.BHH.localEmbeddedMoment_physical_entry
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:10.076567+00:00
-- url     : https://prove2.me/submissions/fc87a509-fe99-40ba-a73a-aa8d2f4b2ccd

import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_dd.hex_7c.Def_HKOT23Verified_HKOT23PhysicalMomentCoordinates
import Definitions.hex_e9.hex_08.Def_HKOT23Verified_HKOT23SparseMomentFeatures
import Definitions.hex_a6.hex_dc.Def_HKOT23Verified_HKOT23SparseMomentIndices
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_44.hex_dd.Thm_HKOT23_BHH_sparseEntryEmbedding_moment
import Theorems.hex_4c.hex_e7.Thm_HKOT23_BHH_sparseMomentAllowed_physical
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open QAlgorithms

namespace HKOT23.BHH







theorem physicalMomentChainEquiv_left (k b : ℕ) (z : HKOT23.MomentIndex (2^b) k)
    (j : Fin b) (a : Fin (k+1)) :
    (physicalMomentChainEquiv k b z j).1 a=
      finTwoEquiv.symm ((bitsEquivFin b).symm (momentLeftIndices z a) j) := rfl

theorem physicalMomentChainEquiv_right (k b : ℕ) (z : HKOT23.MomentIndex (2^b) k)
    (j : Fin b) (a : Fin (k+1)) :
    (physicalMomentChainEquiv k b z j).2 a=
      finTwoEquiv.symm ((bitsEquivFin b).symm (momentRightIndices z a) j) := rfl







end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open QAlgorithms

namespace HKOT23.BHH

theorem momentLeftIndices_restrict {d D k : ℕ} (f : Fin D → Fin d)
    (z : HKOT23.MomentIndex D k) (a : Fin (k+1)) :
    momentLeftIndices (restrictMomentIndex f z) a=f (momentLeftIndices z a) := by
  cases a using Fin.cases <;> rfl

theorem momentRightIndices_restrict {d D k : ℕ} (f : Fin D → Fin d)
    (z : HKOT23.MomentIndex D k) (a : Fin (k+1)) :
    momentRightIndices (restrictMomentIndex f z) a=f (momentRightIndices z a) := by
  cases a using Fin.cases <;> rfl

/-- Restriction to an adjacent pair commutes with the physical moment
coordinate map. In particular no cardinality-chosen basis ordering is
used to identify that pair with the local two-site register. -/
theorem restrictMomentIndex_physical {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ)
    (z : HKOT23.MomentIndex (2^b) k) :
    restrictMomentIndex (localRestriction hb edge) z=
      (physicalMomentChainEquiv k 2).symm
        (fun j => physicalMomentChainEquiv k b z (adjacentWires hb edge j)) := by
  apply (physicalMomentChainEquiv k 2).injective
  rw [Equiv.apply_symm_apply]
  funext j
  apply Prod.ext
  · funext a
    rw [physicalMomentChainEquiv_left,physicalMomentChainEquiv_left,momentLeftIndices_restrict]
    simp only [localRestriction,Equiv.symm_apply_apply,Function.comp_apply]
  · funext a
    rw [physicalMomentChainEquiv_right,physicalMomentChainEquiv_right,momentRightIndices_restrict]
    simp only [localRestriction,Equiv.symm_apply_apply,Function.comp_apply]



end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open Classical in

theorem solution {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ)
    (U : Matrix.unitaryGroup (Fin 4) ℂ)
    (x y : Fin b → ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2))) :
    section5_reindex_hom (HKOT23.BHH.physicalMomentChainEquiv k b)
      (HKOT23.tpeMomentMatrix (k := k) (HKOT23.BHH.localEmbeddedUnitary hb edge U).val) x y=
      if ∀ j : Fin b,j ∉ Set.range (HKOT23.BHH.adjacentWires hb edge) → x j=y j then
        HKOT23.tpeMomentMatrix (k := k) U.val
          ((HKOT23.BHH.physicalMomentChainEquiv k 2).symm (fun j => x (HKOT23.BHH.adjacentWires hb edge j)))
          ((HKOT23.BHH.physicalMomentChainEquiv k 2).symm (fun j => y (HKOT23.BHH.adjacentWires hb edge j)))
      else 0 := by
  change HKOT23.tpeMomentMatrix (k := k) (HKOT23.BHH.localEmbeddedUnitary hb edge U).val
    ((HKOT23.BHH.physicalMomentChainEquiv k b).symm x) ((HKOT23.BHH.physicalMomentChainEquiv k b).symm y)=_
  rw [HKOT23.BHH.localEmbeddedUnitary_val,HKOT23.BHH.sparseEntryEmbedding_moment,HKOT23.BHH.sparseMomentAllowed_physical,
    HKOT23.BHH.restrictMomentIndex_physical,HKOT23.BHH.restrictMomentIndex_physical]
  simp only [Equiv.apply_symm_apply]
