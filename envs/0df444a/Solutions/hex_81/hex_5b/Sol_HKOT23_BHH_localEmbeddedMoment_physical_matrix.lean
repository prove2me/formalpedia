-- Prove2me | solution 1 for HKOT23.BHH.localEmbeddedMoment_physical_matrix
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:38.422398+00:00
-- url     : https://prove2.me/submissions/5ba29c5d-5f60-4983-aea7-69f4e68a0097

import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_dd.hex_7c.Def_HKOT23Verified_HKOT23PhysicalMomentCoordinates
import Definitions.hex_6c.hex_4c.Def_HKOT23Verified_HKOT23PhysicalMomentPlacement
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
import Theorems.hex_95.hex_ed.Thm_HKOT23_BHH_localEmbeddedMoment_physical_entry
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH











theorem reindexMatrixCLM_apply {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (A : Matrix I I ℂ) :
    reindexMatrixCLM e A=section5_reindex_hom e A := rfl

open Classical in
theorem sitePlacementCLM_apply {I : Type*} [Fintype I] {b : ℕ}
    (w : Fin 2 ↪ Fin b) (A : Matrix (Fin 2 → I) (Fin 2 → I) ℂ) (x y : Fin b → I) :
    sitePlacementCLM w A x y=
      if ∀ j : Fin b,j ∉ Set.range w → x j=y j then A (x ∘ w) (y ∘ w) else 0 := rfl









end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ)
    (U : Matrix.unitaryGroup (Fin 4) ℂ) :
    HKOT23.BHH.reindexMatrixCLM (HKOT23.BHH.physicalMomentChainEquiv k b)
      (HKOT23.tpeMomentMatrix (k := k) (HKOT23.BHH.localEmbeddedUnitary hb edge U).val)=
      HKOT23.BHH.sitePlacementCLM (HKOT23.BHH.adjacentWires hb edge)
        (HKOT23.BHH.reindexMatrixCLM (HKOT23.BHH.physicalMomentChainEquiv k 2) (HKOT23.tpeMomentMatrix (k := k) U.val)) := by
  classical
  ext x y
  rw [HKOT23.BHH.reindexMatrixCLM_apply,HKOT23.BHH.sitePlacementCLM_apply,HKOT23.BHH.reindexMatrixCLM_apply]
  have he := HKOT23.BHH.localEmbeddedMoment_physical_entry hb edge k U x y
  by_cases h : ∀ j : Fin b,j ∉ Set.range (HKOT23.BHH.adjacentWires hb edge) → x j=y j
  · rw [if_pos h] at he ⊢
    exact he
  · rw [if_neg h] at he ⊢
    exact he
