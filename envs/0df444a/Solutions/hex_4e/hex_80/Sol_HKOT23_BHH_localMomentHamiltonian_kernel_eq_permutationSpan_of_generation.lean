-- Prove2me | solution 1 for HKOT23.BHH.localMomentHamiltonian_kernel_eq_permutationSpan_of_generation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:14:51.920377+00:00
-- url     : https://prove2.me/submissions/82c81f74-5480-44a7-aea9-5003fe4e3049

import Definitions.hex_4f.hex_1f.Def_HKOT23Verified_HKOT23AdjacentGenerationReduction
import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_0e.hex_de.Def_HKOT23Verified_HKOT23BHHGroundSpaceIntersection
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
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
import Theorems.hex_eb.hex_fb.Thm_HKOT23_BHH_global_moment_invariant_iff_permutationSpan
import Theorems.hex_c0.hex_12.Thm_HKOT23_BHH_localMomentHamiltonian_vectorization_kernel_iff
import Theorems.hex_13.hex_66.Thm_HKOT23_BHH_permutation_tensorPower_commute
import Theorems.hex_a9.hex_20.Thm_HKOT23_BHH_placedHaarMoment_fixed_iff
import Theorems.hex_c0.hex_62.Thm_HKOT23_BHH_positive_sum_kernel_iff
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower permutationOp)







/-- Every permutation moment vector lies in the actual local Hamiltonian
ground space. The reverse inclusion requires the remaining universality
and Schur--Weyl argument. -/
theorem permutationMomentSpan_le_groundSpace {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    permutationMomentSpan (2^b) k ≤
      LinearMap.ker (localMomentHamiltonian hb k).mulVecLin := by
  apply Submodule.span_le.mpr
  rintro v ⟨π,rfl⟩
  change (localMomentHamiltonian hb k).mulVec
    (momentVectorization (2^b) k (permutationOp (2^b) (k+1) π)).ofLp=0
  rw [localMomentHamiltonian_vectorization_kernel_iff]
  intro edge U
  exact (permutation_tensorPower_commute (localEmbeddedUnitary hb edge U).val (k+1) π).symm

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH
open Matrix





/-- Ground space of a sum of complementary orthogonal projections. This
is the first equivalence (56) in the proof of BHH16 Lemma 17. -/
theorem complementary_projection_sum_kernel_iff {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (P : I → Matrix J J ℂ) (hP : ∀ i,(P i).IsHermitian)
    (hPP : ∀ i,P i*P i=P i) (x : J → ℂ) :
    (∑ i,(1-P i))*ᵥx=0 ↔ ∀ i,(P i)*ᵥx=x := by
  rw [positive_sum_kernel_iff (fun i => 1-P i)
    (fun i => orthogonal_complement_posSemidef (P i) (hP i) (hPP i))]
  simp only [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero,eq_comm]

/-- The kernel of the actual adjacent Haar moment Hamiltonian is the
intersection of the actual adjacent Haar-projector fixed spaces. The
universality and Schur--Weyl steps are not assumptions of this identity. -/
theorem localMomentHamiltonian_kernel_iff {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (x : HKOT23.MomentIndex (2^b) k → ℂ) :
    localMomentHamiltonian hb k*ᵥx=0 ↔
      ∀ edge : Fin (b-1),placedHaarProjector hb edge k*ᵥx=x := by
  exact complementary_projection_sum_kernel_iff _
    (fun edge => placedHaarProjector_isHermitian hb edge k)
    (fun edge => placedHaarProjector_idempotent hb edge k) x

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.BHH





theorem placedHaarProjector_fixed_iff {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1))
    (k : ℕ) (x : HKOT23.MomentIndex (2^b) k → ℂ) :
    (placedHaarProjector hb edge k).mulVec x=x ↔
      ∀ U : Matrix.unitaryGroup (Fin 4) ℂ,
        HKOT23.unitaryMomentMap (2^b) k (localEmbeddedUnitary hb edge U)
          (WithLp.toLp 2 x)=WithLp.toLp 2 x := by
  have hp : Matrix.toEuclideanCLM (n := HKOT23.MomentIndex (2^b) k) (𝕜 := ℂ)
      (placedHaarProjector hb edge k)=placedHaarMoment hb edge k := by
    exact (Matrix.toEuclideanCLM (n := HKOT23.MomentIndex (2^b) k) (𝕜 := ℂ)).apply_symm_apply _
  rw [← placedHaarMoment_fixed_iff hb edge k (WithLp.toLp 2 x),← hp,
    Matrix.toEuclideanCLM_toLp]
  constructor
  · exact congrArg (WithLp.toLp 2)
  · intro h
    exact congrArg WithLp.ofLp h

/-- BHH16 (56)--(57) for the actual circuit moment representation.
The remaining (58) uses universality, followed by Schur--Weyl duality. -/
theorem localMomentHamiltonian_kernel_iff_local_invariant {b : ℕ} (hb : 2 ≤ b)
    (k : ℕ) (x : HKOT23.MomentIndex (2^b) k → ℂ) :
    (localMomentHamiltonian hb k).mulVec x=0 ↔
      ∀ (edge : Fin (b-1)) (U : Matrix.unitaryGroup (Fin 4) ℂ),
        HKOT23.unitaryMomentMap (2^b) k (localEmbeddedUnitary hb edge U)
          (WithLp.toLp 2 x)=WithLp.toLp 2 x := by
  rw [localMomentHamiltonian_kernel_iff]
  exact forall_congr' (fun edge => placedHaarProjector_fixed_iff hb edge k x)

end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {b : ℕ}
    (hb : 2 ≤ b) (hgen : HKOT23.BHH.adjacentGeneratedGroup hb=⊤) (k : ℕ) :
    LinearMap.ker (HKOT23.BHH.localMomentHamiltonian hb k).mulVecLin=HKOT23.BHH.permutationMomentSpan (2^b) k := by
  apply le_antisymm
  · intro x hx
    have hlocal := (HKOT23.BHH.localMomentHamiltonian_kernel_iff_local_invariant hb k x).mp hx
    have hle : HKOT23.BHH.adjacentGeneratedGroup hb ≤ HKOT23.BHH.momentStabilizer (2^b) k (WithLp.toLp 2 x) := by
      apply (Subgroup.closure_le (HKOT23.BHH.momentStabilizer (2^b) k (WithLp.toLp 2 x))).mpr
      rintro _ ⟨⟨edge,U⟩,rfl⟩
      exact hlocal edge U
    apply (HKOT23.BHH.global_moment_invariant_iff_permutationSpan (2^b) k x).mp
    intro U
    exact hle (by rw [hgen]; exact Subgroup.mem_top U)
  · exact HKOT23.BHH.permutationMomentSpan_le_groundSpace hb k
