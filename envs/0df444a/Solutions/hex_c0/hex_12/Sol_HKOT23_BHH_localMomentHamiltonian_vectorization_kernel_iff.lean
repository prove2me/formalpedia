-- Prove2me | solution 1 for HKOT23.BHH.localMomentHamiltonian_vectorization_kernel_iff
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:41.044152+00:00
-- url     : https://prove2.me/submissions/b98f9e77-2dd9-4c8e-a5c8-7a084127dea0

import Definitions.hex_0e.hex_de.Def_HKOT23Verified_HKOT23BHHGroundSpaceIntersection
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_0a.hex_1f.Def_HKOT23Verified_HKOT23MomentRepresentationNorm
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
import Theorems.hex_a9.hex_20.Thm_HKOT23_BHH_placedHaarMoment_fixed_iff
import Theorems.hex_c0.hex_62.Thm_HKOT23_BHH_positive_sum_kernel_iff
import Theorems.hex_d0.hex_f2.Thm_HKOT23_BHH_unitaryMomentMap_vectorization
import Theorems.hex_2f.hex_c6.Thm_HKOT23_BHH_unitary_conjugation_fixed_iff
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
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
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (tensorPower)

theorem tensorPower_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) :
    (tensorPower A r).conjTranspose=tensorPower A.conjTranspose r := by
  ext i j
  simp [tensorPower,Matrix.conjTranspose_apply,map_prod]



theorem tensorPower_unitary {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin d) ℂ) (r : ℕ) :
    tensorPower A r ∈ Matrix.unitaryGroup (Fin r → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose,tensorPower_conjTranspose,← tensorPower_mul]
  rw [← Matrix.star_eq_conjTranspose,hA.1,tensorPower_one]

end HKOT23.GKKT

namespace HKOT23





end HKOT23

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)









theorem momentVectorization_injective (d k : ℕ) :
    Function.Injective (momentVectorization d k) := by
  intro M N h
  ext i j
  have he := congrArg (fun v : EuclideanSpace ℂ (HKOT23.MomentIndex d k) =>
    v.ofLp ((momentPairEquiv d k).symm (i,j))) h
  simpa only [momentVectorization,WithLp.ofLp_toLp,Equiv.apply_symm_apply] using he







/-- A moment-invariant vector corresponds exactly to a matrix commuting
with the tensor-power unitary. The subsequent Schur--Weyl characterization
of all such matrices is a separate theorem, not an assumption here. -/
theorem unitaryMomentMap_fixed_iff_commutes {d k : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ)
    (M : Matrix (Fin (k+1) → Fin d) (Fin (k+1) → Fin d) ℂ) :
    HKOT23.unitaryMomentMap d k U (momentVectorization d k M)=momentVectorization d k M ↔
      tensorPower U.val (k+1)*M=M*tensorPower U.val (k+1) := by
  classical
  rw [unitaryMomentMap_vectorization,(momentVectorization_injective d k).eq_iff]
  exact unitary_conjugation_fixed_iff _ M (HKOT23.GKKT.tensorPower_unitary U.val U.property (k+1))

end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower permutationOp)

theorem solution {b : ℕ} (hb : 2 ≤ b)
    (k : ℕ) (M : Matrix (Fin (k+1) → Fin (2^b)) (Fin (k+1) → Fin (2^b)) ℂ) :
    (HKOT23.BHH.localMomentHamiltonian hb k).mulVec (HKOT23.BHH.momentVectorization (2^b) k M).ofLp=0 ↔
      ∀ (edge : Fin (b-1)) (U : Matrix.unitaryGroup (Fin 4) ℂ),
        tensorPower (HKOT23.BHH.localEmbeddedUnitary hb edge U).val (k+1)*M=
          M*tensorPower (HKOT23.BHH.localEmbeddedUnitary hb edge U).val (k+1) := by
  rw [HKOT23.BHH.localMomentHamiltonian_kernel_iff_local_invariant]
  simp only [WithLp.toLp_ofLp,HKOT23.BHH.unitaryMomentMap_fixed_iff_commutes]
