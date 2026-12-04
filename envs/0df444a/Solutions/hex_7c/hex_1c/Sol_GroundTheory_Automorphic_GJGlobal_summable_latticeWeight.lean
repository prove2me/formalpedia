-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.summable_latticeWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:15:11.315886+00:00
-- url     : https://prove2.me/submissions/aefaa3fc-c34f-4883-9dd3-c18959d6d5bd

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Theorems.hex_da.hex_08.Thm_GroundTheory_Automorphic_GJGlobal_infNorm_nonneg
import Theorems.hex_73.hex_4c.Thm_GroundTheory_Automorphic_GJGlobal_norm_embPi_le_infNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {M : ℕ}
    (hM : Module.finrank ℝ (Fin n × Fin n → mixedEmbedding.mixedSpace K) < M) :
    Summable (latticeWeight (n := n) J M) := by
  set L := idealLatticePi (K := K) (fun _ : Fin n × Fin n => J) with hL
  have hrank : Module.finrank ℤ L < M := by rw [ZLattice.rank ℝ L]; exact hM
  have hsL : Summable fun z : L => ((1 + ‖(z : Fin n × Fin n → mixedEmbedding.mixedSpace K)‖) ^ M)⁻¹ := by
    have hs := ZLattice.summable_norm_pow_inv L M hrank
    refine Summable.of_norm_bounded_eventually hs ?_
    filter_upwards [(Set.finite_singleton (0 : L)).compl_mem_cofinite] with z hz
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [Real.norm_of_nonneg (inv_nonneg.2 (by positivity)), inv_pow]
    gcongr
    change ‖(z : Fin n × Fin n → mixedEmbedding.mixedSpace K)‖ ≤ _
    linarith [show ‖z‖ = ‖(z : Fin n × Fin n → mixedEmbedding.mixedSpace K)‖ from rfl]
  set T : Set (Matrix (Fin n) (Fin n) K) := {ξ | ∀ i j, ξ i j ∈ (J : FractionalIdeal (𝓞 K)⁰ K)}
  have hmem : ∀ ξ : T, embPi K (matrixCoordEquiv (ξ : Matrix (Fin n) (Fin n) K)) ∈ L := by
    intro ξ
    rw [hL, mem_idealLatticePi]
    intro p
    exact (mixedEmbedding.mem_idealLattice K J).2 ⟨_, ξ.2 p.1 p.2, rfl⟩
  set e : T → L := fun ξ => ⟨_, hmem ξ⟩ with he
  have he_inj : Function.Injective e := by
    intro ξ η h
    have h1 := congrArg (fun z : L => (z : Fin n × Fin n → mixedEmbedding.mixedSpace K)) h
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    have h2 := congrFun h1 (i, j)
    exact (mixedEmbedding K).injective h2
  have hsT : Summable fun ξ : T => ((1 + ‖((e ξ : L) : Fin n × Fin n →
      mixedEmbedding.mixedSpace K)‖) ^ M)⁻¹ := hsL.comp_injective he_inj
  have hsT' : Summable fun ξ : T => ((1 + infNorm (ratMat (ξ : Matrix (Fin n) (Fin n) K))) ^ M)⁻¹ := by
    have h0 : ∀ ξ : T, 0 ≤ ((1 + infNorm (ratMat (ξ : Matrix (Fin n) (Fin n) K))) ^ M)⁻¹ :=
      fun ξ => inv_nonneg.2 (pow_nonneg (by
        have := infNorm_nonneg (ratMat (ξ : Matrix (Fin n) (Fin n) K)); linarith) _)
    refine hsT.of_nonneg_of_le h0 fun ξ => ?_
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ M)
    have := norm_embPi_le_infNorm (ξ : Matrix (Fin n) (Fin n) K)
    change 1 + ‖embPi K (matrixCoordEquiv (ξ : Matrix (Fin n) (Fin n) K))‖ ≤ _
    linarith
  have heq : latticeWeight (n := n) J M =
      T.indicator fun ξ => ((1 + infNorm (ratMat ξ)) ^ M)⁻¹ := by
    funext ξ
    unfold latticeWeight
    by_cases h : ∀ i j, ξ i j ∈ (J : FractionalIdeal (𝓞 K)⁰ K)
    · rw [if_pos h, indicator_of_mem (show ξ ∈ T from h)]
    · rw [if_neg h, indicator_of_notMem (show ξ ∉ T from h)]
  rw [heq, ← summable_subtype_iff_indicator]
  exact hsT'
end GroundTheory.Automorphic.GJGlobal
