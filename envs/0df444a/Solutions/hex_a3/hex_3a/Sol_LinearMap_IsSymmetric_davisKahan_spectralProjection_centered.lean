-- Prove2me | solution 1 for LinearMap.IsSymmetric.davisKahan_spectralProjection_centered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:53:34.761694+00:00
-- url     : https://prove2.me/submissions/3083a177-e36c-443e-96b0-ce05d3c3834c

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_fd.hex_d0.Thm_LinearMap_norm_toContinuousLinearMap_sub_rev
import Theorems.hex_2e.hex_be.Thm_LinearMap_IsSymmetric_shifted_comp_spectralProjection_eq_spectralProjection_comp_shifted
import Theorems.hex_d6.hex_8a.Thm_LinearMap_IsSymmetric_mul_norm_le_norm_shifted_comp_of_forall_mem_spectralSubspace
import Theorems.hex_ba.hex_8f.Thm_LinearMap_IsSymmetric_norm_shifted_comp_spectralProjection_le
import Theorems.hex_e2.hex_cc.Thm_LinearMap_IsSymmetric_spectralProjection_apply_mem
import Theorems.hex_99.hex_18.Thm_LinearMap_IsSymmetric_spectralProjection_eq_self_iff
import Theorems.hex_d1.hex_4c.Thm_LinearMap_IsSymmetric_norm_spectralProjection_apply_le
import Theorems.hex_15.hex_ac.Thm_LinearMap_IsSymmetric_shifted_apply_mem_spectralSubspace
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hn : finrank 𝕜 E = n)
    {I J : Set ℝ} {c r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hI : ∀ i : Fin n, hA.eigenvalues hn i ∈ I →
      |hA.eigenvalues hn i - c| ≤ r)
    (hJ : ∀ j : Fin n, hB.eigenvalues hn j ∈ J →
      r + δ ≤ |hB.eigenvalues hn j - c|) :
    ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
        (hA.spectralProjection hn I).toContinuousLinearMap‖ ≤
      ‖(A - B).toContinuousLinearMap‖ / δ := by
  let P : E →L[𝕜] E := (hA.spectralProjection hn I).toContinuousLinearMap
  let Q : E →L[𝕜] E := (hB.spectralProjection hn J).toContinuousLinearMap
  let S : E →L[𝕜] E := Q.comp P
  let TA : E →L[𝕜] E :=
    (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)).toContinuousLinearMap
  let TB : E →L[𝕜] E :=
    (B - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)).toContinuousLinearMap
  let H : E →L[𝕜] E := (B - A).toContinuousLinearMap
  have hgap_nonneg : 0 ≤ r + δ := add_nonneg hr hδ.le
  have hSrange : ∀ x : E, S x ∈ hB.spectralSubspace hn J := by
    intro x
    exact hB.spectralProjection_apply_mem hn J (P x)
  have hlower :
      (r + δ) * ‖S‖ ≤ ‖TB.comp S‖ := by
    simpa [TB] using
      hB.mul_norm_le_norm_shifted_comp_of_forall_mem_spectralSubspace
        hn hgap_nonneg hJ S hSrange
  have hHnorm : ‖H‖ = ‖(A - B).toContinuousLinearMap‖ := by
    simpa [H] using norm_toContinuousLinearMap_sub_rev A B
  have hHterm :
      ‖Q.comp (H.comp P)‖ ≤ ‖(A - B).toContinuousLinearMap‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro x
    have hQle : ‖Q ((H.comp P) x)‖ ≤ ‖(H.comp P) x‖ := by
      simpa [Q] using hB.norm_spectralProjection_apply_le hn J ((H.comp P) x)
    have hHle : ‖(H.comp P) x‖ ≤ ‖H‖ * ‖P x‖ := H.le_opNorm (P x)
    have hPle : ‖P x‖ ≤ ‖x‖ := by
      simpa [P] using hA.norm_spectralProjection_apply_le hn I x
    calc
      ‖(Q.comp (H.comp P)) x‖ = ‖Q ((H.comp P) x)‖ := rfl
      _ ≤ ‖(H.comp P) x‖ := hQle
      _ ≤ ‖H‖ * ‖P x‖ := hHle
      _ ≤ ‖H‖ * ‖x‖ := mul_le_mul_of_nonneg_left hPle (norm_nonneg H)
      _ = ‖(A - B).toContinuousLinearMap‖ * ‖x‖ := by rw [hHnorm]
  have hTAfactor : Q.comp (TA.comp P) = S.comp (TA.comp P) := by
    ext x
    have hxP : P x ∈ hA.spectralSubspace hn I := by
      simpa [P] using hA.spectralProjection_apply_mem hn I x
    have hTAmem :
        (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x) ∈
          hA.spectralSubspace hn I :=
      hA.shifted_apply_mem_spectralSubspace hn I c hxP
    have hfix :
        hA.spectralProjection hn I
            ((A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x)) =
          (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x) :=
      (hA.spectralProjection_eq_self_iff hn I).mpr hTAmem
    change
      Q ((A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x)) =
        Q (hA.spectralProjection hn I
          ((A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x)))
    exact congrArg Q hfix.symm
  have hTAop : ‖TA.comp P‖ ≤ r := by
    simpa [TA, P] using hA.norm_shifted_comp_spectralProjection_le hn hr hI
  have hTAterm :
      ‖Q.comp (TA.comp P)‖ ≤ r * ‖S‖ := by
    rw [hTAfactor]
    calc
      ‖S.comp (TA.comp P)‖ ≤ ‖S‖ * ‖TA.comp P‖ :=
        ContinuousLinearMap.opNorm_comp_le S (TA.comp P)
      _ ≤ ‖S‖ * r := mul_le_mul_of_nonneg_left hTAop (norm_nonneg S)
      _ = r * ‖S‖ := by ring
  have hdecomp :
      TB.comp S = Q.comp (H.comp P) + Q.comp (TA.comp P) := by
    ext x
    have hcommB := LinearMap.congr_fun
      (hB.shifted_comp_spectralProjection_eq_spectralProjection_comp_shifted hn J c)
      (P x)
    change
      (B - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E))
          (hB.spectralProjection hn J (P x)) =
        hB.spectralProjection hn J
            ((B - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x)) at hcommB
    change
      (B - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E))
          (hB.spectralProjection hn J (P x)) =
        hB.spectralProjection hn J ((B - A) (P x)) +
          hB.spectralProjection hn J
            ((A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x))
    rw [hcommB, ← map_add]
    congr 1
    simp [sub_eq_add_neg, add_assoc]
  have hupper :
      ‖TB.comp S‖ ≤ ‖(A - B).toContinuousLinearMap‖ + r * ‖S‖ := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add hHterm hTAterm)
  have hdeltaS : δ * ‖S‖ ≤ ‖(A - B).toContinuousLinearMap‖ := by
    nlinarith
  have htarget : ‖S‖ * δ ≤ ‖(A - B).toContinuousLinearMap‖ := by
    nlinarith
  have hmain := (le_div_iff₀ hδ).mpr htarget
  simpa [S, P, Q] using hmain
end LinearMap.IsSymmetric
