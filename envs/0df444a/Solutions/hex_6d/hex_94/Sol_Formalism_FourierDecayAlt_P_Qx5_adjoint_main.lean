-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.adjoint_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:01:12.392075+00:00
-- url     : https://prove2.me/submissions/2eaa4ada-d2db-4861-bf30-934a53c8b7f2

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_d1.hex_c2.Thm_Formalism_FourierDecayAlt_P_Qx5_smooth_clm
import Theorems.hex_da.hex_bc.Thm_Formalism_FourierDecayAlt_P_Qx5_inner_coef
import Theorems.hex_a8.hex_18.Thm_Formalism_FourierDecayAlt_P_Qx5_smooth_univ
import Theorems.hex_65.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx5_key_pt
import Theorems.hex_c6.hex_90.Thm_Formalism_FourierDecayAlt_P_Qx5_integrable_pair
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Qx2
variable {k r : ℕ}
variable {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution [FiniteDimensional ℂ Wp] (hH : HermHaar) (hz : inWb k r z) (hz' : inWb k r z')
    (X : ActualOps k r z z' π π') {μ : Measure (Mt k r)} (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ)
    (Φ Ψ : RadSp k r z z' π π') {c : Fin r → ℂ} (hc : c ∈ OmX r) {K : Set (Mx k r)} (hK : IsCompact K)
    (hKD : K ⊆ Dp k r z z')
    (h0 : ∀ g ∈ Glev k r (Fin.last r), g ∉ K →
      (Φ : Fn k r (Wq →L[ℂ] Wp)) c g = 0 ∧ (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g = 0) (Y : ℂ) (a b : Fin 2) (v : Wq) :
    (∫ x : Mt k r, ⟪(X.t Y a b Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x) v,
        (Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x) v⟫_ℂ ∂μ) =
      ∫ x : Mt k r, ⟪(Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x) v,
        (X.t (star Y) b a Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x) v⟫_ℂ ∂μ := by
  simp only [inner_coef]
  rw [integral_finsetSum _ fun j _ => (integrable_pair hμ (X.t Y a b Φ) Ψ hc hK hKD (fun g hg hgK => (h0 g hg hgK).2) _).1,
    integral_finsetSum _ fun j _ => (integrable_pair hμ (X.t (star Y) b a Ψ) Φ hc hK hKD
      (fun g hg hgK => (h0 g hg hgK).1) _).2]
  refine Finset.sum_congr rfl fun j _ => ?_
  set φ := coefL (stdOrthonormalBasis ℂ Wp j) v with hφ
  have hs1 : SmoothLev k r (Fin.last r) Set.univ (fun y => φ ((Φ : Fn k r (Wq →L[ℂ] Wp)) c y)) :=
    smooth_clm φ (smooth_univ Φ.2 hc hK hKD fun g hg hgK => (h0 g hg hgK).1)
  have hs2 : SmoothLev k r (Fin.last r) Set.univ (fun y => φ ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c y)) :=
    smooth_clm φ (smooth_univ Ψ.2 hc hK hKD fun g hg hgK => (h0 g hg hgK).2)
  have hc1 : CptOn k r (Fin.last r) (fun y => φ ((Φ : Fn k r (Wq →L[ℂ] Wp)) c y)) :=
    ⟨K, hK, fun g hg hgK => by simp [(h0 g hg hgK).1]⟩
  have hc2 : CptOn k r (Fin.last r) (fun y => φ ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c y)) :=
    ⟨K, hK, fun g hg hgK => by simp [(h0 g hg hgK).2]⟩
  have hh := hH k r z z' (Fin.last r) μ hμ hz hz' _ _ hs2 hs1 hc2 hc1 (star Y) b a
  rw [star_star] at hh
  have e1 : ∀ x : Mt k r, φ ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x)) *
      star (φ ((X.t Y a b Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) = _ :=
    fun x => key_pt X Φ Ψ hc Y a b φ (Matrix.of x)
  have e2 : ∀ x : Mt k r, φ ((X.t (star Y) b a Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x)) *
      star (φ ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) =
      tL k r z z' (Fin.last r) (star Y) b a (fun y => φ ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c y)) (Matrix.of x) *
        star (φ ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) := by
    intro x
    have := congrArg star (key_pt X Ψ Φ hc (star Y) b a φ (Matrix.of x))
    simpa [mul_comm] using this
  simp only [e1, e2]
  exact hh.symm
end Formalism.FourierDecayAlt.P.Qx5
