-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.QQ_mem_adjAlg_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:16:44.203376+00:00
-- url     : https://prove2.me/submissions/19624ca2-3021-4a7c-acfe-3cc3d4803792

import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairAtTAdjCut
import Definitions.hex_16.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableOfContinuousOnZero
import Definitions.hex_27.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrablePairOfSquareIntegrable
import Theorems.hex_d2.hex_56.Thm_Formalism_FourierDecayAlt_P5_HerB_lop_mem
import Theorems.hex_9d.hex_b8.Thm_Formalism_FourierDecayAlt_P5_HerB_pairAt_t_adj_cut
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (hP : IsPlace P z z' π π') (X : ActualOps P.k P.r z z' π π')
    (μ : Measure (Mt P.k P.r)) (hμ : B.IsHaarOn (Glev P.k P.r (Fin.last P.r)) μ)
    (h11 : UpperLeftBlockAdjoint P z z' π π' X μ) (Y : ℂ) (hY : star Y = Y) (a b : Fin 2) :
    X.QQ Y a b ∈ adjAlg μ (TopCls X μ) (intOn_topCls X μ) := by
  refine ⟨lop_mem X μ (Sum.inl (a, b, Y)), lop_mem X μ (Sum.inl (b, a, star Y)), fun c hc Φ hΦ Ψ hΨ => ?_⟩
  show pairAt μ (X.t Y a b Φ) Ψ c = pairAt μ Φ (X.t (star Y) b a Ψ) c
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    exact h11 Y hY c hc Φ hΦ Ψ hΨ
  · have hab' : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push_neg at h
      exact hab h
    obtain ⟨⟨ε1, h1, h10⟩, -⟩ := hΦ c hc
    obtain ⟨⟨ε2, h2, h20⟩, -⟩ := hΨ c hc
    have hm := fun (l : Lt) (Θ : RadSp P.k P.r z z' π π') (hΘ : Θ ∈ TopCls X μ) =>
      square_integrable_slice_of_mem X μ (lop_mem X μ l Θ hΘ) hc
    exact pairAt_t_adj_cut P z z' π π' hP X μ hμ Φ Ψ c hc (min ε1 ε2) (lt_min h1 h2)
      (fun g hg hG => h10 g hg (lt_of_lt_of_le hG (min_le_left _ _)))
      (fun g hg hG => h20 g hg (lt_of_lt_of_le hG (min_le_right _ _))) Y a b hab'
      (integrable_pair_of_square_integrable μ (hm (Sum.inl (a, b, Y)) Φ hΦ) (square_integrable_slice_of_mem X μ hΨ hc))
      (integrable_pair_of_square_integrable μ (square_integrable_slice_of_mem X μ hΦ hc) (hm (Sum.inl (b, a, star Y)) Ψ hΨ))
      (integrable_pair_of_square_integrable μ (hm (Sum.inl (1, 1, Y)) Φ hΦ) (square_integrable_slice_of_mem X μ hΨ hc))
      (integrable_pair_of_square_integrable μ (square_integrable_slice_of_mem X μ hΦ hc) (hm (Sum.inl (1, 1, star Y)) Ψ hΨ))
end Formalism.FourierDecayAlt.P5.HerB
