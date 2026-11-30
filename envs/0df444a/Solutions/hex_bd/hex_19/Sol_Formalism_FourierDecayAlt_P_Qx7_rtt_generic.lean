-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.rtt_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:13:01.96923+00:00
-- url     : https://prove2.me/submissions/16b3720f-bb93-462d-b967-56ded82754e7

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_7a.hex_18.Thm_Formalism_FourierDecayAlt_P_Qx7_smooth_phi
import Theorems.hex_7c.hex_b9.Thm_Formalism_FourierDecayAlt_P_Qx7_reflection_mul_mem_lower_level
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Qx7
theorem _root_.solution (hCS : ChainStep) (hRS : ResSurj) (hCC : CapCommute) (hTP : TPreservesFF) (hInd : RTTIndependence)
    (k r : ℕ) (l : Fin r) (z z' : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (π' : Mx k r → (Wq →L[ℂ] Wq))
    (D : Set (Mx k r)) (hz : inWb k r z) (hz' : inWb k r z') (hD : IsDom k r z z' l.succ D)
    (J : Mx k r → (Wq →L[ℂ] Wp)) (hJ : J ∈ FFl k r z z' π π' l.succ D) (g : Mx k r) (hg : g ∈ Glev k r l.succ ∩ D)
    (Y Y' : ℂ) (hne : Y' ≠ Y + 1) (A B : Fin 2 × Fin 2) : xAB k r z z' l.succ J g Y Y' A B = 0 := by
  refine hInd (Wq →L[ℂ] Wp) (xAB k r z z' l.succ J g Y Y') Y Y' hne ?_ A B
  intro c₀ hc₀ β n
  obtain ⟨D₀, hD₀, -, hiff, Jt, hJt, hval⟩ := hRS Wp Wq k r z z' π π' l D
    (fun x : ℂ => ((‖x‖ : ℝ) : ℂ) ^ (2 * (β - ((Mdim k r l - 1 : ℕ) : ℂ) / 2)) * x ^ n) J hz hz' hD (smooth_phi _ n) hJ
  have rep0 : Rep β n l (Glev k r l.succ ∩ D) (res1 k r l Jt) [⟨1, 0, 0, J⟩] := by
    intro c hc x hx
    show ((‖c l‖ ^ (Mdim k r l - 1) : ℝ) : ℂ) • Jt (w1 k r l (c l) * x) = _
    rw [hval (c l) (hc l) x hx, smul_smul]
    simp only [ev_cons, ev_nil, add_zero]
    congr 1
    have h0 : ((‖c l‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hc l)
    have e : ((‖c l‖ : ℝ) : ℂ) ^ (2 * β) = ((‖c l‖ : ℝ) : ℂ) ^ (((Mdim k r l - 1 : ℕ)) : ℂ) *
        ((‖c l‖ : ℝ) : ℂ) ^ (2 * (β - ((Mdim k r l - 1 : ℕ) : ℂ) / 2)) := by
      rw [← Complex.cpow_add _ _ h0]; congr 1; ring
    rw [mu, e, Complex.cpow_natCast]
    push_cast
    simp only [pow_zero, inv_one, mul_one, one_mul]
    ring
  have step : ∀ (y : ℂ) (J' : Mx k r → (Wq →L[ℂ] Wp)) (L : List (Term k r (Wq →L[ℂ] Wp))),
      J' ∈ FFl k r z z' π π' l.castSucc D₀ → Rep β n l (Glev k r l.succ ∩ D) (res1 k r l J') L →
      AllP (fun f => f ∈ FFl k r z z' π π' l.succ D) L →
      Rep β n l (Glev k r l.succ ∩ D) (res1 k r l (tL k r z z' l.castSucc y 0 0 J'))
        (capelliCorner11OnTermSums β n (tL k r z z' l.succ y) y L) := by
    intro y J' L hJ' hR hL c hc x hx
    rw [hCS Wp Wq k r z z' π π' l D₀ y 0 0 hz hz' hD₀ J' hJ' c hc x hx.1 ((hiff (c l) (hc l) x hx.1).2 hx.2)]
    exact Rep.chain hD.1 z z' y hR (hL.mono fun f hf => hf.1) c hc x hx
  have all0 : AllP (fun f => f ∈ FFl k r z z' π π' l.succ D) [(⟨1, 0, 0, J⟩ : Term k r (Wq →L[ℂ] Wp))] := by
    intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    exact hJ
  have hP : ∀ (y : ℂ) (a b : Fin 2) (f : Mx k r → (Wq →L[ℂ] Wp)), f ∈ FFl k r z z' π π' l.succ D →
      tL k r z z' l.succ y a b f ∈ FFl k r z z' π π' l.succ D :=
    fun y a b f hf => hTP Wp Wq k r z z' π π' l.succ D y a b hz hz' hD f hf
  have hA : ∀ y : ℂ, tL k r z z' l.castSucc y 0 0 Jt ∈ FFl k r z z' π π' l.castSucc D₀ :=
    fun y => hTP Wp Wq k r z z' π π' l.castSucc D₀ y 0 0 hz hz' hD₀ Jt hJt
  have r1 := step Y' _ _ (hA Y) (step Y Jt _ hJt rep0 all0) (all0.capelliCorner11OnTermSums β n (hP Y) Y)
  have r2 := step Y _ _ (hA Y') (step Y' Jt _ hJt rep0 all0) (all0.capelliCorner11OnTermSums β n (hP Y') Y')
  have hc : (fun _ : Fin r => c₀) ∈ OmX r := fun _ => hc₀
  have hmem : w1 k r l c₀ * g ∈ Glev k r l.castSucc ∩ D₀ :=
    ⟨reflection_mul_mem_lower_level hc₀ hg.1, (hiff c₀ hc₀ g hg.1).2 hg.2⟩
  have comm := hCC (Wq →L[ℂ] Wp) k r l.castSucc D₀ Jt hD₀.1 hJt.1 _ hmem (uC k r l.castSucc Y') (uC k r l.castSucc Y)
  have key := (r1 _ hc g hg).symm.trans ((congrArg (fun v => ((‖c₀‖ ^ (Mdim k r l - 1) : ℝ) : ℂ) • v) comm).trans (r2 _ hc g hg))
  simp only [capelliCorner11OnTermSums, sc, shS, shS', opQ, List.map_cons, List.map_nil, List.cons_append, List.nil_append, ev_cons, ev_nil,
    mu] at key
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, xAB, Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
    and_true, and_false, ↓reduceIte, Fin.val_zero, Fin.val_one]
  linear_combination (norm := module) (Y' - Y - 1) • key
end Formalism.FourierDecayAlt.P.Qx7
