-- Prove2me | solution 1 for GlobalTheory.TwV.DelA.ev1_eq_prod_det_pow_mul_valZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:51:20.626483+00:00
-- url     : https://prove2.me/submissions/3dfd4495-7175-46b6-b070-f28b7a272a51

import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalStdFramesEqDetPowerMulBlockValue
import Theorems.hex_65.hex_d1.Thm_GlobalTheory_TwV_DelA_zAt_eq_zT
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr
import Theorems.hex_ad.hex_d6.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
namespace GlobalTheory.TwV.DelA
theorem _root_.solution : ∀ {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (i : ℕ) {n : ℕ} (h : (X.Pj i).m + 1 = n) (R : XR (X.Pj i) ℂ) (f : Fr1 D n), ev1 X D pos i h R f = (∏ τ, (zT X D pos f.1 τ).det ^ eT X D pos i τ) * valZ X D pos i h R f.1 := by
  intro p _ X D pos i n h R f
  show (∏ v, ∏ s : Fin ((X.Pj i).n' v), (zAt (X.Pj i) h (posJ X D pos i) (fun _ => 1) f.1 v s).det ^ (eAt (X.Pj i) v s)) *
      MvPolynomial.eval (fun x : Var (X.Pj i) => zAt (X.Pj i) h (posJ X D pos i) (fun _ => 1) f.1 x.1 x.2.1 x.2.2.1 x.2.2.2) R = _
  congr 1
  · simp_rw [zAt_eq_zT, Matrix.det_submatrix_equiv_self]
    rw [← Equiv.prod_comp (posJ X D pos i), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun s _ => ?_
    unfold eT
    rw [Equiv.symm_apply_apply]
  · unfold valZ
    congr 2
    funext x
    rw [zAt_eq_zT]
    rfl
end GlobalTheory.TwV.DelA
