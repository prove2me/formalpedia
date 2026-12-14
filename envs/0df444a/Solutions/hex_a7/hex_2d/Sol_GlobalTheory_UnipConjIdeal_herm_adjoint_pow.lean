-- Prove2me | solution 1 for GlobalTheory.UnipConjIdeal.herm_adjoint_pow
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:18:07.939498+00:00
-- url     : https://prove2.me/submissions/7bbc9b39-42bb-4aea-941d-380b14c9d73a

import Mathlib
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunModel
import Definitions.hex_d0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryUnipotentModIdealModConjIdeal
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares GlobalTheory.ShareOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipConjIdeal
open Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem solution (G : Matrix (Fin r) (Fin r) E) (β : GL (Fin r) E)
    (hU : ∀ v w, ReciprocityTheory.ChartRestriction.G.FD.herm G ((β : Matrix (Fin r) (Fin r) E) *ᵥ v)
      ((β : Matrix (Fin r) (Fin r) E) *ᵥ w) = ReciprocityTheory.ChartRestriction.G.FD.herm G v w) (k : ℕ) (x y : Fin r → E) :
    ReciprocityTheory.ChartRestriction.G.FD.herm G ((((β : Matrix (Fin r) (Fin r) E) - 1) ^ k) *ᵥ x) y =
      ReciprocityTheory.ChartRestriction.G.FD.herm G x (((((β⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) - 1) ^ k) *ᵥ y) := by
  have hadd1 : ∀ (u v w : Fin r → E), ReciprocityTheory.ChartRestriction.G.FD.herm G (u - v) w =
      ReciprocityTheory.ChartRestriction.G.FD.herm G u w - ReciprocityTheory.ChartRestriction.G.FD.herm G v w := by
    intro u v w
    unfold ReciprocityTheory.ChartRestriction.G.FD.herm
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Pi.sub_apply]
    ring
  have hadd2 : ∀ (u v w : Fin r → E), ReciprocityTheory.ChartRestriction.G.FD.herm G u (v - w) =
      ReciprocityTheory.ChartRestriction.G.FD.herm G u v - ReciprocityTheory.ChartRestriction.G.FD.herm G u w := by
    intro u v w
    unfold ReciprocityTheory.ChartRestriction.G.FD.herm
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hcc : ReciprocityTheory.ChartRestriction.G.FD.cc ((v - w) b) =
        ReciprocityTheory.ChartRestriction.G.FD.cc (v b) - ReciprocityTheory.ChartRestriction.G.FD.cc (w b) := by
      unfold ReciprocityTheory.ChartRestriction.G.FD.cc
      rw [Pi.sub_apply, map_sub]
    rw [hcc]
    ring
  have hinv : ∀ w : Fin r → E, (β : Matrix (Fin r) (Fin r) E) *ᵥ
      (((β⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ w) = w := by
    intro w
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hstep : ∀ (v w : Fin r → E), ReciprocityTheory.ChartRestriction.G.FD.herm G
      (((β : Matrix (Fin r) (Fin r) E) - 1) *ᵥ v) w =
      ReciprocityTheory.ChartRestriction.G.FD.herm G v
        ((((β⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) - 1) *ᵥ w) := by
    intro v w
    have h1 := hU v (((β⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ w)
    rw [hinv] at h1
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, hadd1, hadd2, h1]
  induction k generalizing y with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_mulVec]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, hstep, ih, Matrix.mulVec_mulVec, ← pow_succ]
