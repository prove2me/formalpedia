-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx5.form_cs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:47:10.943545+00:00
-- url     : https://prove2.me/submissions/d18513ce-1936-45b8-b0ed-4429adea2cd7

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Theorems.hex_c8.hex_b6.Thm_Formalism_FourierDecayAlt_P_TBBx5_cs_abs
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_a1.hex_85.Thm_Formalism_FourierDecayAlt_P_PBL_form_sl
import Theorems.hex_2b.hex_79.Thm_Formalism_FourierDecayAlt_P_PBL_form_sr
import Theorems.hex_7b.hex_6c.Thm_Formalism_FourierDecayAlt_P_PBL_herm_of_nonneg
import Theorems.hex_8e.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBL_nv_add
import Theorems.hex_2a.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBL_nv_smul
import Theorems.hex_a5.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBL_nv_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.TBBx5
theorem _root_.solution (p : KB.Pl P Wp Wq) (hpos : FormNonneg p) (j : ℕ) (hj : j ≤ P.r) (w : List C.Letter)
    (hw : KB.CutWord P p.l0 w) {ε : ℝ} (hε : 0 < ε)
    (x y : Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp))
    (hx : PBL.NV (p.T.bs j) ε x) (hy : PBL.NV (p.T.bs j) ε y) :
    ‖p.form j hj w x y‖ ^ 2 ≤ (p.form j hj w x x).re * (p.form j hj w y y).re := by
  let VT := Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)
  have hadd : ∀ x y : VT, PBL.NV (p.T.bs j) ε x → PBL.NV (p.T.bs j) ε y → PBL.NV (p.T.bs j) ε (x + y) :=
    fun _ _ => PBL.nv_add
  have hsmul : ∀ (c : ℂ) (x : VT), PBL.NV (p.T.bs j) ε x → PBL.NV (p.T.bs j) ε (c • x) := fun c _ => PBL.nv_smul c
  have hl : ∀ (x₁ x₂ y : VT) (c : ℂ), PBL.NV (p.T.bs j) ε x₁ → PBL.NV (p.T.bs j) ε x₂ → PBL.NV (p.T.bs j) ε y →
      p.form j hj w (x₁ + c • x₂) y = p.form j hj w x₁ y + c * p.form j hj w x₂ y :=
    fun x₁ x₂ y c h₁ h₂ h₃ => PBL.form_sl p j hj w x₁ x₂ y c h₁ h₂ h₃
  have hr : ∀ (x y₁ y₂ : VT) (c : ℂ), PBL.NV (p.T.bs j) ε x → PBL.NV (p.T.bs j) ε y₁ → PBL.NV (p.T.bs j) ε y₂ →
      p.form j hj w x (y₁ + c • y₂) = p.form j hj w x y₁ + conj c * p.form j hj w x y₂ :=
    fun x y₁ y₂ c h₁ h₂ h₃ => PBL.form_sr p j hj w x y₁ y₂ c h₁ h₂ h₃
  have hp : ∀ x : VT, PBL.NV (p.T.bs j) ε x → 0 ≤ p.form j hj w x x := fun x hx => hpos j hj w hw x ε hε hx
  refine cs_abs (PBL.NV (p.T.bs j) ε) (p.form j hj w) hadd hsmul hl hr hp x y hx hy ?_
  exact PBL.herm_of_nonneg (PBL.NV (p.T.bs j) ε) (p.form j hj w) PBL.nv_zero hadd hsmul hl hr hp x y hx hy
end Formalism.FourierDecayAlt.P.TBBx5
