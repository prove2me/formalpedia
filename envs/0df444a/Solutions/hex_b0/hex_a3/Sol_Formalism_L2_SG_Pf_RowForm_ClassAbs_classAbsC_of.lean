-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassAbs.classAbsC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:13:49.213619+00:00
-- url     : https://prove2.me/submissions/c7f73efd-c351-4406-8fd9-29187d53036c

import Mathlib
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Definitions.hex_e7.hex_a2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_Torsor
import Definitions.hex_0b.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RowsAbsX
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_9c.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassAbs
import Theorems.hex_4c.hex_17.Thm_Formalism_L2_SG_Pf_RowForm_ClassAbs_vec_norm_ge
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c1.hex_d4.Thm_Formalism_L2_SG_RowsAbsX_summable_of_fibre_bound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassAbs
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
namespace Formalism.L2.SG.Pf.RowForm.ClassAbs
theorem _root_.solution
    (hAC : Formalism.L2.SG.TermOp.AbsConvT (X.Fu u) (X.Fu u') Y.TR (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u'))
    (hA : AmpValLowerC X Y u u' vR i0 i0' νq) (hM : LiftMassC X Y u u') :
    ClassAbsC X Y u u' vR i0 i0' νq κ := by
  obtain ⟨c, hc, hA⟩ := hA
  have hv : Summable (fun s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') =>
      ‖(Y.tO u u').vec s‖) := hAC.2.1
  intro ρ
  refine Formalism.L2.SG.RowsAbsX.summable_of_fibre_bound
    (fun (t : ClassT X Y u u' κ ρ) (s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) =>
      s.toTerm = t.1)
    (fun p p' s hp hp' => Subtype.ext (hp.symm.trans hp'))
    (fun s => c⁻¹ * ‖(Y.tO u u').vec s‖) (fun s => mul_nonneg (inv_nonneg.2 hc.le) (norm_nonneg _))
    (hv.mul_left _) _ (fun _ => norm_nonneg _) ?_
  intro t
  rw [tsum_mul_left]
  set A : ℝ := ‖Formalism.L2.SG.PairVal.cTerm vR t.1‖ *
    ‖Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.RealObj.unscaledOperatorAtPointRepresentative X u u' 1 i0 i0' νq (Formalism.L2.SG.PairVal.ptOf t.1))‖ with hAdef
  have hA0 : 0 ≤ A := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hF : ‖(((Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) : ℝ) : ℂ) * Formalism.L2.SG.PairVal.cTerm vR t.1) •
      Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.RealObj.unscaledOperatorAtPointRepresentative X u u' 1 i0 i0' νq (Formalism.L2.SG.PairVal.ptOf t.1))‖ =
      Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) * A := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hAdef, mul_assoc]
  rw [hF]
  have hw0 : ∀ s : {s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // s.toTerm = t.1},
      0 ≤ Formalism.MainNotions.S.wRow D (X.Fu u') s.1.lam' := fun s => inv_nonneg.2 (Nat.cast_nonneg _)
  have hsum := hM t.1 t.2.1
  have hws : Summable (fun s : {s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') //
      s.toTerm = t.1} => Formalism.MainNotions.S.wRow D (X.Fu u') s.1.lam') := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hsum
    exact zero_ne_one hsum
  have hw1 : ∀ s : {s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // s.toTerm = t.1},
      Formalism.MainNotions.S.wRow D (X.Fu u') s.1.lam' ≤ 1 := by
    intro s
    rw [← hsum]
    exact hws.le_tsum s (fun j _ => hw0 j)
  have hvf : Summable (fun s : {s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') //
      s.toTerm = t.1} => ‖(Y.tO u u').vec s.1‖) := hv.subtype _
  have key : ∀ s : {s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // s.toTerm = t.1},
      c * (Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) * A) * Formalism.MainNotions.S.wRow D (X.Fu u') s.1.lam' ≤
        ‖(Y.tO u u').vec s.1‖ := by
    intro s
    obtain ⟨s, hs⟩ := s
    have hgen : s.toTerm.generic := hs ▸ t.2.1.1
    have hG : s.toTerm.G ≠ 0 := hs ▸ t.2.1.2
    have h1 := hA s hgen hG
    rw [hs] at h1
    have hlam : s.lam = t.1.lam := congrArg Term.lam hs
    have h2 := vec_norm_ge X Y u u' s
    have hwt : Formalism.L2.SG.TermOp.wt s =
        Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) * Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u') s.lam') := by
      unfold Formalism.L2.SG.TermOp.wt
      rw [← hlam]
      exact Real.sqrt_mul (inv_nonneg.2 (Nat.cast_nonneg _)) _
    have hsq : Formalism.MainNotions.S.wRow D (X.Fu u') s.lam' ≤ Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u') s.lam') := by
      have h0 : 0 ≤ Formalism.MainNotions.S.wRow D (X.Fu u') s.lam' := inv_nonneg.2 (Nat.cast_nonneg _)
      have h1' : Formalism.MainNotions.S.wRow D (X.Fu u') s.lam' ≤ 1 := hw1 ⟨s, hs⟩
      calc Formalism.MainNotions.S.wRow D (X.Fu u') s.lam'
          = Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u') s.lam') * Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u') s.lam') :=
            (Real.mul_self_sqrt h0).symm
        _ ≤ Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u') s.lam') * 1 :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 h1') (Real.sqrt_nonneg _)
        _ = _ := mul_one _
    rw [hwt] at h2
    have hS0 : 0 ≤ Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) := Real.sqrt_nonneg _
    have hS1 : 0 ≤ Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u') s.lam') := Real.sqrt_nonneg _
    calc c * (Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) * A) * Formalism.MainNotions.S.wRow D (X.Fu u') s.lam'
        ≤ c * (Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) * A) * Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u') s.lam') :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hc.le (mul_nonneg hS0 hA0))
      _ = Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) * Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u') s.lam') * (c * A) := by ring
      _ ≤ Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) * Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u') s.lam') *
            ‖Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.TermOp.ampN (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') s)‖ :=
          mul_le_mul_of_nonneg_left (by rw [hAdef]; exact h1) (mul_nonneg hS0 hS1)
      _ ≤ _ := h2
  have hle := Summable.tsum_le_tsum key (hws.mul_left _) hvf
  rw [tsum_mul_left, hsum, mul_one] at hle
  rw [le_inv_mul_iff₀ hc]
  exact hle
end Formalism.L2.SG.Pf.RowForm.ClassAbs
