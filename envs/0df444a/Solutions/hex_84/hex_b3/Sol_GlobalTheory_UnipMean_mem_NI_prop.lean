-- Prove2me | solution 1 for GlobalTheory.UnipMean.mem_NI_prop
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:26:19.711672+00:00
-- url     : https://prove2.me/submissions/c0f5d2ae-b35b-4e10-b72b-55ebff14279a

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_40.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalMeanEqVolumeMulRationalMean
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_MixModel_mt_inv_mul
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_94.hex_5c.Thm_GlobalTheory_UnipMean_mul_sub_one_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7}
set_option maxHeartbeats 2000000
theorem solution (V : HSp D) {r k : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E)
    (B : Matrix (Fin V.rank) (Fin k) D.host.E) (hB : adj D C * V.gram * B = 0) {g : GA D V} (hg : g ∈ NI V C) :
    (mt V g - 1) ⬝ C.map (incA D) = 0 ∧
      ∃ Y : Matrix (Fin r) (Fin k) (AE D), (mt V g - 1) ⬝ B.map (incA D) = C.map (incA D) ⬝ Y := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h1, -, h3⟩ := hx
    refine ⟨h1, ?_⟩
    have hcol : ∀ j, (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram).mulVec (fun i => B i j) = 0 := by
      intro j
      funext i
      have := congrFun (congrFun hB i) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, adj] using this
    choose a ha using fun j => h3 (fun i => B i j) (hcol j)
    refine ⟨Matrix.of fun i j => a j i, ?_⟩
    funext i j
    have := congrFun (ha j) i
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply] at this ⊢
    exact this
  | one =>
    refine ⟨by simp [GlobalTheory.MixModel.mt_one], 0, by simp [GlobalTheory.MixModel.mt_one]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, Yx, hx2⟩ := hx
    obtain ⟨hy1, Yy, hy2⟩ := hy
    have e : mt V (x * y) - 1 = (mt V x - 1) * (mt V y - 1) + (mt V x - 1) + (mt V y - 1) := by
      rw [GlobalTheory.MixModel.mt_mul]; exact mul_sub_one_eq _ _
    refine ⟨?_, Yx + Yy, ?_⟩
    · rw [e, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, hy1, hx1, Matrix.mul_zero, add_zero, add_zero]
    · rw [e, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, hy2, hx2, ← Matrix.mul_assoc, hx1, Matrix.zero_mul,
        zero_add, Matrix.mul_add]
  | inv x _ hx =>
    obtain ⟨hx1, Y, hx2⟩ := hx
    have hinv : ∀ {q : ℕ} (Z : Matrix (Fin V.rank) (Fin q) (AE D)), mt V x⁻¹ ⬝ (mt V x ⬝ Z) = Z := fun Z => by
      rw [← Matrix.mul_assoc, GlobalTheory.MixModel.mt_inv_mul, Matrix.one_mul]
    have hc : mt V x ⬝ (C.map (incA D) : Matrix (Fin V.rank) (Fin r) (AE D)) = C.map (incA D) := by
      have h := hx1
      rw [Matrix.sub_mul] at h
      rw [Matrix.one_mul] at h
      exact sub_eq_zero.1 h
    have hb : mt V x ⬝ (B.map (incA D) : Matrix (Fin V.rank) (Fin k) (AE D)) = B.map (incA D) + (C.map (incA D) : Matrix (Fin V.rank) (Fin r) (AE D)) ⬝ Y := by
      have h := hx2
      rw [Matrix.sub_mul] at h
      rw [Matrix.one_mul] at h
      exact sub_eq_iff_eq_add'.1 h
    have h2 : mt V x⁻¹ ⬝ (C.map (incA D) : Matrix (Fin V.rank) (Fin r) (AE D)) = C.map (incA D) := by
      conv_lhs => rw [← hc]
      exact hinv _
    refine ⟨by rw [Matrix.sub_mul, Matrix.one_mul, h2, sub_self], -Y, ?_⟩
    have h3 := hinv (B.map (incA D))
    rw [hb, Matrix.mul_add, ← Matrix.mul_assoc, h2] at h3
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_neg]
    rw [← eq_sub_iff_add_eq] at h3
    rw [h3]
    abel
