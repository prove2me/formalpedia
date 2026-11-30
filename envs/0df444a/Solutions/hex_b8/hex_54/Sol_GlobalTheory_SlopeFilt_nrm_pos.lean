-- Prove2me | solution 1 for GlobalTheory.SlopeFilt.nrm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:20:06.336064+00:00
-- url     : https://prove2.me/submissions/aa92fe96-807e-4138-bacd-28e409aa8248

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanIntersectionSubspaceStatement
import Definitions.hex_bc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankInfKerAddOneOfNeZeroStatement
import Definitions.hex_61.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLemmaSmallVectorStatement
import Definitions.hex_7f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLineLatticeEqLogIndexStatement
import Definitions.hex_52.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIndexSubLogNormEqStatement
import Definitions.hex_53.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeNormMulPowIdealStatement
import Definitions.hex_3c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequality
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_LamCM_Dx_lastL_apply
import Theorems.hex_50.hex_f2.Thm_Formalism_L2_LamCM_Dx_snocL_castSucc
import Theorems.hex_a3.hex_06.Thm_Formalism_L2_LamCM_Dx_snocL_last
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.LamCM.Dx.lastL_apply
attribute [local simp] Formalism.L2.LamCM.Dx.snocL_castSucc
attribute [local simp] Formalism.L2.LamCM.Dx.snocL_last
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SlopeFilt
namespace GlobalTheory.SlopeFilt
theorem _root_.solution {K : Type} [Field K] {m : ℕ} (h : HermFam K (Fin m → K)) (σ : K →+* ℂ) {x : Fin m → K}
    (hx : x ≠ 0) : 0 < h.nrm σ x := by
  have hpd := h.posDef σ 1 ![x] (linearIndependent_unique_iff.2 (by simpa using hx))
  have h0 := hpd.diag_pos (i := 0)
  simp only [Matrix.diag_apply, Matrix.of_apply, Matrix.cons_val_fin_one] at h0
  unfold HermFam.nrm
  exact Real.sqrt_pos.2 (by simpa using (Complex.lt_def.1 h0).1)
end GlobalTheory.SlopeFilt
