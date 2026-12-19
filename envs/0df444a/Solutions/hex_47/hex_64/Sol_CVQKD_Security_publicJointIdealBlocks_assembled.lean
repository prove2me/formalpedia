-- Prove2me | solution 1 for CVQKD.Security.publicJointIdealBlocks_assembled
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:39.246487+00:00
-- url     : https://prove2.me/submissions/dd5078f9-75f3-49e8-aad0-c02fc70e1301

import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_f7.hex_09.Thm_CVQKD_Security_publicJointIdealBlocks_actual_marginal

noncomputable section

section
/-! Exact regrouping of finite classical transcript blocks. These are norm
and operator equalities; no public message is removed or charged a factor. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

variable {J C Z K F E : Type*} [Fintype J] [Fintype C] [Fintype Z]
  [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem assembly_zero : diagonalAssembly (fun _ : C => (0 : HermitianTC E)) = 0 := by
  simp only [diagonalAssembly, map_zero, Finset.sum_const_zero]

private theorem assembly_smul (a : ℝ) (ρ : C → HermitianTC E) :
    diagonalAssembly (fun c => a • ρ c) = a • diagonalAssembly ρ := by
  simpa only [diagonalAssemblyCLM_apply, Pi.smul_def] using
    (map_smul (diagonalAssemblyCLM (J := C) (E := E)) a ρ)

private theorem assembly_sum (ρ : Z → C → HermitianTC E) :
    diagonalAssembly (fun c => ∑ z, ρ z c) = ∑ z, diagonalAssembly (ρ z) := by
  have he : (fun c => ∑ z, ρ z c) = ∑ z, ρ z := by
    funext c
    simp only [Finset.sum_apply]
  rw [he]
  simpa only [diagonalAssemblyCLM_apply] using
    (map_sum (diagonalAssemblyCLM (J := C) (E := E)) ρ Finset.univ)
end CVQKD.Security
end

/-! Exact regrouping of finite classical transcript blocks. These are norm
and operator equalities; no public message is removed or charged a factor. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {J C Z K F E : Type*} [Fintype J] [Fintype C] [Fintype Z]
  [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [Fintype F]

theorem solution (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) (fab : F × (K × K)) :
    publicJointIdealBlocks p h (fun zz => diagonalAssembly (ρ zz)) fab =
      diagonalAssembly (fun c => publicJointIdealBlocks p h (fun zz => ρ zz c) fab) := by
  rcases fab with ⟨f,a,b⟩
  simp_rw [publicJointIdealBlocks_actual_marginal]
  by_cases hab : a = b
  · simp only [hab, ite_true]
    rw [← assembly_sum, ← assembly_smul, ← assembly_smul]
  · simp [hab, assembly_zero]
