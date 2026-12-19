-- Prove2me | solution 1 for CVQKD.Security.publicJoint_transcript_mismatch
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:57.370772+00:00
-- url     : https://prove2.me/submissions/7ba2c536-494f-4b72-87fa-b13f4d6eaf0b

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_3a.hex_04.Thm_CVQKD_Security_assembly_smul
import Theorems.hex_7d.hex_83.Thm_CVQKD_Security_publicMismatchMass_eq_blocks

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

private theorem assembly_sum (ρ : Z → C → HermitianTC E) :
    diagonalAssembly (fun c => ∑ z, ρ z c) = ∑ z, diagonalAssembly (ρ z) := by
  have he : (fun c => ∑ z, ρ z c) = ∑ z, ρ z := by
    funext c
    simp only [Finset.sum_apply]
  rw [he]
  simpa only [diagonalAssemblyCLM_apply] using
    (map_sum (diagonalAssemblyCLM (J := C) (E := E)) ρ Finset.univ)

omit [Fintype K] in
private theorem assembly_pushforward (h : Z → K) (ρ : Z → C → HermitianTC E) (k : K) :
    pushforward h (fun z => diagonalAssembly (ρ z)) k =
      diagonalAssembly (fun c => pushforward h (fun z => ρ z c) k) := by
  have he (z : Z) : (if h z = k then diagonalAssembly (ρ z) else 0) =
      diagonalAssembly (fun c => if h z = k then ρ z c else 0) := by
    by_cases hz : h z = k <;> simp [hz, assembly_zero]
  unfold pushforward
  simp_rw [he]
  rw [← assembly_sum]

omit [Fintype K] in
private theorem assembly_pairHash (h : Z → K) (ρ : Z × Z → C → HermitianTC E) (ab : K × K) :
    pairHash h (fun zz => diagonalAssembly (ρ zz)) ab =
      diagonalAssembly (fun c => pairHash h (fun zz => ρ zz c) ab) :=
  assembly_pushforward _ ρ ab

omit [Fintype F] [Fintype K] in
private theorem publicJointBlocks_assembled (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) (fab : F × (K × K)) :
    publicJointBlocks p h (fun zz => diagonalAssembly (ρ zz)) fab =
      diagonalAssembly (fun c => publicJointBlocks p h (fun zz => ρ zz c) fab) := by
  unfold publicJointBlocks
  rw [assembly_pairHash, ← assembly_smul]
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

theorem solution (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) :
    (∑ jc : (F × (K × K)) × C, if jc.1.2.1 = jc.1.2.2 then 0 else
      realTrace (publicJointBlocks p h (fun zz => ρ zz jc.2) jc.1)) =
      publicMismatchMass p h (fun zz => diagonalAssembly (ρ zz)) := by
  rw [publicMismatchMass_eq_blocks]
  simp only [Fintype.sum_prod_type, publicJointBlocks_assembled, diagonalAssembly_trace]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hab : a = b <;> simp [hab]
