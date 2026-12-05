-- Prove2me | solution 1 for GlobalTheory.UAut.DopComp.foldr_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:24:42.374365+00:00
-- url     : https://prove2.me/submissions/c0a39f67-73f0-4662-acf7-9dd3d9d97720

import Mathlib
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_ae.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DopEqSum
import Theorems.hex_cd.hex_92.Thm_GlobalTheory_UAut_DopComp_isSm_sum
import Theorems.hex_6e.hex_ba.Thm_GlobalTheory_UAut_foldr_add
import Theorems.hex_39.hex_70.Thm_GlobalTheory_UAut_foldr_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.DopComp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem solution {l : List (ℝ → GAd σ J)} (hl : ∀ γ ∈ l, IsRealLine σ J γ) {ι : Type} (s : Finset ι)
    (φ : ι → GAd σ J → ℂ) (h : ∀ i ∈ s, IsSm σ J (φ i)) :
    l.foldr lineDer (∑ i ∈ s, φ i) = ∑ i ∈ s, l.foldr lineDer (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := foldr_smul l (0 : ℂ) (0 : GAd σ J → ℂ)
    simpa using this
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, IsSm σ J (φ i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      foldr_add hl (h a (Finset.mem_insert_self _ _)) (isSm_sum s φ hs), ih hs]
