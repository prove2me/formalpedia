-- Prove2me | solution 1 for GlobalTheory.SymBridge.PhiAgreeProof.exists_KO_of_det
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:15:04.551281+00:00
-- url     : https://prove2.me/submissions/de1c988e-909c-4a65-8a0a-52ee89f73fb8

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_a2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionChainLatticeEntriesAgreeStatement
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_23.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainPatternIteratedStatement
import Definitions.hex_f9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedFormStatement
import Definitions.hex_c2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedLevelPatternToFramePlacesStatement
import Definitions.hex_8a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedLevelPatternOfFramePlacesStatement
import Definitions.hex_9a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelCharacterByResidueCharacterStatement
import Definitions.hex_84.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelTestFunctionsAgreeRationalPoints
import Theorems.hex_cc.hex_71.Thm_GlobalTheory_StepData_exists_mem_KO_of_mul
import Theorems.hex_e7.hex_94.Thm_GlobalTheory_StepData_maxM_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.PhiAgreeProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n k} (hA : IntM A)
    (hd : valuation k A.det = 1) : ∃ g ∈ KO k n, g.val = A := by
  have h0 : A.det ≠ 0 := by intro h; rw [h, map_zero] at hd; exact zero_ne_one hd
  refine exists_mem_KO_of_mul hA (A' := A⁻¹) ?_ (by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h0), sub_self]; exact maxM_zero)
  let A₀ : Matrix n n 𝒪[k] := fun i j => ⟨A i j, hA i j⟩
  have hA₀ : (algebraMap 𝒪[k] k).mapMatrix A₀ = A := by ext i j; rfl
  intro i j
  rw [Matrix.inv_def, ← hA₀, ← RingHom.map_adjugate, Matrix.smul_apply, smul_eq_mul]
  refine mul_mem ?_ (by simp [RingHom.mapMatrix_apply]; exact (A₀.adjugate i j).2)
  rw [Ring.inverse_eq_inv', Valuation.mem_integer_iff, map_inv₀, hA₀, hd, inv_one]
