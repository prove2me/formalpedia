-- Prove2me | solution 1 for GlobalTheory.TwBridge.Lev.pos_stdOrd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:56:59.000753+00:00
-- url     : https://prove2.me/submissions/d19b4d8e-f140-4986-afaa-f9f6466b7669

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_29.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSymmEntry
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation
import Theorems.hex_1f.hex_bc.Thm_GlobalTheory_StepData_standardOrderExtendedBasis_apply_low_block
import Theorems.hex_04.hex_c2.Thm_GlobalTheory_StepData_stdOrd_d
import Theorems.hex_66.hex_42.Thm_GlobalTheory_StepData_stdOrd_eps
import Theorems.hex_7c.hex_8e.Thm_GlobalTheory_StepData_stdOrd_f
import Theorems.hex_02.hex_b2.Thm_GlobalTheory_SymBridge_Coords_xPos_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.Lev
variable {E k : Type} [Field E] [NumberField E] [StarRing E] [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ} {κ τ j c s n : ℕ}
theorem solution (h : j + c = s + 1) (hn : n = κ + j * (τ + 1)) (x : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j) :
    (κ + j ≤ yPos xPos n (stdOrd (Fin κ) (Fin τ) j c h x) ∧ yPos xPos n (stdOrd (Fin κ) (Fin τ) j c h x) < n) ↔
      x.isRight = true := by
  obtain ⟨y, rfl⟩ := (stdOrd (Fin κ) (Fin τ) j c h).symm.surjective x
  rw [Equiv.apply_symm_apply]
  rcases y with ((i | i) | p) | i
  · rw [(Equiv.symm_apply_eq _).2 (stdOrd_eps _ _ j c h i).symm]
    have := i.2
    simp [yPos, xPos]; omega
  · rw [(Equiv.symm_apply_eq _).2 (stdOrd_f _ _ j c h i).symm]
    simp [yPos, xPos]
  · rw [(Equiv.symm_apply_eq _).2 (stdOrd_d _ _ j c h p).symm]
    have := GlobalTheory.SymBridge.Coords.xPos_lt (κ := κ) (.inr p)
    simp only [yPos, xPos, Sum.elim_inl, Sum.isRight_inr, iff_true] at this ⊢
    omega
  · rw [(Equiv.symm_apply_eq _).2 (standardOrderExtendedBasis_apply_low_block _ _ j c h i).symm]
    simp [yPos]
