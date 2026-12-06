-- Prove2me | solution 1 for GlobalTheory.SymBridge.TopAgree.bottom_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:41.290352+00:00
-- url     : https://prove2.me/submissions/d13b3033-f939-46b9-a07a-3c3e745165d5

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_82.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZPosIxSuccInl
import Definitions.hex_f9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedFormStatement
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_23.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainPatternIteratedStatement
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIntegralGLIffIsUnitDetAtPrimeStatement
import Definitions.hex_80.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymChainPatternIffPlaceConditionsStatement
import Definitions.hex_b5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelCharacterAtRationalPointStatement
import Definitions.hex_f3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastStepTestFunctionsAgreeRationalPoints
import Theorems.hex_1d.hex_40.Thm_GlobalTheory_SymBridge_TopAgree_zEquiv_val
import Theorems.hex_6c.hex_ca.Thm_GlobalTheory_SymBridge_TopAgree_zPos_ixSucc_inr
import Theorems.hex_3f.hex_80.Thm_GlobalTheory_SymBridge_TopAgree_zPos_lt
import Theorems.hex_92.hex_e0.Thm_GlobalTheory_T_residues_of_completionAtPrimeWithUniformizer
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.TopAgree
variable {E K k : Type} [Field E] [NumberField E] [StarRing E] [Field K] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ} (hC : IsCompl P q ι ϖ)
    (hU : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) (κ l τ j : ℕ) (M : ℕ → ℕ → E) :
    MaxM ((Matrix.of fun a b => ι (M (zPos a) (zPos b)) :
        Matrix (Ix (Fin κ ⊕ Fin l) (Fin τ) (j + 1)) (Ix (Fin κ ⊕ Fin l) (Fin τ) j) k).submatrix
          (ixSucc (Fin κ ⊕ Fin l) (Fin τ) j) id).toRows₂ ↔
      ∀ p p', κ + l + j * τ ≤ p → p < κ + l + (j + 1) * τ → p' < κ + l + j * τ → IntAt P (M p p' / (q : E)) := by
  have res := GlobalTheory.T.residues_of_completionAtPrimeWithUniformizer E k P q ι ϖ hC hU
  constructor
  · intro h p p' hp hp' hp''
    have := h ⟨p - (κ + l + j * τ), by rw [Nat.add_mul] at hp'; omega⟩ ((zEquiv κ l τ j).symm ⟨p', hp''⟩)
    simp only [Matrix.toRows₂, Matrix.submatrix_apply, id, Matrix.of_apply, zPos_ixSucc_inr] at this
    rw [← zEquiv_val, Equiv.apply_symm_apply] at this
    rw [← (res.1 _)]
    convert this using 4
    omega
  · intro h u b
    simp only [Matrix.toRows₂, Matrix.submatrix_apply, id, Matrix.of_apply, zPos_ixSucc_inr]
    rw [res.1]
    exact h _ _ (by omega) (by rw [Nat.add_mul]; omega) (zPos_lt b)
