-- Prove2me | solution 1 for GlobalTheory.T.hasCuspidalFactorAtBlock_leviPiTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:00:11.35062+00:00
-- url     : https://prove2.me/submissions/0634a02d-e82a-4618-82cf-d09b908b6594

import Mathlib
import Definitions.hex_74.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspidalFactorAtBlockLeviPiTensor
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_ef.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTensorBlockExt
import Definitions.hex_1b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspidalFactorAtBlockLeviPiTensorStatement
import Theorems.hex_31.hex_3b.Thm_GlobalTheory_HcIrr_Factor_factor_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.DIV GlobalTheory.HcIrr
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (r s : ℕ) (b : Fin r → Fin s) (lam : ∀ c : Fin s, FDRep ℂ (GL {i // b i = c} K)), (∀ c, Simple (lam c)) → ∀ (c : Fin s) (d : ℕ) (h : Fintype.card (GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors.Block (natBlocks b) (c : ℕ)) = d) (W : Type) [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GL (Fin d) K) W), GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors.HasFactor (natBlocks b) (leviTensor b lam) (c : ℕ) h ρ → ∃ (e : {i // b i = c} ≃ Fin d) (L : W ≃ₗ[ℂ] (lam c : Type)), ∀ g v, L (ρ g v) = (lam c).ρ ((glEquiv K e).symm g) (L v) := by
  first | exact @GlobalTheory.HcIrr.Factor.factor_iso | exact GlobalTheory.HcIrr.Factor.factor_iso | (intros; apply GlobalTheory.HcIrr.Factor.factor_iso <;> assumption)
end _root_.GlobalTheory.T
