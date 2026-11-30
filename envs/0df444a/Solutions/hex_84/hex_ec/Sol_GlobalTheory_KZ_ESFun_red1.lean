-- Prove2me | solution 1 for GlobalTheory.KZ.ESFun.red1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:08:20.882392+00:00
-- url     : https://prove2.me/submissions/80daa9e5-c4c1-4b67-9515-2b57eef62a83

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalPowerUnitsTowerClosureProperties
import Definitions.hex_c2.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunctionStatement
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevelStatement
import Definitions.hex_ae.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimesStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerHeckeProductInvariantPrincipalLevelStatement
import Definitions.hex_58.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerGaloisActionPreservesGammaLevelStatement
import Definitions.hex_a8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerUnitGroupStableSlashGaloisStatement
import Definitions.hex_3a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerRatioReducesToConstModValuationStatement
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelFunctionsIntermediateFieldStatement
import Definitions.hex_00.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerJInvariantTranscendentalStatement
import Definitions.hex_42.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRootOfUnityCloseOfPowReducesOneStatement
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraKummerModularUnit
import Theorems.hex_67.hex_8d.Thm_GlobalTheory_T_kroneckerRatio_reduces_to_const_mod_valuation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ESFun
namespace GlobalTheory.KZ.ESFun
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), Function.Injective ε → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (M : ℕ) (f : X.Kˣ), 0 < M → (∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (f : X.K) = f) → ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ (V : ValuationSubring Ω) (s : Ω ≃ₐ[ℚ] Ω), ((q : ℕ) : Ω) ∈ V.nonunits → (∀ x ∈ V, s x ∈ V ∧ s.symm x ∈ V ∧ V.valuation (s x - x ^ q) < 1) → ∀ σ : SL(2, ℤ), ((en σ 0 1 : ZMod M) = 0 ∧ (en σ 1 0 : ZMod M) = 0 ∧ (en σ 1 1 : ZMod M) = q) → ∀ W : ValuationSubring X.K, (∀ a : Ω, algebraMap Ω X.K a ∈ W ↔ a ∈ V) → (∀ g : X.K, (∀ r, (X.exp g).coeff r ∈ V) → (∀ r, r ≠ 0 → (X.exp g).coeff r ∈ V.nonunits) → W.valuation (g - algebraMap Ω X.K ((X.exp g).coeff 0)) < 1) → ∃ κ : Ω, κ ≠ 0 ∧ W.valuation (algebraMap Ω X.K κ * ((∏ j ∈ Finset.range q, X.sl (toGQ !![1, (j * M : ℤ); 0, (q : ℤ)]) (f : X.K)) * X.sl (toGQ ((σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1])) (f : X.K)) / (X.gal s (f : X.K) * (X.gal s.symm (X.sl (ofSL σ) (f : X.K))) ^ q) - 1) < 1 := GlobalTheory.T.kroneckerRatio_reduces_to_const_mod_valuation
end GlobalTheory.KZ.ESFun
