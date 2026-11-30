-- Prove2me | solution 1 for GlobalTheory.ProdThetaConj.adp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:47:47.510631+00:00
-- url     : https://prove2.me/submissions/ae9349c3-4bd8-4bbd-b5c9-884f222af7ea

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_b3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilPairingGaloisEquivariantCmTorsionStatement
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLatticeStatement
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTaylorThetaTranslateStatement
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmQuadraticPhaseEquivariantEmbeddingsStatement
import Definitions.hex_7d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTorsionTranslatesOddThetaProduct
import Theorems.hex_ae.hex_15.Thm_GlobalTheory_T_galStar_complexMultiplication_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ProdThetaConj
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {s : ℂ →+* ℂ}
namespace GlobalTheory.ProdThetaConj
theorem _root_.solution (hc : Crv D cc δ) (hK : FixK D ⊤ (topHom s)) {n m : ℕ} (hn : 0 < n) {x x' : ℂ}
    (hx : Adp1 ⊤ (topHom s) (lamOf D cc δ) n x x') (hm : (m : ℂ) * x ∈ lamOf D cc δ) :
    (m : ℂ) * x' ∈ lamConj ⊤ (topHom s) (lamOf D cc δ) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := (GlobalTheory.T.galStar_complexMultiplication_points D cc δ hc ⊤ _ hK trivial trivial).2.2.2.2.2.1 (m * n) _ _ hx
  have e : ∀ y : ℂ, ((m * n : ℕ) : ℂ) * (y / n) = m * y := fun y => by
    push_cast; field_simp
  rw [e, e] at h
  exact h.1 hm
end GlobalTheory.ProdThetaConj
