-- Prove2me | solution 1 for GlobalTheory.MomOne.Translates.product_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:43.607366+00:00
-- url     : https://prove2.me/submissions/ca003218-04c1-4b68-b44b-87a9bfdc2728

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_ae.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IteratedFDerivCombMem
import Definitions.hex_27.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MeasureOfProducts
import Definitions.hex_5e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormSumProdLeOfCoord
import Definitions.hex_f2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DifferentiableU1
import Definitions.hex_67.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLawsStatement
import Definitions.hex_85.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeHeisenbergRelationsOneVariableStatement
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrimeStatement
import Definitions.hex_fb.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaVectorsSetupExistsEqSmulStatement
import Definitions.hex_05.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeisenbergOperatorsOrthogonalFrameCoordsStatement
import Definitions.hex_aa.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsOrthogonalFrameNormsCoprimeOfUnimodularStatement
import Definitions.hex_cb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmThetaOperatorInvariantOfLiftCongrOneStatement
import Definitions.hex_4e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPadicIntFrameChangeEtaleBasisStatement
import Definitions.hex_fc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmThetaEqSumProdTranslatesStatement
import Definitions.hex_8a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorsionLiftPairingInOrthogonalFrameStatement
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeTranslationOperatorEqPhaseMulNegComp
import Theorems.hex_01.hex_f7.Thm_GlobalTheory_MomOne_Translates_rho_mem
import Theorems.hex_a1.hex_e1.Thm_GlobalTheory_MomOne_Translates_comb_translate
import Theorems.hex_8f.hex_c6.Thm_GlobalTheory_AlgJetComb_iteratedFDeriv_comb_mem
import Theorems.hex_36.hex_d0.Thm_GlobalTheory_AlgJetComb_pow_mem
import Theorems.hex_80.hex_3a.Thm_GlobalTheory_MomOne_jets_algebraic
import Theorems.hex_65.hex_0c.Thm_GlobalTheory_T_cmLattice_heisenberg_relations_one_variable
import Theorems.hex_06.hex_c6.Thm_GlobalTheory_T_imagQuadraticMaximalOrder_arithmetic_at_split_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Translates
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.Translates
theorem _root_.solution (d : ℕ) (ι : ℂ ≃+* ℂ_[q]) (δ : ℂ) (θ : ℂ → ℂ) (hp : d.Prime) (h7 : d % 16 = 7)
    (hS : Split d q) (hθ : IsTh d θ) (hδ : δ ≠ 0)
    (hL : ∀ ι' : ℂ ≃+* ℂ_[q], ∃ Ω' : ℂ_[q], ‖Ω'‖ = 1 ∧ ThetaLaws ι' d (Ω' / ι' δ) θ) {g m : ℕ} (a : Fin g → ℕ)
    (c : Fin m → ℂ) (hc : ∀ j, c j ∈ algebraicClosure ℚ ℂ) (t : Fin m → Fin g → ℂ) (ht : ∀ j i, PrimeTo d q (t j i))
    (τ : Fin g → ℂ) (hτ : ∀ i, PrimeTo d q (τ i)) (n s : ℕ) (y : Fin g → ℂ) (hs : Nat.Coprime s q)
    (hst : ∀ j i, InOK d ((s : ℂ) * (τ i + t j i))) (hy : ∀ i, Good ι d n s (y i)) (k : ℕ)
    (ys : Fin k → Fin g → ℂ) (hys : ∀ l i, ys l i ∈ algebraicClosure ℚ ℂ) :
    iteratedFDeriv ℂ k (fun z : Fin g → ℂ =>
      ∑ j, c j * ∏ i, W1 d (y i) (U1 d (τ i) (U1 d (t j i) θ)) (z i) ^ a i) 0 (fun l => δ⁻¹ • ys l)
      ∈ algebraicClosure ℚ ℂ := by
  have hd := hp.pos
  have H := (GlobalTheory.T.cmLattice_heisenberg_relations_one_variable d hd).2.2.1
  rw [comb_translate hd]
  refine GlobalTheory.AlgJetComb.iteratedFDeriv_comb_mem g m k δ a _ (fun j i => W1 d (y i) (U1 d (τ i + t j i) θ)) ys
    (fun j i => (H _ _ (H _ _ hθ.1).1).2)
    (fun j i k' => jets_algebraic d q δ θ hp h7 hS hθ hδ hL ι _ _ n s k' hs (hst j i) (hy i)) (fun j => ?_) hys
  refine mul_mem (hc j) (prod_mem fun i _ => pow_mem ?_ _)
  exact rho_mem (GlobalTheory.T.imagQuadraticMaximalOrder_arithmetic_at_split_prime d q ι hp h7 hS).2.2.2.2.2.1 (hτ i) (ht j i)
end GlobalTheory.MomOne.Translates
