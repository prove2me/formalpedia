-- Prove2me | solution 1 for GlobalTheory.RealZetaSmoothHi.exists_smooth_highestUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T12:18:56.500292+00:00
-- url     : https://prove2.me/submissions/462b6a00-3dee-4210-97cd-4b50af8f104f

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_85.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealMatrixCoeffFockVectorsLeDoublingHeightPowStatement
import Definitions.hex_f6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaInnerFockProductEqProdRealPlacesStatement
import Definitions.hex_9d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralRealUnitaryHaarEqProdUpqHaarStatement
import Definitions.hex_56.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightAtRealPlaceContinuousPosLeOneStatement
import Definitions.hex_23.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStepWeilDatumNonzeroFockVacuumStatement
import Definitions.hex_72.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSmoothKFiniteUnitHighestWeightVector
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_94.hex_09.Thm_GlobalTheory_FockEmbExp_smul_mem
import Theorems.hex_3a.hex_92.Thm_GlobalTheory_Published_AnalyticOnUJ_smoothVec
import Theorems.hex_c5.hex_f7.Thm_GlobalTheory_Published_HarishChandraModules_smoothVec
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RealZetaSmoothHi
namespace GlobalTheory.RealZetaSmoothHi
theorem _root_.solution : GlobalTheory.Published.HarishChandraModules → ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (τ : D.what₂.Tau), ∃ w : M.H τ, w ∈ M.sm τ ∧ w ∈ GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.kfin M τ ∧ IsHighestUnit (M.ε τ) (M.lam τ) (M.σ τ) w := by
  intro h D V S M τ
  obtain ⟨hC, hN, hU, hI, -, ⟨K, hK⟩, -⟩ := M.ds τ
  haveI := hC
  obtain ⟨v, hv, hv0, hw⟩ := hK.2.2.2.1
  have hwS : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ K := K.smul_mem _ hv
  have hKf : IsKFin (M.ε τ) (M.σ τ) (((‖v‖⁻¹ : ℝ) : ℂ) • v) := ⟨K, hK.1, hwS, hK.2.1⟩
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_, ?_, ?_, ?_⟩
  · refine Submodule.subset_span ?_
    exact h.smoothVec hU hI hKf (M.fr_unit τ) (M.fr_gram τ)
  · exact Submodule.subset_span hKf
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)
  · exact (le_sSup hK : K ≤ lowKSub (M.ε τ) (M.lam τ) (M.σ τ)) hwS
  · intro θ hθ
    rw [map_smul, hw θ hθ, smul_comm]
end GlobalTheory.RealZetaSmoothHi
