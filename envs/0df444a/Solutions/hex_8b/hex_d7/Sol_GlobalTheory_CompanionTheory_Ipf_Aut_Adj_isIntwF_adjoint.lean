-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ipf.Aut.Adj.isIntwF_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:01:40.410377+00:00
-- url     : https://prove2.me/submissions/56c9f16e-fc24-4993-bfeb-06968cf581b7

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesPureInnerProductsTensorProduct
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealIntertwinerContractionOnePlace
import Definitions.hex_86.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDerivStatement
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_76.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_IsFDiagIffDiagonal
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwine
import Theorems.hex_24.hex_f0.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_clause_bdd
import Theorems.hex_12.hex_c5.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_clause_eqK
import Theorems.hex_97.hex_77.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_clause_eqg
import Theorems.hex_0c.hex_81.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_clause_invK
import Theorems.hex_36.hex_b5.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_clause_invg
import Theorems.hex_83.hex_d1.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_clause_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ipf GlobalTheory.CompanionTheory.Ipf.Aut GlobalTheory.CompanionTheory.Ipf.Aut.Adj
theorem solution : ∀ (D : D7) (V W : HSp D) (S S' : D.what₂.Tau → SPar) (M : DSModel V S) (M' : DSModel W S') (Z P : Type) [AddCommGroup P] [Module ℂ P] (θ : InfFam D) (ω : GA D V × GA D W →* Module.End ℂ (Z → ℂ)) (ω' : GA D W × GA D V →* Module.End ℂ (Z → ℂ)) (pt : P → Z → ℂ) (It : P →ₗ[ℂ] SmT M →ₗ[ℂ] SmT M') (Tp : P → SmT M' →ₗ[ℂ] SmT M), (∀ g h, ω' (h, g) = ω (g, h)) → GlobalTheory.Grid.IsIntw θ M' M ω' pt It → (∀ (p : P) (v : M.Vec) (w : M'.Vec), ellT M' (fun τ => w τ) (inclT M' (It p (PiTensorProduct.tprod ℂ v))) = starRingEnd ℂ (ellT M (fun τ => v τ) (inclT M (Tp p (PiTensorProduct.tprod ℂ w))))) → IsIntwF θ M M' ω pt Tp := by
  classical
  intro D V W S S' M M' Z P _ _ θ ω ω' pt It Tp hω hI hadj
  have hA : AdjRel It Tp := fun p u w => by rw [hadj, Complex.conj_conj]
  exact ⟨clause_ne hI hA, clause_bdd hI hA, fun τ g hg φ φ' hp y => clause_eqK hω hI hA τ g hg φ φ' hp y,
    fun τ Y hY φ φ' hd y => clause_eqg hω hI hA τ Y hY φ φ' hd y,
    fun τ h hh φ φ' v v' hp hv => clause_invK hω hI hA τ h hh φ φ' v v' hp hv,
    fun τ Y hY φ φ' v v' hd hv => clause_invg hω hI hA τ Y hY φ φ' v v' hd hv⟩
