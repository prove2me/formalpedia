-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwFinM.mulVec_mem_latO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T00:03:39.970694+00:00
-- url     : https://prove2.me/submissions/a5b8c78b-fb9c-4595-9757-77695819b31c

import Definitions.hex_04.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SchrodingerMatching_PsiPlaces
import Definitions.hex_f3.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityLevelFormula
import Definitions.hex_1a.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueRingStructure
import Definitions.hex_07.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedFiniteIntegralStatement
import Definitions.hex_ac.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_IntAtEventually
import Theorems.hex_87.hex_4a.Thm_GlobalTheory_CompanionTheory_SwFinM_mem_ringOf
import Theorems.hex_a0.hex_25.Thm_GlobalTheory_CompanionTheory_SiegLoc_NuIndex_mem_latO_iff
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory NumberField IsDedekindDomain
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwFinM
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d : ℕ} {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.CompanionTheory.SwFinM
theorem _root_.solution {σ : E →ₐ[F] E} (h : PositivityTheory.SiegelWeilFormula.Gunr.IntAt v (PositivityTheory.SiegelWeilFormula.Gunr.basisSet σ bs)) {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) (hX : ∀ i j, X i j ∈ PositivityTheory.SiegelWeilFormula.Gunr.Rv bs v)
    (y : Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E) (hy : y ∈ PositivityTheory.PfSWUS.Loc.latO bs v) :
    X *ᵥ y ∈ PositivityTheory.PfSWUS.Loc.latO bs v := by
  have hy' : ∀ j, y j ∈ PositivityTheory.SiegelWeilFormula.Gunr.Rv bs v := (GlobalTheory.CompanionTheory.SiegLoc.NuIndex.mem_latO_iff bs v y).1 hy
  refine (GlobalTheory.CompanionTheory.SiegLoc.NuIndex.mem_latO_iff bs v _).2 fun i => ?_
  have e : (X *ᵥ y) i = ∑ j, X i j * y j := rfl
  rw [e]
  have hs : (∑ j, X i j * y j) ∈ GlobalTheory.CompanionTheory.RvRingPf.ringOf h :=
    Subring.sum_mem _ fun j _ => Subring.mul_mem _ ((mem_ringOf h _).2 (hX i j)) ((mem_ringOf h _).2 (hy' j))
  exact (mem_ringOf h _).1 hs
end GlobalTheory.CompanionTheory.SwFinM
