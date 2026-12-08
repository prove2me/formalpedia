-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HermPoisson.rat_of_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:19:24.326867+00:00
-- url     : https://prove2.me/submissions/acb35812-75c2-4679-8d1e-1077b93226ee

import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_d7.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralEqTsumFd
import Definitions.hex_dd.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqZeroOfFourierCoefficientsVanish
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Theorems.hex_25.hex_08.Thm_GlobalTheory_CompanionTheory_HermPoisson_halfTr_add_cA
import Theorems.hex_ea.hex_51.Thm_GlobalTheory_CompanionTheory_HermPoisson_hE_mem
import Theorems.hex_8b.hex_c9.Thm_GlobalTheory_CompanionTheory_HermPoisson_trace_hE_mul
import Theorems.hex_e1.hex_4e.Thm_GlobalTheory_CompanionTheory_HermPoisson_hE_rat
import Theorems.hex_ad.hex_5e.Thm_GlobalTheory_CompanionTheory_HermPoisson_ann_E
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HermPoisson
variable {D : D7} {r : ℕ}
namespace GlobalTheory.CompanionTheory.HermPoisson
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) (z : hermA D r)
    (h : ∀ t : ratHerm D r, chi ψ t.1.1 z = 1) : z ∈ ratHerm D r := by
  have key : ∀ i j, ∃ w : D.host.E, z.1 i j = incA D w := fun i j => by
    refine ann_E hψ _ fun e => ?_
    have h1 := h ⟨⟨hE i j (incA D e), hE_mem _ _ _⟩, AddSubgroup.mem_comap.2 (hE_rat i j e)⟩
    have h2 : chi ψ (hE i j (incA D e)) z = ψ (halfTr (Matrix.trace (HMul.hMul (hE i j (incA D e)) z.1 : Mx D r r))) := rfl
    rw [show chi ψ (hE i j (incA D e)) z = 1 from h1] at h2
    rw [trace_hE_mul i j _ z.2, halfTr_add_cA] at h2
    exact h2.symm
  choose w hw using key
  refine AddSubgroup.mem_comap.2 ⟨Matrix.of w, ?_⟩
  ext i j
  exact (hw i j).symm
end GlobalTheory.CompanionTheory.HermPoisson
