-- Prove2me | solution 1 for GlobalTheory.FockDensity.fockDense
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:05:33.800666+00:00
-- url     : https://prove2.me/submissions/bc77a167-65a8-44a7-b2ef-d3b81b4073c1

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_3a.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LowVanishFockOfLowVanish
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_45.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeisenbergSmoothVectorDerivativeCalculus
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_1b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormCreationAnnihilationWordLeNumberOperatorPowStatement
import Definitions.hex_fa.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylNumberOperatorCommutationStatement
import Definitions.hex_89.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowSubCreationVacuumFockBoundStatement
import Definitions.hex_b0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroAtOneOfIteratedDerivsVanishOfGrowthStatement
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumProjectorRangeAnnihilatedStatement
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEuclideanCoordsHermitianCartanInvolutionStatement
import Definitions.hex_74.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationPreservesFockVectorsTwoFramesStatement
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_7a.hex_b1.Thm_GlobalTheory_FockDensity_coe_word
import Theorems.hex_38.hex_7c.Thm_GlobalTheory_FockDensity_dense_vec
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart
import Theorems.hex_83.hex_c0.Thm_GlobalTheory_RealWeil_coe_toB
import Theorems.hex_fa.hex_1a.Thm_GlobalTheory_RealWeil_enorm_sq_inj
import Theorems.hex_23.hex_35.Thm_GlobalTheory_RealWeil_lintegral_norm_sq_eq_toL2
import Theorems.hex_4f.hex_7e.Thm_GlobalTheory_RealWeil_lintegral_rhoB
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
noncomputable section
open GlobalTheory GlobalTheory.FockDensity
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Size GlobalTheory.ChainFr GlobalTheory.FockCompare GlobalTheory.OrientedHeis
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D}
variable (h : Chart θ σ) (hψ : IsStdChar D ψ (-1))
include h
omit h
theorem solution : ∀ D : D7, GlobalTheory.ChainFr.FockDense D := by
  intro D V W A B θ ψ hψ hθ μ 𝓕 hm f hf
  obtain ⟨σ, h⟩ := GlobalTheory.RealLineAt.exists_inverse_chart hθ
  obtain ⟨U, hU, hl⟩ := hf.level
  refine ⟨U, hU, ⟨hf, hl⟩, fun d δ hδ => ?_⟩
  obtain ⟨-, i2, i3, i4, i5, -⟩ := GlobalTheory.AdelicMatrixLattice.lattice D W V
  haveI : BorelSpace (WO V W) := ⟨rfl⟩
  haveI : IsFiniteMeasure (μ.restrict 𝓕) := ⟨by rw [Measure.restrict_apply_univ, hm.2.2]; exact ENNReal.one_lt_top⟩
  have e0 : coeL ψ V W (toB hψ f hf) = f := coe_toB hψ f hf
  have hF : toB hψ f hf ∈ (thetaLevel ψ V W U).comap (coeL ψ V W) := by
    rw [Submodule.mem_comap, e0]
    exact ⟨hf, hl⟩
  obtain ⟨g, h1, h2, h3⟩ := dense_vec h hψ A B hU (toL2 _ _ (μ.restrict 𝓕))
    (fun v G => by
      rw [← enorm_sq_inj, ← lintegral_norm_sq_eq_toL2, ← lintegral_norm_sq_eq_toL2]
      exact lintegral_rhoB hψ μ 𝓕 hm.1 hm.2.1 _ G)
    (fun a : D.what₂.Tau × Fin W.rank × Fin V.rank × Bool =>
      atPl a.1 (Matrix.single a.2.1 a.2.2.1 (if a.2.2.2 then Complex.I else 1))) d hF hδ
  refine ⟨coeL ψ V W g, h1, h2, lt_of_eq_of_lt ?_ h3⟩
  have e1 : ∀ G : BB ψ V W, l2O μ 𝓕 (coeL ψ V W G) = ‖toL2 _ _ (μ.restrict 𝓕) G‖ₑ := fun G =>
    (eLpNorm_congr_ae (BoundedContinuousFunction.coeFn_toLp 2 (μ.restrict 𝓕) ℂ G.1)).symm.trans (Lp.enorm_def _).symm
  have e2 : f - coeL ψ V W g = coeL ψ V W (toB hψ f hf - g) := by rw [LinearMap.map_sub, e0]
  simp only [sobO, wordSum, e2, coe_word h hψ hU _ (sub_mem hF h2), e1]
