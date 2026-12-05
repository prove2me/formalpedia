-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Place.psi_trace_at
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:32:14.753181+00:00
-- url     : https://prove2.me/submissions/5a441356-1c78-4310-b153-66557234da18

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_ca.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactOfUnits
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_ThK_Dbl_Dense_ext_trace
import Theorems.hex_f7.hex_1a.Thm_GlobalTheory_ThK_Dbl_Dense_piInf_cA
import Theorems.hex_93.hex_55.Thm_PositivityTheory_SiegelWeilFormula_Place_psi_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Place
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w)
    (w : InfinitePlace F) (z : AE F E) (hf : finOne F • z = 0) (hw : ∀ u, u ≠ w → piInf (τ u) z = 0) :
    ψ (Algebra.trace (AF F) (AE F E) z) =
      Complex.exp (-(2 * Real.pi * Complex.I) * ((2 * (piInf (τ w) z).re : ℝ) : ℂ)) := by
  have e : ∀ u, InfinitePlace.Completion.extensionEmbedding u ((Algebra.trace (AF F) (AE F E) z).1 u) =
      piInf (τ u) z + star (piInf (τ u) z) := fun u => by rw [Dense.ext_trace h (τ u), Dense.piInf_cA h]
  have hf' : finOne F * Algebra.trace (AF F) (AE F E) z = 0 := by
    rw [← smul_eq_mul, ← LinearMap.map_smul, hf, map_zero]
  rw [psi_at hψ h.1 w _ hf' fun u hu => by rw [e u, hw u hu, star_zero, add_zero], e w]
  congr 3
  rw [Complex.add_re, Complex.star_def, Complex.conj_re, two_mul]
