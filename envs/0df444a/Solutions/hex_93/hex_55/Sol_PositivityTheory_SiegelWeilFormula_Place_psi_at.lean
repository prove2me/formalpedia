-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Place.psi_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:07:39.380065+00:00
-- url     : https://prove2.me/submissions/49c5d4ed-1060-4a5d-9090-0db2bfab4791

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_ca.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactOfUnits
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Theorems.hex_90.hex_dc.Thm_PositivityTheory_SiegelWeilFormula_Place_at_of_finOne
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f4.hex_f3.Thm_GlobalTheory_ThK_Dbl_Dense_trace_evI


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
namespace PositivityTheory.SiegelWeilFormula.Place
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (hF : IsTotallyReal F) (w : InfinitePlace F) (a : AF F)
    (hf : finOne F * a = 0) (hw : ∀ u, u ≠ w → InfinitePlace.Completion.extensionEmbedding u (a.1 u) = 0) :
    ψ a = Complex.exp (-(2 * Real.pi * Complex.I) * ((InfinitePlace.Completion.extensionEmbedding w (a.1 w)).re : ℂ)) := by
  rw [hψ.2.2 a (at_of_finOne hf), Dense.trace_evI hF, Finset.sum_eq_single w (fun u _ hu => by rw [hw u hu, Complex.zero_re])
    (fun hw' => absurd (Finset.mem_univ w) hw')]
end PositivityTheory.SiegelWeilFormula.Place
