-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.partFT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:41:12.691903+00:00
-- url     : https://prove2.me/submissions/6b61fe76-5802-44a8-a9a4-abc2cb228564

import Definitions.hex_0b.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTE
import Definitions.hex_22.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFT
import Theorems.hex_57.hex_57.Thm_PositivityTheory_Rg_Rsw_L_LPartFT_clause1
import Theorems.hex_6f.hex_c2.Thm_PositivityTheory_Rg_Rsw_L_LPartFT_clause2
import Theorems.hex_2f.hex_cf.Thm_PositivityTheory_Rg_Rsw_L_LPartFT_clause3
import Theorems.hex_db.hex_73.Thm_GlobalTheory_CompanionTheory_RatPtsUnn_clause1
import Theorems.hex_81.hex_ac.Thm_GlobalTheory_CompanionTheory_RatPtsUnn_clause2
import Theorems.hex_86.hex_3a.Thm_GlobalTheory_CompanionTheory_RatPtsUnn_clause3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
namespace PositivityTheory.Rg.Rsw.L
theorem _root_.solution : PartFT := by
  intro D n r t hn M V ψ hψ χ hχ hη θ hθ μ hμ ω hω μr μt hμr hμt Φ
  have hS : LPartFT.SetW D n V ψ χ θ μ ω := ⟨hψ, hχ, hθ, hμ, hω⟩
  exact ⟨LPartFT.clause1 hS hn M μr hμr Φ, LPartFT.clause2 hθ hn Φ,
    fun w hw x v₀ => LPartFT.clause3 hS hn M μt hμt Φ w hw x v₀⟩
end PositivityTheory.Rg.Rsw.L
