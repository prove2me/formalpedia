-- Prove2me | solution 1 for PositivityTheory.PfSWUS.siegel_weil_schrodinger_of_generation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:12:17.759344+00:00
-- url     : https://prove2.me/submissions/4ef622eb-97ee-449e-9d57-8ba5c602b634

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_SiegelWeilSchrodingerOfLocal
import Definitions.hex_1e.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Top7
import Definitions.hex_9c.hex_e7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_SiegelWeilSchrodingerOfGeneration
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_d1.hex_6b.Thm_P2M_GlobalTheory_FourthRootStd_h__b075c7be4d2f
import Theorems.hex_97.hex_bd.Thm_PositivityTheory_PfSWUS_coefND_of
import Theorems.hex_cf.hex_7c.Thm_PositivityTheory_Rg_Sw_Glob_top7
import Theorems.hex_5d.hex_30.Thm_PositivityTheory_Rg_Sw_Glob_wtc
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.PfSWUS
open PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.PfSWUS
theorem _root_.solution (hGA : GenA) (hId : GIdil) (hG : PositivityTheory.SiegelWeilFormula.Gen.WhitGenLt) :
    GlobalTheory.Published.SiegelWeilUnitarySchrodingerLit := by
  intro D n V a1 a2 a3 ψ hψ χ hχ hη θ hθ μ 𝓕 hμ ω hω H hH l hl s hs ν hν Φ hΦ g
  exact top7 hGA hId (coefND_of wtc hG) D n V ψ χ θ μ ω H l s ν Φ
    ⟨hψ, hχ, hη, hθ, ⟨𝓕, hμ⟩, hω, hH, hl, hs, hν, hΦ⟩ ⟨a1, a2, a3⟩ (by omega) g
end PositivityTheory.PfSWUS
