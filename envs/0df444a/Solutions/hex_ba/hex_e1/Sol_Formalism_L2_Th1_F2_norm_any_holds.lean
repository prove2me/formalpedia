-- Prove2me | solution 1 for Formalism.L2.Th1.F2.norm_any_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:10:13.280313+00:00
-- url     : https://prove2.me/submissions/8059f069-00d6-461d-8848-3a664a40eb12

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_cc.hex_11.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_DensityIntegrableFundDomain
import Theorems.hex_0f.hex_d8.Thm_Formalism_L2_Th1_F2_dens_vadd
import Theorems.hex_0f.hex_e2.Thm_Formalism_L2_Th1_F2_fd0
import Theorems.hex_06.hex_b6.Thm_Formalism_L2_Th1_F2_vol_real
import Theorems.hex_c2.hex_ce.Thm_Formalism_L2_Th1_F2_density_integrable_fundDomain
import Theorems.hex_70.hex_da.Thm_Formalism_L2_Th1_F2_normSq1_eq
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_54.hex_62.Thm_Formalism_L2_Th1_F2_area_eq_holds
import Theorems.hex_71.hex_73.Thm_Formalism_L2_Th1_F_areaPos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Pointwise
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
namespace Formalism.L2.Th1.F2
theorem _root_.solution : NormAny := by
  rintro d Λ G Fd ⟨L, rfl⟩ hG hFd
  have hv := vol_real L Fd hFd
  have hpos := F.areaPos L
  refine ⟨?_, ?_, ?_⟩
  · rw [area_eq_holds L, ← hv]
    refine (ENNReal.ofReal_toReal ?_).symm
    intro htop
    rw [Measure.real, htop, ENNReal.toReal_top] at hv
    exact absurd hv hpos.ne
  · exact (hFd.integrableOn_iff (fd0 L) (dens_vadd d _ G hG)).mpr (density_integrable_fundDomain L G hG.1.continuous)
  · obtain ⟨Fe, hFe, he⟩ := normSq1_eq L G
    rw [he, area_eq_holds L, hFe.setIntegral_eq hFd (dens_vadd d _ G hG)]
    rfl
end Formalism.L2.Th1.F2
