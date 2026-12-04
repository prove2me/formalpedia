-- Prove2me | solution 1 for Formalism.L2.S.S7.CovolumeGaugeFrames.covolume_gauge_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:18:45.362043+00:00
-- url     : https://prove2.me/submissions/96ca4b98-36b8-43f7-8eb2-21631dd643b8

import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovTie
import Definitions.hex_38.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovR
import Definitions.hex_77.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_UnfoldingBorel
import Definitions.hex_83.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPf
import Definitions.hex_53.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_CovolumeGaugeFrames
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_cc.hex_36.Thm_Formalism_L2_S_S7_UnfoldingBorel_UnfoldVol_of_borel
import Theorems.hex_1f.hex_54.Thm_Formalism_L2_S_S7_ZsCovR_covolR_le
import Theorems.hex_a3.hex_bc.Thm_Formalism_L2_S_S7_ZsCovR_covolR_nonneg
import Theorems.hex_dd.hex_ae.Thm_Formalism_L2_S_S7_ZsCovTie_covolSum_of_tie
import Theorems.hex_69.hex_6e.Thm_Formalism_MainNotions_FundamentalDomainUnfolding_gauge_volume_bound_of_parts
import Theorems.hex_d7.hex_d1.Thm_Formalism_MainNotions_S_Gauge_complex_gauge_normalization
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.StandardLattice
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.CovolumeGaugeFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.S.S7.CovolumeGaugeFrames
theorem _root_.solution (hB : Formalism.L2.SG.LitS.BorelClassFinite)
    (hGD : ∀ (n : ℕ) (ε : Fin n → Bool), Gauge.GaugeDens ε) (hMR : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.MassRatioStd)
    (hVU : ∀ n, Gauge.VolUn n) :
    ∀ (X : CData) (n₀ : ℕ) (A C cb : ℝ), 8 ≤ n₀ → X.HypC n₀ A C cb →
      (∃ (D : D7) (V : HSp D) (fr : Formalism.IndefR.Eqv.UI.Frames D V) (P Q : ℕ),
        X.I = Formalism.IndefR.Eqv.UI.instV fr ∧ fr.Λ = Formalism.IndefR.Eqv.UI.Lv D V ∧
        (∀ v, (Finset.univ.filter fun i => fr.ε v i = true).card = P) ∧ V.SigOK ∧ (∀ τ, V.sig τ = (P, Q)) ∧
        VolTie D ∧ Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.VolSigIndep D ∧ Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassItemsAt D V.rank ∧ cdScaleTie D) →
      Formalism.MainNotions.BridgeVolRatio.GaugeVolumeBoundVar X (ZsCovR.CasimirBaseCount : ℝ) := by
  intro X n₀ A C cb hn hX hT
  obtain ⟨D, V, fr, P, Q, hXI, hΛ, hε, hV, hs, hTie, hI, hC, hcd⟩ := hT
  exact Formalism.MainNotions.FundamentalDomainUnfolding.gauge_volume_bound_of_parts (Formalism.L2.S.S7.UnfoldingBorel.UnfoldVol_of_borel hB) hGD X hX.1
    (ZsCovR.covolR_nonneg X)
    (ZsCovTie.covolSum_of_tie fr X hXI hΛ hV hs hε hTie hI hC hcd
      (fun v => Formalism.MainNotions.S.Gauge.complex_gauge_normalization D hcd _ _) (hVU _))
    (ZsCovR.covolR_le hMR X hX.1 (by have := hX.1.1.1; omega))
end Formalism.L2.S.S7.CovolumeGaugeFrames
