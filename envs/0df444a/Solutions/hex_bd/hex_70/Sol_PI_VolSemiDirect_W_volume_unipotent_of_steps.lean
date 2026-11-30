-- Prove2me | solution 1 for PI.VolSemiDirect.W.volume_unipotent_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:26:22.096125+00:00
-- url     : https://prove2.me/submissions/3061514c-028f-41cb-9e62-14d4394421d1

import Mathlib
import Definitions.hex_36.hex_54.Def_Formalism_PeriodIntegrals_VolSemiDirect
import Definitions.hex_5c.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ClosedStep
import Definitions.hex_a7.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_VolumeUnipotentOfSteps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
namespace PI.VolSemiDirect.W
theorem _root_.solution (hSub : SubLCSC) (hFD : FDExG) (hPr : ProdHaarG) (hV : VolG)
    (hLC : LcscHA) (hD : DiscHA) (hCl : ClosedStep) (hSe : SemiStep) (hCo : ConjStep) :
    PI.VolSemiDirect.VolumeUnipotentAllCM := by
  intro F E _ _ _ _ _ σ hCM M J hJ hJ' r P T hr hP μN hμN μH hμH
  have : BorelSpace (HA (AF F) σ J) := ⟨rfl⟩
  have hX := hLC F E σ hCM M J hJ
  obtain ⟨hcnt, hdisc⟩ := hD F E σ hCM M J hJ
  obtain ⟨cS, cN, cH⟩ := hCl F E σ hCM M J hJ r P T hr hP
  obtain ⟨hsemi, hrat⟩ := hSe F E σ hCM M J hJ r P T hr hP
  have hconj := hCo F E σ hCM M J hJ r P T hr hP
  obtain ⟨lS, dS⟩ := hSub (HA (AF F) σ J) (HFinIn (AF F) σ J) _ hX cS hcnt hdisc
  obtain ⟨lN, dN⟩ := hSub (HA (AF F) σ J) (HFinIn (AF F) σ J) _ hX cN hcnt hdisc
  obtain ⟨lH, dH⟩ := hSub (HA (AF F) σ J) (HFinIn (AF F) σ J) _ hX cH hcnt hdisc
  obtain ⟨μ0, hμ0, hp0⟩ := hPr (HA (AF F) σ J) _ _ _ hsemi lS lN lH hconj μN hμN μH hμH
  obtain ⟨𝓕0, -, h𝓕0⟩ := hFD (HA (AF F) σ J) (HFinIn (AF F) σ J) _ lS dS
  obtain ⟨𝓕N0, -, h𝓕N0⟩ := hFD (HA (AF F) σ J) (HFinIn (AF F) σ J) _ lN dN
  obtain ⟨𝓕H0, -, h𝓕H0⟩ := hFD (HA (AF F) σ J) (HFinIn (AF F) σ J) _ lH dH
  unfold AllSome
  refine ⟨⟨μ0, hμ0, hp0⟩, ?_⟩
  rintro μS ⟨hμS, hpS⟩
  refine ⟨⟨𝓕0, h𝓕0 μS⟩, fun 𝓕 h𝓕 => ⟨⟨𝓕N0, h𝓕N0 μN⟩, fun 𝓕N h𝓕N =>
    ⟨⟨𝓕H0, h𝓕H0 μH⟩, fun 𝓕H h𝓕H => ?_⟩⟩⟩
  exact hV (HA (AF F) σ J) _ _ _ _ hsemi hrat lS lN lH dS dN dH μS μN μH hμS hμN hμH hpS 𝓕 𝓕N 𝓕H h𝓕 h𝓕N h𝓕H
end PI.VolSemiDirect.W
