-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.FinVolSk.omFinVol_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:48:44.538708+00:00
-- url     : https://prove2.me/submissions/b53bfbd6-cb25-4896-81a8-78ea7e9afa6d

import Mathlib
import Definitions.hex_75.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplitSk
import Definitions.hex_10.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSFinVolSk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.FinVolSk
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes Formalism.L2.SG.LocVol
  NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.NcS.FinVolSk
theorem _root_.solution (h1 : KfOrb) (h2 : LocSB) (h3 : BoxVol) : Formalism.L2.SG.Pf.NcS.SplitSk.OmFinVol := by
  intro F E _ _ _ _ _ σ n J ψ a X0 hT νX Λ μf hStd hdet ha hn hSWa hSWc hLat hOm _ _ _
  obtain ⟨hKYm, hKYiff⟩ := h1 F E σ n J a X0 Λ hStd.1 hStd.2.1 hLat
  refine ⟨hKYm, ?_⟩
  intro μinf νinf fibInf hμ hν hfib hne ωf hdec
  obtain ⟨hsupp, hbox⟩ := h3 F E σ n J ψ a X0 hT νX hStd hdet ha hn hSWa hSWc hOm μinf νinf fibInf hμ hν hfib
    hne ωf hdec
  obtain ⟨d, b, C, hSB, hCm, hCeq, hCa⟩ := h2 F E σ n J a X0 Λ hStd.1 hStd.2.1 hdet hLat
  have hae : ∀ᵐ x ∂ωf, ∀ v : HeightOneSpectrum (𝓞 F),
      gramR (Fv F v) σ J (projV v x) = (gramE σ J X0).map (inclR (Fv F v)) := ae_iff.2 hsupp
  have hset : ωf {x | ∃ k ∈ Kf σ J Λ, x = k • ratTup (Af F) X0} = ωf {x | ∀ v, projV v x ∈ C v} := by
    apply measure_congr
    filter_upwards [hae] with x hx
    apply propext
    show (∃ k ∈ Kf σ J Λ, x = k • ratTup (Af F) X0) ↔ ∀ v, projV v x ∈ C v
    constructor
    · intro h v
      have h' := (hKYiff x).1 h v
      rw [← hCeq v] at h'
      exact h'.1
    · intro h
      refine (hKYiff x).2 fun v => ?_
      rw [← hCeq v]
      exact ⟨h v, hx v⟩
  rw [hset, hbox d b C hSB hCm hCa]
  congr 1
  exact tprod_congr fun v => by rw [hCeq v]
end Formalism.L2.SG.Pf.NcS.FinVolSk
