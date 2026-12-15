-- Prove2me | solution 1 for CatalyticLib.inCL_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T16:44:07.301192+00:00
-- url     : https://prove2.me/submissions/ff7605e5-d0fc-49fd-8874-e324cbf20fb3

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction

namespace CLMono
end CLMono

theorem solution (D D' : List Bool → Prop) (Rel Rel' : List Bool → List Bool → Prop)
    (hD : ∀ x, D' x → D x) (hRel : ∀ x, D' x → ∀ out, Rel x out → Rel' x out)
    (h : CatalyticMatching.General.InCL D Rel) :
    CatalyticMatching.General.InCL D' Rel' := by
  obtain ⟨M, C, p, hC, hM⟩ := h
  refine ⟨M, C, p, hC, ?_⟩
  intro x hx τ hτ
  obtain ⟨t, cfg, hrun, hst, hcat, hrel, hwb⟩ := hM x (hD x hx) τ hτ
  exact ⟨t, cfg, hrun, hst, hcat, hRel x hx _ hrel, hwb⟩
