-- Prove2me | solution 1 for DifferentiableLines.FlagIso.eq_zero_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:05:15.468083+00:00
-- url     : https://prove2.me/submissions/7372864a-667f-42ae-861f-d803071dc8b8

import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_bb.hex_83.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_IsIsoOfIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open DifferentiableLines DifferentiableLines.FlagIso
namespace DifferentiableLines.FlagIso
theorem _root_.solution {X : Scheme.{0}} [IsReduced X] {V : X.Opens} (O : X.Opens) (hO : Dense (O : Set X))
    (s : Γ(X, V)) (h : X.presheaf.map (homOfLE (inf_le_left : V ⊓ O ≤ V)).op s = 0) : s = 0 := by
  rw [← basicOpen_eq_bot_iff] at h ⊢
  rw [Scheme.basicOpen_res] at h
  by_contra hne
  obtain ⟨x, hx, hx'⟩ := hO.inter_open_nonempty _ (X.basicOpen s).isOpen
    ((Opens.not_nonempty_iff_eq_bot _).not.2 hne |> not_not.1)
  have : x ∈ V ⊓ O ⊓ X.basicOpen s := ⟨⟨X.basicOpen_le s hx, hx'⟩, hx⟩
  rw [h] at this
  exact this
end DifferentiableLines.FlagIso
