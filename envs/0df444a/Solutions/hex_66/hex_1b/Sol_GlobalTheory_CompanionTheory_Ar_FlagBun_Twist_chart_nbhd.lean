-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.chart_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:29:51.856363+00:00
-- url     : https://prove2.me/submissions/a16d07b4-aca6-4bb6-b81f-0dfa7d3b62b0

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
import Theorems.hex_66.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_isUnit_germ_iff
import Theorems.hex_ea.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chart_data

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
theorem _root_.solution (h : CoordTie ℤ ξ x) {c : κ} (hc : x c ≠ 0) (q : Cpt ξ) (hqc : InChart ξ x c q)
    (W : X.Opens) (hW : q.1 ∈ W) :
    ∃ s : chartR x c, unitAt ξ q (s : Ω) ∧ ∀ q' : Cpt ξ, InChart ξ x c q' → unitAt ξ q' (s : Ω) → q'.1 ∈ W := by
  obtain ⟨U, hU, θ, hq, hθ, hr, hs⟩ := chart_data h hc
  have hqU : q.1 ∈ U := (hq _).2 ⟨q.2, hqc⟩
  obtain ⟨f, hfW, hqf⟩ := hU.exists_basicOpen_le (V := W) ⟨q.1, hW⟩ hqU
  refine ⟨⟨θ f, hr f⟩, ?_, fun q' hq' hu => ?_⟩
  · exact (isUnit_germ_iff h.gen θ hθ q hqU f).1 ((X.mem_basicOpen f q.1 hqU).1 hqf)
  · have hqU' : q'.1 ∈ U := (hq _).2 ⟨q'.2, hq'⟩
    exact hfW ((X.mem_basicOpen f q'.1 hqU').2 ((isUnit_germ_iff h.gen θ hθ q' hqU' f).2 hu))
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
