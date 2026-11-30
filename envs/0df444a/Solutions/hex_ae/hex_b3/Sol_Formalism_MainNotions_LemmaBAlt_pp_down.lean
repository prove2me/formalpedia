-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.pp_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:38:09.562034+00:00
-- url     : https://prove2.me/submissions/28cf94bd-35eb-4d21-8e9e-bf9f22344dc0

import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Theorems.hex_d7.hex_dc.Thm_Formalism_MainNotions_LemmaBAlt_domLE_first
import Theorems.hex_4e.hex_a8.Thm_Formalism_MainNotions_LemmaBAlt_domLE_last
import Theorems.hex_de.hex_d1.Thm_Formalism_MainNotions_LemmaBAlt_sizes_eq
import Theorems.hex_38.hex_51.Thm_Formalism_MainNotions_LemmaBAlt_prvB1_of_D7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) {N r K : ℕ} [NeZero r] [NeZero K] (LL : Letters (Fin N)) (B : Fin N → ℕ)
    (hK : N + r ≤ K) (L : List (PathInequality N))
    (x1 q1 : Fin (N + 1) → Fin r → ℤ) (x2 q2 : Fin (N + 1) → Fin K → ℤ)
    (hx : (∃ P : PPath (r + K) N LL B, P.mu = joinPT x1 x2) ∧ ∀ e ∈ L, e.Sat x1 x2)
    (h1 : ∃ b', ∃ P1 : PPath r N LL b', P1.mu = q1) (h2 : ∃ b'', ∃ P2 : PPath K N LL b'', P2.mu = q2)
    (hle1 : ∀ i, DomLE (q1 i) (x1 i)) (hle2 : ∀ i, DomLE (q2 i) (x2 i)) :
    (∃ P : PPath (r + K) N LL B, P.mu = joinPT q1 q2) ∧ ∀ e ∈ L, e.Sat q1 q2 := by
  obtain ⟨c', c'', hc, ⟨Q1, hQ1⟩, ⟨Q2, hQ2⟩, hC⟩ := (prvB1_of_D7 D N r K LL B hK x1 x2).1 hx.1
  obtain ⟨b', P1, hP1⟩ := h1
  obtain ⟨b'', P2, hP2⟩ := h2
  have e1 : b' = c' := sizes_eq P1 Q1 fun i => by rw [hP1, hQ1]; exact (hle1 i).2
  have e2 : b'' = c'' := sizes_eq P2 Q2 fun i => by rw [hP2, hQ2]; exact (hle2 i).2
  constructor
  · refine (prvB1_of_D7 D N r K LL B hK q1 q2).2 ⟨b', b'', by rw [e1, e2]; exact hc, ⟨P1, hP1⟩, ⟨P2, hP2⟩, ?_⟩
    intro i
    have := hC i
    unfold CondC at this ⊢
    split_ifs at this ⊢ with hv
    · exact (domLE_first (hle2 _)).trans (this.trans (domLE_last (hle1 _)))
    · exact (domLE_first (hle2 _)).trans (this.trans (domLE_last (hle1 _)))
  · intro e he
    have := hx.2 e he
    cases e with
    | nuGe i th =>
      have h3 : th ≤ x1 i (lastIdx r) := this
      exact (h3.trans (domLE_last (hle1 i)) : th ≤ q1 i (lastIdx r))
    | kaLe i M =>
      have h3 : x2 i 0 ≤ M := this
      exact ((domLE_first (hle2 i)).trans h3 : q2 i 0 ≤ M)
    | mix j i m =>
      have h3 : x2 j 0 + m ≤ x1 i (lastIdx r) := this
      have h4 := domLE_first (hle2 j)
      have h5 := domLE_last (hle1 i)
      exact (by linarith : q2 j 0 + m ≤ q1 i (lastIdx r))
end Formalism.MainNotions.LemmaBAlt
