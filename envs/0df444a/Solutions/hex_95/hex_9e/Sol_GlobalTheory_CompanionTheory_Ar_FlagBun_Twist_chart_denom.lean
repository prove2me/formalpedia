-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.chart_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:45:43.573202+00:00
-- url     : https://prove2.me/submissions/f64f833e-6799-4c61-ab33-1d17eb4dfe78

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
import Theorems.hex_d0.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chart_prime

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
theorem _root_.solution (h : CoordTie ℤ ξ x) {c : κ} (hc : x c ≠ 0) (s : chartR x c) (g : Ω)
    (hg : ∀ q : Cpt ξ, InChart ξ x c q → unitAt ξ q (s : Ω) → g ∈ regAt ξ q) :
    ∃ N : ℕ, (s : Ω) ^ N * g ∈ chartR x c := by
  let J : Ideal (chartR x c) :=
    { carrier := {d | ∃ N : ℕ, (s : Ω) ^ N * ((d : Ω) * g) ∈ chartR x c}
      add_mem' := by
        rintro d d' ⟨N, hN⟩ ⟨N', hN'⟩
        refine ⟨N + N', ?_⟩
        have e : (s : Ω) ^ (N + N') * (((d + d' : chartR x c) : Ω) * g) =
            (s : Ω) ^ N' * ((s : Ω) ^ N * ((d : Ω) * g)) + (s : Ω) ^ N * ((s : Ω) ^ N' * ((d' : Ω) * g)) := by
          push_cast
          ring
        rw [e]
        exact add_mem (mul_mem (pow_mem s.2 _) hN) (mul_mem (pow_mem s.2 _) hN')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro t d ⟨N, hN⟩
        refine ⟨N, ?_⟩
        have e : (s : Ω) ^ N * (((t • d : chartR x c) : Ω) * g) = (t : Ω) * ((s : Ω) ^ N * ((d : Ω) * g)) := by
          rw [smul_eq_mul]
          push_cast
          ring
        rw [e]
        exact mul_mem t.2 hN }
  have hrad : s ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨hJQ, hQ⟩
    by_contra hsQ
    obtain ⟨q, hqc, f1, f2⟩ := chart_prime h hc Q hQ
    have hu : unitAt ξ q (s : Ω) := by
      by_contra hn
      exact hsQ ((f1 s).2 hn)
    obtain ⟨u, v, hv, e⟩ := f2 g (hg q hqc hu)
    apply hv
    apply hJQ
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, mul_comm, e]
    exact u.2
  obtain ⟨M, N, hN⟩ := hrad
  refine ⟨N + M, ?_⟩
  have e : (s : Ω) ^ (N + M) * g = (s : Ω) ^ N * ((((s ^ M : chartR x c)) : Ω) * g) := by
    push_cast
    ring
  rw [e]
  exact hN
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
