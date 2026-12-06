-- Prove2me | solution 1 for PvsNP.selected_local_values_are_exact_for_verified_transport
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:34:15.262201+00:00
-- url     : https://prove2.me/submissions/8bd5e66c-6b03-4562-8bee-aa1fcf608695

import Definitions.hex_d7.hex_33.Def_PvsNP_AffineTransportInterfaces

namespace PvsNP.AffineTransportCertificate

variable {Symbol : Type*}

theorem along_line (velocity : ℤ) (initial : ℤ → Symbol)
    (action : ℕ → ℤ → Symbol → Symbol) (time : ℕ) (origin : ℤ) :
    transport velocity initial action time (origin + velocity * time) =
      (List.range time).foldl
        (fun current t => action t (origin + velocity * t) current) (initial origin) := by
  induction time with
  | zero => simp [transport]
  | succ time ih =>
      have predecessor : origin + velocity * ((time + 1 : ℕ) : ℤ) - velocity =
          origin + velocity * time := by
        push_cast
        ring
      rw [transport, predecessor, ih, List.range_succ, List.foldl_append]
      rfl

variable {Track Slot : Type*}

/-- Actions can be guessed independently of how the true stencil is evaluated.
Every reconstructed cell is exact if all checked actions agree on the reconstructed
predecessor and the actual local stencil agrees with the initial conditions. -/
theorem selected_finite_sound (velocity : Track → ℤ) (initial : Track → ℤ → Symbol)
    (action : Track → ℕ → ℤ → Symbol → Symbol)
    (actual : ℕ → Track → ℤ → Symbol) (limit : ℕ)
    (parents : ℕ → Track → ℤ → Slot → Track × ℤ)
    (rule : ℕ → Track → ℤ → (Slot → Symbol) → Symbol)
    (selected : ℕ → Track → ℤ → Prop)
    (initialAgreement : ∀ i p, selected 0 i p → actual 0 i p = initial i p)
    (trueStep : ∀ t i p, actual (t + 1) i p =
      rule t i p (fun slot => actual t (parents t i p slot).1 (parents t i p slot).2))
    (dependence : ∀ t < limit, ∀ i p, selected (t + 1) i p →
      ∀ slot, selected t (parents t i p slot).1 (parents t i p slot).2)
    (check : ∀ t < limit, ∀ i p, selected (t + 1) i p →
      action i t (p - velocity i) (reconstructed velocity initial action t i (p - velocity i)) =
        rule t i p (fun slot => reconstructed velocity initial action t
          (parents t i p slot).1 (parents t i p slot).2)) :
    ∀ t ≤ limit, ∀ i p, selected t i p →
      reconstructed velocity initial action t i p = actual t i p := by
  intro t
  induction t with
  | zero => intro _ i p chosen; exact (initialAgreement i p chosen).symm
  | succ t ih =>
      intro within i p chosen
      have earlier : t < limit := by omega
      change action i t (p - velocity i)
        (reconstructed velocity initial action t i (p - velocity i)) = actual (t + 1) i p
      rw [check t earlier i p chosen, trueStep]
      exact congrArg (rule t i p)
        (funext fun slot => ih earlier.le _ _ (dependence t earlier i p chosen slot))

end PvsNP.AffineTransportCertificate

theorem solution {Track Slot Symbol : Type} (velocity : Track → ℤ) (initial : Track → ℤ → Symbol)
    (action : Track → ℕ → ℤ → Symbol → Symbol)
    (actual : ℕ → Track → ℤ → Symbol) (limit : ℕ)
    (parents : ℕ → Track → ℤ → Slot → Track × ℤ)
    (rule : ℕ → Track → ℤ → (Slot → Symbol) → Symbol)
    (selected : ℕ → Track → ℤ → Prop)
    (initialAgreement : ∀ i p, selected 0 i p → actual 0 i p = initial i p)
    (trueStep : ∀ t i p, actual (t + 1) i p =
      rule t i p (fun slot => actual t (parents t i p slot).1 (parents t i p slot).2))
    (dependence : ∀ t < limit, ∀ i p, selected (t + 1) i p →
      ∀ slot, selected t (parents t i p slot).1 (parents t i p slot).2)
    (check : ∀ t < limit, ∀ i p, selected (t + 1) i p →
      action i t (p - velocity i)
        (PvsNP.AffineTransportCertificate.reconstructed velocity initial action t i (p - velocity i)) =
        rule t i p (fun slot => PvsNP.AffineTransportCertificate.reconstructed velocity
          initial action t (parents t i p slot).1 (parents t i p slot).2)) :
    ∀ t ≤ limit, ∀ i p, selected t i p →
      PvsNP.AffineTransportCertificate.reconstructed velocity initial action t i p = actual t i p := by
  exact PvsNP.AffineTransportCertificate.selected_finite_sound velocity initial action
    actual limit parents rule selected initialAgreement trueStep dependence check
