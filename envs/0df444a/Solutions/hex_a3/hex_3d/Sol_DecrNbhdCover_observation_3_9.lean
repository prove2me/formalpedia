-- Prove2me | solution 1 for DecrNbhdCover.observation_3_9
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:20:34.983409+00:00
-- url     : https://prove2.me/submissions/ceb0b2ac-5fd9-4c36-9cc0-1d4da192af62

import Mathlib
import Definitions.hex_c8.hex_00.Def_DecrNbhdCover_MaintainEmulator

set_option autoImplicit false

open DynConnWC DecrNbhdCover
open scoped ENNReal

theorem solution (eps : ℝ) (d : ℕ) (D D' : ℝ)
    (heps : 0 < eps) (heps1 : eps < 1) (hd : 0 < d)
    (hdD : (d : ℝ) ≤ D) (hDD' : D ≤ D') :
    (∀ {α β ε η : Type} (G : ℕ → DecrNbhdCover.Graph α ε) (H : ℕ → WSGraph α β η),
      IsPartialDyn G H eps d D → IsPartialDyn G H eps d D') ∧
    (∀ (Q : Program) (C c₀ : ℕ) (A : EmuHistory),
      IsProperPT Q C c₀ A eps d D → IsProperPT Q C c₀ A eps d D') := by
  have hscale : eps * D ≤ eps * D' :=
    mul_le_mul_of_nonneg_left hDD' heps.le
  have hpartial : ∀ {α β ε η : Type} (G : DecrNbhdCover.Graph α ε) (H : WSGraph α β η),
      IsPartial G H eps d D → IsPartial G H eps d D' := by
    intro α β ε η G H h
    refine { wf := h.wf, V_eq := h.V_eq, p2 := h.p2, p3 := ?_, q1 := ?_ }
    · intro u hu v hv
      exact (h.p3 u hu v hv).trans
        (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hscale))
    · intro vs es v v' hp hh hl hne
      rcases h.q1 vs es v v' hp hh hl hne with
        ⟨i, a, u, hia, hav, hu, hvu, hau, hcases⟩
      refine ⟨i, a, u, hia, hav, hu, hvu, hau, ?_⟩
      rcases hcases with hfirst | hrest
      · exact Or.inl ⟨hfirst.1, hfirst.2.trans
          (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hscale))⟩
      · exact Or.inr hrest
  constructor
  · intro α β ε η G H h
    exact ⟨h.decr, h.dyn, fun τ => hpartial (G τ) (H τ) (h.partial' τ)⟩
  · intro Q C c₀ A h
    rcases h with ⟨hOk, hproper, hpath⟩
    refine ⟨hOk, ?_, hpath⟩
    intro τ
    exact ⟨hpartial (A.Gτ τ) (A.Hτ τ).g (hproper τ).toIsPartial, (hproper τ).p4⟩

#print axioms solution
