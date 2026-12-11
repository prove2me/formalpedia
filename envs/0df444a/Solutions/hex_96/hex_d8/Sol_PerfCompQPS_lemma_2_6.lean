-- Prove2me | solution 1 for PerfCompQPS.lemma_2_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @malharmanek
-- created : 2026-12-11T16:22:20.694673+00:00
-- url     : https://prove2.me/submissions/a37fd214-84ce-43b7-872e-70cdb9639169
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_34.hex_6c.Thm_PerfCompQPS_fact_2_7

open PerfCompQPS QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PolyTimeComputable)

private theorem accept_of_prepared_terminal {G : GateSet} {V : IPVerifier G}
    {P : Type} [Fintype P] [DecidableEq P] (pr : Prover V P)
    (C : PrepCircuit G (V.msgQubits + V.privQubits)) (χ : P → ℂ)
    (hC : V.PrepAcceptedWithCertainty C) (hχ : ∑ q, ‖χ q‖ ^ 2 = 1)
    (hterm : pr.terminalState = fun a => C.prepared a.1 * χ a.2) :
    pr.acceptProb = 1 := by
  classical
  obtain ⟨hunit, hreject⟩ := hC
  unfold Prover.acceptProb
  rw [hterm, Fintype.sum_prod_type]
  calc
    _ = ∑ w : V.Wire, ∑ q : P, ‖C.prepared w‖ ^ 2 * ‖χ q‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro q _
      cases hw : w V.output with
      | false => simp [hw, hreject w hw]
      | true => simp [hw, norm_mul, mul_pow]
    _ = 1 := by simp only [← Finset.mul_sum, hχ, mul_one, hunit]

theorem solution (G : GateSet) (hG : IsAdmissibleGateSet G) :
    ∃ (T : Str → Str) (f : IPVerifier G → IPVerifier G),
      PolyTimeComputable T ∧ (∀ V, T V.encode = (f V).encode) ∧
      ∀ V : IPVerifier G,
        (f V).rounds = V.rounds + 1 ∧
        (V.AcceptsExactly (1 / 2) → (f V).AcceptsWith 1) ∧
        ∀ s : ℝ, s < 1 / 2 → V.AcceptsAllAtMost s → (f V).AcceptsAllAtMost (gEPR s) := by
  obtain ⟨T, f, _, prep, _, _, hT, hcode, _, _, hV⟩ := fact_2_7 G hG
  refine ⟨T, f, hT, hcode, fun V => ?_⟩
  obtain ⟨hrounds, hsound, _, hprep, hyes⟩ := hV V
  refine ⟨hrounds, ?_, hsound⟩
  intro hexact
  obtain ⟨P, instF, instD, pr, χ, hχ, _, hterm⟩ := hyes hexact
  exact ⟨P, instF, instD, pr, (accept_of_prepared_terminal pr (prep V) χ hprep hχ hterm).ge⟩
