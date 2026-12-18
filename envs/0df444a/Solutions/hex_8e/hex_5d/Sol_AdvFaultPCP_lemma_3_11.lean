-- Prove2me | solution 1 for AdvFaultPCP.lemma_3_11
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-17T23:25:25.388294+00:00
-- url     : https://prove2.me/submissions/f94b8d41-d906-4fe0-b69c-4f051332253d

import Mathlib
import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

open AdvFaultPCP Circuit

theorem solution : ¬ (∀ {F : Type} [Field F] [Fintype F] (u : ℕ) (n k : Fin u → ℕ)
    (C : ∀ i, Submodule F (Fin (n i) → F)) (Enc : ∀ i, (Fin (k i) → F) ≃ₗ[F] C i) (ib : Fin u)
    (lamIn lamRun : ℝ) (hin : 0 ≤ lamIn) (hrun : 0 ≤ lamRun),
    (∃ (N' : Type) (_ : Fintype N') (R : Circuit F N') (ein : ((i : Fin u) → Fin (n i)) → N')
        (eout : Fin (k ib) × ((i : {i // i ≠ ib}) → Fin (n i)) → N'),
      UsesGateSet R (initTermCXGates F) ∧ Fintype.card N' ≤ 2 * ∏ i, n i ∧
      R.T ≤ n ib ^ 2 + 2 ∧
      IsFTGadget R ein eout (perStep (atLeast lamRun) R.T)
        ⟨tensorEnc k n (fun i x => (Enc i x : Fin (n i) → F)), atLeast lamIn⟩
        (DCode.pow (Fin (k ib))
          ⟨tensorEnc (fun i : {i // i ≠ ib} => k i) (fun i => n i)
              (fun i x => (Enc i x : Fin (n i) → F)),
            atLeast ((n ib : ℝ) * lamIn + 3 * (n ib : ℝ) ^ 3 * lamRun)⟩)
        {fun x a κ => x ((Equiv.piSplitAt ib (fun i => Fin (k i))).symm (a, κ))}) ∧
    (∃ (N' : Type) (_ : Fintype N') (R : Circuit F N')
        (ein : Fin (k ib) × ((i : {i // i ≠ ib}) → Fin (n i)) → N')
        (eout : ((i : Fin u) → Fin (n i)) → N'),
      UsesGateSet R (initTermCXGates F) ∧ Fintype.card N' ≤ 2 * ∏ i, n i ∧
      R.T ≤ n ib ^ 2 + 2 ∧
      IsFTGadget R ein eout (perStep (atLeast lamRun) R.T)
        (DCode.pow (Fin (k ib))
          ⟨tensorEnc (fun i : {i // i ≠ ib} => k i) (fun i => n i)
              (fun i x => (Enc i x : Fin (n i) → F)), atLeast lamIn⟩)
        ⟨tensorEnc k n (fun i x => (Enc i x : Fin (n i) → F)),
          atLeast ((n ib : ℝ) ^ 2 * lamIn + 3 * (n ib : ℝ) ^ 3 * lamRun)⟩
        {fun x κ => x ((Equiv.piSplitAt ib (fun i => Fin (k i))) κ).1
          ((Equiv.piSplitAt ib (fun i => Fin (k i))) κ).2})) := by
  intro h
  classical
  obtain ⟨-, ⟨N', _, R, ein, eout, -, -, -, hFT⟩⟩ :=
    h (F := ZMod 2) 1 (fun _ => 0) (fun _ => 0) (fun _ => ⊤) (fun _ => Submodule.topEquiv.symm) 0
      0 1 le_rfl zero_le_one
  have hdev := hFT.2.2 (fun a => a.elim0) (fun _ => 0) ⟨_, rfl, fun E hE => by
    obtain ⟨a, _⟩ := hE
    exact a.elim0⟩ noFault (by
      intro E hE hsub
      obtain ⟨t, _, _, E0, hE0, rfl⟩ := hE
      have hpos : 0 < E0.card := by
        have : (1 : ℝ) ≤ E0.card := hE0
        exact_mod_cast (lt_of_lt_of_le zero_lt_one this)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      have hmem := hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun j => (j, t)) hj))
      obtain ⟨_, _, _, s, _, hne⟩ := hmem
      exact hne rfl)
  obtain ⟨c, _, hav⟩ := hdev
  exact hav ∅ (by simp [atLeast]) (by simp)
