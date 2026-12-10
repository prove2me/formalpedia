-- Prove2me | solution 1 for OrientedProductFreeDichotomy.inv_pf_three_sets_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:43:30.350753+00:00
-- url     : https://prove2.me/submissions/f5c4c5b3-4d01-45a9-afac-80f95b433656

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {G : Type} (Gops : GroupOps G) (S : G → Prop)
    (hInvPF : IsInvPF Gops S) (s : G) (hs : S s) :
    (∀ g : G, S g → ¬ S (Gops.inv g)) ∧
    (∀ t u : G, S t → S u → t ≠ Gops.mul (Gops.inv s) u) ∧
    (∀ t u : G, S t → S u → Gops.inv t ≠ Gops.mul (Gops.inv s) u) := by
  rcases hInvPF with ⟨hPF, hOri⟩
  refine ⟨hOri, ?_, ?_⟩
  · intro t u ht hu heq
    have h1 := congrArg (Gops.mul s) heq
    rw [← Gops.mul_assoc, Gops.mul_inv, Gops.one_mul] at h1
    exact hPF s t hs ht (h1 ▸ hu)
  · intro t u ht hu heq
    have h1 := congrArg (Gops.mul s) heq
    rw [← Gops.mul_assoc, Gops.mul_inv, Gops.one_mul] at h1
    have h2 := congrArg (fun x => Gops.mul x t) h1
    rw [Gops.mul_assoc, Gops.inv_mul, Gops.mul_one] at h2
    exact hPF u t hu ht (h2.symm ▸ hs)
