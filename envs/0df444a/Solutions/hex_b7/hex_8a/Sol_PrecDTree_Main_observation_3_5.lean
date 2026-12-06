-- Prove2me | solution 1 for PrecDTree.Main.observation_3_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:25:21.209897+00:00
-- url     : https://prove2.me/submissions/7258454f-2b4b-41d3-a603-2de1b0ff4e80

import Mathlib
import Definitions.hex_90.hex_a0.Def_PrecDTree_Main_Sepcover

set_option autoImplicit false

namespace PrecDTree.Main

namespace O35

variable {m : ℕ} {H : Type}

theorem walk_len [DecidableEq H] (T : Fin m → H → ℕ) (n : ℕ) (pre : List (Fin m))
    (Hc : Finset H) (D : DTree m H) (S : List (Fin m)) (hw : SepWalk T n pre Hc D S) :
    Hc.Nonempty → ∃ h ∈ Hc, S.length ≤ pre.length + cost T D h := by
  induction hw with
  | stop pre Hc t c _ =>
    intro hne
    obtain ⟨h, hh⟩ := hne
    refine ⟨h, hh, ?_⟩
    simp [cost, tests]
  | step pre Hc t c v S _ hgt _ ih =>
    intro _
    have hne : (block T Hc t v).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨h, hh, hlen⟩ := ih hne
    simp only [block, Finset.mem_filter] at hh
    refine ⟨h, hh.1, ?_⟩
    simp only [cost, tests, List.length_cons, hh.2] at hlen ⊢
    simp only [List.length_append, List.length_singleton] at hlen
    omega

theorem main [DecidableEq H] (le : Fin m → Fin m → Prop) (T : Fin m → H → ℕ) (Hs : Finset H)
    (hne : Hs.Nonempty) (D : DTree m H) (hD : IsOptimalW le T Hs D) (S : List (Fin m))
    (hS : IsSepcover T Hs D S) : S.length ≤ optW le T Hs := by
  obtain ⟨h, hh, hlen⟩ := walk_len T Hs.card [] Hs D S hS hne
  have hcost : cost T D h ≤ costW T Hs D := Finset.le_sup (f := cost T D) hh
  have hopt : costW T Hs D ≤ optW le T Hs := by
    have hmem : optW le T Hs ∈ {c | ∃ D : DTree m H, IsPCTree le T Hs D ∧ costW T Hs D = c} :=
      Nat.sInf_mem ⟨_, D, hD.1, rfl⟩
    obtain ⟨D', hD', hc⟩ := hmem
    rw [← hc]
    exact hD.2 D' hD'
  simp only [List.length_nil, zero_add] at hlen
  omega

end O35

end PrecDTree.Main

open PrecDTree.Main in
theorem solution {m : ℕ} {H : Type} [DecidableEq H] (le : Fin m → Fin m → Prop)
    (T : Fin m → H → ℕ) (Hs : Finset H) (hle : IsPartialOrderRel le) (hid : Identifiable T Hs)
    (hne : Hs.Nonempty) (D : DTree m H) (hD : IsOptimalW le T Hs D) (S : List (Fin m))
    (hS : IsSepcover T Hs D S) :
    S.length ≤ optW le T Hs :=
  O35.main le T Hs hne D hD S hS

#print axioms solution
