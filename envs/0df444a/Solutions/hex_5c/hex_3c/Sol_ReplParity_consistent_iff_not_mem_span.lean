-- Prove2me | solution 1 for ReplParity.consistent_iff_not_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:15:09.744978+00:00
-- url     : https://prove2.me/submissions/91f96166-8e17-4e96-9d1b-24cfd94d32ca

import Mathlib
import Definitions.hex_36.hex_6c.Def_ReplParity_parity

open ReplParity

namespace ReplParityAux

theorem mem_hyp {d : ℕ} (z : Vec d) (e : Example d) :
    lift e ∈ hyperplaneG z ↔ parity z e.1 = e.2 := by
  show z ⬝ᵥ Fin.init (Fin.snoc e.1 e.2 : Vec (d + 1)) =
    (Fin.snoc e.1 e.2 : Vec (d + 1)) (Fin.last d) ↔ _
  rw [Fin.init_snoc, Fin.snoc_last]
  rfl

theorem eLast_not_mem {d : ℕ} (z : Vec d) : eLast d ∉ hyperplaneG z := by
  intro h
  have h' : z ⬝ᵥ Fin.init (eLast d) = eLast d (Fin.last d) := h
  have h0 : (Fin.init (eLast d) : Vec d) = 0 := by
    funext i
    simp [eLast, Fin.init, Fin.castSucc_ne_last]
  rw [h0, dotProduct_zero] at h'
  simp [eLast] at h'

theorem two_a : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

theorem two_b : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

end ReplParityAux

theorem solution (d m : ℕ) (S : Fin m → Example d) :
    (∀ z : Vec d, (∀ i, parity z (S i).1 = (S i).2) ↔ ∀ i, lift (S i) ∈ hyperplaneG z) ∧
      ((∃ z : Vec d, ∀ i, parity z (S i).1 = (S i).2) ↔
        eLast d ∉ Submodule.span (ZMod 2) (Set.range (fun i => lift (S i)))) := by
  have h1 : ∀ z : Vec d, (∀ i, parity z (S i).1 = (S i).2) ↔
      ∀ i, lift (S i) ∈ hyperplaneG z := fun z =>
    forall_congr' fun i => (ReplParityAux.mem_hyp z (S i)).symm
  refine ⟨h1, ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz⟩ hmem
    have hle : Submodule.span (ZMod 2) (Set.range (fun i => lift (S i))) ≤ hyperplaneG z :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (h1 z).mp hz i)
    exact ReplParityAux.eLast_not_mem z (hle hmem)
  · intro hnot
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hker : ∀ w ∈ Submodule.span (ZMod 2) (Set.range (fun i => lift (S i))), f w = 0 := by
      intro w hw
      have hw' : f w ∈ Submodule.map f
          (Submodule.span (ZMod 2) (Set.range (fun i => lift (S i)))) :=
        Submodule.mem_map_of_mem hw
      rw [hmap] at hw'
      exact (Submodule.mem_bot _).mp hw'
    have hf1 : f (eLast d) = 1 := ReplParityAux.two_a _ hf
    have hsingle : ∀ a : Fin (d + 1),
        (fun k : Fin (d + 1) => if a = k then (1 : ZMod 2) else 0) = Pi.single a 1 := by
      intro a
      funext k
      simp [Pi.single_apply, eq_comm]
    refine ⟨fun j => f (Pi.single (Fin.castSucc j) 1), fun i => ?_⟩
    have h0 := hker (lift (S i)) (Submodule.subset_span ⟨i, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ, Fin.sum_univ_castSucc] at h0
    simp only [hsingle] at h0
    have hl : f (Pi.single (Fin.last d) 1) = 1 := hf1
    rw [hl] at h0
    have e1 : ∀ j : Fin d, lift (S i) (Fin.castSucc j) = (S i).1 j := fun j => by
      simp [lift]
    have e2 : lift (S i) (Fin.last d) = (S i).2 := by simp [lift]
    simp only [e1, e2, smul_eq_mul, mul_one] at h0
    have h2 := ReplParityAux.two_b _ _ h0
    rw [← h2]
    unfold parity
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
