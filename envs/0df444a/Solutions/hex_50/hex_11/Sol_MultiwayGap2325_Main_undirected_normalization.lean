-- Prove2me | solution 1 for MultiwayGap2325.Main.undirected_normalization
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T03:06:44.558451+00:00
-- url     : https://prove2.me/submissions/1a42f36e-eb5e-4c7f-9481-b6ea7314bdf9

import Definitions.hex_ac.hex_b0.Def_MultiwayGap2325_Main_FiniteGap
open MultiwayGap2325.Main

lemma gen_sum {n k : ℕ} (I : MultiwayCut.Instance (Fin n) k) (f : Fin n × Fin n → ℝ)
    (hsym : ∀ a b, f (a, b) = f (b, a)) (hdiag : ∀ a, f (a, a) = 0) :
    ∑ e ∈ (normalize I).E, (normalize I).w e * f e = ∑ a ∈ I.E, I.w a * f a := by
  simp only [MultiwayGap2325.Main.normalize, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  rcases a with ⟨u, v⟩
  rcases lt_trichotomy u v with h | h | h
  · rw [if_pos]
    · simp [min_eq_left h.le, max_eq_right h.le]
    · simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨(u, v), ha, rfl⟩, by simp [min_eq_left h.le, max_eq_right h.le, h]⟩
  · subst h; simp [hdiag]
  · rw [if_pos]
    · simp [min_eq_right h.le, max_eq_left h.le, hsym]
    · simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨(u, v), ha, rfl⟩, by simp [min_eq_right h.le, max_eq_left h.le, h]⟩

theorem solution {n k : ℕ}
    (I : MultiwayCut.Instance (Fin n) k) :
    (∀ e ∈ (normalize I).E, e.1 < e.2) ∧
    (∀ c : Fin n → Fin k,
      MultiwayCut.cutWeight (normalize I) c = MultiwayCut.cutWeight I c) ∧
    (∀ x : Fin n → Fin k → ℝ,
      MultiwayCut.relaxValue (normalize I) x = MultiwayCut.relaxValue I x) ∧
    integralOpt (normalize I) = integralOpt I ∧
    fractionalOpt (normalize I) = fractionalOpt I ∧
    instanceGap (normalize I) = instanceGap I := by
  have h0 : ∀ e ∈ (normalize I).E, e.1 < e.2 := by
    intro e he
    simp only [MultiwayGap2325.Main.normalize, Finset.mem_filter] at he
    exact he.2
  have h1 : ∀ c : Fin n → Fin k,
      MultiwayCut.cutWeight (normalize I) c = MultiwayCut.cutWeight I c := by
    intro c
    have := gen_sum I (fun e => if c e.1 ≠ c e.2 then 1 else 0)
      (fun a b => by simp [eq_comm]) (fun a => by simp)
    simp only [mul_ite, mul_one, mul_zero] at this
    simp only [MultiwayCut.cutWeight, Finset.sum_filter]
    exact this
  have h2 : ∀ x : Fin n → Fin k → ℝ,
      MultiwayCut.relaxValue (normalize I) x = MultiwayCut.relaxValue I x := by
    intro x
    exact gen_sum I (fun e => MultiwayCut.halfL1 (x e.1) (x e.2))
      (fun a b => by simp only [MultiwayCut.halfL1, abs_sub_comm])
      (fun a => by simp [MultiwayCut.halfL1])
  have hL : ∀ c, MultiwayCut.IsFeasibleLabeling (normalize I) c ↔
      MultiwayCut.IsFeasibleLabeling I c := fun c => Iff.rfl
  have hE : ∀ x, MultiwayCut.IsFeasibleEmbedding (normalize I) x ↔
      MultiwayCut.IsFeasibleEmbedding I x := fun x => Iff.rfl
  have h5 : integralValues (normalize I) = integralValues I := by
    ext r; simp only [integralValues, Set.mem_setOf_eq, hL, h1]
  have h6 : fractionalValues (normalize I) = fractionalValues I := by
    ext r; simp only [fractionalValues, Set.mem_setOf_eq, hE, h2]
  have h7 : integralOpt (normalize I) = integralOpt I := by simp only [integralOpt, h5]
  have h8 : fractionalOpt (normalize I) = fractionalOpt I := by simp only [fractionalOpt, h6]
  exact ⟨h0, h1, h2, h7, h8, by simp only [instanceGap, h7, h8]⟩
