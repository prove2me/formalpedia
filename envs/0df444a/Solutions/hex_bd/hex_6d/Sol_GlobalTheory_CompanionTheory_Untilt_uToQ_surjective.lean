-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Untilt.uToQ_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:45:47.807899+00:00
-- url     : https://prove2.me/submissions/9f13cc66-7ef2-433c-8abd-b7c5ee213d13

import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
noncomputable section

open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg

theorem solution {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ) :
    Function.Surjective (A.uToQ n) := by
  let q : A.Acr0 →+* (A.Acr n ⧸ A.Fil n 1) :=
    (Ideal.Quotient.mk (A.Fil n 1)).comp (A.mkAcr n)
  have h : ∀ (x : WL l A.A) (hx : x ∈ A.Acr0),
      q ⟨x, hx⟩ ∈ (A.uToQ n).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      change Ideal.Quotient.mk (A.Fil n 1) (A.dxi n k) ∈ (A.uToQ n).range
      by_cases hk : k = 0
      · subst k
        have hzero : A.dxi0 0 = 1 := by
          apply Subtype.ext
          simp [dxi0, dpw]
        rw [dxi, hzero, map_one, map_one]
        exact (A.uToQ n).range.one_mem
      · have hz : Ideal.Quotient.mk (A.Fil n 1) (A.dxi n k) = 0 := by
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          exact Ideal.subset_span ⟨k, Nat.one_le_iff_ne_zero.mpr hk, rfl⟩
        rw [hz]
        exact (A.uToQ n).range.zero_mem
    | algebraMap w =>
      exact ⟨A.th w, rfl⟩
    | add x y hx hy hx' hy' =>
      change q (⟨x, hx⟩ + ⟨y, hy⟩) ∈ (A.uToQ n).range
      rw [map_add]
      exact add_mem hx' hy'
    | mul x y hx hy hx' hy' =>
      change q (⟨x, hx⟩ * ⟨y, hy⟩) ∈ (A.uToQ n).range
      rw [map_mul]
      exact mul_mem hx' hy'
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  change q z ∈ (A.uToQ n).range
  exact h z.val z.property
