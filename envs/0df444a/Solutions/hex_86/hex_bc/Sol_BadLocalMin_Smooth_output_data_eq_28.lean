-- Prove2me | solution 1 for BadLocalMin.Smooth.output_data_eq_28
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:07:06.236427+00:00
-- url     : https://prove2.me/submissions/17eaf092-b7ba-4224-a455-af12edb23ead

import Mathlib
import Definitions.hex_dc.hex_1d.Def_BadLocalMin_Smooth_Model

open BadLocalMin.Smooth

namespace P2M_86bc0e92

/-- Rows linearly independent implies the matrix map is surjective. -/
lemma surj_of_li {ι : Type*} [Fintype ι] {N : ℕ} (f : ι → Fin N → ℝ)
    (hf : LinearIndependent ℝ f) : Function.Surjective (Matrix.of f).mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card]
  exact LinearIndependent.rank_matrix (M := Matrix.of f) hf

lemma mulVecLin_of_apply {ι : Type*} [Fintype ι] {N : ℕ} (f : ι → Fin N → ℝ)
    (u : Fin N → ℝ) (k : ι) : (Matrix.of f).mulVecLin u k = ∑ n, f k n * u n := by
  simp [Matrix.mulVec, dotProduct]

/-- Kernel dimension of a surjective map. -/
lemma finrank_ker_of_surj {ι : Type*} [Fintype ι] {N : ℕ}
    (Φ : (Fin N → ℝ) →ₗ[ℝ] (ι → ℝ)) (hΦ : Function.Surjective Φ) :
    Module.finrank ℝ (LinearMap.ker Φ) = N - Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hΦ, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fin_fun] at h
  omega

/-- In a space of dimension `L` with a surjection onto `ℝ^d`, there are `L` linearly
independent vectors all of whose images have positive coordinates. -/
lemma exists_pos_basis {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L d : ℕ} (hL : Module.finrank ℝ V = L) (ψ : V →ₗ[ℝ] (Fin d → ℝ))
    (hψ : Function.Surjective ψ) :
    ∃ w : Fin L → V, LinearIndependent ℝ w ∧ ∀ l j, 0 < ψ (w l) j := by
  let b : Module.Basis (Fin L) ℝ V := Module.finBasisOfFinrankEq ℝ V hL
  obtain ⟨w0, hw0⟩ := hψ (fun _ => 1)
  let σ : V →ₗ[ℝ] ℝ := ∑ k, b.coord k
  have hσb : ∀ l, σ (b l) = 1 := by
    intro l
    simp [σ, Finsupp.single_apply]
  obtain ⟨t, htT, htS⟩ : ∃ t : ℝ, (1 + ∑ l, ∑ j, |ψ (b l) j|) ≤ t ∧ 1 + t * σ w0 ≠ 0 := by
    by_cases h : 1 + (1 + ∑ l, ∑ j, |ψ (b l) j|) * σ w0 = 0
    · refine ⟨(1 + ∑ l, ∑ j, |ψ (b l) j|) + 1, by linarith, ?_⟩
      intro h'
      have hS0 : σ w0 = 0 := by linarith
      rw [hS0] at h
      simp at h
    · exact ⟨_, le_rfl, h⟩
  let Aop : V →ₗ[ℝ] V := LinearMap.id + t • (σ.smulRight w0)
  have hA : ∀ x, Aop x = x + (t * σ x) • w0 := by
    intro x
    simp [Aop, LinearMap.smulRight_apply, smul_smul]
  have hinj : LinearMap.ker Aop = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [hA] at hx
    have h1 : σ x + t * σ x * σ w0 = 0 := by
      have h' := congrArg σ hx
      rw [map_add, map_smul, smul_eq_mul, map_zero] at h'
      exact h'
    have h2 : σ x = 0 := by
      have h3 : σ x * (1 + t * σ w0) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd h htS
    rw [h2, mul_zero, zero_smul, add_zero] at hx
    exact hx
  refine ⟨fun l => Aop (b l), b.linearIndependent.map' Aop hinj, ?_⟩
  intro l j
  have e : Aop (b l) = b l + t • w0 := by rw [hA, hσb, mul_one]
  show 0 < ψ (Aop (b l)) j
  rw [e, map_add, map_smul, hw0]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  have h1 : |ψ (b l) j| ≤ ∑ j', |ψ (b l) j'| :=
    Finset.single_le_sum (f := fun j' => |ψ (b l) j'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  have h2 : ∑ j', |ψ (b l) j'| ≤ ∑ l', ∑ j', |ψ (b l') j'| :=
    Finset.single_le_sum (f := fun l' => ∑ j', |ψ (b l') j'|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ l)
  have h3 := neg_abs_le (ψ (b l) j)
  linarith

/-- Number of ordered pairs `i ≤ j` in `Fin d`. -/
lemma card_le_pairs (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = d * (d + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin d)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

abbrev Idx (d0 : ℕ) := Option (Fin d0 ⊕ {p : Fin d0 × Fin d0 // p.1 ≤ p.2})

def sqIdx {d0 : ℕ} (j : Fin d0) : Idx d0 := some (Sum.inr ⟨(j, j), le_rfl⟩)

lemma sq_injective (d0 : ℕ) : Function.Injective (sqIdx (d0 := d0)) := by
  intro j j' h
  simp only [sqIdx, Option.some.injEq, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
  exact h.1

abbrev Idx' (d0 : ℕ) := {k : Idx d0 // k ∉ Set.range (sqIdx (d0 := d0))}

end P2M_86bc0e92

open P2M_86bc0e92

theorem solution (d0 N : ℕ) (X : Fin d0 → Fin N → ℝ) (hA1 : Assumption1 X)
    (κ : ℝ) (hκ : κ ≠ 0) :
    ∃ u : Fin (N - d0 * (d0 + 1) / 2 - 1) → Fin N → ℝ, LinearIndependent ℝ u ∧
      (∀ l, (∑ n, u l n = 0) ∧ (∀ j, ∑ n, u l n * X j n = 0) ∧
        (∀ j j', j ≠ j' → ∑ n, u l n * (X j n * X j' n) = 0) ∧
        (∀ j, 0 < ∑ n, u l n * (X j n * X j n))) ∧
      ∀ (m : ℕ) (α : Fin m → Fin (N - d0 * (d0 + 1) / 2 - 1) → ℝ),
        (∀ i l, 0 < κ * α i l) →
        Cond23 X κ (fun i n => ∑ l, α i l * u l n) := by
  classical
  obtain ⟨hdim, hli⟩ := hA1
  set L := N - d0 * (d0 + 1) / 2 - 1 with hLdef
  -- index bookkeeping
  let f : Idx d0 → Fin N → ℝ := features X
  have hsq : Function.Injective (sqIdx (d0 := d0)) := sq_injective d0
  let f' : Idx' d0 → Fin N → ℝ := fun k => f k.val
  have hli' : LinearIndependent ℝ f' := hli.comp Subtype.val Subtype.val_injective
  let Φ := (Matrix.of f).mulVecLin
  let Φ' := (Matrix.of f').mulVecLin
  have hΦ : Function.Surjective Φ := surj_of_li f hli
  have hΦ' : Function.Surjective Φ' := surj_of_li f' hli'
  let V' := LinearMap.ker Φ'
  -- cardinalities
  have hcardI : Fintype.card (Idx d0) = 1 + (d0 + d0 * (d0 + 1) / 2) := by
    simp only [Idx, Fintype.card_option, Fintype.card_sum, Fintype.card_fin, card_le_pairs]
    ring
  have hcardI' : Fintype.card (Idx d0) = d0 + Fintype.card (Idx' d0) := by
    have h := Fintype.card_congr ((Equiv.sumCongr (Equiv.ofInjective sqIdx hsq)
      (Equiv.refl (Idx' d0))).trans (Equiv.sumCompl (fun k => k ∈ Set.range (sqIdx (d0 := d0)))))
    rw [Fintype.card_sum, Fintype.card_fin] at h
    exact h.symm
  have hcard' : Fintype.card (Idx' d0) = 1 + d0 * (d0 + 1) / 2 := by omega
  have hfinV : Module.finrank ℝ V' = L := by
    rw [finrank_ker_of_surj Φ' hΦ', hcard', hLdef]
    omega
  -- the map ψ
  let g : Fin d0 → Fin N → ℝ := fun j n => X j n * X j n
  let ψ : V' →ₗ[ℝ] (Fin d0 → ℝ) := (Matrix.of g).mulVecLin ∘ₗ V'.subtype
  have hψ : Function.Surjective ψ := by
    intro c
    let τ : Idx d0 → ℝ := fun k => ∑ j, if k = sqIdx j then c j else 0
    obtain ⟨u0, hu0⟩ := hΦ τ
    have hu0V : u0 ∈ V' := by
      show Φ' u0 = 0
      funext k
      have h1 : Φ' u0 k = Φ u0 k.val := by
        simp only [Φ, Φ', mulVecLin_of_apply, f']
      rw [h1, hu0]
      simp only [τ, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      intro h
      exact k.2 ⟨j, h.symm⟩
    refine ⟨⟨u0, hu0V⟩, ?_⟩
    funext j
    have h1 : ψ ⟨u0, hu0V⟩ j = Φ u0 (sqIdx j) := by
      simp only [ψ, Φ, LinearMap.comp_apply, Submodule.subtype_apply, mulVecLin_of_apply, g, f, sqIdx,
        features]
    rw [h1, hu0]
    simp only [τ]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      rw [if_neg]
      intro h
      exact hj' (hsq h).symm
    · intro h
      exact absurd (Finset.mem_univ j) h
  obtain ⟨w, hw, hwpos⟩ := exists_pos_basis hfinV ψ hψ
  -- the vectors
  let u : Fin L → Fin N → ℝ := fun l => (w l : Fin N → ℝ)
  have hu_li : LinearIndependent ℝ u := hw.map' V'.subtype (Submodule.ker_subtype V')
  have hker : ∀ l (k : Idx' d0), ∑ n, f k.val n * u l n = 0 := by
    intro l k
    have h1 : Φ' (u l) = 0 := (w l).2
    have h2 := congrFun h1 k
    simpa [Φ', mulVecLin_of_apply, f'] using h2
  have hprops : ∀ l, (∑ n, u l n = 0) ∧ (∀ j, ∑ n, u l n * X j n = 0) ∧
      (∀ j j', j ≠ j' → ∑ n, u l n * (X j n * X j' n) = 0) ∧
      (∀ j, 0 < ∑ n, u l n * (X j n * X j n)) := by
    intro l
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hk : (none : Idx d0) ∉ Set.range (sqIdx (d0 := d0)) := by
        rintro ⟨j, hj⟩
        simp [sqIdx] at hj
      have h := hker l ⟨none, hk⟩
      simpa [f, features] using h
    · intro j
      have hk : (some (Sum.inl j) : Idx d0) ∉ Set.range (sqIdx (d0 := d0)) := by
        rintro ⟨j', hj'⟩
        simp [sqIdx] at hj'
      have h := hker l ⟨some (Sum.inl j), hk⟩
      simp only [f, features] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro n _
      ring
    · intro j j' hjj'
      rcases lt_or_gt_of_ne hjj' with hlt | hlt
      · have hk : (some (Sum.inr ⟨(j, j'), hlt.le⟩) : Idx d0) ∉ Set.range (sqIdx (d0 := d0)) := by
          rintro ⟨i, hi⟩
          simp only [sqIdx, Option.some.injEq, Sum.inr.injEq, Subtype.mk.injEq,
            Prod.mk.injEq] at hi
          exact hjj' (hi.1.symm.trans hi.2)
        have h := hker l ⟨some (Sum.inr ⟨(j, j'), hlt.le⟩), hk⟩
        simp only [f, features] at h
        rw [← h]
        apply Finset.sum_congr rfl
        intro n _
        ring
      · have hk : (some (Sum.inr ⟨(j', j), hlt.le⟩) : Idx d0) ∉ Set.range (sqIdx (d0 := d0)) := by
          rintro ⟨i, hi⟩
          simp only [sqIdx, Option.some.injEq, Sum.inr.injEq, Subtype.mk.injEq,
            Prod.mk.injEq] at hi
          exact hjj' (hi.2.symm.trans hi.1)
        have h := hker l ⟨some (Sum.inr ⟨(j', j), hlt.le⟩), hk⟩
        simp only [f, features] at h
        rw [← h]
        apply Finset.sum_congr rfl
        intro n _
        ring
    · intro j
      have h := hwpos l j
      have e : ψ (w l) j = ∑ n, g j n * u l n := by
        simp only [ψ, LinearMap.comp_apply, Submodule.subtype_apply, mulVecLin_of_apply, u]
      rw [e] at h
      calc (0 : ℝ) < ∑ n, g j n * u l n := h
        _ = ∑ n, u l n * (X j n * X j n) := by
          apply Finset.sum_congr rfl
          intro n _
          simp only [g]
          ring
  refine ⟨u, hu_li, hprops, ?_⟩
  intro m α hα i
  have hsum : ∀ h : Fin N → ℝ,
      ∑ n, (∑ l, α i l * u l n) * h n = ∑ l, α i l * ∑ n, u l n * h n := by
    intro h
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro n _
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hsum (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    apply Finset.sum_eq_zero
    intro l _
    rw [(hprops l).1, mul_zero]
  · intro j
    rw [hsum (fun n => X j n)]
    apply Finset.sum_eq_zero
    intro l _
    rw [(hprops l).2.1 j, mul_zero]
  · intro j j' hjj'
    rw [hsum (fun n => X j n * X j' n)]
    apply Finset.sum_eq_zero
    intro l _
    rw [(hprops l).2.2.1 j j' hjj', mul_zero]
  · intro j
    rw [hsum (fun n => X j n * X j n), Finset.mul_sum]
    have hL1 : 0 < L := by
      have hj := j.2
      have hT2 : d0 * (d0 + 1) / 2 * 2 = d0 * (d0 + 1) :=
        Nat.div_two_mul_two_of_even (Nat.even_mul_succ_self d0)
      have e1 : d0 * (d0 + 1) = d0 * d0 + d0 := by ring
      rw [hLdef]
      omega
    have hne : (Finset.univ : Finset (Fin L)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hL1⟩⟩
    apply Finset.sum_pos _ hne
    intro l _
    have h1 := hα i l
    have h2 := (hprops l).2.2.2 j
    calc (0 : ℝ) < κ * α i l * ∑ n, u l n * (X j n * X j n) := mul_pos h1 h2
      _ = κ * (α i l * ∑ n, u l n * (X j n * X j n)) := by ring
