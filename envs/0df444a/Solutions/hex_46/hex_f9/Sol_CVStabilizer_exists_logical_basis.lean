-- Prove2me | solution 1 for CVStabilizer.exists_logical_basis
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:48:52.496755+00:00
-- url     : https://prove2.me/submissions/290e9efd-c8cc-41d0-b8a5-5ba7d82b849f

import Mathlib
import Definitions.hex_d7.hex_7e.Def_CVStabilizer_Weyl

open CVStabilizer Module LinearMap.BilinForm

namespace CVLogicalBasis

theorem omega_self (n : ℕ) (v : PhaseSpace n) : omega n v v = 0 := by simp

theorem omega_antisymm (n : ℕ) (v w : PhaseSpace n) : omega n w v = -omega n v w := by
  simp only [omega_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem omega_isRefl (n : ℕ) : (omega n).IsRefl := fun v w h => by
  rw [omega_antisymm, h, neg_zero]

theorem omega_sepLeft (n : ℕ) (v : PhaseSpace n) (hv : ∀ y, omega n v y = 0) : v = 0 := by
  have h1 : ∀ i, v.2 i = 0 := fun i => by
    have := hv (Pi.single i 1, 0)
    simpa [Pi.single_apply] using this
  have h2 : ∀ i, v.1 i = 0 := fun i => by
    have := hv (0, Pi.single i 1)
    simpa [Pi.single_apply] using this
  ext i <;> simp [h1, h2]

theorem omega_nondeg (n : ℕ) : (omega n).Nondegenerate :=
  ⟨fun v hv => omega_sepLeft n v hv,
    fun v hv => omega_sepLeft n v fun y => by rw [omega_antisymm n y v, hv, neg_zero]⟩

theorem linIndep_of_rel (n m : ℕ) (x z : Fin m → PhaseSpace n)
    (hxx : ∀ i j, omega n (x i) (x j) = 0) (hzz : ∀ i j, omega n (z i) (z j) = 0)
    (hxz : ∀ i j, omega n (x i) (z j) = if i = j then 1 else 0) :
    LinearIndependent ℝ (Sum.elim x z) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hzx : ∀ i j, omega n (z j) (x i) = -(if i = j then 1 else 0) := fun i j => by
    rw [omega_antisymm, hxz]
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr] at hg
  have ha : ∀ j, g (Sum.inl j) = 0 := fun j => by
    have := congrArg (omega n (z j)) hg
    simpa [-omega_apply, map_sum, hzz, hzx] using this
  have hb : ∀ j, g (Sum.inr j) = 0 := fun j => by
    have := congrArg (omega n (x j)) hg
    simpa [-omega_apply, map_sum, hxx, hxz] using this
  rintro (j | j)
  exacts [ha j, hb j]

theorem symp_basis (n : ℕ) : ∀ (m : ℕ) (C : Submodule ℝ (PhaseSpace n)),
    finrank ℝ C = 2 * m → C ⊓ (omega n).orthogonal C = ⊥ →
    ∃ x z : Fin m → PhaseSpace n, (∀ i, x i ∈ C ∧ z i ∈ C) ∧
      (∀ i j, omega n (x i) (x j) = 0 ∧ omega n (z i) (z j) = 0 ∧
        omega n (x i) (z j) = if i = j then 1 else 0) ∧
      Submodule.span ℝ (Set.range (Sum.elim x z)) = C := by
  intro m
  induction m with
  | zero =>
    intro C hC _
    refine ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    rw [Nat.mul_zero, Submodule.finrank_eq_zero] at hC
    rw [hC]
    simp [Set.range_eq_empty]
  | succ m ih =>
    intro C hC hnd
    obtain ⟨x0, hcC, hc0⟩ : ∃ c ∈ C, c ≠ 0 :=
      Submodule.exists_mem_ne_zero_of_ne_bot (by rintro rfl; simp at hC)
    obtain ⟨d, hdC, hcd⟩ : ∃ d ∈ C, omega n x0 d ≠ 0 := by
      by_contra h
      push_neg at h
      apply hc0
      have : x0 ∈ C ⊓ (omega n).orthogonal C := by
        refine ⟨hcC, (mem_orthogonal_iff).2 fun d hd => ?_⟩
        show omega n d x0 = 0
        rw [omega_antisymm, h d hd, neg_zero]
      rw [hnd] at this
      exact this
    set z0 := (omega n x0 d)⁻¹ • d with hz0
    have h00 : omega n x0 z0 = 1 := by
      rw [hz0, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hcd
    have h00' : omega n z0 x0 = -1 := by rw [omega_antisymm, h00]
    have hz0C : z0 ∈ C := C.smul_mem _ hdC
    set P : Submodule ℝ (PhaseSpace n) := Submodule.span ℝ {x0, z0} with hP
    set C' : Submodule ℝ (PhaseSpace n) := C ⊓ (omega n).orthogonal P with hC'
    have memC' : ∀ v, v ∈ C' ↔ v ∈ C ∧ omega n x0 v = 0 ∧ omega n z0 v = 0 := by
      intro v
      constructor
      · rintro ⟨hv, ho⟩
        replace ho := mem_orthogonal_iff.1 ho
        exact ⟨hv, ho x0 (Submodule.subset_span (by simp)),
          ho z0 (Submodule.subset_span (by simp))⟩
      · rintro ⟨hv, h1, h2⟩
        refine ⟨hv, (mem_orthogonal_iff).2 fun p hp => ?_⟩
        obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hp
        show omega n (s • x0 + t • z0) v = 0
        simp [-omega_apply, h1, h2]
    have hPC : P ≤ C := by
      rw [hP, Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hcC, hz0C⟩
    have hsup : P ⊔ C' = C := by
      refine le_antisymm (sup_le hPC inf_le_left) fun v hv => ?_
      rw [Submodule.mem_sup]
      refine ⟨(-(omega n z0 v)) • x0 + (omega n x0 v) • z0,
        Submodule.mem_span_pair.2 ⟨_, _, rfl⟩,
        v + (omega n z0 v) • x0 - (omega n x0 v) • z0, ?_, by module⟩
      rw [memC']
      refine ⟨C.sub_mem (C.add_mem hv (C.smul_mem _ hcC)) (C.smul_mem _ hz0C), ?_, ?_⟩
      · simp [-omega_apply, h00, omega_self]
      · simp [-omega_apply, h00', omega_self]
    have hinf : P ⊓ C' = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨hvP, hvC'⟩
      obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hvP
      obtain ⟨-, h1, h2⟩ := (memC' _).1 hvC'
      simp [-omega_apply, h00, h00', omega_self] at h1 h2
      simp [h1, h2]
    have hP2 : finrank ℝ P = 2 := by
      have hli : LinearIndependent ℝ ![x0, z0] := by
        rw [LinearIndependent.pair_iff]
        intro s t hst
        have e1 := congrArg (omega n x0) hst
        have e2 := congrArg (omega n z0) hst
        simp [-omega_apply, h00, h00', omega_self] at e1 e2
        exact ⟨e2, e1⟩
      have := finrank_span_eq_card hli
      rw [Fintype.card_fin, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
        Set.union_empty, Set.singleton_union] at this
      rw [hP]
      convert this using 3
    have hfC' : finrank ℝ C' = 2 * m := by
      have := Submodule.finrank_sup_add_finrank_inf_eq P C'
      rw [hsup, hinf, finrank_bot, hP2, hC] at this
      omega
    have hndC' : C' ⊓ (omega n).orthogonal C' = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨hvC', hvo⟩
      rw [← hnd]
      refine ⟨hvC'.1, (mem_orthogonal_iff).2 fun w hw => ?_⟩
      rw [← hsup, Submodule.mem_sup] at hw
      obtain ⟨p, hp, c', hc', rfl⟩ := hw
      show omega n (p + c') v = 0
      rw [map_add, LinearMap.add_apply]
      have e1 : omega n p v = 0 := (mem_orthogonal_iff.1 hvC'.2) p hp
      have e2 : omega n c' v = 0 := (mem_orthogonal_iff.1 hvo) c' hc'
      rw [e1, e2, add_zero]
    obtain ⟨x', z', hmem, hrel, hspan⟩ := ih C' hfC' hndC'
    have hx' : ∀ i, omega n x0 (x' i) = 0 ∧ omega n z0 (x' i) = 0 :=
      fun i => ((memC' _).1 (hmem i).1).2
    have hz' : ∀ i, omega n x0 (z' i) = 0 ∧ omega n z0 (z' i) = 0 :=
      fun i => ((memC' _).1 (hmem i).2).2
    refine ⟨Fin.cons x0 x', Fin.cons z0 z', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ⟨hcC, hz0C⟩ (fun i => ?_) i
      simp only [Fin.cons_succ]
      exact ⟨((memC' _).1 (hmem i).1).1, ((memC' _).1 (hmem i).2).1⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [-omega_apply, omega_self, h00]
      · simp [-omega_apply, (hx' j).1, (hz' j).2, (hz' j).1, (Fin.succ_ne_zero j).symm]
      · simp only [Fin.cons_succ, Fin.cons_zero]
        rw [omega_antisymm n x0 (x' i), omega_antisymm n z0 (z' i), omega_antisymm n z0 (x' i)]
        simp [-omega_apply, (hx' i).1, (hz' i).2, (hx' i).2, (Fin.succ_ne_zero i)]
      · simp only [Fin.cons_succ, Fin.succ_inj]
        exact hrel i j
    · refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨(i | i), rfl⟩
        · refine Fin.cases hcC (fun i => ?_) i
          simpa using ((memC' _).1 (hmem i).1).1
        · refine Fin.cases hz0C (fun i => ?_) i
          simpa using ((memC' _).1 (hmem i).2).1
      · rw [← hsup]
        refine sup_le ?_ ?_
        · rw [hP, Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
          exact ⟨Submodule.subset_span ⟨Sum.inl 0, by simp⟩,
            Submodule.subset_span ⟨Sum.inr 0, by simp⟩⟩
        · rw [← hspan]
          refine Submodule.span_mono ?_
          rintro _ ⟨(i | i), rfl⟩
          · exact ⟨Sum.inl i.succ, by simp⟩
          · exact ⟨Sum.inr i.succ, by simp⟩

end CVLogicalBasis

open CVLogicalBasis in
theorem solution (n k : ℕ) (u : Fin k → CVStabilizer.PhaseSpace n)
    (hu : LinearIndependent ℝ u) (hiso : ∀ i j, CVStabilizer.omega n (u i) (u j) = 0) :
    let W : Submodule ℝ (CVStabilizer.PhaseSpace n) := Submodule.span ℝ (Set.range u)
    let Wω : Submodule ℝ (CVStabilizer.PhaseSpace n) := (CVStabilizer.omega n).orthogonal W
    ∃ x z : Fin (n - k) → CVStabilizer.PhaseSpace n,
      (∀ i, x i ∈ Wω ∧ z i ∈ Wω) ∧
      (∀ i j, CVStabilizer.omega n (x i) (x j) = 0 ∧ CVStabilizer.omega n (z i) (z j) = 0 ∧
        CVStabilizer.omega n (x i) (z j) = if i = j then 1 else 0) ∧
      LinearIndependent ℝ (Sum.elim u (Sum.elim x z)) ∧
      Submodule.span ℝ (Set.range (Sum.elim u (Sum.elim x z))) = Wω := by
  intro W Wω
  have hu' : ∀ i, u i ∈ Wω := by
    intro i
    refine (mem_orthogonal_iff).2 fun w hw => ?_
    show omega n w (u i) = 0
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      exact hiso j i
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  have hWle : W ≤ Wω := Submodule.span_le.2 (Set.range_subset_iff.2 hu')
  have hV : finrank ℝ (PhaseSpace n) = 2 * n := by simp; ring
  have hfW : finrank ℝ W = k := by
    rw [finrank_span_eq_card hu, Fintype.card_fin]
  have hfWo : finrank ℝ Wω = 2 * n - k := by
    rw [finrank_orthogonal (omega_nondeg n), hV, hfW]
  have hkn : k ≤ n := by
    have := Submodule.finrank_mono hWle
    omega
  have hWoo : (omega n).orthogonal Wω = W :=
    orthogonal_orthogonal (omega_nondeg n) (omega_isRefl n) W
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl W
  set C : Submodule ℝ (PhaseSpace n) := D ⊓ Wω with hCdef
  have hsup : W ⊔ C = Wω := by
    rw [hCdef, ← sup_inf_assoc_of_le D hWle, hD.sup_eq_top, top_inf_eq]
  have hinf : W ⊓ C = ⊥ :=
    eq_bot_iff.2 (le_trans (inf_le_inf_left _ inf_le_left) hD.inf_eq_bot.le)
  have hfC : finrank ℝ C = 2 * (n - k) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq W C
    rw [hsup, hinf, finrank_bot, hfWo, hfW] at this
    omega
  have hndC : C ⊓ (omega n).orthogonal C = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvC, hvo⟩
    rw [← hinf]
    refine ⟨?_, hvC⟩
    rw [← hWoo]
    refine (mem_orthogonal_iff).2 fun w hw => ?_
    rw [← hsup, Submodule.mem_sup] at hw
    obtain ⟨a, ha, c, hc, rfl⟩ := hw
    show omega n (a + c) v = 0
    rw [map_add, LinearMap.add_apply]
    have e1 : omega n a v = 0 := (mem_orthogonal_iff.1 hvC.2) a ha
    have e2 : omega n c v = 0 := (mem_orthogonal_iff.1 hvo) c hc
    rw [e1, e2, add_zero]
  obtain ⟨x, z, hmem, hrel, hspan⟩ := symp_basis n (n - k) C hfC hndC
  refine ⟨x, z, fun i => ⟨(hmem i).1.2, (hmem i).2.2⟩, hrel, ?_, ?_⟩
  · refine hu.sum_type (linIndep_of_rel n _ x z (fun i j => (hrel i j).1)
      (fun i j => (hrel i j).2.1) (fun i j => (hrel i j).2.2)) ?_
    rw [hspan]
    exact disjoint_iff.2 hinf
  · rw [Set.Sum.elim_range, Submodule.span_union, hspan]
    exact hsup
