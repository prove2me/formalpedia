-- Prove2me | solution 1 for SubspaceConv.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:15:40.455206+00:00
-- url     : https://prove2.me/submissions/546e89d6-5ba8-4d4d-8f36-15c2425ef223

import Mathlib
import Definitions.hex_4b.hex_11.Def_SubspaceConv_SubLE
import Definitions.hex_c9.hex_d2.Def_SubspaceConv_cosetSum
import Definitions.hex_ed.hex_30.Def_SubspaceConv_annih
import Definitions.hex_71.hex_55.Def_SubspaceConv_fourier



lemma subspaceConv_preimage_subset_iff {F : Type} [Field F] {d : ℕ}
    {B D : Submodule F (Fin d → F)} (hB : B ≤ D) (c' : (Fin d → F) ⧸ B)
    (c : (Fin d → F) ⧸ D) :
    (B.mkQ ⁻¹' {c'} ⊆ D.mkQ ⁻¹' {c}) ↔ Submodule.mapQ B D LinearMap.id hB c' = c := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective B c'
  constructor
  · intro hsub
    have hx : x ∈ B.mkQ ⁻¹' {Submodule.Quotient.mk x} := rfl
    simpa using (hsub hx).symm.symm
  · intro hc y hy
    simp only [Set.mem_preimage, Submodule.mkQ_apply, Set.mem_singleton_iff,
      Submodule.Quotient.eq] at hy ⊢
    rw [← hc]
    simp only [Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.eq]
    exact hB hy

lemma subspaceConv_annihEval_mono {F : Type} [Field F] {d : ℕ}
    {B D : Submodule F (Fin d → F)} (hB : B ≤ D) (lam : SubspaceConv.annih D) (c' : (Fin d → F) ⧸ B) :
    SubspaceConv.annihEval (SubspaceConv.annihMono hB lam) c' = SubspaceConv.annihEval lam (Submodule.mapQ B D LinearMap.id hB c') := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective B c'
  rfl

open Classical in
theorem solution (F : Type) [Field F] [Fintype F] [DecidableEq F] {S : Type*} [CommRing S]
    (ψ : F → S) (d ℓ : ℕ) (h : (B : SubspaceConv.SubLE F d ℓ) → (Fin d → F) ⧸ B.1 → S)
    (D : SubspaceConv.SubLE F d ℓ) (lam : SubspaceConv.annih D.1) :
    SubspaceConv.fourier ψ (SubspaceConv.cosetSum h D) lam =
      ∑ B : SubspaceConv.SubLE F d ℓ,
        if hB : B.1 ≤ D.1 then SubspaceConv.fourier ψ (h B) (SubspaceConv.annihMono hB lam) else 0 := by
  unfold SubspaceConv.fourier SubspaceConv.cosetSum
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs with hB
  · simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp_rw [subspaceConv_preimage_subset_iff hB, subspaceConv_annihEval_mono hB]
    rw [Finset.sum_ite_eq]
    simp
  · simp
