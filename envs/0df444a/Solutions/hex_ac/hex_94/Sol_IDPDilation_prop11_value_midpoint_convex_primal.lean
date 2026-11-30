-- Prove2me | solution 1 for IDPDilation.prop11_value_midpoint_convex_primal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:32:24.743456+00:00
-- url     : https://prove2.me/submissions/bf070016-0282-44a2-9ea3-eaa77cef0753

import Theorems.hex_ed.hex_67.Thm_FourBlockIP_FPT_lemma_4
import Theorems.hex_6d.hex_de.Thm_IDPDilation_corollary_15
import Theorems.hex_2c.hex_3a.Thm_IDPDilation_prop11_primal_treedepth


namespace FourBlockIP.Thm2Aux
open FourBlockIP.FPT

theorem valueFn_eq_zero_offset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (f : SepConvexExt n) (r : Fin m → ℤ) (M : ℕ) (z : Fin m → ℤ) :
    valueFn A f r M z = valueFn A f (r + M • z) 0 0 := by
  simp [valueFn]

theorem midpoint_convex_of_idp (cls : MatrixClass) (M : ℕ)
    (hcls : ClosedUnderInvertingColumns cls) (hidp : IDPAfterDilation cls M)
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls)
    (r : Fin m → ℤ) (f : SepConvexExt n) (hfin : EverywhereFinite A f) :
    IntMidpointConvex (fun z => (valueFn A f r M z).toReal) := by
  intro z p
  have hfv : ∀ w : Fin m → ℤ, ∃ v : ℝ, valueFn A f r M w = (v : EReal) := by
    intro w
    obtain ⟨v, hv⟩ := hfin (r + M • w)
    exact ⟨v, by rw [valueFn_eq_zero_offset, hv]⟩
  by_cases hp : p = 0
  · subst hp; simp
  obtain ⟨v0, h0⟩ := hfv z
  obtain ⟨v1, h1⟩ := hfv (z - p)
  obtain ⟨v2, h2⟩ := hfv (z + p)
  simp only [h0, h1, h2, EReal.toReal_coe]
  have hpv : castVec p ≠ 0 := by
    intro h; apply hp; funext j
    have := congrFun h j
    simpa [castVec] using this
  let L : AffineSubspace ℝ (Fin m → ℝ) :=
    AffineSubspace.mk' (castVec z) (Submodule.span ℝ {castVec p})
  have hL : Module.finrank ℝ L.direction = 1 := by
    have hd : L.direction = Submodule.span ℝ {castVec p} := AffineSubspace.direction_mk' _ _
    rw [hd]
    exact finrank_span_singleton hpv
  obtain ⟨F, hF, hFeq⟩ := ((lemma_4 cls M hcls).1 hidp) m n A hA f r L hL
  have memL : ∀ c : ℤ, z + c • p ∈ {w : Fin m → ℤ | castVec w ∈ L} := by
    intro c
    simp only [Set.mem_setOf_eq, L, AffineSubspace.mem_mk']
    have : castVec (z + c • p) -ᵥ castVec z = (c : ℝ) • castVec p := by
      funext j; simp [castVec]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have e1 : z - p = z + (-1 : ℤ) • p := by simp [sub_eq_add_neg]
  have e2 : z + p = z + (1 : ℤ) • p := by simp
  have e0 : z = z + (0 : ℤ) • p := by simp
  have F1 : F (castVec (z - p)) = (v1 : EReal) := by
    rw [hFeq _ (e1 ▸ memL (-1)), h1]
  have F2 : F (castVec (z + p)) = (v2 : EReal) := by
    rw [hFeq _ (e2 ▸ memL 1), h2]
  have F0 : F (castVec z) = (v0 : EReal) := by
    rw [hFeq _ (e0 ▸ memL 0), h0]
  have m1 : (castVec (z - p), v1) ∈ {q : (Fin m → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)} := by
    simp [F1]
  have m2 : (castVec (z + p), v2) ∈ {q : (Fin m → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)} := by
    simp [F2]
  have hmid := hF m1 m2 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hpt : (1/2 : ℝ) • (castVec (z - p), v1) + (1/2 : ℝ) • (castVec (z + p), v2) =
      (castVec z, (v1 + v2) / 2) := by
    ext j
    · simp [castVec]; ring
    · simp; ring
  rw [hpt] at hmid
  simp only [Set.mem_setOf_eq, F0] at hmid
  exact_mod_cast hmid

end FourBlockIP.Thm2Aux

namespace IDPDilation.P11PAux
open FourBlockIP.FPT

theorem invert_td {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j0 : Fin n) {d : ℕ} {S : Finset (Fin n)}
    (h : DualTDLe A.transpose d S) : DualTDLe (invertColumn A j0).transpose d S := by
  induction h with
  | empty d => exact DualTDLe.empty _
  | split d S T hd hS hT hsep _ _ ih1 ih2 =>
    refine DualTDLe.split _ S T hd hS hT ?_ ih1 ih2
    intro i hi i' hi' j
    simp only [Matrix.transpose_apply, invertColumn]
    rcases hsep i hi i' hi' j with h | h <;> simp only [Matrix.transpose_apply] at h <;>
      [left; right] <;> split_ifs <;> simp [h]
  | remove d S i hi _ ih => exact DualTDLe.remove _ S i hi ih

end IDPDilation.P11PAux

open FourBlockIP.FPT IDPDilation in
theorem solution (d Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      DualTDLe A.transpose d Finset.univ →
      ∀ (r0 : Fin m → ℤ) (fbar : SepConvexExt (n + m)), EverywhereFinite (augment A) fbar →
        IntMidpointConvex (fun z => (valueFn (augment A) fbar r0 M z).toReal) := by
  obtain ⟨M, hM0, hidp⟩ := IDPDilation.corollary_15 (d + 1) (max Δ 1)
  refine ⟨M, hM0, fun {m n} A hA hd r0 fbar hfin => ?_⟩
  let cls : MatrixClass := {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ ((max Δ 1 : ℕ) : ℤ)) ∧
      IDPDilation.DualTDLe S.2.2.transpose (d + 1) Finset.univ}
  have hcls : ClosedUnderInvertingColumns cls := by
    intro m' n' A' hA' j
    obtain ⟨hb, ht⟩ := hA'
    refine ⟨fun a c => ?_, IDPDilation.P11PAux.invert_td A' j ht⟩
    simp only [invertColumn]
    split_ifs
    · rw [abs_neg]; exact hb a c
    · exact hb a c
  have hmem : (⟨m, n + m, augment A⟩ : SizedMatrix) ∈ cls := by
    refine ⟨fun i j => ?_, (IDPDilation.prop11_primal_treedepth A d hd).2⟩
    show |augment A i j| ≤ _
    unfold augment
    split_ifs
    · exact (hA _ _).trans (by exact_mod_cast le_max_left Δ 1)
    · simp
    · simp
  exact FourBlockIP.Thm2Aux.midpoint_convex_of_idp cls M hcls hidp (augment A) hmem r0 fbar hfin
