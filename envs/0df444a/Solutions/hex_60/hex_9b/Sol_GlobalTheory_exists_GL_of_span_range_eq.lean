-- Prove2me | solution 1 for GlobalTheory.exists_GL_of_span_range_eq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:47:43.557978+00:00
-- url     : https://prove2.me/submissions/3d79362e-7fbb-4c06-a0be-5d04413f7407

import Definitions.hex_4a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGLOfSpanRangeEqLocalRing
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators Matrix
open GlobalTheory
namespace L3
lemma sr {k : Type*} [Field k] {n : ℕ} (A B : Matrix (Fin n) (Fin n) k) :
    ∃ T : Matrix (Fin n) (Fin n) k, (A + T * (1 - B * A)).det ≠ 0 := by
  classical
  set C : Matrix (Fin n) (Fin n) k := 1 - B * A with hC
  set a := Matrix.toLin' A with ha
  set c := Matrix.toLin' C with hc
  set W := LinearMap.ker a with hW
  have cW : ∀ x ∈ W, c x = x := by
    intro x hx
    have : A.mulVec x = 0 := LinearMap.mem_ker.mp hx
    simp [hc, hC, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, this]
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range a)
  have hdim : Module.finrank k W = Module.finrank k U := by
    have h1 := LinearMap.finrank_range_add_finrank_ker a
    have h2 := Submodule.finrank_add_eq_of_isCompl hU
    rw [← hW] at h1
    omega
  let f : W ≃ₗ[k] U := LinearEquiv.ofFinrankEq _ _ hdim
  obtain ⟨Z, hZ⟩ := Submodule.exists_isCompl W
  let g : (Fin n → k) →ₗ[k] (Fin n → k) := U.subtype ∘ₗ f.toLinearMap ∘ₗ Submodule.projectionOnto W Z hZ
  have gU : ∀ y, g y ∈ U := fun y => (f (Submodule.projectionOnto W Z hZ y)).2
  have hg : ∀ x (hx : x ∈ W), g x = (f ⟨x, hx⟩ : Fin n → k) := by
    intro x hx
    simp only [g, LinearMap.comp_apply]
    rw [show Submodule.projectionOnto W Z hZ x = ⟨x, hx⟩ from Submodule.projectionOnto_apply_left hZ ⟨x, hx⟩]
    rfl
  set T := LinearMap.toMatrix' g with hT
  refine ⟨T, ?_⟩
  have hinj : Function.Injective (Matrix.toLin' (A + T * C)) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have h0 : a x + g (c x) = 0 := by
      have : Matrix.toLin' (A + T * C) x = a x + g (c x) := by
        rw [map_add, Matrix.toLin'_mul, hT, Matrix.toLin'_toMatrix']
        rfl
      rw [← this]; exact hx
    have h1 : a x ∈ U := by
      have : a x = -g (c x) := eq_neg_of_add_eq_zero_left h0
      rw [this]; exact U.neg_mem (gU _)
    have h2 : a x = 0 := by
      have := Submodule.disjoint_def.mp hU.disjoint (a x) ⟨x, rfl⟩ h1
      exact this
    have h3 : x ∈ W := h2
    rw [h2, zero_add, cW x h3, hg x h3] at h0
    have : f ⟨x, h3⟩ = 0 := Subtype.ext h0
    have := (LinearEquiv.map_eq_zero_iff f).mp this
    simpa using congrArg Subtype.val this
  rw [← LinearMap.det_toLin']
  intro h
  have := LinearMap.bot_lt_ker_of_det_eq_zero h
  rw [LinearMap.ker_eq_bot.mpr hinj] at this
  exact lt_irrefl _ this
end L3

theorem _root_.solution : ∀ (O M : Type) [CommRing O] [IsLocalRing O] [AddCommGroup M]
    [Module O M] (n : ℕ) (x y : Fin n → M),
    Submodule.span O (Set.range x) = Submodule.span O (Set.range y) →
    ∃ h : GL (Fin n) O, ∀ i, y i = ∑ j, (h : Matrix (Fin n) (Fin n) O) i j • x j  := by
  intro O M _ _ _ _ n x y h
  classical
  have hy : ∀ i, y i ∈ Submodule.span O (Set.range x) := fun i => h ▸ Submodule.subset_span ⟨i, rfl⟩
  have hx : ∀ i, x i ∈ Submodule.span O (Set.range y) := fun i => h.symm ▸ Submodule.subset_span ⟨i, rfl⟩
  simp only [Submodule.mem_span_range_iff_exists_fun] at hx hy
  choose G hG using hx
  choose H hH using hy
  let Hm : Matrix (Fin n) (Fin n) O := Matrix.of H
  let Gm : Matrix (Fin n) (Fin n) O := Matrix.of G
  set π := IsLocalRing.residue O
  obtain ⟨T0, hT0⟩ := L3.sr (Hm.map π) (Gm.map π)
  have hs : Function.Surjective π := IsLocalRing.residue_surjective
  choose lift hlift using hs
  let T : Matrix (Fin n) (Fin n) O := T0.map lift
  let N := Hm + T * (1 - Gm * Hm)
  have hN : IsUnit N.det := by
    have hm : π N.det = (Hm.map π + T0 * (1 - Gm.map π * Hm.map π)).det := by
      rw [RingHom.map_det]
      congr 1
      have hT : π.mapMatrix T = T0 := by
        ext i j; simp [T, hlift]
      simp only [N, map_add, map_mul, map_sub, map_one, hT]
      rfl
    by_contra hu
    apply hT0
    rw [← hm]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hu
  have act : ∀ (A B : Matrix (Fin n) (Fin n) O) (v : Fin n → M),
      (fun i => ∑ j, (A * B) i j • v j) = fun i => ∑ l, A i l • ∑ j, B l j • v j := by
    intro A B v
    funext i
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  have hGH : ∀ i, ∑ j, (Gm * Hm) i j • x j = x i := by
    intro i
    rw [congrFun (act Gm Hm x) i]
    simp only [Hm, Gm, Matrix.of_apply, hH, hG]
  have h1 : ∀ i, ∑ j, (1 - Gm * Hm) i j • x j = 0 := by
    intro i
    simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, hGH]
    simp [Matrix.one_apply, ite_smul]
  refine ⟨Matrix.GeneralLinearGroup.mk'' N hN, fun i => ?_⟩
  change y i = ∑ j, N i j • x j
  simp only [N, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  rw [congrFun (act T (1 - Gm * Hm) x) i]
  simp only [h1, smul_zero, Finset.sum_const_zero, add_zero]
  exact (hH i).symm
