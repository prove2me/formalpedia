-- Prove2me | solution 1 for DbarRegularity.exists_bound_iteratedFDeriv_comp_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T10:10:08.401484+00:00
-- url     : https://prove2.me/submissions/bf36c858-f7ff-4e6e-98b3-2edb1b173830

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded
import Theorems.hex_5f.hex_bb.Thm_DbarRegularity_exists_bound_iteratedFDeriv_prodMk_of_isCompact
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Operator.Prod



set_option autoImplicit false

namespace DbarRegularity

open Metric Set Filter Topology
open scoped Nat

noncomputable section

namespace UJUF

lemma norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (x : E) (i : ℕ)
    (hi : 1 ≤ i) : ‖iteratedFDeriv ℝ i L x‖ ≤ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have hd : fderiv ℝ L = fun _ => L := funext fun y => L.fderiv
  rw [hd]
  rcases k with _ | k
  · rw [norm_iteratedFDeriv_zero]; exact hL
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem main {Λ T E F : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Λ × T × E → F) (n : ℕ)
    (K : Set T) (hK : IsCompact K) (p₀ : Λ) (e₀ : E)
    (hG : ∀ t ∈ K, ContDiffAt ℝ n G (p₀, t, e₀)) (C : ℝ) :
    ∃ δ > 0, ∃ M : ℝ, ∀ j : Λ × E → T, ∀ x ∈ ball (p₀, e₀) δ, ContDiffAt ℝ n j x → j x ∈ K →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i j x‖ ≤ C) →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun w : Λ × E => G (w.1, j w, w.2)) x‖ ≤ M := by
  -- the open set where `G` is `Cⁿ`
  set O : Set (Λ × T × E) := {y | ContDiffAt ℝ n G y} with hOdef
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun y hy =>
    (show ContDiffAt ℝ n G y from hy).eventually (by simp)
  have hGO : ContDiffOn ℝ n G O := fun y hy => (show ContDiffAt ℝ n G y from hy).contDiffWithinAt
  -- a uniform neighbourhood of the slice `{p₀} × K × {e₀}`
  have hS : IsCompact ((fun t : T => (p₀, t, e₀)) '' K) :=
    hK.image (by fun_prop)
  obtain ⟨δ₁, hδ₁, hth⟩ := hS.exists_thickening_subset_open hO (by
    rintro _ ⟨t, ht, rfl⟩; exact hG t ht)
  -- uniform bounds on the derivatives of `G` there
  set U : Set (T × (Λ × T × E)) := {q | (q.2.1, q.1 + q.2.2.1, q.2.2.2) ∈ O} with hUdef
  have hU : IsOpen U := hO.preimage (by fun_prop)
  have hfU : ContDiffOn ℝ n (fun q : T × (Λ × T × E) => G (q.2.1, q.1 + q.2.2.1, q.2.2.2)) U := by
    intro q hq
    have hq' : ContDiffAt ℝ n G (q.2.1, q.1 + q.2.2.1, q.2.2.2) := hq
    exact (hq'.comp q (by fun_prop)).contDiffWithinAt
  obtain ⟨δ₂, hδ₂, M₁, hM₁⟩ := exists_bound_iteratedFDeriv_prodMk_of_isCompact U hU n
    (fun q : T × (Λ × T × E) => G (q.2.1, q.1 + q.2.2.1, q.2.2.2)) hfU K hK (p₀, 0, e₀)
    (fun z hz => by simpa [hUdef, hOdef] using hG z hz)
  have hbound : ∀ z ∈ K, ∀ p : Λ, ∀ e : E, dist (p, e) (p₀, e₀) < δ₂ → ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m G (p, z, e)‖ ≤ M₁ := by
    intro z hz p e hpe m hm
    have hball : ((p, 0, e) : Λ × T × E) ∈ ball (p₀, 0, e₀) δ₂ := by
      rw [mem_ball]; simp only [Prod.dist_eq, dist_self] at hpe ⊢
      exact lt_of_le_of_lt (max_le_max le_rfl (max_le (dist_nonneg) le_rfl)) (by
        rcases le_total (dist p p₀) (dist e e₀) with h | h <;>
          simp_all [max_eq_right, max_eq_left])
    have h := hM₁ z hz _ hball m hm
    have hfun : (fun y : Λ × T × E => G (y.1, z + y.2.1, y.2.2)) =
        fun y => G (y + ((0 : Λ), z, (0 : E))) := by
      funext y
      obtain ⟨a, b, c⟩ := y
      show G (a, z + b, c) = G ((a, b, c) + ((0 : Λ), z, (0 : E)))
      rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, add_comm]
    rw [hfun, iteratedFDeriv_comp_add_right] at h
    simpa using h
  set δ := min δ₁ δ₂ with hδ
  set D := max 1 C with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨δ, lt_min hδ₁ hδ₂, n ! * max M₁ 0 * D ^ n, ?_⟩
  intro j x hx hj hjK hjD m hm
  have hxδ : dist x (p₀, e₀) < δ := hx
  set Fm : Λ × E → Λ × T × E := fun w => (w.1, j w, w.2) with hFm
  have hFc : ContDiffAt ℝ n Fm x := contDiffAt_fst.prodMk (hj.prodMk contDiffAt_snd)
  have hFx : Fm x ∈ O := by
    apply hth
    rw [mem_thickening_iff]
    refine ⟨(p₀, j x, e₀), ⟨j x, hjK, rfl⟩, ?_⟩
    have : dist (Fm x) (p₀, j x, e₀) = dist x (p₀, e₀) := by
      simp only [hFm, Prod.dist_eq, dist_self]
      rcases le_total (dist x.1 p₀) (dist x.2 e₀) with h | h <;>
        simp [max_eq_right, max_eq_left, h, dist_nonneg]
    rw [this]; exact lt_of_lt_of_le hxδ (min_le_left _ _)
  obtain ⟨u, hu, hFu⟩ := hFc.contDiffOn le_rfl (by simp)
  set s := interior (u ∩ Fm ⁻¹' O) with hs
  have hxs : x ∈ s :=
    mem_interior_iff_mem_nhds.2 (inter_mem hu (hFc.continuousAt.preimage_mem_nhds
      (hO.mem_nhds hFx)))
  have hso : IsOpen s := isOpen_interior
  have hFs : ContDiffOn ℝ n Fm s := hFu.mono (interior_subset.trans inter_subset_left)
  have hmaps : MapsTo Fm s O := fun w hw => (interior_subset hw).2
  have key := norm_iteratedFDerivWithin_comp_le (n := m) (N := n) hGO hFs
    (by exact_mod_cast hm) hO.uniqueDiffOn hso.uniqueDiffOn hmaps hxs (C := max M₁ 0) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hO hFx]
      refine (hbound (j x) hjK x.1 x.2 ?_ i (hi.trans hm)).trans (le_max_left _ _)
      exact lt_of_lt_of_le hxδ (min_le_right _ _))
    (fun i hi1 hi => by
      rw [iteratedFDerivWithin_of_isOpen i hso hxs]
      have hin : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hi.trans hm
      have e1 : iteratedFDeriv ℝ i Fm x = (iteratedFDeriv ℝ i (fun w : Λ × E => w.1) x).prod
          (iteratedFDeriv ℝ i (fun w : Λ × E => (j w, w.2)) x) :=
        iteratedFDeriv_prodMk contDiffAt_fst (hj.prodMk contDiffAt_snd) hin
      have e2 : iteratedFDeriv ℝ i (fun w : Λ × E => (j w, w.2)) x =
          (iteratedFDeriv ℝ i j x).prod (iteratedFDeriv ℝ i (fun w : Λ × E => w.2) x) :=
        iteratedFDeriv_prodMk hj contDiffAt_snd hin
      have hfst : ‖iteratedFDeriv ℝ i (fun w : Λ × E => w.1) x‖ ≤ 1 :=
        norm_iteratedFDeriv_clm_le (ContinuousLinearMap.fst ℝ Λ E)
          (ContinuousLinearMap.norm_fst_le ℝ Λ E) x i hi1
      have hsnd : ‖iteratedFDeriv ℝ i (fun w : Λ × E => w.2) x‖ ≤ 1 :=
        norm_iteratedFDeriv_clm_le (ContinuousLinearMap.snd ℝ Λ E)
          (ContinuousLinearMap.norm_snd_le ℝ Λ E) x i hi1
      rw [e1, e2, ContinuousMultilinearMap.opNorm_prod, ContinuousMultilinearMap.opNorm_prod]
      refine le_trans ?_ (le_self_pow₀ hD1 (by omega))
      refine max_le (hfst.trans hD1) (max_le ((hjD i hi1 (hi.trans hm)).trans
        (le_max_right _ _)) (hsnd.trans hD1)))
  rw [iteratedFDerivWithin_of_isOpen m hso hxs] at key
  refine key.trans ?_
  have h0 : 0 ≤ max M₁ 0 := le_max_right _ _
  have hfac : (m ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hm
  have hpow : D ^ m ≤ D ^ n := pow_le_pow_right₀ hD1 hm
  have hDm : 0 ≤ D ^ m := pow_nonneg (le_trans zero_le_one hD1) m
  calc (m ! : ℝ) * max M₁ 0 * D ^ m ≤ n ! * max M₁ 0 * D ^ m := by gcongr
    _ ≤ n ! * max M₁ 0 * D ^ n := by gcongr

end UJUF

end

end DbarRegularity

open DbarRegularity

open Metric Set

theorem solution {Λ T E F : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Λ × T × E → F) (n : ℕ)
    (K : Set T) (hK : IsCompact K) (p₀ : Λ) (e₀ : E)
    (hG : ∀ t ∈ K, ContDiffAt ℝ n G (p₀, t, e₀)) (C : ℝ) :
    ∃ δ > 0, ∃ M : ℝ, ∀ j : Λ × E → T, ∀ x ∈ ball (p₀, e₀) δ, ContDiffAt ℝ n j x → j x ∈ K →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i j x‖ ≤ C) →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun w : Λ × E => G (w.1, j w, w.2)) x‖ ≤ M :=
  UJUF.main G n K hK p₀ e₀ hG C
