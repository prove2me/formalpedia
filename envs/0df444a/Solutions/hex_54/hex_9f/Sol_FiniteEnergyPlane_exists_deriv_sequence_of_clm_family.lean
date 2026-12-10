-- Prove2me | solution 1 for FiniteEnergyPlane.exists_deriv_sequence_of_clm_family
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T09:29:34.252168+00:00
-- url     : https://prove2.me/submissions/a66e0243-70aa-4386-b5f8-b93aa2d4ca2a

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

universe u₁ u₂ u₃ u₄

set_option maxHeartbeats 1000000 in
theorem exists_deriv_sequence_of_clm_family_aux {V : Type u₁} {E : Type u₂} {G : Type u₃}
    {Y : Type u₄} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Set V) (hS : UniqueDiffOn ℝ S) (Φ : V × G → E) (B : Set G) (hB : IsOpen B)
    (hΦ : ContDiffOn ℝ ∞ Φ (S ×ˢ B))
    (L : V → Y →L[ℝ] G) (L' : V → Y →L[ℝ] (V →L[ℝ] G)) (C : ℝ)
    (hL : ∀ y : Y, ContDiffOn ℝ 1 (fun z => L z y) S ∧
      ∀ z ∈ S, fderivWithin ℝ (fun z => L z y) S z = L' z y)
    (hLC : ∀ z ∈ S, ‖L z‖ ≤ C ∧ ‖L' z‖ ≤ C)
    (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Y) (hγ : ContDiffOn ℝ ∞ γ I)
    (hγB : ∀ τ ∈ I, ∀ z ∈ S, L z (γ τ) ∈ B) :
    ∃ w : ℕ → ℝ × V → E, (∀ p, w 0 p = Φ (p.2, L p.2 (γ p.1))) ∧ ∀ k,
      ContinuousOn (w k) (I ×ˢ S) ∧ (∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => w k (τ, z)) S) ∧
      ContinuousOn (fun p : ℝ × V => fderivWithin ℝ (fun z => w k (p.1, z)) S p.2) (I ×ˢ S) ∧
      ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => w k (τ, p.2)) (w (k + 1) p) p.1 := by
  -- joint continuity of a bounded, pointwise continuous family of operators
  have hjc : ∀ (Y : Type u₄) (H : Type (max u₁ u₃)) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H) (A : V → Y →L[ℝ] H) (C : ℝ) (γ : ℝ → Y),
      (∀ z ∈ S, ‖A z‖ ≤ C) → (∀ y, ContinuousOn (fun z => A z y) S) → ContinuousOn γ I →
      ContinuousOn (fun p : ℝ × V => A p.2 (γ p.1)) (I ×ˢ S) := by
    intro Y H _ _ _ _ A C γ hA hAc hγ p hp
    have h1 : Tendsto (fun q : ℝ × V => A q.2 (γ q.1 - γ p.1)) (𝓝[I ×ˢ S] p) (𝓝 0) := by
      have hg : Tendsto (fun q : ℝ × V => C * ‖γ q.1 - γ p.1‖) (𝓝[I ×ˢ S] p) (𝓝 0) := by
        have h := (hγ.comp (f := fun q : ℝ × V => q.1) (s := I ×ˢ S) continuousOn_fst
          fun q hq => hq.1) p hp
        have h2 := ((h.sub (continuousWithinAt_const (b := γ p.1))).norm.const_mul C).tendsto
        simpa using h2
      refine squeeze_zero_norm' ?_ hg
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (A q.2).le_of_opNorm_le (hA _ hq.2) _
    have h2 : Tendsto (fun q : ℝ × V => A q.2 (γ p.1)) (𝓝[I ×ˢ S] p) (𝓝 (A p.2 (γ p.1))) :=
      ((hAc (γ p.1)).comp (f := fun q : ℝ × V => q.2) (s := I ×ˢ S) continuousOn_snd
        fun q hq => hq.2) p hp
    have h3 := h1.add h2
    rw [zero_add] at h3
    refine h3.congr fun q => ?_
    rw [map_sub, sub_add_cancel]
  have key : ∀ k : ℕ, ∀ (G : Type u₃) (Y : Type u₄) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (Φ : V × G → E) (B : Set G) (_ : IsOpen B) (_ : ContDiffOn ℝ ∞ Φ (S ×ˢ B))
      (L : V → Y →L[ℝ] G) (L' : V → Y →L[ℝ] (V →L[ℝ] G)) (C : ℝ)
      (_ : ∀ y : Y, ContDiffOn ℝ 1 (fun z => L z y) S ∧
        ∀ z ∈ S, fderivWithin ℝ (fun z => L z y) S z = L' z y)
      (_ : ∀ z ∈ S, ‖L z‖ ≤ C ∧ ‖L' z‖ ≤ C)
      (γ : ℝ → Y) (_ : ContDiffOn ℝ ∞ γ I) (_ : ∀ τ ∈ I, ∀ z ∈ S, L z (γ τ) ∈ B),
      ContinuousOn (fun p : ℝ × V => iteratedDeriv k (fun s => Φ (p.2, L p.2 (γ s))) p.1) (I ×ˢ S) ∧
      (∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => iteratedDeriv k (fun s => Φ (z, L z (γ s))) τ) S) ∧
      ContinuousOn (fun p : ℝ × V => fderivWithin ℝ
        (fun z => iteratedDeriv k (fun s => Φ (z, L z (γ s))) p.1) S p.2) (I ×ˢ S) ∧
      ∀ p ∈ I ×ˢ S, DifferentiableAt ℝ (iteratedDeriv k (fun s => Φ (p.2, L p.2 (γ s)))) p.1 := by
    intro k
    induction k with
    | zero =>
      intro G Y _ _ _ _ Φ B hB hΦ L L' C hL hLC γ hγ hγB
      simp only [iteratedDeriv_zero]
      have hSB : UniqueDiffOn ℝ (S ×ˢ B) := hS.prod hB.uniqueDiffOn
      have hℓ : ContinuousOn (fun p : ℝ × V => L p.2 (γ p.1)) (I ×ˢ S) := by
        have h := hjc Y (ULift.{u₁} G) _ _ _ _
          (fun z => (ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := G)).symm.toContinuousLinearMap.comp
            (L z)) (‖((ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := G)).symm.toContinuousLinearMap)‖ * C) γ
          (fun z hz => (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (hLC z hz).1 (norm_nonneg _)))
          (fun y => (ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := G)).symm.continuous.comp_continuousOn
            (hL y).1.continuousOn) hγ.continuousOn
        exact continuous_uliftDown.comp_continuousOn h
      have hL'c : ∀ y, ContinuousOn (fun z => L' z y) S := fun y =>
        ((hL y).1.continuousOn_fderivWithin hS (by simp)).congr fun z hz => ((hL y).2 z hz).symm
      have hℓ' : ContinuousOn (fun p : ℝ × V => L' p.2 (γ p.1)) (I ×ˢ S) :=
        hjc Y (V →L[ℝ] G) _ _ _ _ L' C γ (fun z hz => (hLC z hz).2) hL'c hγ.continuousOn
      have hpair : ContinuousOn (fun p : ℝ × V => (p.2, L p.2 (γ p.1))) (I ×ˢ S) :=
        continuousOn_snd.prodMk hℓ
      have hpm : Set.MapsTo (fun p : ℝ × V => (p.2, L p.2 (γ p.1))) (I ×ˢ S) (S ×ˢ B) :=
        fun p hp => ⟨hp.2, hγB p.1 hp.1 p.2 hp.2⟩
      have hΦd : ∀ q ∈ S ×ˢ B, HasFDerivWithinAt Φ (fderivWithin ℝ Φ (S ×ˢ B) q) (S ×ˢ B) q :=
        fun q hq => (hΦ.differentiableOn (by simp) q hq).hasFDerivWithinAt
      have hLd : ∀ y, ∀ z ∈ S, HasFDerivWithinAt (fun z => L z y) (L' z y) S z := fun y z hz => by
        rw [← (hL y).2 z hz]
        exact ((hL y).1.differentiableOn (by simp) z hz).hasFDerivWithinAt
      refine ⟨hΦ.continuousOn.comp hpair hpm, fun τ hτ => ?_, ?_, ?_⟩
      · exact (hΦ.of_le (by simp)).comp (contDiffOn_id.prodMk (hL (γ τ)).1)
          fun z hz => ⟨hz, hγB τ hτ z hz⟩
      · refine ContinuousOn.congr (f := fun p : ℝ × V =>
          (fderivWithin ℝ Φ (S ×ˢ B) (p.2, L p.2 (γ p.1))).comp
            ((ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := V) (F := V) (G := G) ℝ)
              (ContinuousLinearMap.id ℝ V, L' p.2 (γ p.1)))) ?_ ?_
        · refine ((hΦ.continuousOn_fderivWithin hSB (by simp)).comp hpair hpm).clm_comp ?_
          exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := V) (F := V) (G := G)
            ℝ).continuous.comp_continuousOn (continuousOn_const.prodMk hℓ')
        · intro p hp
          have h := (hΦd _ (hpm hp)).comp p.2
            ((hasFDerivWithinAt_id p.2 S).prodMk (hLd (γ p.1) p.2 hp.2))
            (fun z hz => Set.mk_mem_prod hz (hγB p.1 hp.1 z hz))
          exact h.fderivWithin (hS p.2 hp.2)
      · intro p hp
        have hb := hpm hp
        have h1 : HasFDerivWithinAt (fun g : G => Φ (p.2, g)) _ B (L p.2 (γ p.1)) :=
          (hΦd _ hb).comp (L p.2 (γ p.1)) (hasFDerivAt_prodMk_right p.2 _).hasFDerivWithinAt
            (fun g hg => ⟨hp.2, hg⟩)
        have h2 : DifferentiableAt ℝ (fun g : G => Φ (p.2, g)) (L p.2 (γ p.1)) :=
          (h1.hasFDerivAt (hB.mem_nhds hb.2)).differentiableAt
        have h3 : DifferentiableAt ℝ (fun s => L p.2 (γ s)) p.1 :=
          (L p.2).differentiableAt.comp p.1
            ((hγ.contDiffAt (hI.mem_nhds hp.1)).differentiableAt (by simp))
        exact DifferentiableAt.comp (g := fun g : G => Φ (p.2, g)) (f := fun s => L p.2 (γ s))
          p.1 h2 h3
    | succ k ih =>
      intro G Y _ _ _ _ Φ B hB hΦ L L' C hL hLC γ hγ hγB
      have hSB : UniqueDiffOn ℝ (S ×ˢ B) := hS.prod hB.uniqueDiffOn
      set Φ₁ : V × (G × G) → E :=
        fun q => fderivWithin ℝ Φ (S ×ˢ B) (q.1, q.2.1) (0, q.2.2) with hΦ₁
      set γ₁ : ℝ → Y × Y := fun s => (γ s, deriv γ s) with hγ₁
      set L₁ : V → (Y × Y) →L[ℝ] (G × G) := fun z => (L z).prodMap (L z) with hL₁
      set L₁' : V → (Y × Y) →L[ℝ] (V →L[ℝ] (G × G)) := fun z =>
        ((ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := V) (F := G) (G := G)
          ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp ((L' z).prodMap (L' z)) with hL₁'
      have hd : ∀ z ∈ S, ∀ s ∈ I, deriv (fun s => Φ (z, L z (γ s))) s = Φ₁ (z, L₁ z (γ₁ s)) := by
        intro z hz s hs
        have hb : (z, L z (γ s)) ∈ S ×ˢ B := ⟨hz, hγB s hs z hz⟩
        have h1 : HasFDerivWithinAt (fun g : G => Φ (z, g)) _ B (L z (γ s)) :=
          ((hΦ.differentiableOn (by simp) _ hb).hasFDerivWithinAt).comp (L z (γ s))
            (hasFDerivAt_prodMk_right z _).hasFDerivWithinAt (fun g hg => ⟨hz, hg⟩)
        have h3 : HasDerivAt (fun s => L z (γ s)) (L z (deriv γ s)) s :=
          (L z).hasFDerivAt.comp_hasDerivAt s
            ((hγ.contDiffAt (hI.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
        have h4 := (h1.hasFDerivAt (hB.mem_nhds hb.2)).comp_hasDerivAt s h3
        have h5 : deriv (fun s => Φ (z, L z (γ s))) s = _ := h4.deriv
        rw [h5]
        simp [hΦ₁, hL₁, hγ₁]
      have hit : ∀ z ∈ S, ∀ s ∈ I, iteratedDeriv (k + 1) (fun s => Φ (z, L z (γ s))) =ᶠ[𝓝 s]
          iteratedDeriv k (fun s => Φ₁ (z, L₁ z (γ₁ s))) := by
        intro z hz s hs
        filter_upwards [hI.mem_nhds hs] with t ht
        rw [iteratedDeriv_succ']
        exact Filter.EventuallyEq.iteratedDeriv_eq k
          (Filter.eventually_of_mem (hI.mem_nhds ht) fun r hr => hd z hz r hr)
      have hΦ₁s : ContDiffOn ℝ ∞ Φ₁ (S ×ˢ (B ×ˢ Set.univ)) := by
        have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ Φ (S ×ˢ B)) (S ×ˢ B) :=
          hΦ.fderivWithin hSB (le_of_eq (by norm_cast))
        refine (h1.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
          fun q hq => ⟨hq.1, hq.2.1⟩).clm_apply ?_
        exact (contDiff_const.prodMk contDiff_snd.snd).contDiffOn
      obtain ⟨i1, i2, i3, i4⟩ := ih (G × G) (Y × Y) _ _ _ _ Φ₁ (B ×ˢ Set.univ)
        (hB.prod isOpen_univ) hΦ₁s L₁ L₁' C
        (by
          intro y
          refine ⟨(hL y.1).1.prodMk (hL y.2).1, fun z hz => ?_⟩
          have h := (((hL y.1).1.differentiableOn (by simp) z hz).hasFDerivWithinAt.prodMk
            ((hL y.2).1.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin (hS z hz)
          rw [(hL y.1).2 z hz, (hL y.2).2 z hz] at h
          exact h)
        (by
          intro z hz
          have hC0 : 0 ≤ C := (norm_nonneg _).trans (hLC z hz).1
          refine ⟨ContinuousLinearMap.opNorm_le_bound _ hC0 fun y => ?_,
            ContinuousLinearMap.opNorm_le_bound _ hC0 fun y => ?_⟩
          · show ‖(L z y.1, L z y.2)‖ ≤ _
            rw [Prod.norm_mk]
            exact max_le
              (((L z).le_of_opNorm_le (hLC z hz).1 _).trans
                (mul_le_mul_of_nonneg_left (norm_fst_le y) hC0))
              (((L z).le_of_opNorm_le (hLC z hz).1 _).trans
                (mul_le_mul_of_nonneg_left (norm_snd_le y) hC0))
          · show ‖(ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := V) (F := G) (G := G) ℝ)
              (L' z y.1, L' z y.2)‖ ≤ _
            rw [LinearIsometryEquiv.norm_map, Prod.norm_mk]
            exact max_le
              (((L' z).le_of_opNorm_le (hLC z hz).2 _).trans
                (mul_le_mul_of_nonneg_left (norm_fst_le y) hC0))
              (((L' z).le_of_opNorm_le (hLC z hz).2 _).trans
                (mul_le_mul_of_nonneg_left (norm_snd_le y) hC0)))
        γ₁ (hγ.prodMk (hγ.deriv_of_isOpen hI (le_of_eq (by norm_cast))))
        (fun τ hτ z hz => ⟨hγB τ hτ z hz, Set.mem_univ _⟩)
      have hev : ∀ τ ∈ I, ∀ z ∈ S, iteratedDeriv (k + 1) (fun s => Φ (z, L z (γ s))) τ =
          iteratedDeriv k (fun s => Φ₁ (z, L₁ z (γ₁ s))) τ :=
        fun τ hτ z hz => (hit z hz τ hτ).eq_of_nhds
      refine ⟨i1.congr fun p hp => hev p.1 hp.1 p.2 hp.2, fun τ hτ => (i2 τ hτ).congr fun z hz =>
        hev τ hτ z hz, i3.congr fun p hp => ?_, fun p hp => ?_⟩
      · exact fderivWithin_congr (fun z hz => hev p.1 hp.1 z hz) (hev p.1 hp.1 p.2 hp.2)
      · exact (i4 p hp).congr_of_eventuallyEq (hit p.2 hp.2 p.1 hp.1)
  refine ⟨fun k p => iteratedDeriv k (fun s => Φ (p.2, L p.2 (γ s))) p.1, fun p => by simp,
    fun k => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := key k G Y _ _ _ _ Φ B hB hΦ L L' C hL hLC γ hγ hγB
  refine ⟨h1, h2, h3, fun p hp => ?_⟩
  have h := (h4 p hp).hasDerivAt
  simp only [iteratedDeriv_succ]
  exact h

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {V E G Y : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Set V) (hS : UniqueDiffOn ℝ S) (Φ : V × G → E) (B : Set G) (hB : IsOpen B)
    (hΦ : ContDiffOn ℝ ∞ Φ (S ×ˢ B))
    (L : V → Y →L[ℝ] G) (L' : V → Y →L[ℝ] (V →L[ℝ] G)) (C : ℝ)
    (hL : ∀ y : Y, ContDiffOn ℝ 1 (fun z => L z y) S ∧
      ∀ z ∈ S, fderivWithin ℝ (fun z => L z y) S z = L' z y)
    (hLC : ∀ z ∈ S, ‖L z‖ ≤ C ∧ ‖L' z‖ ≤ C)
    (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Y) (hγ : ContDiffOn ℝ ∞ γ I)
    (hγB : ∀ τ ∈ I, ∀ z ∈ S, L z (γ τ) ∈ B) :
    ∃ w : ℕ → ℝ × V → E, (∀ p, w 0 p = Φ (p.2, L p.2 (γ p.1))) ∧ ∀ k,
      ContinuousOn (w k) (I ×ˢ S) ∧ (∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => w k (τ, z)) S) ∧
      ContinuousOn (fun p : ℝ × V => fderivWithin ℝ (fun z => w k (p.1, z)) S p.2) (I ×ˢ S) ∧
      ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => w k (τ, p.2)) (w (k + 1) p) p.1 :=
  exists_deriv_sequence_of_clm_family_aux S hS Φ B hB hΦ L L' C hL hLC I hI γ hγ hγB
