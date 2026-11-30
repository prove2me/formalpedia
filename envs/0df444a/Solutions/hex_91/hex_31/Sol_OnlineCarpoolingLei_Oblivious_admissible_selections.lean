-- Prove2me | solution 1 for OnlineCarpoolingLei.Oblivious.admissible_selections
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:44:41.320455+00:00
-- url     : https://prove2.me/submissions/47c56b6a-9cf1-4c1e-94e8-291d667eca16

import Mathlib
import Definitions.hex_86.hex_0d.Def_OnlineCarpoolingLei_Oblivious_ConvexOrder
import Definitions.hex_d7.hex_9f.Def_OnlineCarpoolingLei_Oblivious_Majorant
import Theorems.hex_fb.hex_ce.Thm_OnlineCarpoolingLei_Oblivious_convex_majorant
import Theorems.hex_aa.hex_3d.Thm_OnlineCarpoolingLei_Oblivious_positive_affine_combination
open MeasureTheory ProbabilityTheory
open OnlineCarpoolingLei.Oblivious
namespace OnlineCarpoolingLei.Oblivious.A33
theorem lawInt_eq_sum {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) (f : (Fin n → ℝ) → ℝ) :
    lawInt μ f = μ.sum (fun x w => w * f x) := rfl
theorem lawInt_add {n : ℕ} (μ ν : (Fin n → ℝ) →₀ ℝ) (f : (Fin n → ℝ) → ℝ) :
    lawInt (μ + ν) f = lawInt μ f + lawInt ν f := by
  rw [lawInt_eq_sum, lawInt_eq_sum, lawInt_eq_sum]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
theorem lawInt_single {n : ℕ} (a : Fin n → ℝ) (w : ℝ) (f : (Fin n → ℝ) → ℝ) :
    lawInt (Finsupp.single a w) f = w * f a := by
  rw [lawInt_eq_sum]
  exact Finsupp.sum_single_index (zero_mul _)
theorem lawInt_finsetSum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin n → ℝ) →₀ ℝ)
    (f : (Fin n → ℝ) → ℝ) : lawInt (∑ i ∈ s, g i) f = ∑ i ∈ s, lawInt (g i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lawInt]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lawInt_add, ih]
theorem lawInt_pushSel {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) (e : Edge n) (p : μ.support → ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    lawInt (pushSel μ e p) f =
      ∑ x : μ.support, μ x.1 * (p x * f (x.1 + e.vecR) + (1 - p x) * f (x.1 - e.vecR)) := by
  unfold pushSel
  rw [lawInt_finsetSum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [lawInt_add, lawInt_single, lawInt_single]
  ring
theorem lawInt_eq_sum_coe {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) (f : (Fin n → ℝ) → ℝ) :
    lawInt μ f = ∑ x : μ.support, μ x.1 * f x.1 := by
  unfold lawInt
  exact (Finset.sum_coe_sort μ.support (fun x => μ x * f x)).symm
theorem forced_nonempty {n : ℕ} (e : Edge n) (x : Fin n → ℝ) : (forced e x).Nonempty := by
  unfold forced; split_ifs
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, by norm_num⟩
theorem forced_isCompact {n : ℕ} (e : Edge n) (x : Fin n → ℝ) : IsCompact (forced e x) := by
  unfold forced; split_ifs
  · exact isCompact_singleton
  · exact isCompact_singleton
  · exact isCompact_Icc
theorem forced_convex {n : ℕ} (e : Edge n) (x : Fin n → ℝ) : Convex ℝ (forced e x) := by
  unfold forced; split_ifs
  · exact convex_singleton _
  · exact convex_singleton _
  · exact convex_Icc _ _
theorem selBox_eq_pi {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) (e : Edge n) :
    selBox μ e = Set.univ.pi (fun x : μ.support => forced e x.1) := by
  ext p; simp [selBox]
noncomputable def Phi {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) (e : Edge n) (f : (Fin n → ℝ) → ℝ)
    (p : μ.support → ℝ) : ℝ :=
  ∑ x : μ.support, μ x.1 * (p x * f (x.1 + e.vecR) + (1 - p x) * f (x.1 - e.vecR)) -
    ∫ y, f y ∂gamma n
theorem Phi_continuous {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) (e : Edge n) (f : (Fin n → ℝ) → ℝ) :
    Continuous (Phi μ e f) := by
  unfold Phi
  fun_prop
theorem Phi_comb {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) (e : Edge n) (f : (Fin n → ℝ) → ℝ)
    (p q : μ.support → ℝ) (a b : ℝ) (hab : a + b = 1) :
    Phi μ e f (a • p + b • q) = a * Phi μ e f p + b * Phi μ e f q := by
  unfold Phi
  have hb : b = 1 - a := by linarith
  subst hb
  have hA : ∑ x : μ.support, μ x.1 * ((a • p + (1 - a) • q) x * f (x.1 + e.vecR) +
      (1 - (a • p + (1 - a) • q) x) * f (x.1 - e.vecR)) =
      a * ∑ x : μ.support, μ x.1 * (p x * f (x.1 + e.vecR) + (1 - p x) * f (x.1 - e.vecR)) +
      (1 - a) * ∑ x : μ.support, μ x.1 * (q x * f (x.1 + e.vecR) + (1 - q x) * f (x.1 - e.vecR)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hA]; ring
theorem admissible_eq {n : ℕ} (μ : (Fin n → ℝ) →₀ ℝ) (e : Edge n) :
    admissible μ e = selBox μ e ∩ ⋂ i : {f : (Fin n → ℝ) → ℝ // IsCPlus f},
      {p | Phi μ e i.1 p ≤ 0} := by
  ext p
  simp only [admissible, CxLeGamma, lawInt_pushSel, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_iInter, Subtype.forall, Phi, sub_nonpos]
noncomputable def aff {N : ℕ} (w : Fin N → ℝ) (c : ℝ) : (Fin N → ℝ) →ᵃ[ℝ] ℝ where
  toFun q := ∑ j, w j * q j + c
  linear :=
    { toFun := fun q => ∑ j, w j * q j
      map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro r x; simp [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intros; ring }
  map_vadd' := by
    intro q v
    simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_add,
      Finset.sum_add_distrib]
    ring
theorem aff_apply {N : ℕ} (w : Fin N → ℝ) (c : ℝ) (q : Fin N → ℝ) :
    aff w c q = ∑ j, w j * q j + c := rfl
end OnlineCarpoolingLei.Oblivious.A33
open OnlineCarpoolingLei.Oblivious.A33 in
theorem solution {n : ℕ} (e : Edge n) (μ : (Fin n → ℝ) →₀ ℝ) (hμ : IsFinProb μ)
    (hdom : CxLeGamma μ) :
    (admissible μ e).Nonempty ∧ IsCompact (admissible μ e) ∧ Convex ℝ (admissible μ e) ∧
      admissible μ e ⊆ selBox μ e := by
  classical
  have hBc : IsCompact (selBox μ e) := by
    rw [selBox_eq_pi]; exact isCompact_univ_pi (fun x => forced_isCompact e x.1)
  have hBconv : Convex ℝ (selBox μ e) := by
    rw [selBox_eq_pi]; exact convex_pi (fun x _ => forced_convex e x.1)
  have hclosed : ∀ i : {f : (Fin n → ℝ) → ℝ // IsCPlus f}, IsClosed {p | Phi μ e i.1 p ≤ 0} :=
    fun i => isClosed_le (Phi_continuous μ e i.1) continuous_const
  have hconvi : ∀ i : {f : (Fin n → ℝ) → ℝ // IsCPlus f}, Convex ℝ {p | Phi μ e i.1 p ≤ 0} := by
    intro i p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    rw [Phi_comb μ e i.1 p q a b hab]
    nlinarith
  have hsingle : ∀ f, IsCPlus f → ∃ p ∈ selBox μ e, Phi μ e f p ≤ 0 := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := convex_majorant e f hf
    choose q hq hqle using h3
    refine ⟨fun x => q x.1, fun x => hq x.1, ?_⟩
    have hle : ∑ x : μ.support, μ x.1 * (q x.1 * f (x.1 + e.vecR) + (1 - q x.1) * f (x.1 - e.vecR))
        ≤ ∑ x : μ.support, μ x.1 * psiF e f x.1 :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hqle x.1) (hμ.1 x.1))
    have hdom' := hdom _ h1
    rw [lawInt_eq_sum_coe] at hdom'
    unfold Phi
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [admissible_eq]
    refine hBc.inter_iInter_nonempty _ hclosed ?_
    intro u
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcov : ∀ p ∈ selBox μ e, ∃ i ∈ u, 0 < Phi μ e i.1 p := by
      intro p hp
      by_contra h
      push Not at h
      have : p ∈ selBox μ e ∩ ⋂ i ∈ u, {p | Phi μ e i.1 p ≤ 0} := by
        refine ⟨hp, ?_⟩
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        exact h
      rw [hne] at this; exact this
    set N := Fintype.card μ.support
    let σ : μ.support ≃ Fin N := Fintype.equivFin μ.support
    let τ : {x // x ∈ u} ≃ Fin u.card := u.equivFin
    let F : Fin u.card → (Fin n → ℝ) → ℝ := fun j => (τ.symm j).1.1
    have hF : ∀ j, IsCPlus (F j) := fun j => (τ.symm j).1.2
    let T : (μ.support → ℝ) → (Fin N → ℝ) := fun p j => p (σ.symm j)
    let Tinv : (Fin N → ℝ) → (μ.support → ℝ) := fun q x => q (σ x)
    have hTT : ∀ p, Tinv (T p) = p := by intro p; funext x; simp [T, Tinv]
    let B' : Set (Fin N → ℝ) := Set.univ.pi (fun j => forced e (σ.symm j).1)
    have hB'ne : B'.Nonempty := by
      refine ⟨fun j => (forced_nonempty e (σ.symm j).1).some, ?_⟩
      intro j _; exact (forced_nonempty e (σ.symm j).1).some_mem
    have hB'c : IsCompact B' := isCompact_univ_pi (fun j => forced_isCompact e _)
    have hB'conv : Convex ℝ B' := convex_pi (fun j _ => forced_convex e _)
    have hTinvB : ∀ q ∈ B', Tinv q ∈ selBox μ e := by
      intro q hq x
      have := hq (σ x) (Set.mem_univ _)
      simpa [Tinv] using this
    have hTB : ∀ p ∈ selBox μ e, T p ∈ B' := by
      intro p hp j _
      exact hp (σ.symm j)
    let w : Fin u.card → Fin N → ℝ := fun j k =>
      μ (σ.symm k).1 * (F j ((σ.symm k).1 + e.vecR) - F j ((σ.symm k).1 - e.vecR))
    let c : Fin u.card → ℝ := fun j =>
      ∑ x : μ.support, μ x.1 * F j (x.1 - e.vecR) - ∫ y, F j y ∂gamma n
    let ϕ : Fin u.card → (Fin N → ℝ) →ᵃ[ℝ] ℝ := fun j => aff (w j) (c j)
    have hϕ : ∀ j q, ϕ j q = Phi μ e (F j) (Tinv q) := by
      intro j q
      simp only [ϕ, aff_apply, Phi, w, c, Tinv]
      have hs : ∑ k, μ (σ.symm k).1 * (F j ((σ.symm k).1 + e.vecR) - F j ((σ.symm k).1 - e.vecR)) * q k
          = ∑ x : μ.support, μ x.1 * (F j (x.1 + e.vecR) - F j (x.1 - e.vecR)) * q (σ x) := by
        rw [← Equiv.sum_comp σ]; simp
      rw [hs]
      rw [show ∀ A B C : ℝ, A + (B - C) = (A + B) - C by intros; ring]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    have hcover : B' = ⋃ j, {q | q ∈ B' ∧ 0 < ϕ j q} := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hq
        obtain ⟨i, hi, hpos⟩ := hcov (Tinv q) (hTinvB q hq)
        refine ⟨τ ⟨i, hi⟩, hq, ?_⟩
        rw [hϕ]
        have : F (τ ⟨i, hi⟩) = i.1 := by simp [F]
        rw [this]; exact hpos
      · rintro ⟨j, hq, _⟩; exact hq
    obtain ⟨lam, hlam0, hlampos⟩ :=
      positive_affine_combination B' hB'ne hB'c hB'conv ϕ hcover
    let f : (Fin n → ℝ) → ℝ := fun y => ∑ j, lam j * F j y
    have hf : IsCPlus f := by
      refine ⟨?_, ?_, ?_⟩
      · intro y; exact Finset.sum_nonneg (fun j _ => mul_nonneg (hlam0 j) ((hF j).1 y))
      · refine ⟨convex_univ, ?_⟩
        intro x _ y _ a b ha hb hab
        simp only [f, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun j _ => ?_)
        have := (hF j).2.1.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
        simp only [smul_eq_mul] at this
        have h2 := mul_le_mul_of_nonneg_left this (hlam0 j)
        linarith
      · exact integrable_finsetSum _ (fun j _ => ((hF j).2.2).const_mul _)
    have hlin : ∀ p, Phi μ e f p = ∑ j, lam j * Phi μ e (F j) p := by
      intro p
      unfold Phi
      rw [integral_finsetSum _ (fun j _ => ((hF j).2.2).const_mul _)]
      simp only [integral_const_mul]
      have hS : ∑ x : μ.support, μ x.1 * (p x * f (x.1 + e.vecR) + (1 - p x) * f (x.1 - e.vecR)) =
          ∑ j, lam j * ∑ x : μ.support,
            μ x.1 * (p x * F j (x.1 + e.vecR) + (1 - p x) * F j (x.1 - e.vecR)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [f]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
      rw [hS, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    obtain ⟨p, hp, hPhi⟩ := hsingle f hf
    have := hlampos (T p) (hTB p hp)
    simp only [hϕ, hTT] at this
    rw [← hlin] at this
    linarith
  · rw [admissible_eq]
    exact hBc.inter_right (isClosed_iInter hclosed)
  · rw [admissible_eq]
    exact hBconv.inter (convex_iInter hconvi)
  · intro p hp; exact hp.1
