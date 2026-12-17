-- Prove2me | solution 1 for IdentifyControl.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:09:29.726991+00:00
-- url     : https://prove2.me/submissions/2bde658e-d7de-4242-8fa6-36854891fe65

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_d1.hex_7e.Def_IdentifyControl_AffineMatroid

set_option autoImplicit false

open IdentifyControl

namespace IC32

lemma exists_dot_eq {ι E : Type} [Fintype ι] [Fintype E] (v : ι → E → ℝ)
    (hv : LinearIndependent ℝ v) (b : ι → ℝ) :
    ∃ γ : E → ℝ, ∀ j, v j ⬝ᵥ γ = b j := by
  classical
  let A : Matrix ι E ℝ := Matrix.of v
  have hrank : A.rank = Fintype.card ι := by
    rw [Matrix.rank_eq_finrank_span_row]
    have : A.row = v := rfl
    rw [this, finrank_span_eq_card hv]
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]; exact hrank
  have hb : b ∈ LinearMap.range A.mulVecLin := by rw [htop]; exact Submodule.mem_top
  obtain ⟨γ, hγ⟩ := hb
  refine ⟨γ, fun j => ?_⟩
  have := congrFun hγ j
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, A] using this

lemma mem_affineSpan {E : Type} {X : Set (E → ℝ)} {k : ℕ} {xs : Fin (k+1) → E → ℝ}
    (hxs : IsAffineBasisOf X xs) {y : E → ℝ} (hy : y ∈ X) :
    y ∈ affineSpan ℝ (Set.range xs) := by
  by_cases hr : y ∈ Set.range xs
  · exact subset_affineSpan ℝ _ hr
  by_contra hns
  apply hxs.2.2 y hy hr
  have himg : (Fin.cons y xs : Fin (k+2) → E → ℝ) '' {x | x ≠ 0} = Set.range xs := by
    ext z; constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
      exact ⟨j', by simp⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j.succ, Fin.succ_ne_zero j, by simp⟩
  refine AffineIndependent.affineIndependent_of_notMem_span (i := 0) ?_ ?_
  · let f : {x : Fin (k+2) // x ≠ 0} ↪ Fin (k+1) :=
      ⟨fun x => x.1.pred x.2, fun a b h => Subtype.ext (by simpa using h)⟩
    have := hxs.2.1.comp_embedding f
    have heq : (fun x : {x : Fin (k+2) // x ≠ 0} => (Fin.cons y xs : Fin (k+2) → E → ℝ) x)
        = xs ∘ f := by
      funext x
      obtain ⟨j, hj⟩ := x
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
      show xs j' = xs ((j'.succ).pred hj)
      rw [Fin.pred_succ]
    rw [heq]; exact this
  · rw [himg]; simpa using hns

lemma ctrl_to_id {E : Type} [Fintype E] [DecidableEq E] (X : Set (E → ℝ)) (S : Finset E)
    (h : IsControlling X (subgradCosts X) S) : IsIdentifying X S := by
  intro x hx x' hx' hne
  by_contra hcon
  push Not at hcon
  obtain ⟨e0, he0⟩ : ∃ e, x e ≠ x' e := by
    by_contra h'; push Not at h'; exact hne (funext h')
  set a := x e0 - x' e0 with ha_def
  let c : (E → ℝ) → ℝ := fun z => a * z e0
  have hc : c ∈ subgradCosts X := by
    intro y _
    refine ⟨fun e => if e = e0 then a else 0, fun z _ => ?_⟩
    simp [c, ite_mul]
    nlinarith
  obtain ⟨γ, hγ⟩ := h c hc x hx
  have h1 := hγ x' hx'
  have hsum : ∑ e ∈ S, γ e * x e = ∑ e ∈ S, γ e * x' e :=
    Finset.sum_congr rfl (fun e he => by rw [hcon e he])
  have ha : 0 < a * a := mul_self_pos.mpr (sub_ne_zero.mpr he0)
  have h2 : a * x e0 - a * x' e0 = a * a := by rw [ha_def]; ring
  simp only [c] at h1
  linarith

lemma id_to_inAX {E : Type} [Fintype E] [DecidableEq E] (X : Set (E → ℝ)) (hX : Convex ℝ X)
    {k : ℕ} (xs : Fin (k + 1) → E → ℝ) (hxs : IsAffineBasisOf X xs) (S : Finset E)
    (hS : IsIdentifying X S) : InAX xs (Finset.univ \ S) := by
  classical
  by_contra hn
  unfold InAX at hn
  rw [Fintype.not_linearIndependent_iff] at hn
  obtain ⟨g, hg, i0, hi0⟩ := hn
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr] at hg
  set lam : Fin k → ℝ := fun i => g (Sum.inl i) with hlam
  set Δ : E → ℝ := ∑ i, lam i • (xs i.succ - xs 0) with hΔ
  set U : E → ℝ := ∑ f : ↥(Finset.univ \ S), g (Sum.inr f) • (Pi.single (f : E) (1 : ℝ) : E → ℝ)
    with hU
  have hg' : Δ + U = 0 := hg
  have hUS : ∀ e ∈ S, U e = 0 := by
    intro e he
    rw [hU, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro f _
    have hf : (f : E) ≠ e := by
      intro h; have := f.2; rw [h] at this; simp at this; exact this he
    simp [Pi.single_apply, Ne.symm hf]
  have hΔS : ∀ e ∈ S, Δ e = 0 := by
    intro e he
    have := congrFun hg' e
    simp only [Pi.add_apply, Pi.zero_apply] at this
    rw [hUS e he] at this; simpa using this
  have hUval : ∀ f : ↥(Finset.univ \ S), U f = g (Sum.inr f) := by
    intro f
    rw [hU, Finset.sum_apply]
    rw [Finset.sum_eq_single f]
    · simp
    · intro b _ hb
      have : (b : E) ≠ f := fun h => hb (Subtype.ext h)
      simp [Pi.single_apply, Ne.symm this]
    · simp
  -- Δ ≠ 0
  have hΔne : Δ ≠ 0 := by
    intro h0
    have hU0 : U = 0 := by rw [h0, zero_add] at hg'; exact hg'
    have hinr : ∀ f, g (Sum.inr f) = 0 := by
      intro f; rw [← hUval f, hU0]; rfl
    -- affine independence gives lam = 0
    have hai := hxs.2.1
    rw [affineIndependent_iff] at hai
    let w : Fin (k+1) → ℝ := Fin.cons (-∑ i, lam i) lam
    have hw0 : ∑ j ∈ Finset.univ, w j = 0 := by
      simp [w, Fin.sum_univ_succ]
    have hw1 : ∑ j ∈ Finset.univ, w j • xs j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [w, Fin.cons_zero, Fin.cons_succ]
      have : Δ = ∑ i, lam i • xs i.succ - (∑ i, lam i) • xs 0 := by
        rw [hΔ]; simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [neg_smul, ← h0, this]; abel
    have hall := hai Finset.univ w hw0 hw1
    have hl : ∀ i, lam i = 0 := by
      intro i; have := hall i.succ (Finset.mem_univ _); simpa [w] using this
    rcases i0 with i | f
    · exact hi0 (hl i)
    · exact hi0 (hinr f)
  -- barycentric perturbation
  set L : ℝ := ∑ i, |lam i| with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hk : (0:ℝ) < k + 1 := by positivity
  set ε : ℝ := 1 / ((k + 1) * (1 + L)) with hε
  have hεpos : 0 < ε := by positivity
  let cc : Fin (k+1) → ℝ := Fin.cons (-∑ i, lam i) lam
  have hcc : ∀ j, |cc j| ≤ L := by
    intro j
    cases j using Fin.cases with
    | zero =>
      simp only [cc, Fin.cons_zero, abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    | succ i =>
      simp only [cc, Fin.cons_succ]
      exact Finset.single_le_sum (f := fun i => |lam i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
  let w : Fin (k+1) → ℝ := fun j => 1 / (k + 1) + ε * cc j
  have hwpos : ∀ j, 0 ≤ w j := by
    intro j
    have h1 : ε * |cc j| ≤ ε * L := mul_le_mul_of_nonneg_left (hcc j) hεpos.le
    have h2 : ε * L < 1 / (k + 1) := by
      rw [hε]
      rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) hk]
      nlinarith
    have h3 : -(ε * |cc j|) ≤ ε * cc j := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hεpos.le
    simp only [w]; linarith
  have hccsum : ∑ j, cc j = 0 := by simp [cc, Fin.sum_univ_succ]
  have hwsum : ∑ j, w j = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hccsum, mul_zero, add_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hp0 : ∑ j, (1 / ((k:ℝ) + 1)) • xs j ∈ X := by
    apply hX.sum_mem
    · intro j _; positivity
    · simp [Finset.sum_const]; field_simp
    · intro j _; exact hxs.1 j
  have hp1 : ∑ j, w j • xs j ∈ X := hX.sum_mem (fun j _ => hwpos j) hwsum (fun j _ => hxs.1 j)
  have hccΔ : ∑ j, cc j • xs j = Δ := by
    rw [Fin.sum_univ_succ]
    simp only [cc, Fin.cons_zero, Fin.cons_succ]
    rw [hΔ]; simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, neg_smul]; abel
  have hdiff : ∑ j, w j • xs j = ∑ j, (1 / ((k:ℝ) + 1)) • xs j + ε • Δ := by
    simp only [w, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hccΔ]
  obtain ⟨e, heS, hne⟩ := hS _ hp1 _ hp0 (by
    rw [hdiff]; intro h
    have : ε • Δ = 0 := by
      have := congrArg (fun v => v - ∑ j, (1 / ((k:ℝ) + 1)) • xs j) h
      simpa using this
    rcases smul_eq_zero.mp this with h' | h'
    · exact hεpos.ne' h'
    · exact hΔne h')
  apply hne
  rw [hdiff]; simp [hΔS e heS]

lemma inAX_to_ctrl {E : Type} [Fintype E] [DecidableEq E] (X : Set (E → ℝ))
    {k : ℕ} (xs : Fin (k + 1) → E → ℝ) (hxs : IsAffineBasisOf X xs) (S : Finset E)
    (hA : InAX xs (Finset.univ \ S)) : IsControlling X (subgradCosts X) S := by
  classical
  intro c hc xstar hxstar
  obtain ⟨d, hd⟩ := hc xstar hxstar
  obtain ⟨γ, hγ⟩ := exists_dot_eq _ hA
    (Sum.elim (fun i => -(d ⬝ᵥ (xs i.succ - xs 0))) (fun _ => 0))
  have hγ1 : ∀ i : Fin k, (xs i.succ - xs 0) ⬝ᵥ γ = -(d ⬝ᵥ (xs i.succ - xs 0)) :=
    fun i => by simpa using hγ (Sum.inl i)
  have hγ2 : ∀ e, e ∉ S → γ e = 0 := fun e he => by
    have := hγ (Sum.inr ⟨e, by simpa using he⟩)
    simpa using this
  have hsumS : ∀ y : E → ℝ, ∑ e ∈ S, γ e * y e = γ ⬝ᵥ y := by
    intro y; unfold dotProduct
    apply Finset.sum_subset (Finset.subset_univ S)
    intro e _ he; simp [hγ2 e he]
  have horth : ∀ u ∈ vectorSpan ℝ (Set.range xs), (d + γ) ⬝ᵥ u = 0 := by
    intro u hu
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ xs 0] at hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j, rfl⟩ := hu
      cases j using Fin.cases with
      | zero => simp
      | succ i =>
        simp only [vsub_eq_sub]
        rw [add_dotProduct, dotProduct_comm γ, hγ1 i]; ring
    | zero => simp
    | add u v _ _ hu hv => rw [dotProduct_add, hu, hv, add_zero]
    | smul a u _ hu => rw [dotProduct_smul, hu, smul_zero]
  refine ⟨γ, ?_⟩
  intro z hz
  have hzx : z - xstar ∈ vectorSpan ℝ (Set.range xs) := by
    have h1 := mem_affineSpan hxs hz
    have h2 := mem_affineSpan hxs hxstar
    have := AffineSubspace.vsub_mem_direction h1 h2
    rwa [direction_affineSpan] at this
  have h0 := horth _ hzx
  have hsub := hd z hz
  rw [hsumS, hsumS]
  have h3 : d ⬝ᵥ (z - xstar) + γ ⬝ᵥ (z - xstar) = 0 := by rw [← add_dotProduct]; exact h0
  have e1 : ∑ e, d e * (z e - xstar e) = d ⬝ᵥ (z - xstar) := rfl
  rw [dotProduct_sub, dotProduct_sub] at h3
  rw [e1, dotProduct_sub] at hsub
  linarith

end IC32

theorem solution {E : Type} [Fintype E] [DecidableEq E] (X : Set (E → ℝ)) (hX : Convex ℝ X)
    {k : ℕ} (xs : Fin (k + 1) → E → ℝ) (hxs : IsAffineBasisOf X xs) (S : Finset E) :
    (IsControlling X (subgradCosts X) S ↔ IsIdentifying X S) ∧
      (IsIdentifying X S ↔ InAX xs (Finset.univ \ S)) := by
  have hA := IC32.ctrl_to_id X S
  have hB := IC32.id_to_inAX X hX xs hxs S
  have hC := IC32.inAX_to_ctrl X xs hxs S
  exact ⟨⟨hA, fun h => hC (hB h)⟩, ⟨hB, fun h => hA (hC h)⟩⟩
