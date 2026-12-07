-- Prove2me | solution 1 for AdaptiveRefresh.Main.additive_to_relative
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-07T19:45:06.415821+00:00
-- url     : https://prove2.me/submissions/ea541818-310b-4441-b42b-0d7c28fc3e71

import Mathlib
import Definitions.hex_16.hex_6c.Def_AdaptiveRefresh_Main_Graph

set_option autoImplicit false
open Matrix SpectralSparsify.Sampling WeightedSpectralSketch.LowerBound
open AdaptiveRefresh.Main

private lemma pairWeights_symm (n : ℕ) (G : Graph) (u v : Fin n) :
    pairWeights n G u v = pairWeights n G v u := by
  simp only [pairWeights]
  congr 1
  apply List.map_congr_left
  intro e _
  congr 1
  exact propext (by tauto)

private lemma pairWeights_nonneg_of (n : ℕ) (G : Graph) (hw : ∀ e ∈ G, 0 ≤ e.weight) (u v : Fin n) :
    0 ≤ pairWeights n G u v := by
  simp only [pairWeights]
  apply List.sum_nonneg
  intro r hr
  rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
  split_ifs
  · exact hw e he
  · exact le_rfl

private lemma pairWeights_diag_of (n : ℕ) (G : Graph) (hdiag : ∀ e ∈ G, e.u ≠ e.v) (u : Fin n) :
    pairWeights n G u u = 0 := by
  simp only [pairWeights]
  have hzero : ∀ e ∈ G,
      (if (e.u = u.val ∧ e.v = u.val) ∨ (e.v = u.val ∧ e.u = u.val) then e.weight else 0) = 0 := by
    intro e he
    have hne := hdiag e he
    split_ifs with h
    · exfalso
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.trans h2.symm)
      · exact hne (h2.trans h1.symm)
    · rfl
  rw [List.map_congr_left hzero]
  simp

private lemma pairWeight_slotWeights_eq (n : ℕ) (G : Graph) (hG : ValidGraph n G) :
    pairWeight (slotWeights n G) = pairWeights n G := by
  funext u v
  by_cases huv : u = v
  · subst huv
    simp [pairWeight, pairWeights_diag_of n G (fun e he => (hG.2 e he).2.2.1)]
  · simp [pairWeight, huv, slotWeights]

private lemma lapMat_isSymm {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ u v, w u v = w v u) :
    (lapMat w).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, lapMat, degMat, adjMat, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.of_apply, hw u v]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

private lemma dotProduct_lapMat_mulVec_eq_lapForm {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ u v, w u v = w v u) (x : Fin n → ℝ) :
    x ⬝ᵥ (lapMat w *ᵥ x) = lapForm w x := by
  have hL : x ⬝ᵥ (lapMat w *ᵥ x) =
      ∑ u : Fin n, ∑ v : Fin n, (w u v * x u ^ 2 - w u v * x u * x v) := by
    simp only [dotProduct, Matrix.mulVec, lapMat, degMat, adjMat, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply, wDegree]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdiag : (∑ v : Fin n, (if u = v then ∑ z : Fin n, w u z else 0) * x v) =
        (∑ v : Fin n, w u v) * x u := by
      simp [Finset.sum_ite_eq]
    have hsplit : (∑ v : Fin n, ((if u = v then ∑ z : Fin n, w u z else 0) - w u v) * x v) =
        (∑ v : Fin n, (if u = v then ∑ z : Fin n, w u z else 0) * x v) -
          ∑ v : Fin n, w u v * x v := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hdiag, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
  have hswap : (∑ u : Fin n, ∑ v : Fin n, w u v * x v ^ 2) =
      ∑ u : Fin n, ∑ v : Fin n, w u v * x u ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hw u v]
  have hR : lapForm w x =
      (1 / 2) * ((∑ u : Fin n, ∑ v : Fin n, w u v * x u ^ 2) -
        2 * (∑ u : Fin n, ∑ v : Fin n, w u v * x u * x v) +
        ∑ u : Fin n, ∑ v : Fin n, w u v * x v ^ 2) := by
    simp only [lapForm]
    congr 1
    have hexp : ∀ u v : Fin n, w u v * (x u - x v) ^ 2 =
        w u v * x u ^ 2 - 2 * (w u v * x u * x v) + w u v * x v ^ 2 := fun u v => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hL, hR, hswap]
  simp only [Finset.sum_sub_distrib]
  ring

private lemma abs_dotProduct_mulVec_le_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ opNorm A * ∑ u : Fin n, x u ^ 2 := by
  let vx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hinner : x ⬝ᵥ (A *ᵥ x) = @inner ℝ (EuclideanSpace ℝ (Fin n)) _ vx
      (Matrix.toEuclideanCLM.toFun A vx) :=
    (Matrix.inner_toEuclideanCLM A vx vx).symm
  rw [hinner]
  have hcs := abs_real_inner_le_norm vx (Matrix.toEuclideanCLM.toFun A vx)
  have hop := (Matrix.toEuclideanCLM.toFun A).le_opNorm vx
  have hsq : ‖vx‖ * ‖vx‖ = ∑ u : Fin n, x u ^ 2 := by
    rw [← sq, EuclideanSpace.norm_sq_eq]
    simp [vx, Real.norm_eq_abs, sq_abs]
  have hnorm_le : ‖vx‖ * ‖Matrix.toEuclideanCLM.toFun A vx‖ ≤ opNorm A * ∑ u : Fin n, x u ^ 2 := by
    calc
      ‖vx‖ * ‖Matrix.toEuclideanCLM.toFun A vx‖
        ≤ ‖vx‖ * (opNorm A * ‖vx‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg vx)
      _ = opNorm A * (‖vx‖ * ‖vx‖) := by ring
      _ = opNorm A * ∑ u : Fin n, x u ^ 2 := by rw [hsq]
  exact le_trans hcs hnorm_le

private lemma cheeger_cut_nonneg {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw_sym : ∀ u v, w u v = w v u) (_hw_nn : ∀ u v, 0 ≤ w u v)
    (d : Fin n → ℝ) (hd_pos : ∀ u, 0 < d u)
    (φ : ℝ) (_hφ : 0 < φ)
    (hexp : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      φ * min (∑ u ∈ S, d u) (∑ u ∈ Sᶜ, d u) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v) :
    ∀ k : ℕ, ∀ f : Fin n → ℝ,
      (Finset.univ.filter (fun u => 0 < f u)).card ≤ k →
      (∀ u, 0 ≤ f u) →
      (∑ u ∈ Finset.univ.filter (fun u => 0 < f u), d u) ≤ (∑ u : Fin n, d u) / 2 →
      φ * ∑ u : Fin n, d u * f u ≤ (1 / 2) * ∑ u : Fin n, ∑ v : Fin n, w u v * |f u - f v| := by
  intro k
  induction k with
  | zero =>
    intro f hk hf_nn _
    have hS : Finset.univ.filter (fun u => 0 < f u) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    have hf0 : ∀ u, f u = 0 := by
      intro u
      have hu : u ∉ Finset.univ.filter (fun u => 0 < f u) := by rw [hS]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
      exact le_antisymm hu (hf_nn u)
    simp [hf0]
  | succ k ih =>
    intro f hk hf_nn hvol
    set S := Finset.univ.filter (fun u => 0 < f u)
    by_cases hSne : S.Nonempty
    · have hSuniv : S ≠ Finset.univ := by
        intro hEq
        have hsum_all : (∑ u : Fin n, d u) ≤ (∑ u : Fin n, d u) / 2 := by
          simpa [S, hEq] using hvol
        have hVpos : 0 < ∑ u : Fin n, d u :=
          Finset.sum_pos (fun u _ => hd_pos u) ⟨hSne.choose, Finset.mem_univ _⟩
        linarith
      have hSc_vol : (∑ u ∈ S, d u) ≤ ∑ u ∈ Sᶜ, d u := by
        have htot : (∑ u ∈ S, d u) + ∑ u ∈ Sᶜ, d u = ∑ u : Fin n, d u :=
          Finset.sum_add_sum_compl S d
        linarith
      have hexpS : φ * ∑ u ∈ S, d u ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v := by
        have h := hexp S hSne hSuniv
        rwa [min_eq_left hSc_vol] at h
      have himg : (S.image f).Nonempty := hSne.image f
      let m := (S.image f).min' himg
      obtain ⟨u₀, hu₀S, hu₀m⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image f) himg)
      have hm_pos : 0 < m := by
        have := (Finset.mem_filter.mp hu₀S).2
        linarith
      have hm_le : ∀ u ∈ S, m ≤ f u := fun u hu =>
        Finset.min'_le _ _ (Finset.mem_image_of_mem f hu)
      let f' : Fin n → ℝ := fun u => if u ∈ S then f u - m else 0
      have hf'_nn : ∀ u, 0 ≤ f' u := by
        intro u
        by_cases hu : u ∈ S
        · simp [f', hu, hm_le u hu]
        · simp [f', hu]
      let S' := Finset.univ.filter (fun u => 0 < f' u)
      have hS'_sub : S' ⊆ S.erase u₀ := by
        intro u hu
        have hpos := (Finset.mem_filter.mp hu).2
        have huS : u ∈ S := by
          by_contra hnu
          simp [f', hnu] at hpos
        refine Finset.mem_erase.mpr ⟨?_, huS⟩
        intro hEq
        subst hEq
        simp [f', huS] at hpos
        linarith
      have hS'_card : S'.card ≤ k := by
        have h1 : S'.card ≤ (S.erase u₀).card := Finset.card_le_card hS'_sub
        have h2 : (S.erase u₀).card = S.card - 1 := Finset.card_erase_of_mem hu₀S
        omega
      have hS'_vol : (∑ u ∈ S', d u) ≤ (∑ u : Fin n, d u) / 2 := by
        have hsub : S' ⊆ S := Finset.Subset.trans hS'_sub (Finset.erase_subset u₀ S)
        have hle : (∑ u ∈ S', d u) ≤ ∑ u ∈ S, d u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => le_of_lt (hd_pos u)
        exact le_trans hle hvol
      have hIH := ih f' hS'_card hf'_nn hS'_vol
      have hdeg_split : (∑ u : Fin n, d u * f u) =
          m * (∑ u ∈ S, d u) + ∑ u : Fin n, d u * f' u := by
        have h1 : ∀ u : Fin n, d u * f u = (if u ∈ S then m * d u else 0) + d u * f' u := by
          intro u
          by_cases hu : u ∈ S
          · simp [f', hu]; ring
          · have hfu : f u = 0 := by
              have hle : f u ≤ 0 := by
                simpa [S] using hu
              exact le_antisymm hle (hf_nn u)
            simp [f', hu, hfu]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      have hcut_split :
          (∑ u : Fin n, ∑ v : Fin n, w u v * |f u - f v|) =
            2 * m * (∑ u ∈ S, ∑ v ∈ Sᶜ, w u v) +
              ∑ u : Fin n, ∑ v : Fin n, w u v * |f' u - f' v| := by
        have hterm : ∀ u v : Fin n,
            w u v * |f u - f v| =
              (if u ∈ S ∧ v ∈ Sᶜ then m * w u v else 0) +
              (if u ∈ Sᶜ ∧ v ∈ S then m * w u v else 0) +
              w u v * |f' u - f' v| := by
          intro u v
          have hfu0 : u ∉ S → f u = 0 := fun h =>
            le_antisymm (by simpa [S] using h) (hf_nn u)
          have hfv0 : v ∉ S → f v = 0 := fun h =>
            le_antisymm (by simpa [S] using h) (hf_nn v)
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
          · simp [f', hu, hv]
          · have hfu_pos : 0 ≤ f u := hf_nn u
            have hf'u_nn : 0 ≤ f u - m := sub_nonneg.mpr (hm_le u hu)
            simp [f', hu, hv, hfv0 hv, abs_of_nonneg hfu_pos, abs_of_nonneg hf'u_nn]
            ring
          · have hfv_pos : 0 ≤ f v := hf_nn v
            have hmf_np : m - f v ≤ 0 := sub_nonpos.mpr (hm_le v hv)
            simp [f', hu, hv, hfu0 hu, abs_of_nonneg hfv_pos, abs_of_nonpos hmf_np]
            ring
          · simp [f', hu, hv, hfu0 hu, hfv0 hv]
        simp only [hterm, Finset.sum_add_distrib]
        have hA : (∑ u : Fin n, ∑ v : Fin n, if u ∈ S ∧ v ∈ Sᶜ then m * w u v else 0) =
            m * ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v := by
          simp only [Finset.mul_sum]
          have h1 : ∀ u : Fin n,
              (∑ v : Fin n, if u ∈ S ∧ v ∈ Sᶜ then m * w u v else 0) =
                if u ∈ S then ∑ v ∈ Sᶜ, m * w u v else 0 := by
            intro u
            by_cases hu : u ∈ S
            · simp only [hu, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
            · simp [hu]
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
        have hB : (∑ u : Fin n, ∑ v : Fin n, if u ∈ Sᶜ ∧ v ∈ S then m * w u v else 0) =
            m * ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
          have h1 : ∀ v : Fin n,
              (∑ u : Fin n, if u ∈ Sᶜ ∧ v ∈ S then m * w u v else 0) =
                if v ∈ S then ∑ u ∈ Sᶜ, m * w v u else 0 := by
            intro v
            by_cases hv : v ∈ S
            · simp only [hv, and_true, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
              refine Finset.sum_congr rfl fun u _ => by rw [hw_sym u v]
            · simp [hv]
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
        rw [hA, hB]
        ring
      rw [hdeg_split, hcut_split]
      have hm_exp : φ * (m * ∑ u ∈ S, d u) ≤ m * ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v := by
        have h := mul_le_mul_of_nonneg_left hexpS (le_of_lt hm_pos)
        linarith
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      have hf0 : ∀ u, f u = 0 := by
        intro u
        have hu : u ∉ S := by rw [hSne]; simp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
        exact le_antisymm hu (hf_nn u)
      simp [hf0]

private lemma cheeger_sq_nonneg {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw_sym : ∀ u v, w u v = w v u) (hw_nn : ∀ u v, 0 ≤ w u v)
    (d : Fin n → ℝ) (hd_eq : ∀ u, d u = ∑ v : Fin n, w u v) (hd_pos : ∀ u, 0 < d u)
    (φ : ℝ) (hφ : 0 < φ)
    (hexp : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      φ * min (∑ u ∈ S, d u) (∑ u ∈ Sᶜ, d u) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v)
    (g : Fin n → ℝ) (hg_nn : ∀ u, 0 ≤ g u)
    (hvol : (∑ u ∈ Finset.univ.filter (fun u => 0 < g u), d u) ≤ (∑ u : Fin n, d u) / 2) :
    (φ ^ 2 / 2) * ∑ u : Fin n, d u * g u ^ 2 ≤ lapForm w g := by
  let f : Fin n → ℝ := fun u => g u ^ 2
  have hf_nn : ∀ u, 0 ≤ f u := fun u => sq_nonneg (g u)
  have hf_supp : Finset.univ.filter (fun u => 0 < f u) =
      Finset.univ.filter (fun u => 0 < g u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    constructor
    · intro h
      exact lt_of_not_ge fun hle => by
        have hg0 : g u = 0 := le_antisymm hle (hg_nn u)
        simp [hg0] at h
    · intro h
      exact sq_pos_of_pos h
  have hvol_f : (∑ u ∈ Finset.univ.filter (fun u => 0 < f u), d u) ≤ (∑ u : Fin n, d u) / 2 := by
    rw [hf_supp]; exact hvol
  have hcut := cheeger_cut_nonneg w hw_sym hw_nn d hd_pos φ hφ hexp n f
    (le_trans (Finset.card_le_univ _) (by simp)) hf_nn hvol_f
  by_cases hG0 : ∑ u : Fin n, d u * g u ^ 2 = 0
  · rw [hG0, mul_zero]
    simp only [lapForm]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun v _ => mul_nonneg (hw_nn u v) (sq_nonneg _))
  · have hG_pos : 0 < ∑ u : Fin n, d u * g u ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun u _ => mul_nonneg (le_of_lt (hd_pos u)) (sq_nonneg _))
        (Ne.symm hG0)
    let P : Finset (Fin n × Fin n) := Finset.univ ×ˢ Finset.univ
    let a : Fin n × Fin n → ℝ := fun p => Real.sqrt (w p.1 p.2) * |g p.1 - g p.2|
    let b : Fin n × Fin n → ℝ := fun p => Real.sqrt (w p.1 p.2) * (g p.1 + g p.2)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P a b
    have hab : ∑ p ∈ P, a p * b p = ∑ u : Fin n, ∑ v : Fin n, w u v * |f u - f v| := by
      dsimp only [P]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hsq : Real.sqrt (w u v) * Real.sqrt (w u v) = w u v :=
        Real.mul_self_sqrt (hw_nn u v)
      have habs : |f u - f v| = |g u - g v| * (g u + g v) := by
        have hdiff : f u - f v = (g u - g v) * (g u + g v) := by simp only [f]; ring
        rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (hg_nn u) (hg_nn v))]
      simp only [a, b]
      calc
        Real.sqrt (w u v) * |g u - g v| * (Real.sqrt (w u v) * (g u + g v))
          = (Real.sqrt (w u v) * Real.sqrt (w u v)) * (|g u - g v| * (g u + g v)) := by ring
        _ = w u v * |f u - f v| := by rw [hsq, habs]
    have ha2 : ∑ p ∈ P, a p ^ 2 = 2 * lapForm w g := by
      dsimp only [P]
      rw [Finset.sum_product]
      simp only [lapForm]
      have hsum : (∑ u : Fin n, ∑ v : Fin n, a (u, v) ^ 2) =
          ∑ u : Fin n, ∑ v : Fin n, w u v * (g u - g v) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        simp only [a, mul_pow, Real.sq_sqrt (hw_nn u v), sq_abs]
      rw [hsum]
      ring
    have hb2 : ∑ p ∈ P, b p ^ 2 ≤ 4 * ∑ u : Fin n, d u * g u ^ 2 := by
      dsimp only [P]
      rw [Finset.sum_product]
      have h1 : ∀ u v : Fin n, b (u, v) ^ 2 ≤ 2 * (w u v * g u ^ 2 + w u v * g v ^ 2) := by
        intro u v
        simp only [b, mul_pow, Real.sq_sqrt (hw_nn u v)]
        have hsq : (g u + g v) ^ 2 ≤ 2 * (g u ^ 2 + g v ^ 2) := by nlinarith [sq_nonneg (g u - g v)]
        nlinarith [hw_nn u v]
      have h2 : ∑ u : Fin n, ∑ v : Fin n, b (u, v) ^ 2 ≤
          ∑ u : Fin n, ∑ v : Fin n, 2 * (w u v * g u ^ 2 + w u v * g v ^ 2) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h1 u v
      have hsum_uv : (∑ u : Fin n, ∑ v : Fin n, (w u v * g u ^ 2 + w u v * g v ^ 2)) =
          2 * ∑ u : Fin n, d u * g u ^ 2 := by
        simp only [Finset.sum_add_distrib]
        have hleft : (∑ u : Fin n, ∑ v : Fin n, w u v * g u ^ 2) = ∑ u : Fin n, d u * g u ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_mul, ← hd_eq u]
        have hright : (∑ u : Fin n, ∑ v : Fin n, w u v * g v ^ 2) = ∑ u : Fin n, d u * g u ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          have : (∑ u : Fin n, w u v * g v ^ 2) = (∑ u : Fin n, w v u) * g v ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by rw [hw_sym u v]
          rw [this, ← hd_eq v]
        rw [hleft, hright]; ring
      calc
        ∑ u : Fin n, ∑ v : Fin n, b (u, v) ^ 2
          ≤ ∑ u : Fin n, ∑ v : Fin n, 2 * (w u v * g u ^ 2 + w u v * g v ^ 2) := h2
        _ = 2 * ∑ u : Fin n, ∑ v : Fin n, (w u v * g u ^ 2 + w u v * g v ^ 2) := by
          simp [Finset.mul_sum]
        _ = 4 * ∑ u : Fin n, d u * g u ^ 2 := by rw [hsum_uv]; ring
    rw [hab, ha2] at hcs
    have hphi_nn : 0 ≤ φ * ∑ u : Fin n, d u * g u ^ 2 :=
      mul_nonneg (le_of_lt hφ) (le_of_lt hG_pos)
    have hlap_nn : 0 ≤ 2 * lapForm w g := by
      rw [← ha2]
      exact Finset.sum_nonneg fun p _ => sq_nonneg _
    have hcut2 : 2 * (φ * ∑ u : Fin n, d u * g u ^ 2) ≤
        ∑ u : Fin n, ∑ v : Fin n, w u v * |f u - f v| := by
      simpa [f] using by linarith
    have hsq1 : (2 * (φ * ∑ u : Fin n, d u * g u ^ 2)) ^ 2 ≤
        (∑ u : Fin n, ∑ v : Fin n, w u v * |f u - f v|) ^ 2 := by
      nlinarith
    have hsq2 : (∑ u : Fin n, ∑ v : Fin n, w u v * |f u - f v|) ^ 2 ≤
        (2 * lapForm w g) * (4 * ∑ u : Fin n, d u * g u ^ 2) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hb2 hlap_nn)
    have hsq3 : 4 * φ ^ 2 * (∑ u : Fin n, d u * g u ^ 2) ^ 2 ≤
        8 * lapForm w g * (∑ u : Fin n, d u * g u ^ 2) := by
      nlinarith
    have hfinal : (φ ^ 2 / 2 * (∑ u : Fin n, d u * g u ^ 2)) * (∑ u : Fin n, d u * g u ^ 2) ≤
        lapForm w g * (∑ u : Fin n, d u * g u ^ 2) := by
      linarith
    exact le_of_mul_le_mul_right hfinal hG_pos

private lemma cheeger_split {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw_sym : ∀ u v, w u v = w v u) (hw_nn : ∀ u v, 0 ≤ w u v)
    (d : Fin n → ℝ) (hd_eq : ∀ u, d u = ∑ v : Fin n, w u v) (hd_pos : ∀ u, 0 < d u)
    (φ : ℝ) (hφ : 0 < φ)
    (hexp : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      φ * min (∑ u ∈ S, d u) (∑ u ∈ Sᶜ, d u) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v)
    (z : Fin n → ℝ)
    (hpos : (∑ u ∈ Finset.univ.filter (fun u => 0 < z u), d u) ≤ (∑ u : Fin n, d u) / 2)
    (hneg : (∑ u ∈ Finset.univ.filter (fun u => z u < 0), d u) ≤ (∑ u : Fin n, d u) / 2) :
    (φ ^ 2 / 2) * ∑ u : Fin n, d u * z u ^ 2 ≤ lapForm w z := by
  let zp : Fin n → ℝ := fun u => max (z u) 0
  let zm : Fin n → ℝ := fun u => max (-z u) 0
  have hzp_nn : ∀ u, 0 ≤ zp u := fun u => le_max_right _ _
  have hzm_nn : ∀ u, 0 ≤ zm u := fun u => le_max_right _ _
  have hzp_supp : Finset.univ.filter (fun u => 0 < zp u) =
      Finset.univ.filter (fun u => 0 < z u) := by
    ext u; simp [zp]
  have hzm_supp : Finset.univ.filter (fun u => 0 < zm u) =
      Finset.univ.filter (fun u => z u < 0) := by
    ext u; simp [zm]
  have hp := cheeger_sq_nonneg w hw_sym hw_nn d hd_eq hd_pos φ hφ hexp zp hzp_nn
    (by rw [hzp_supp]; exact hpos)
  have hm := cheeger_sq_nonneg w hw_sym hw_nn d hd_eq hd_pos φ hφ hexp zm hzm_nn
    (by rw [hzm_supp]; exact hneg)
  have hsq_eq : ∀ u, z u ^ 2 = zp u ^ 2 + zm u ^ 2 := by
    intro u
    by_cases h : 0 ≤ z u
    · simp [zp, zm, h]
    · have hlt : z u ≤ 0 := le_of_not_ge h
      simp [zp, zm, hlt]
  have hdiff_le : ∀ u v, (zp u - zp v) ^ 2 + (zm u - zm v) ^ 2 ≤ (z u - z v) ^ 2 := by
    intro u v
    by_cases hu : 0 ≤ z u <;> by_cases hv : 0 ≤ z v
    · simp [zp, zm, hu, hv]
    · have hv' : z v ≤ 0 := le_of_not_ge hv
      simp [zp, zm, hu, hv']
      nlinarith
    · have hu' : z u ≤ 0 := le_of_not_ge hu
      simp [zp, zm, hu', hv]
      nlinarith
    · have hu' : z u ≤ 0 := le_of_not_ge hu
      have hv' : z v ≤ 0 := le_of_not_ge hv
      simp [zp, zm, hu', hv']
      ring_nf; rfl
  have hsum_sq : ∑ u : Fin n, d u * z u ^ 2 =
      (∑ u : Fin n, d u * zp u ^ 2) + ∑ u : Fin n, d u * zm u ^ 2 := by
    simp_rw [hsq_eq, mul_add, Finset.sum_add_distrib]
  have hlap_le : lapForm w zp + lapForm w zm ≤ lapForm w z := by
    simp only [lapForm]
    have hsum : (∑ u : Fin n, ∑ v : Fin n, w u v * (zp u - zp v) ^ 2) +
        ∑ u : Fin n, ∑ v : Fin n, w u v * (zm u - zm v) ^ 2 ≤
        ∑ u : Fin n, ∑ v : Fin n, w u v * (z u - z v) ^ 2 := by
      simp_rw [← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (hdiff_le u v) (hw_nn u v)
    linarith
  rw [hsum_sq, mul_add]
  linarith

private lemma exists_weighted_median {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) (hd_pos : ∀ u, 0 < d u)
    (y : Fin n → ℝ) :
    ∃ c : ℝ,
      (∑ u ∈ Finset.univ.filter (fun u => 0 < y u - c), d u) ≤ (∑ u : Fin n, d u) / 2 ∧
      (∑ u ∈ Finset.univ.filter (fun u => y u - c < 0), d u) ≤ (∑ u : Fin n, d u) / 2 := by
  let V := ∑ u : Fin n, d u
  let vals : Finset ℝ := Finset.univ.image y
  have hne_u : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hvals_ne : vals.Nonempty := hne_u.image y
  let good : Finset ℝ := vals.filter (fun t => V / 2 ≤ ∑ u ∈ Finset.univ.filter (fun u => y u ≤ t), d u)
  let tmax := vals.max' hvals_ne
  have htmax_mem : tmax ∈ good := by
    refine Finset.mem_filter.mpr ⟨Finset.max'_mem vals hvals_ne, ?_⟩
    have hall : Finset.univ.filter (fun u => y u ≤ tmax) = Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_max' vals (y u) (Finset.mem_image_of_mem y (Finset.mem_univ u))
    rw [hall]
    have hV : 0 ≤ V := Finset.sum_nonneg fun u _ => le_of_lt (hd_pos u)
    linarith
  have hgood_ne : good.Nonempty := ⟨tmax, htmax_mem⟩
  let c := good.min' hgood_ne
  have hc_mem := Finset.min'_mem good hgood_ne
  have hc_good : V / 2 ≤ ∑ u ∈ Finset.univ.filter (fun u => y u ≤ c), d u :=
    (Finset.mem_filter.mp hc_mem).2
  refine ⟨c, ?_, ?_⟩
  · have hcompl : Finset.univ.filter (fun u => 0 < y u - c) =
        (Finset.univ.filter (fun u => y u ≤ c))ᶜ := by
      ext u; simp [sub_pos, not_le]
    rw [hcompl]
    have htot : (∑ u ∈ Finset.univ.filter (fun u => y u ≤ c), d u) +
        (∑ u ∈ (Finset.univ.filter (fun u => y u ≤ c))ᶜ, d u) = V :=
      Finset.sum_add_sum_compl _ d
    linarith
  · have hlt_empty_or :
        (Finset.univ.filter (fun u => y u - c < 0) = ∅) ∨
        (Finset.univ.filter (fun u => y u - c < 0)).Nonempty :=
      Finset.eq_empty_or_nonempty _
    rcases hlt_empty_or with hemp | hne_lt
    · rw [hemp, Finset.sum_empty]
      have hV : 0 ≤ V := Finset.sum_nonneg fun u _ => le_of_lt (hd_pos u)
      linarith
    · let below : Finset ℝ := vals.filter (fun t => t < c)
      have hbelow_ne : below.Nonempty := by
        obtain ⟨u₀, hu₀⟩ := hne_lt
        have hyu₀ : y u₀ < c := sub_neg.mp (Finset.mem_filter.mp hu₀).2
        exact ⟨y u₀, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem y (Finset.mem_univ u₀), hyu₀⟩⟩
      let c' := below.max' hbelow_ne
      have hc'_mem := Finset.max'_mem below hbelow_ne
      have hc'_vals : c' ∈ vals := (Finset.mem_filter.mp hc'_mem).1
      have hc'_lt : c' < c := (Finset.mem_filter.mp hc'_mem).2
      have hc'_not_good : c' ∉ good := fun hg =>
        not_le_of_gt hc'_lt (Finset.min'_le good c' hg)
      have hc'_sum_lt : ∑ u ∈ Finset.univ.filter (fun u => y u ≤ c'), d u < V / 2 := by
        by_contra hge
        push Not at hge
        exact hc'_not_good (Finset.mem_filter.mpr ⟨hc'_vals, hge⟩)
      have heq_set : Finset.univ.filter (fun u => y u - c < 0) =
          Finset.univ.filter (fun u => y u ≤ c') := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_neg]
        constructor
        · intro hyu
          have hyu_below : y u ∈ below :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem y (Finset.mem_univ u), hyu⟩
          exact Finset.le_max' below (y u) hyu_below
        · intro hyu
          exact lt_of_le_of_lt hyu hc'_lt
      rw [heq_set]
      exact le_of_lt hc'_sum_lt

private lemma cheeger_orthog {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℝ)
    (hw_sym : ∀ u v, w u v = w v u) (hw_nn : ∀ u v, 0 ≤ w u v)
    (d : Fin n → ℝ) (hd_eq : ∀ u, d u = ∑ v : Fin n, w u v) (hd_pos : ∀ u, 0 < d u)
    (φ : ℝ) (hφ : 0 < φ)
    (hexp : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      φ * min (∑ u ∈ S, d u) (∑ u ∈ Sᶜ, d u) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v)
    (y : Fin n → ℝ) (hy : ∑ u : Fin n, d u * y u = 0) :
    (φ ^ 2 / 2) * ∑ u : Fin n, d u * y u ^ 2 ≤ lapForm w y := by
  obtain ⟨c, hc_pos, hc_neg⟩ := exists_weighted_median hn d hd_pos y
  let z : Fin n → ℝ := fun u => y u - c
  have hsplit := cheeger_split w hw_sym hw_nn d hd_eq hd_pos φ hφ hexp z hc_pos hc_neg
  have hlap_eq : lapForm w z = lapForm w y := by
    simp only [lapForm]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [z]
  have hnorm_le : ∑ u : Fin n, d u * y u ^ 2 ≤ ∑ u : Fin n, d u * z u ^ 2 := by
    have hexp_z : ∑ u : Fin n, d u * z u ^ 2 =
        (∑ u : Fin n, d u * y u ^ 2) - 2 * c * (∑ u : Fin n, d u * y u) +
          c ^ 2 * (∑ u : Fin n, d u) := by
      have hterm : ∀ u : Fin n, d u * z u ^ 2 = d u * y u ^ 2 - 2 * c * (d u * y u) + c ^ 2 * d u := by
        intro u; simp only [z]; ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp_z, hy, mul_zero, sub_zero]
    have hnonneg : 0 ≤ c ^ 2 * ∑ u : Fin n, d u :=
      mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun u _ => le_of_lt (hd_pos u))
    linarith
  have hphi2 : 0 ≤ φ ^ 2 / 2 := by positivity
  calc
    (φ ^ 2 / 2) * ∑ u : Fin n, d u * y u ^ 2
      ≤ (φ ^ 2 / 2) * ∑ u : Fin n, d u * z u ^ 2 := mul_le_mul_of_nonneg_left hnorm_le hphi2
    _ ≤ lapForm w z := hsplit
    _ = lapForm w y := hlap_eq

theorem solution (n : ℕ) (G H : Graph) (φ Δ ρ η ε : ℝ)
    (hn : 2 ≤ n) (hG : ValidGraph n G) (hH : ReweightedSubgraph n G H)
    (hφ : 0 < φ) (hΔ : 0 < Δ) (hρ : 0 < ρ) (hε : 0 < ε) (hη : 0 ≤ η)
    (hexp : Expander n φ G)
    (hdegrees : ∀ v : Fin n, Δ / ρ ≤ degree n G v ∧ degree n G v ≤ Δ)
    (hscale : η ≤ φ ^ 2 * ε / (2 * ρ))
    (herror : opNorm (laplacian n H - laplacian n G) ≤ η * Δ) :
    SpectralApprox n ε G H := by
  have _ := hH
  have _ := hη
  have hG_sym : ∀ u v, pairWeights n G u v = pairWeights n G v u := pairWeights_symm n G
  have hG_nn : ∀ u v, 0 ≤ pairWeights n G u v :=
    pairWeights_nonneg_of n G (fun e he => le_of_lt (hG.2 e he).2.2.2)
  have hH_sym : ∀ u v, pairWeights n H u v = pairWeights n H v u := pairWeights_symm n H
  have hn_pos : 0 < n := by omega
  have hd_pos : ∀ u : Fin n, 0 < degree n G u := fun u =>
    lt_of_lt_of_le (div_pos hΔ hρ) (hdegrees u).1
  refine ⟨lapMat_isSymm (pairWeights n H) hH_sym, ?_⟩
  intro x
  have hLG_form : x ⬝ᵥ (laplacian n G *ᵥ x) = lapForm (pairWeights n G) x :=
    dotProduct_lapMat_mulVec_eq_lapForm (pairWeights n G) hG_sym x
  have hLH_form : x ⬝ᵥ (laplacian n H *ᵥ x) = lapForm (pairWeights n H) x :=
    dotProduct_lapMat_mulVec_eq_lapForm (pairWeights n H) hH_sym x
  have hslot : laplacianForm (slotWeights n G) x = lapForm (pairWeights n G) x := by
    simp only [laplacianForm, pairWeight_slotWeights_eq n G hG]
  rw [hslot, hLH_form]
  let μ : ℝ := (∑ u : Fin n, x u) / (n : ℝ)
  let x₀ : Fin n → ℝ := fun u => x u - μ
  have hx₀_sum : ∑ u : Fin n, x₀ u = 0 := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [x₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, μ]
    field_simp [hnR]
    ring
  have hlapG_x₀ : lapForm (pairWeights n G) x₀ = lapForm (pairWeights n G) x := by
    simp only [lapForm]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [x₀]
  have hlapH_x₀ : lapForm (pairWeights n H) x₀ = lapForm (pairWeights n H) x := by
    simp only [lapForm]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [x₀]
  let V : ℝ := ∑ u : Fin n, degree n G u
  have hV_pos : 0 < V := Finset.sum_pos (fun u _ => hd_pos u) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let α : ℝ := (∑ u : Fin n, degree n G u * x₀ u) / V
  let y : Fin n → ℝ := fun u => x₀ u - α
  have hy_orth : ∑ u : Fin n, degree n G u * y u = 0 := by
    have hVne : V ≠ 0 := ne_of_gt hV_pos
    have hexp_y : ∀ u : Fin n, degree n G u * y u = degree n G u * x₀ u - α * degree n G u := by
      intro u; simp only [y]; ring
    simp only [hexp_y, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ u : Fin n, degree n G u * x₀ u) - α * V = 0
    simp only [α]
    field_simp [hVne]
    ring
  have hlapG_y : lapForm (pairWeights n G) y = lapForm (pairWeights n G) x₀ := by
    simp only [lapForm]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [y]
  have hy_norm : ∑ u : Fin n, x₀ u ^ 2 ≤ ∑ u : Fin n, y u ^ 2 := by
    have hexp_y2 : ∀ u : Fin n, y u ^ 2 = x₀ u ^ 2 - 2 * α * x₀ u + α ^ 2 := by
      intro u; simp only [y]; ring
    simp only [hexp_y2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hx₀_sum, mul_zero, sub_zero]
    have hsq_nn : 0 ≤ ∑ _u : Fin n, α ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg α
    linarith
  have hcheeg := cheeger_orthog hn_pos (pairWeights n G) hG_sym hG_nn (degree n G)
    (fun _ => rfl) hd_pos φ hφ hexp y hy_orth
  have hdeg_lb : (Δ / ρ) * ∑ u : Fin n, y u ^ 2 ≤ ∑ u : Fin n, degree n G u * y u ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hdegrees u).1 (sq_nonneg _)
  have hnorm_G : η * Δ * ∑ u : Fin n, x₀ u ^ 2 ≤ ε * lapForm (pairWeights n G) x := by
    calc
      η * Δ * ∑ u : Fin n, x₀ u ^ 2
        ≤ (φ ^ 2 * ε / (2 * ρ)) * Δ * ∑ u : Fin n, x₀ u ^ 2 := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_right hscale (le_of_lt hΔ)
          · exact Finset.sum_nonneg fun u _ => sq_nonneg _
      _ ≤ (φ ^ 2 * ε / (2 * ρ)) * Δ * ∑ u : Fin n, y u ^ 2 := by
          apply mul_le_mul_of_nonneg_left hy_norm
          positivity
      _ = ε * ((φ ^ 2 / 2) * ((Δ / ρ) * ∑ u : Fin n, y u ^ 2)) := by ring
      _ ≤ ε * ((φ ^ 2 / 2) * ∑ u : Fin n, degree n G u * y u ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hε)
          exact mul_le_mul_of_nonneg_left hdeg_lb (by positivity)
      _ ≤ ε * lapForm (pairWeights n G) y := mul_le_mul_of_nonneg_left hcheeg (le_of_lt hε)
      _ = ε * lapForm (pairWeights n G) x := by rw [hlapG_y, hlapG_x₀]
  have hdiff_form :
      x₀ ⬝ᵥ ((laplacian n H - laplacian n G) *ᵥ x₀) =
        lapForm (pairWeights n H) x - lapForm (pairWeights n G) x := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
    dsimp only [laplacian]
    rw [dotProduct_lapMat_mulVec_eq_lapForm (pairWeights n H) hH_sym x₀]
    rw [dotProduct_lapMat_mulVec_eq_lapForm (pairWeights n G) hG_sym x₀]
    rw [hlapH_x₀, hlapG_x₀]
  have hnorm_err :
      |lapForm (pairWeights n H) x - lapForm (pairWeights n G) x| ≤ ε * lapForm (pairWeights n G) x := by
    rw [← hdiff_form]
    have h1 := abs_dotProduct_mulVec_le_opNorm (laplacian n H - laplacian n G) x₀
    have h2 : opNorm (laplacian n H - laplacian n G) * ∑ u : Fin n, x₀ u ^ 2 ≤
        η * Δ * ∑ u : Fin n, x₀ u ^ 2 :=
      mul_le_mul_of_nonneg_right herror (Finset.sum_nonneg fun u _ => sq_nonneg _)
    exact le_trans h1 (le_trans h2 hnorm_G)
  rcases abs_le.mp hnorm_err with ⟨hlow, hhigh⟩
  constructor <;> linarith
