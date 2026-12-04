-- Prove2me | solution 1 for EuclidDiamStream.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:33:14.480576+00:00
-- url     : https://prove2.me/submissions/d5b5fa6f-c99f-4afd-adea-743324973748

import Mathlib
import Definitions.hex_61.hex_2e.Def_EuclidDiamStream_IsBallSubspaceEvading

section
namespace EuclidDiamStream.Dev.L35

open Matrix Finset
open scoped MatrixOrder ComplexOrder

/-- Abel summation inequality. -/
lemma abel_nonneg (c a : ℕ → ℝ) (n : ℕ) (hC : ∀ j ≤ n, 0 ≤ ∑ k ∈ range j, c k)
    (ha : ∀ i j, i ≤ j → j < n → a j ≤ a i) (hn : ∑ k ∈ range n, c k = 0) :
    0 ≤ ∑ k ∈ range n, c k * a k := by
  have key : ∀ j, j < n → (∑ k ∈ range (j+1), c k) * a j ≤ ∑ k ∈ range (j+1), c k * a k := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : a (j+1) ≤ a j := ha j (j+1) (by omega) hj
      have h3 := hC (j+1) (by omega)
      rw [sum_range_succ _ (j+1), sum_range_succ (fun k => c k * a k) (j+1)]
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  cases n with
  | zero => simp
  | succ n =>
    have := key n (by omega)
    rw [hn] at this
    simpa using this

/-- Greedy basis. -/
lemma greedy {m : ℕ} (w : ℕ → (Fin m → ℝ)) (n : ℕ) :
    ∃ S : Finset ℕ, S ⊆ range n ∧
      (∀ j ≤ n, Submodule.span ℝ (w '' (↑(S ∩ range j) : Set ℕ))
          = Submodule.span ℝ (w '' (↑(range j) : Set ℕ))) ∧
      (∀ j ≤ n, Module.finrank ℝ (Submodule.span ℝ (w '' (↑(range j) : Set ℕ))) = (S ∩ range j).card) := by
  classical
  set S := (range n).filter (fun k => w k ∉ Submodule.span ℝ (w '' (↑(range k) : Set ℕ))) with hS
  refine ⟨S, filter_subset _ _, ?_⟩
  have key : ∀ j ≤ n, Submodule.span ℝ (w '' (↑(S ∩ range j) : Set ℕ))
          = Submodule.span ℝ (w '' (↑(range j) : Set ℕ)) ∧
      Module.finrank ℝ (Submodule.span ℝ (w '' (↑(range j) : Set ℕ))) = (S ∩ range j).card := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by simp, ?_⟩
      rw [range_zero, inter_empty, coe_empty, Set.image_empty, Submodule.span_empty, finrank_bot,
        card_empty]
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have himg : w '' (↑(range (j+1)) : Set ℕ) = insert (w j) (w '' (↑(range j) : Set ℕ)) := by
        rw [range_add_one, coe_insert, Set.image_insert_eq]
      by_cases hw : w j ∈ Submodule.span ℝ (w '' (↑(range j) : Set ℕ))
      · have hjS : j ∉ S := by
          rw [hS, mem_filter]; exact fun h => h.2 hw
        have e : S ∩ range (j+1) = S ∩ range j := by
          rw [range_add_one, inter_insert_of_notMem hjS]
        rw [e, himg, Submodule.span_insert_eq_span hw]
        exact ⟨h1, h2⟩
      · have hjS : j ∈ S := by
          rw [hS, mem_filter, mem_range]; exact ⟨by omega, hw⟩
        have e : S ∩ range (j+1) = insert j (S ∩ range j) := by
          rw [range_add_one, inter_insert_of_mem hjS]
        refine ⟨?_, ?_⟩
        · rw [e, himg, coe_insert, Set.image_insert_eq, Submodule.span_insert,
            Submodule.span_insert, h1]
        · have hlt : Submodule.span ℝ (w '' (↑(range j) : Set ℕ)) <
              Submodule.span ℝ (insert (w j) (w '' (↑(range j) : Set ℕ))) := by
            refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) (fun h => hw ?_)
            rw [h]; exact Submodule.subset_span (Set.mem_insert _ _)
          have h3 := Submodule.finrank_lt_finrank_of_lt hlt
          have h4 : Module.finrank ℝ (Submodule.span ℝ (insert (w j) (w '' (↑(range j) : Set ℕ))))
              ≤ Module.finrank ℝ (Submodule.span ℝ (w '' (↑(range j) : Set ℕ))) + 1 := by
            rw [Submodule.span_insert]
            refine le_trans (Submodule.finrank_add_le_finrank_add_finrank _ _) ?_
            have := finrank_span_le_card (R := ℝ) ({w j} : Set (Fin m → ℝ))
            simp only [Set.toFinset_singleton, card_singleton] at this
            omega
          rw [e, card_insert_of_notMem (by simp), himg]
          omega
  exact ⟨fun j hj => (key j hj).1, fun j hj => (key j hj).2⟩

lemma det_one_add_ge {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) :
    1 ≤ (1 + Q).det := by
  have hH : (1 + Q).IsHermitian := isHermitian_one.add hQ.isHermitian
  rw [hH.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  apply Finset.one_le_prod
  intro i _
  set v : Fin m → ℝ := ⇑(hH.eigenvectorBasis i) with hv
  have h1 : (1 + Q) *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
  have h2 : v ⬝ᵥ v = 1 := by
    have := hH.eigenvectorBasis.orthonormal.1 i
    have h3 := EuclideanSpace.real_norm_sq_eq (hH.eigenvectorBasis i)
    rw [this] at h3
    simp only [dotProduct, hv]
    simp only [sq] at h3
    linarith
  have h4 := hQ.dotProduct_mulVec_nonneg v
  have h5 := congrArg (fun z => v ⬝ᵥ z) h1
  simp only [add_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, h2] at h5
  simp only [star_trivial] at h4
  linarith

lemma det_add_ge {m : ℕ} (C P : Matrix (Fin m) (Fin m) ℝ) (hC : C.det ≠ 0) (hP : P.PosSemidef) :
    C.det ^ 2 ≤ (C * Cᵀ + P).det := by
  have hu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  set Q := C⁻¹ * P * (C⁻¹)ᵀ with hQ
  have hQp : Q.PosSemidef := by
    have := hP.mul_mul_conjTranspose_same C⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have e : C * Cᵀ + P = C * (1 + Q) * Cᵀ := by
    have h1 : C * Q * Cᵀ = P := by
      have h2 : (C⁻¹)ᵀ * Cᵀ = 1 := by
        rw [← transpose_mul, mul_nonsing_inv _ hu, transpose_one]
      calc C * Q * Cᵀ = (C * C⁻¹) * P * ((C⁻¹)ᵀ * Cᵀ) := by
            simp only [hQ, Matrix.mul_assoc]
        _ = P := by rw [h2, mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1]
  rw [e, det_mul, det_mul, det_transpose]
  have := det_one_add_ge Q hQp
  nlinarith [sq_nonneg C.det]

section Forster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

noncomputable def Mt (v : ι → Fin m → ℝ) (t : ι → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ i, Real.exp (t i) • vecMulVec (v i) (v i)

lemma quad (v : ι → Fin m → ℝ) (t : ι → ℝ) (x y : Fin m → ℝ) :
    x ⬝ᵥ Mt v t *ᵥ y = ∑ i, Real.exp (t i) * ((x ⬝ᵥ v i) * (v i ⬝ᵥ y)) := by
  simp only [Mt, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [vecMulVec_mulVec]
  simp only [op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
  ring

lemma herm_sum (v : ι → Fin m → ℝ) (t : ι → ℝ) (s : Finset ι) :
    (∑ i ∈ s, Real.exp (t i) • vecMulVec (v i) (v i)).PosSemidef := by
  refine posSemidef_sum s fun i _ => ?_
  have := posSemidef_vecMulVec_self_star (v i)
  rw [star_trivial] at this
  exact this.smul (Real.exp_pos _).le

lemma Mt_posDef (v : ι → Fin m → ℝ) (hv : Submodule.span ℝ (Set.range v) = ⊤) (t : ι → ℝ) :
    (Mt v t).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (herm_sum v t univ).isHermitian fun x hx => ?_
  rw [star_trivial, quad]
  have hterm : ∀ i, Real.exp (t i) * ((x ⬝ᵥ v i) * (v i ⬝ᵥ x)) = Real.exp (t i) * (x ⬝ᵥ v i) ^ 2 := by
    intro i; rw [dotProduct_comm (v i) x]; ring
  simp only [hterm]
  have hex : ∃ i, x ⬝ᵥ v i ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    have hall : ∀ y ∈ Submodule.span ℝ (Set.range v), x ⬝ᵥ y = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
      | zero => simp
      | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
      | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]
    have := hall x (by rw [hv]; trivial)
    exact dotProduct_self_eq_zero.mp this
  obtain ⟨i, hi⟩ := hex
  refine sum_pos' (fun j _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ⟨i, mem_univ _, ?_⟩
  exact mul_pos (Real.exp_pos _) (by positivity)

noncomputable def Phi (v : ι → Fin m → ℝ) (t : ι → ℝ) : ℝ :=
  Real.log (Mt v t).det - (m : ℝ) / Fintype.card ι * ∑ i, t i

lemma Phi_bdd (v : ι → Fin m → ℝ) (hv : Submodule.span ℝ (Set.range v) = ⊤) (hm : 0 < m)
    (ha : ∀ Z : Submodule ℝ (Fin m → ℝ), ∀ T : Finset ι, (∀ i ∈ T, v i ∈ Z) →
      T.card * m ≤ Module.finrank ℝ Z * Fintype.card ι) :
    ∃ L : ℝ, ∀ t, L ≤ Phi v t := by
  classical
  refine ⟨-∑ σ : Fin m → ι, |Real.log ((Matrix.of fun k j => v (σ j) k).det ^ 2)|, fun t => ?_⟩
  set n := Fintype.card ι with hn
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
      rw [Set.range_eq_empty, Submodule.span_empty] at hv
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact bot_ne_top hv
    · exact h
  -- order by decreasing t
  let e0 : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let e : Fin n ≃ ι := (Tuple.sort (fun k => -t (e0 k))).trans e0
  have hmono : ∀ i j : Fin n, i ≤ j → t (e j) ≤ t (e i) := by
    intro i j hij
    have := Tuple.monotone_sort (fun k => -t (e0 k)) hij
    simpa [e] using this
  let g : ℕ → ι := fun k => if h : k < n then e ⟨k, h⟩ else e ⟨0, hn0⟩
  have hg : ∀ k : Fin n, g k = e k := fun k => by simp [g, k.2]
  let w : ℕ → (Fin m → ℝ) := fun k => v (g k)
  obtain ⟨S, hSn, hSspan, hSrank⟩ := greedy w n
  have hwtop : Submodule.span ℝ (w '' (↑(range n) : Set ℕ)) = ⊤ := by
    rw [← top_le_iff, ← hv]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    refine ⟨(e.symm i : ℕ), by simp, ?_⟩
    simp only [w, hg, Equiv.apply_symm_apply]
  have hSn' : S ∩ range n = S := inter_eq_left.mpr hSn
  have hScard : S.card = m := by
    have := hSrank n le_rfl
    rw [hwtop, finrank_top, Module.finrank_fin_fun, hSn'] at this
    exact this.symm
  have ginj : Set.InjOn g (↑(range n) : Set ℕ) := by
    intro a ha' b hb' hab
    simp only [coe_range, Set.mem_Iio] at ha' hb'
    simp only [g, ha', hb', dif_pos] at hab
    simpa using e.injective hab
  -- Abel summation
  have habel : (m : ℝ) / n * ∑ i, t i ≤ ∑ k ∈ S, t (g k) := by
    set c : ℕ → ℝ := fun k => (if k ∈ S then 1 else 0) - (m:ℝ)/n with hc
    have hsum : ∀ j, ∑ k ∈ range j, c k = (S ∩ range j).card - (m:ℝ)/n * j := by
      intro j
      simp only [hc, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_boole]
      rw [filter_mem_eq_inter, inter_comm]
      ring
    have hnR : (0:ℝ) < n := by exact_mod_cast hn0
    have h0 := abel_nonneg c (fun k => t (g k)) n (by
        intro j hj
        rw [hsum]
        have h1 : ((range j).image g).card * m ≤ (S ∩ range j).card * n := by
          rw [← hSrank j hj]
          apply ha
          intro i hi
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
          exact Submodule.subset_span ⟨k, hk, rfl⟩
        rw [card_image_of_injOn (ginj.mono (by
          simpa using range_subset_range.mpr hj)), card_range] at h1
        have h2 : (j:ℝ) * m ≤ (S ∩ range j).card * n := by exact_mod_cast h1
        rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hnR]
        linarith) (by
        intro i j hij hj
        have hi : i < n := by omega
        simp only [g, hi, hj, dif_pos]
        exact hmono _ _ hij) (by
        rw [hsum, hSn', hScard]; field_simp; ring)
    have h3 : ∑ k ∈ range n, c k * t (g k) = ∑ k ∈ S, t (g k) - (m:ℝ)/n * ∑ k ∈ range n, t (g k) := by
      simp only [hc, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_sum]
      rw [sum_ite_mem, inter_comm, hSn']
    have h4 : ∑ k ∈ range n, t (g k) = ∑ i, t i := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => t (g k)), ← e.sum_comp t]
      simp only [hg]
    rw [h3, h4] at h0
    linarith
  -- determinant bound
  let σ : Fin m → ι := fun j => g (S.orderEmbOfFin hScard j)
  have hσinj : Function.Injective σ := by
    intro a b hab
    have := ginj (hSn (S.orderEmbOfFin_mem hScard a)) (hSn (S.orderEmbOfFin_mem hScard b)) hab
    exact (S.orderEmbOfFin hScard).injective this
  set V : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k j => v (σ j) k with hV
  have hVdet : V.det ≠ 0 := by
    have hsp : Submodule.span ℝ (Set.range V.col) = ⊤ := by
      have : Set.range V.col = w '' (↑S : Set ℕ) := by
        have h1 : V.col = w ∘ (S.orderEmbOfFin hScard) := rfl
        rw [h1, Set.range_comp, range_orderEmbOfFin]
      rw [this, ← hwtop]
      have := hSspan n le_rfl
      rwa [hSn'] at this
    have hli : LinearIndependent ℝ V.col := by
      apply linearIndependent_of_top_le_span_of_card_eq_finrank
      · rw [hsp]
      · simp
    have := linearIndependent_cols_iff_isUnit.mp hli
    exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp this)
  set d : Fin m → ℝ := fun j => Real.exp (t (σ j) / 2) with hd
  set C := V * diagonal d with hC
  have hCdet : C.det = V.det * ∏ j, d j := by rw [hC, det_mul, det_diagonal]
  have hprod : 0 < ∏ j, d j := prod_pos fun j _ => Real.exp_pos _
  have hCne : C.det ≠ 0 := by rw [hCdet]; exact mul_ne_zero hVdet hprod.ne'
  set T := univ.image σ with hT
  have hsplit : Mt v t = C * Cᵀ + ∑ i ∈ univ \ T, Real.exp (t i) • vecMulVec (v i) (v i) := by
    rw [Mt, ← sum_sdiff (subset_univ T), add_comm]
    congr 1
    rw [hT, sum_image (fun a _ b _ h => hσinj h)]
    ext a b
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    have : Real.exp (t (σ j)) = d j * d j := by
      rw [hd, ← Real.exp_add]; congr 1; ring
    simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hC, transpose_apply,
      mul_diagonal, hV, of_apply, this]
    ring
  have hdet : C.det ^ 2 ≤ (Mt v t).det := by
    rw [hsplit]; exact det_add_ge _ _ hCne (herm_sum v t _)
  have hprod2 : (∏ j, d j) ^ 2 = Real.exp (∑ k ∈ S, t (g k)) := by
    have h1 : ∑ k ∈ S, t (g k) = ∑ j, t (σ j) := by
      conv_lhs => rw [← image_orderEmbOfFin_univ S hScard]
      rw [sum_image (fun a _ b _ h => (S.orderEmbOfFin hScard).injective h)]
    rw [h1, Real.exp_sum, ← prod_pow]
    refine prod_congr rfl fun j _ => ?_
    rw [hd, sq, ← Real.exp_add]; congr 1; ring
  have hlog : Real.log (V.det ^ 2) + ∑ k ∈ S, t (g k) ≤ Real.log (Mt v t).det := by
    have h1 : 0 < V.det ^ 2 := by positivity
    have h2 : Real.log (C.det ^ 2) ≤ Real.log (Mt v t).det :=
      Real.log_le_log (by positivity) hdet
    rw [hCdet, mul_pow, hprod2, Real.log_mul h1.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    exact h2
  have hL : -∑ σ : Fin m → ι, |Real.log ((Matrix.of fun k j => v (σ j) k).det ^ 2)|
      ≤ Real.log (V.det ^ 2) := by
    have := single_le_sum (f := fun σ : Fin m → ι => |Real.log ((Matrix.of fun k j => v (σ j) k).det ^ 2)|)
      (fun _ _ => abs_nonneg _) (mem_univ σ)
    have h2 := neg_abs_le (Real.log (V.det ^ 2))
    change |Real.log (V.det ^ 2)| ≤ _ at this
    linarith
  unfold Phi
  rw [← hn]
  linarith

lemma forster (v : ι → Fin m → ℝ) (hv : Submodule.span ℝ (Set.range v) = ⊤) (hm : 0 < m)
    (hι : 0 < Fintype.card ι)
    (ha : ∀ Z : Submodule ℝ (Fin m → ℝ), ∀ T : Finset ι, (∀ i ∈ T, v i ∈ Z) →
      T.card * m ≤ Module.finrank ℝ Z * Fintype.card ι)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : Matrix (Fin m) (Fin m) ℝ, IsUnit R.det ∧
      ∀ u : Fin m → ℝ, u ⬝ᵥ u = 1 →
        (Fintype.card ι : ℝ) / ((1 + ε) * m) ≤
          ∑ i, (u ⬝ᵥ R *ᵥ v i) ^ 2 / ((R *ᵥ v i) ⬝ᵥ (R *ᵥ v i)) := by
  obtain ⟨L, hL⟩ := Phi_bdd v hv hm ha
  set n := Fintype.card ι with hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hι
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  set D := Phi v 0 - L + 1 with hD
  have hD1 : 1 ≤ D := by have := hL 0; linarith
  set b := ε * m / (2 * n) with hb
  have hb0 : 0 < b := by positivity
  set η := b ^ 2 / D with hη
  have hη0 : 0 < η := by positivity
  let Ψ : (ι → ℝ) → ℝ := fun t => Phi v t + η * ∑ i, t i ^ 2
  have hdetpos : ∀ t, 0 < (Mt v t).det := fun t => (Mt_posDef v hv t).det_pos
  have hcont : Continuous Ψ := by
    have h1 : Continuous fun t : ι → ℝ => (Mt v t).det := by
      apply Continuous.matrix_det
      unfold Mt
      exact continuous_finsetSum _ fun i _ =>
        (Real.continuous_exp.comp (continuous_apply i)).smul continuous_const
    have h2 : Continuous fun t : ι → ℝ => Real.log (Mt v t).det :=
      h1.log fun t => (hdetpos t).ne'
    simp only [Ψ, Phi]
    exact (h2.sub (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i))).add
      (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2))
  have hΨ0 : Ψ 0 = Phi v 0 := by simp [Ψ]
  set R0 := Real.sqrt (D / η) with hR0
  set K : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc (-R0) R0 with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have h0K : (0 : ι → ℝ) ∈ K := by
    intro i _
    have : 0 ≤ R0 := Real.sqrt_nonneg _
    exact ⟨by simpa using this, by simpa using this⟩
  obtain ⟨ts, htsK, hmin⟩ := hKc.exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
  have hglob : ∀ t, Ψ ts ≤ Ψ t := by
    intro t
    by_cases ht : t ∈ K
    · exact hmin ht
    · have h1 : Ψ ts ≤ Ψ 0 := hmin h0K
      have h2 : Ψ 0 ≤ Ψ t := by
        have : ∃ i, D / η < t i ^ 2 := by
          by_contra h
          push Not at h
          apply ht
          intro i _
          exact abs_le.mp (Real.abs_le_sqrt (h i))
        obtain ⟨i, hi⟩ := this
        have h3 : t i ^ 2 ≤ ∑ j, t j ^ 2 :=
          single_le_sum (f := fun j => t j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
        have h4 : D < η * ∑ j, t j ^ 2 := by
          rw [div_lt_iff₀ hη0] at hi
          nlinarith
        rw [hΨ0]
        have := hL t
        simp only [Ψ]
        linarith
      linarith
  set M := Mt v ts with hM
  have hMpd : M.PosDef := Mt_posDef v hv ts
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr (hdetpos ts).ne'
  set l : ι → ℝ := fun i => Real.exp (ts i) * (v i ⬝ᵥ M⁻¹ *ᵥ v i) with hl
  -- first order condition
  have hfoc : ∀ i, l i - (m:ℝ)/n + 2 * η * ts i = 0 := by
    intro i
    let tt : ℝ → (ι → ℝ) := fun h => ts + Pi.single i h
    have hdet : ∀ h, (Mt v (tt h)).det = M.det * (1 + (Real.exp h - 1) * l i) := by
      intro h
      have e : Mt v (tt h) = M + replicateCol Unit (((Real.exp h - 1) * Real.exp (ts i)) • v i)
          * replicateRow Unit (v i) := by
        have e2 : ∀ j, Real.exp (tt h j) • vecMulVec (v j) (v j)
            = Real.exp (ts j) • vecMulVec (v j) (v j)
              + (if j = i then ((Real.exp h - 1) * Real.exp (ts i)) • vecMulVec (v i) (v i) else 0) := by
          intro j
          by_cases hj : j = i
          · subst hj
            rw [if_pos rfl, ← add_smul]
            congr 1
            simp only [tt, Pi.add_apply, Pi.single_eq_same, Real.exp_add]
            ring
          · simp [tt, hj]
        rw [← vecMulVec_eq, smul_vecMulVec, hM]
        simp only [Mt, e2, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      rw [e, det_add_replicateCol_mul_replicateRow hMu]
      congr 1
      congr 1
      rw [det_unique]
      simp only [Matrix.add_apply, one_apply_eq]
      rw [Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol_apply,
        mulVec_smul, dotProduct_smul, smul_eq_mul, hl]
      ring
    have hpos : ∀ h, 0 < 1 + (Real.exp h - 1) * l i := by
      intro h
      have := hdetpos (tt h)
      rw [hdet] at this
      exact pos_of_mul_pos_right this (hdetpos ts).le
    let F : ℝ → ℝ := fun h => Real.log M.det + Real.log (1 + (Real.exp h - 1) * l i)
      - (m:ℝ)/n * ((∑ j, ts j) + h) + η * ((∑ j, ts j ^ 2) + 2 * ts i * h + h ^ 2)
    have hF : ∀ h, Ψ (tt h) = F h := by
      intro h
      have s1 : ∑ j, tt h j = (∑ j, ts j) + h := by
        simp [tt, sum_add_distrib]
      have s2 : ∑ j, tt h j ^ 2 = (∑ j, ts j ^ 2) + 2 * ts i * h + h ^ 2 := by
        have : ∀ j, tt h j ^ 2 = ts j ^ 2 + (if j = i then 2 * ts i * h + h ^ 2 else 0) := by
          intro j
          by_cases hj : j = i
          · subst hj; simp [tt]; ring
          · simp [tt, hj]
        simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
        ring
      simp only [Ψ, Phi, F, ← hn]
      rw [s1, s2, hdet, Real.log_mul (hdetpos ts).ne' (hpos h).ne']
    have hlocal : IsLocalMin F 0 := by
      refine Filter.Eventually.of_forall fun h => ?_
      have h0 : tt 0 = ts := by simp [tt]
      rw [← hF, ← hF, h0]
      exact hglob _
    have hder : HasDerivAt F (l i - (m:ℝ)/n + 2 * η * ts i) 0 := by
      have d1 : HasDerivAt (fun h => 1 + (Real.exp h - 1) * l i) (l i) 0 := by
        have := (((Real.hasDerivAt_exp 0).sub_const 1).mul_const (l i)).const_add 1
        simpa using this
      have d2 := d1.log (hpos 0).ne'
      have d3 : HasDerivAt (fun h => (m:ℝ)/n * ((∑ j, ts j) + h)) ((m:ℝ)/n) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).const_add (∑ j, ts j)).const_mul ((m:ℝ)/n)
      have d4 : HasDerivAt (fun h => η * ((∑ j, ts j ^ 2) + 2 * ts i * h + h ^ 2))
          (η * (2 * ts i)) 0 := by
        have a1 := ((hasDerivAt_id (0:ℝ)).const_mul (2 * ts i)).const_add (∑ j, ts j ^ 2)
        have a2 := (a1.add (hasDerivAt_pow 2 (0:ℝ))).const_mul η
        simpa using a2
      have := ((d2.const_add (Real.log M.det)).sub d3).add d4
      refine this.congr_deriv ?_
      simp only [Real.exp_zero, sub_self, zero_mul, add_zero, div_one]
      ring
    exact hlocal.hasDerivAt_eq_zero hder
  have hlbound : ∀ i, l i ≤ (1 + ε) * m / n := by
    intro i
    have h1 : η * ∑ j, ts j ^ 2 ≤ D := by
      have h2 : Ψ ts ≤ Ψ 0 := hglob 0
      rw [hΨ0] at h2
      have := hL ts
      simp only [Ψ] at h2
      linarith
    have h3 : ts i ^ 2 ≤ ∑ j, ts j ^ 2 :=
      single_le_sum (f := fun j => ts j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have h4 : (η * ts i) ^ 2 ≤ b ^ 2 := by
      have h5 : η * ts i ^ 2 ≤ D := le_trans (mul_le_mul_of_nonneg_left h3 hη0.le) h1
      have h6 : η * D = b ^ 2 := by rw [hη]; field_simp
      calc (η * ts i) ^ 2 = η * (η * ts i ^ 2) := by ring
        _ ≤ η * D := mul_le_mul_of_nonneg_left h5 hη0.le
        _ = b ^ 2 := h6
    have h7 := abs_le_of_sq_le_sq' h4 hb0.le
    have h8 := hfoc i
    have h9 : (1 + ε) * m / n = (m:ℝ)/n + 2 * b := by rw [hb]; field_simp
    rw [h9]
    linarith [h7.1]
  -- the matrix R
  obtain ⟨R, hRu, hR⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hMpd.inv.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hR
  have hRd : IsUnit R.det := (isUnit_iff_isUnit_det _).mp hRu
  refine ⟨R, hRd, fun u hu => ?_⟩
  have hRMR : R * M * Rᵀ = 1 := by
    have h1 : (Rᵀ * R) * M = 1 := by rw [← hR, nonsing_inv_mul _ hMu]
    have hRt : IsUnit Rᵀ.det := by rwa [det_transpose]
    have h2 : Rᵀ * (R * M * Rᵀ) = Rᵀ * 1 := by
      rw [Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    have := congrArg (fun X => (Rᵀ)⁻¹ * X) h2
    simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hRt, Matrix.one_mul] using this
  have hlw : ∀ i, l i = Real.exp (ts i) * ((R *ᵥ v i) ⬝ᵥ (R *ᵥ v i)) := by
    intro i
    simp only [hl]
    congr 1
    rw [hR, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hsum : ∑ i, Real.exp (ts i) * (u ⬝ᵥ R *ᵥ v i) ^ 2 = 1 := by
    have h1 : ∀ i, u ⬝ᵥ R *ᵥ v i = (Rᵀ *ᵥ u) ⬝ᵥ v i := by
      intro i
      rw [dotProduct_mulVec, mulVec_transpose]
    have h2 : (Rᵀ *ᵥ u) ⬝ᵥ M *ᵥ (Rᵀ *ᵥ u) = 1 := by
      rw [mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
        ← Matrix.mul_assoc, hRMR, one_mulVec, hu]
    rw [hM, quad] at h2
    rw [← h2]
    refine sum_congr rfl fun i _ => ?_
    rw [h1, dotProduct_comm (v i)]
    ring
  set c := (1 + ε) * m / n with hc
  have hc0 : 0 < c := by positivity
  have hmain : 1 ≤ c * ∑ i, (u ⬝ᵥ R *ᵥ v i) ^ 2 / ((R *ᵥ v i) ⬝ᵥ (R *ᵥ v i)) := by
    rw [← hsum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    set q := (R *ᵥ v i) ⬝ᵥ (R *ᵥ v i) with hq
    have hq0 : 0 ≤ q := sum_nonneg fun k _ => mul_self_nonneg _
    rcases hq0.lt_or_eq with h | h
    · have e : Real.exp (ts i) * (u ⬝ᵥ R *ᵥ v i) ^ 2 = l i * ((u ⬝ᵥ R *ᵥ v i) ^ 2 / q) := by
        rw [hlw i, ← hq]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (hlbound i) (div_nonneg (sq_nonneg _) hq0)
    · have hz : R *ᵥ v i = 0 := dotProduct_self_eq_zero.mp h.symm
      simp [hz]
  have e : (n:ℝ) / ((1 + ε) * m) = 1 / c := by rw [hc, one_div_div]
  rw [e, div_le_iff₀ hc0, mul_comm]
  exact hmain

end Forster

end EuclidDiamStream.Dev.L35

namespace EuclidDiamStream

open Matrix Finset EuclidDiamStream.Dev.L35 in
theorem chk_lemma_3_5 (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 2) (d τ s : ℕ) (f : Cube d → (Fin s → ℝ))
    (hf : IsBallSubspaceEvading δ τ f) :
    ∃ B : Matrix (Cube d) (Cube d) ℝ,
      (∀ x z, 0 ≤ B x z ∧ B x z ≤ 1) ∧
      B.rank ≤ s ^ 2 ∧
      (∀ x z, ham x z ≤ τ → B x z = 0) ∧
      (1 - 2 * δ) * 4 ^ d / (4 * (s : ℝ) ^ 2) ≤ ∑ x, ∑ z, (B x z) ^ 2 := by
  classical
  set Sp : Cube d → Submodule ℝ (Fin s → ℝ) :=
    fun x => Submodule.span ℝ (f '' (↑(hamBall x τ) : Set (Cube d))) with hSp
  set Y : Cube d → Finset (Cube d) := fun x => univ.filter (fun y => f y ∉ Sp x) with hY
  set N : ℝ := (2:ℝ) ^ d with hN
  have hN0 : 0 < N := by positivity
  have hcard : (Fintype.card (Cube d) : ℝ) = N := by simp [hN]
  have h4 : (4:ℝ) ^ d = N * N := by
    rw [hN, ← mul_pow]; norm_num
  have hpairs : (1 - δ) * (N * N) ≤ ∑ x, ((Y x).card : ℝ) := by
    unfold IsBallSubspaceEvading at hf
    rw [h4] at hf
    refine le_trans hf (le_of_eq ?_)
    have : (univ.filter (fun p : Cube d × Cube d => f p.2 ∉
        Submodule.span ℝ (f '' (↑(hamBall p.1 τ) : Set (Cube d))))).card = ∑ x, (Y x).card := by
      rw [card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [hY, card_filter]
    exact_mod_cast this
  set V : Finset (Cube d) := univ.filter (fun x => (1 - 2 * δ) * N ≤ ((Y x).card : ℝ)) with hV
  have hVcard : N / 2 ≤ (V.card : ℝ) := by
    have h1 : ∑ x, ((Y x).card : ℝ) ≤ (V.card : ℝ) * N + (N - V.card) * ((1 - 2 * δ) * N) := by
      rw [← sum_filter_add_sum_filter_not univ (fun x => (1 - 2 * δ) * N ≤ ((Y x).card : ℝ))]
      refine add_le_add ?_ ?_
      · rw [← hV, ← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun x _ => ?_
        rw [← hcard]; exact_mod_cast card_le_univ (Y x)
      · have h2 : ((univ.filter (fun x => ¬ (1 - 2 * δ) * N ≤ ((Y x).card : ℝ))).card : ℝ)
            = N - V.card := by
          have := card_filter_add_card_filter_not (s := (univ : Finset (Cube d)))
            (fun x => (1 - 2 * δ) * N ≤ ((Y x).card : ℝ))
          rw [← hV, card_univ] at this
          have h3 := congrArg (Nat.cast : ℕ → ℝ) this
          rw [Nat.cast_add, hcard] at h3
          linarith
        rw [← h2, ← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun x hx => ?_
        exact le_of_lt (not_le.mp (mem_filter.mp hx).2)
    have h3 := le_trans hpairs h1
    have h5 : δ * N * N ≤ δ * N * (2 * V.card) := by nlinarith
    have h6 := le_of_mul_le_mul_left h5 (mul_pos hδ hN0)
    linarith
  have hYpos : ∀ x ∈ V, (Y x).Nonempty := by
    intro x hx
    rw [← card_pos]
    have h1 := (mem_filter.mp hx).2
    have h2 : 0 < (1 - 2 * δ) * N := mul_pos (by linarith) hN0
    exact_mod_cast lt_of_lt_of_le h2 h1
  -- the vectors g x
  have hg : ∀ x, ∃ g : Fin s → ℝ, (∀ z ∈ hamBall x τ, f z ⬝ᵥ g = 0) ∧
      (∀ y, f y ∉ Sp x → f y ⬝ᵥ g ≠ 0) := by
    intro x
    let F : {y // f y ∉ Sp x} → Module.Dual ℝ (Sp x).dualAnnihilator :=
      fun y => (Module.Dual.eval ℝ (Fin s → ℝ) (f y.1)).comp (Sp x).dualAnnihilator.subtype
    have key : ∀ y, ∃ φ, F y φ ≠ 0 := by
      intro y
      obtain ⟨φ, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem y.2 inferInstance
      refine ⟨⟨φ, ?_⟩, h1⟩
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      have : φ w ∈ (Sp x).map φ := Submodule.mem_map_of_mem hw
      rw [h2] at this
      simpa using this
    have htop : ∀ y, LinearMap.ker (F y) ≠ ⊤ := by
      intro y h
      obtain ⟨φ, hφ⟩ := key y
      exact hφ (LinearMap.mem_ker.mp (h ▸ Submodule.mem_top : φ ∈ LinearMap.ker (F y)))
    obtain ⟨φ, hφ'⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
      (K := ℝ) (M := (Sp x).dualAnnihilator) (ι := {y // f y ∉ Sp x})
      (fun y => LinearMap.ker (F y)) htop
    have hφ : ∀ y, F y φ ≠ 0 := fun y h => hφ' y (LinearMap.mem_ker.mpr h)
    have hrep : ∀ w : Fin s → ℝ, w ⬝ᵥ (fun i => φ.1 (Pi.single i 1)) = φ.1 w := by
      intro w
      conv_rhs => rw [pi_eq_sum_univ' w]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct]
    refine ⟨fun i => φ.1 (Pi.single i 1), fun z hz => ?_, fun y hy => ?_⟩
    · rw [hrep]
      exact (Submodule.mem_dualAnnihilator φ.1).mp φ.2 _
        (Submodule.subset_span ⟨z, hz, rfl⟩)
    · rw [hrep]
      exact hφ ⟨y, hy⟩
  choose g hg0 hg1 using hg
  have hgne : ∀ x ∈ V, g x ≠ 0 := by
    intro x hx h
    obtain ⟨y, hy⟩ := hYpos x hx
    exact hg1 x y (mem_filter.mp hy).2 (by rw [h, dotProduct_zero])
  -- maximal ratio subset
  set r : Finset (Cube d) → ℕ :=
    fun T => Module.finrank ℝ (Submodule.span ℝ (g '' (↑T : Set (Cube d)))) with hr
  have hrpos : ∀ T ⊆ V, T.Nonempty → 0 < r T := by
    intro T hT ⟨x, hx⟩
    rw [hr]
    refine Nat.pos_of_ne_zero fun h => hgne x (hT hx) ?_
    have := Submodule.finrank_eq_zero.mp h
    have hm : g x ∈ Submodule.span ℝ (g '' (↑T : Set (Cube d))) :=
      Submodule.subset_span ⟨x, hx, rfl⟩
    rw [this] at hm
    simpa using hm
  have hVne : V.Nonempty := by
    rw [← card_pos]
    have : (0:ℝ) < V.card := lt_of_lt_of_le (by positivity) hVcard
    exact_mod_cast this
  obtain ⟨V', hV'mem, hmax⟩ := exists_max_image (V.powerset.filter (·.Nonempty))
    (fun T => (T.card : ℝ) / r T) ⟨V, mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, hVne⟩⟩
  rw [mem_filter, mem_powerset] at hV'mem
  obtain ⟨hV'V, hV'ne⟩ := hV'mem
  set W := Submodule.span ℝ (g '' (↑V' : Set (Cube d))) with hW
  set m := Module.finrank ℝ W with hm
  have hmr : r V' = m := rfl
  have hm0 : 0 < m := hrpos V' hV'V hV'ne
  have hms : m ≤ s := by
    have := Submodule.finrank_le W
    rwa [Module.finrank_fin_fun] at this
  have hs0 : 0 < s := lt_of_lt_of_le hm0 hms
  set n := V'.card with hn
  have hn0 : 0 < n := card_pos.mpr hV'ne
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0
  have hsR : (0:ℝ) < s := by exact_mod_cast hs0
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hratio : N / 2 / s ≤ (n:ℝ) / m := by
    have h1 := hmax V (mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, hVne⟩)
    rw [hmr] at h1
    refine le_trans ?_ h1
    have h2 : r V ≤ s := by
      have := Submodule.finrank_le (Submodule.span ℝ (g '' (↑V : Set (Cube d))))
      rwa [Module.finrank_fin_fun] at this
    have h3 : (0:ℝ) < r V := by exact_mod_cast hrpos V subset_rfl hVne
    have h5 : (r V : ℝ) ≤ s := by exact_mod_cast h2
    exact div_le_div₀ (Nat.cast_nonneg _) hVcard h3 h5
  -- coordinates
  let bs : Module.Basis (Fin m) ℝ W := Module.finBasis ℝ W
  have hgW : ∀ x : V', g x.1 ∈ W := fun x => Submodule.subset_span ⟨x.1, x.2, rfl⟩
  let v : V' → (Fin m → ℝ) := fun x => bs.equivFun ⟨g x.1, hgW x⟩
  have hvspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    have h1 : Submodule.span ℝ (Set.range fun x : V' => (⟨g x.1, hgW x⟩ : W)) = ⊤ := by
      apply Submodule.map_injective_of_injective W.injective_subtype
      rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
      refine Eq.trans ?_ hW.symm
      congr 1
      ext w
      simp [Function.comp_def]
    have h2 : Set.range v = bs.equivFun '' (Set.range fun x : V' => (⟨g x.1, hgW x⟩ : W)) := by
      rw [← Set.range_comp]; rfl
    rw [h2]
    have := Submodule.map_span (bs.equivFun : W →ₗ[ℝ] (Fin m → ℝ))
      (Set.range fun x : V' => (⟨g x.1, hgW x⟩ : W))
    rw [h1, Submodule.map_top, LinearEquiv.range] at this
    exact this.symm
  have hcardV' : Fintype.card V' = n := Fintype.card_coe V'
  have ha : ∀ Z : Submodule ℝ (Fin m → ℝ), ∀ T : Finset V', (∀ i ∈ T, v i ∈ Z) →
      T.card * m ≤ Module.finrank ℝ Z * Fintype.card V' := by
    intro Z T hT
    rw [hcardV']
    rcases T.eq_empty_or_nonempty with h | h
    · simp [h]
    set T' : Finset (Cube d) := T.image Subtype.val with hT'
    have hT'c : T'.card = T.card := card_image_of_injective _ Subtype.val_injective
    have hT'V : T' ⊆ V := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx
      exact hV'V y.2
    have hT'ne : T'.Nonempty := h.image _
    have hrT : r T' ≤ Module.finrank ℝ Z := by
      let L : (Fin m → ℝ) →ₗ[ℝ] (Fin s → ℝ) := W.subtype.comp (bs.equivFun.symm : (Fin m → ℝ) →ₗ[ℝ] W)
      have h1 : Submodule.span ℝ (g '' (↑T' : Set (Cube d))) ≤ Z.map L := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        refine ⟨v y, hT y hy, ?_⟩
        simp only [L, v, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
          Submodule.subtype_apply]
      exact le_trans (Submodule.finrank_mono h1) (Submodule.finrank_map_le L Z)
    have h2 := hmax T' (mem_filter.mpr ⟨mem_powerset.mpr hT'V, hT'ne⟩)
    have h3 : (0:ℝ) < r T' := by exact_mod_cast hrpos T' hT'V hT'ne
    rw [hmr, div_le_div_iff₀ h3 hmR, hT'c] at h2
    have h4 : T.card * m ≤ n * r T' := by exact_mod_cast h2
    calc T.card * m ≤ n * r T' := h4
      _ ≤ n * Module.finrank ℝ Z := Nat.mul_le_mul_left _ hrT
      _ = _ := Nat.mul_comm _ _
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 / 2 ≤ (1 / (1 + ε)) ^ 2 := by
    refine ⟨1/4, by norm_num, by norm_num⟩
  obtain ⟨R, hRd, hR⟩ := forster v hvspan hm0 (by rw [hcardV']; exact hn0) ha ε hε0
  rw [hcardV'] at hR
  -- the matrix
  let p : Cube d → (Fin m → ℝ) := fun z k => f z ⬝ᵥ (bs k : Fin s → ℝ)
  let a : Cube d → (Fin m → ℝ) := fun z => (R⁻¹)ᵀ *ᵥ p z
  let w : Cube d → (Fin m → ℝ) := fun x => if h : x ∈ V' then R *ᵥ v ⟨x, h⟩ else 0
  have haw : ∀ z x, x ∈ V' → a z ⬝ᵥ w x = f z ⬝ᵥ g x := by
    intro z x hx
    simp only [a, w, dif_pos hx]
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ hRd, one_mulVec]
    have h1 : ∑ k, v ⟨x, hx⟩ k • (bs k : Fin s → ℝ) = g x := by
      have := congrArg (Subtype.val) (bs.sum_equivFun ⟨g x, hgW ⟨x, hx⟩⟩)
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
    conv_rhs => rw [← h1]
    rw [dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, p]
    exact sum_congr rfl fun k _ => mul_comm _ _
  let B : Matrix (Cube d) (Cube d) ℝ :=
    fun x z => (a z ⬝ᵥ w x) ^ 2 / ((a z ⬝ᵥ a z) * (w x ⬝ᵥ w x))
  have hself : ∀ u : Fin m → ℝ, 0 ≤ u ⬝ᵥ u := fun u => sum_nonneg fun k _ => mul_self_nonneg _
  have hB01 : ∀ x z, 0 ≤ B x z ∧ B x z ≤ 1 := by
    intro x z
    have h0 : 0 ≤ (a z ⬝ᵥ a z) * (w x ⬝ᵥ w x) := mul_nonneg (hself _) (hself _)
    refine ⟨div_nonneg (sq_nonneg _) h0, div_le_one_of_le₀ ?_ h0⟩
    have := sum_mul_sq_le_sq_mul_sq univ (a z) (w x)
    simpa only [dotProduct, sq] using this
  refine ⟨B, hB01, ?_, ?_, ?_⟩
  · let P : Matrix (Cube d) (Fin m × Fin m) ℝ :=
      fun x ij => w x ij.1 * w x ij.2 / (w x ⬝ᵥ w x)
    let Q : Matrix (Fin m × Fin m) (Cube d) ℝ :=
      fun ij z => a z ij.1 * a z ij.2 / (a z ⬝ᵥ a z)
    have hPQ : B = P * Q := by
      ext x z
      rw [Matrix.mul_apply]
      have : ∑ ij, P x ij * Q ij z
          = (∑ ij : Fin m × Fin m, (a z ij.1 * w x ij.1) * (a z ij.2 * w x ij.2))
            / ((a z ⬝ᵥ a z) * (w x ⬝ᵥ w x)) := by
        rw [sum_div]
        refine sum_congr rfl fun ij _ => ?_
        simp only [P, Q, div_eq_mul_inv, mul_inv]
        ring
      have h2 : ∑ ij : Fin m × Fin m, (a z ij.1 * w x ij.1) * (a z ij.2 * w x ij.2)
          = (a z ⬝ᵥ w x) ^ 2 := by
        rw [sq, dotProduct, sum_mul_sum, Fintype.sum_prod_type]
      rw [this, h2]
    rw [hPQ]
    refine le_trans (rank_mul_le_left _ _) (le_trans (rank_le_card_width _) ?_)
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul hms hms
  · intro x z h
    by_cases hx : x ∈ V'
    · have : a z ⬝ᵥ w x = 0 := by
        rw [haw z x hx]
        exact hg0 x z (by simpa [hamBall] using h)
      simp [B, this]
    · have : w x = 0 := dif_neg hx
      simp [B, this]
  · obtain ⟨x0, hx0⟩ := hV'ne
    have hcol : ∀ z ∈ Y x0, (n:ℝ) / (2 * m ^ 2) ≤ ∑ x, (B x z) ^ 2 := by
      intro z hz
      have hne : a z ⬝ᵥ w x0 ≠ 0 := by
        rw [haw z x0 hx0]
        exact hg1 x0 z (mem_filter.mp hz).2
      have haa : 0 < a z ⬝ᵥ a z := by
        refine lt_of_le_of_ne (hself _) fun h => hne ?_
        rw [dotProduct_self_eq_zero.mp h.symm, zero_dotProduct]
      set q := Real.sqrt (a z ⬝ᵥ a z) with hq
      have hq0 : 0 < q := Real.sqrt_pos.mpr haa
      have hq2 : q ^ 2 = a z ⬝ᵥ a z := Real.sq_sqrt haa.le
      set u := q⁻¹ • a z with hu
      have huu : u ⬝ᵥ u = 1 := by
        rw [hu, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hq2]
        field_simp
      have h1 := hR u huu
      have h2 : ∑ i : V', (u ⬝ᵥ R *ᵥ v i) ^ 2 / ((R *ᵥ v i) ⬝ᵥ (R *ᵥ v i)) = ∑ x ∈ V', B x z := by
        rw [← sum_coe_sort V' (fun x => B x z)]
        refine sum_congr rfl fun i _ => ?_
        have hw : w i.1 = R *ᵥ v i := dif_pos i.2
        simp only [B, hw]
        rw [hu, smul_dotProduct, smul_eq_mul, mul_pow, inv_pow, hq2, div_eq_mul_inv, div_eq_mul_inv,
          mul_inv]
        ring
      rw [h2] at h1
      have h3 := sq_sum_le_card_mul_sum_sq (s := V') (f := fun x => B x z)
      rw [← hn] at h3
      have h4 : ∑ x ∈ V', (B x z) ^ 2 ≤ ∑ x, (B x z) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      refine le_trans ?_ h4
      have h5 : ((n:ℝ) / ((1 + ε) * m)) ^ 2 ≤ (∑ x ∈ V', B x z) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h6 := le_trans h5 h3
      have h7 : ((n:ℝ) / ((1 + ε) * m)) ^ 2 = n * ((n / m ^ 2) * (1 / (1 + ε)) ^ 2) := by
        field_simp
      rw [h7] at h6
      have h8 := le_of_mul_le_mul_left h6 hnR
      refine le_trans ?_ h8
      have h9 : (n:ℝ) / (2 * m ^ 2) = n / m ^ 2 * (1/2) := by field_simp
      rw [h9]
      exact mul_le_mul_of_nonneg_left hε (by positivity)
    have h1 : ((Y x0).card : ℝ) * ((n:ℝ) / (2 * m ^ 2)) ≤ ∑ x, ∑ z, (B x z) ^ 2 := by
      rw [sum_comm, ← nsmul_eq_mul]
      refine le_trans (card_nsmul_le_sum _ _ _ hcol) ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
    refine le_trans ?_ h1
    have h2 := (mem_filter.mp (hV'V hx0)).2
    have h3 : N / (4 * s ^ 2) ≤ (n:ℝ) / (2 * m ^ 2) := by
      have e : (n:ℝ) / (2 * m ^ 2) = (n / m) / m / 2 := by field_simp
      have e' : N / (4 * (s:ℝ) ^ 2) = (N / 2 / s) / s / 2 := by field_simp; ring
      rw [e, e']
      have hmsR : (m:ℝ) ≤ s := by exact_mod_cast hms
      have := div_le_div₀ (by positivity) hratio hmR hmsR
      linarith
    have e : (1 - 2 * δ) * 4 ^ d / (4 * (s : ℝ) ^ 2) = ((1 - 2 * δ) * N) * (N / (4 * s ^ 2)) := by
      rw [h4]; ring
    rw [e]
    exact mul_le_mul h2 h3 (by positivity) (Nat.cast_nonneg _)

end EuclidDiamStream
end

theorem solution : type_of% @EuclidDiamStream.chk_lemma_3_5 := @EuclidDiamStream.chk_lemma_3_5
