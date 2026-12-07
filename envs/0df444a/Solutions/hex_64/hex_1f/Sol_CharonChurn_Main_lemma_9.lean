-- Prove2me | solution 1 for CharonChurn.Main.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:59:32.862677+00:00
-- url     : https://prove2.me/submissions/a904e132-560d-41ca-adf4-431630178f55

import Mathlib
import Definitions.hex_67.hex_8a.Def_CharonChurn_Main_Network

open Matrix WithLp CharonChurn.Main

namespace CharonChurnLemma9Aux

lemma inner_mulVec_symm {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ} (hW : Wᵀ = W)
    (u v : EuclideanSpace ℝ ι) :
    inner ℝ u (toLp 2 (W *ᵥ ofLp v)) = inner ℝ (toLp 2 (W *ᵥ ofLp u)) v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hW, dotProduct_comm]

/-- Spectral contraction on the complement of the ones vector: if `W 𝟙 = d 𝟙` and every sorted
eigenvalue except the top one has absolute value at most `b < d`, then `‖W v‖ ≤ b ‖v‖` for
`∑ vᵢ = 0`. -/
theorem norm_mulVec_le_of_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) {d b : ℝ}
    (hW1 : W *ᵥ (fun _ => (1 : ℝ)) = fun _ => d) (hb0 : 0 ≤ b) (hbd : b < d)
    (hb : ∀ i : Fin (Fintype.card ι), 1 ≤ i.val → |hW.eigenvalues₀ i| ≤ b)
    (v : EuclideanSpace ℝ ι) (hv : ∑ i, v i = 0) :
    ‖toLp 2 (W *ᵥ ofLp v)‖ ≤ b * ‖v‖ := by
  have hWt : Wᵀ = W := by
    have := hW.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  set B := hW.eigenvectorBasis with hBdef
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hcoef : ∀ j (u : EuclideanSpace ℝ ι),
      inner ℝ (B j) (toLp 2 (W *ᵥ ofLp u)) = hW.eigenvalues j * inner ℝ (B j) u := by
    intro j u
    rw [inner_mulVec_symm hWt, hW.mulVec_eigenvectorBasis j]
    simp [inner_smul_left, hBdef]
  have htop : ∀ j, (e.symm j).val ≠ 0 → |hW.eigenvalues j| ≤ b := by
    intro j hj
    exact hb _ (Nat.one_le_iff_ne_zero.mpr hj)
  set one : EuclideanSpace ℝ ι := toLp 2 (fun _ => (1 : ℝ))
  have hone : ∀ j, |hW.eigenvalues j| ≤ b → inner ℝ (B j) one = 0 := by
    intro j hj
    have h1 := hcoef j one
    have : toLp 2 (W *ᵥ ofLp one) = d • one := by
      ext i; simp [one, hW1]
    rw [this, inner_smul_right] at h1
    have hne : hW.eigenvalues j ≠ d := by
      intro h; rw [h] at hj; have := le_abs_self d; linarith
    have : (d - hW.eigenvalues j) * inner ℝ (B j) one = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linarith : hW.eigenvalues j = d) hne
    · exact h
  have hvone : inner ℝ one v = 0 := by
    simp [one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hv]
  have key : ∀ j, inner ℝ (B j) v = 0 ∨ |hW.eigenvalues j| ≤ b := by
    intro j
    by_cases hj : |hW.eigenvalues j| ≤ b
    · exact Or.inr hj
    left
    have hj0 : (e.symm j).val = 0 := by
      by_contra h; exact hj (htop j h)
    have hothers : ∀ k, k ≠ j → inner ℝ (B k) one = 0 := by
      intro k hk
      apply hone
      apply htop
      intro hk0
      apply hk
      apply e.symm.injective
      exact Fin.ext (hk0.trans hj0.symm)
    have hsum := B.sum_inner_mul_inner one v
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [real_inner_comm, hothers k hk, zero_mul])
      (by simp), hvone] at hsum
    have hcj : inner ℝ one (B j) ≠ 0 := by
      intro h0
      have hn := B.sum_inner_mul_inner one one
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [real_inner_comm, hothers k hk, zero_mul])
        (by simp), h0, zero_mul] at hn
      have : inner ℝ one one = (Fintype.card ι : ℝ) := by
        simp only [one, EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
      have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
      rw [this] at hn
      have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hpos
      linarith
    rcases mul_eq_zero.mp hsum with h | h
    · exact absurd h hcj
    · exact h
  have hsq : ‖toLp 2 (W *ᵥ ofLp v)‖ ^ 2 ≤ (b * ‖v‖) ^ 2 := by
    rw [← B.sum_sq_inner_right, mul_pow, ← B.sum_sq_inner_right, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [hcoef, mul_pow]
    rcases key j with h | h
    · rw [h]; simp
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

open Classical in
/-- Indicator of adjacency as a real number. -/
noncomputable def a01 (G : SimpleGraph ℕ) (u w : ℕ) : ℝ := if G.Adj u w then 1 else 0

lemma a01_nonneg (G : SimpleGraph ℕ) (u w : ℕ) : 0 ≤ a01 G u w := by
  unfold a01; split_ifs <;> norm_num

lemma a01_le_one (G : SimpleGraph ℕ) (u w : ℕ) : a01 G u w ≤ 1 := by
  unfold a01; split_ifs <;> norm_num

lemma a01_comm (G : SimpleGraph ℕ) (u w : ℕ) : a01 G u w = a01 G w u := by
  by_cases h : G.Adj u w
  · simp [a01, h, h.symm]
  · simp only [a01, h, if_false]
    rw [if_neg (fun h' : G.Adj w u => h h'.symm)]

lemma deg_sum {G : SimpleGraph ℕ} {V : Finset ℕ} {D : ℕ} (hreg : IsRegularOn G V D)
    {u : ℕ} (hu : u ∈ V) : ∑ w ∈ V, a01 G u w = D := by
  classical
  have := hreg u hu
  unfold nbrsIn at this
  unfold a01
  rw [Finset.sum_boole]
  exact_mod_cast this

/-- Spectral bound on the quadratic form of `G[V]` on vectors with zero sum. -/
lemma quad_le (G : SimpleGraph ℕ) (V : Finset ℕ) (D : ℕ) (b : ℝ) (hreg : IsRegularOn G V D)
    (hb0 : 0 ≤ b) (hbD : b < D)
    (hgap : ∀ j : Fin (Fintype.card V), 1 ≤ j.val →
      |(adjMatOn_isHermitian G V).eigenvalues₀ j| ≤ b)
    (f : ℕ → ℝ) (hf : ∑ u ∈ V, f u = 0) :
    ∑ u ∈ V, ∑ w ∈ V, a01 G u w * (f u * f w) ≤ b * ∑ u ∈ V, f u ^ 2 := by
  classical
  set W := adjMatOn G V
  have hW1 : W *ᵥ (fun _ => (1 : ℝ)) = fun _ => (D : ℝ) := by
    funext i
    have := deg_sum hreg i.2
    rw [← Finset.sum_coe_sort V] at this
    simpa [W, adjMatOn, mulVec, dotProduct, a01] using this
  set x : EuclideanSpace ℝ V := toLp 2 (fun i => f i.1)
  have hx : ∑ i, x i = 0 := by
    simp only [x]; rw [Finset.sum_coe_sort V f]; exact hf
  have hn := norm_mulVec_le_of_sum_eq_zero (adjMatOn_isHermitian G V) hW1 hb0 hbD hgap x hx
  have hin := real_inner_le_norm x (toLp 2 (W *ᵥ ofLp x))
  have hnx : ‖x‖ ^ 2 = ∑ u ∈ V, f u ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [x, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_coe_sort V (fun u => f u ^ 2)
  have hq : inner ℝ x (toLp 2 (W *ᵥ ofLp x)) =
      ∑ u ∈ V, ∑ w ∈ V, a01 G u w * (f u * f w) := by
    simp only [x, W, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mulVec,
      adjMatOn]
    rw [← Finset.sum_coe_sort V (fun u => ∑ w ∈ V, a01 G u w * (f u * f w))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort V (fun w => a01 G i w * (f i * f w)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [a01]; ring
  rw [← hq, ← hnx]
  calc inner ℝ x (toLp 2 (W *ᵥ ofLp x)) ≤ ‖x‖ * ‖toLp 2 (W *ᵥ ofLp x)‖ := hin
    _ ≤ ‖x‖ * (b * ‖x‖) := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = b * ‖x‖ ^ 2 := by ring


lemma sum_ind {V S : Finset ℕ} (hSV : S ⊆ V) (g : ℕ → ℝ) :
    ∑ u ∈ V, (if u ∈ S then (1 : ℝ) else 0) * g u = ∑ u ∈ S, g u := by
  classical
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSV]

open Classical in
/-- Edges from `X` into `Y` are carried by the vertices of `X` with a neighbour in `Y`, each
contributing at most `D`. -/
lemma filter_bound {G : SimpleGraph ℕ} {V : Finset ℕ} {D : ℕ} (hreg : IsRegularOn G V D)
    {X Y : Finset ℕ} (hX : X ⊆ V) (hY : Y ⊆ V) :
    ∑ u ∈ X, ∑ w ∈ Y, a01 G u w ≤ D * (X.filter (fun u => ∃ w ∈ Y, G.Adj u w)).card := by
  rw [← Finset.sum_filter_of_ne (p := fun u => ∃ w ∈ Y, G.Adj u w)]
  · calc ∑ u ∈ X.filter (fun u => ∃ w ∈ Y, G.Adj u w), ∑ w ∈ Y, a01 G u w
          ≤ ∑ u ∈ X.filter (fun u => ∃ w ∈ Y, G.Adj u w), (D : ℝ) := by
            refine Finset.sum_le_sum fun u hu => ?_
            rw [← deg_sum hreg (hX (Finset.mem_filter.mp hu).1)]
            exact Finset.sum_le_sum_of_subset_of_nonneg hY (fun _ _ _ => a01_nonneg _ _ _)
        _ = D * (X.filter (fun u => ∃ w ∈ Y, G.Adj u w)).card := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  · intro u _ hne
    by_contra hno
    apply hne
    refine Finset.sum_eq_zero fun w hw => ?_
    have : ¬ G.Adj u w := fun h => hno ⟨w, hw, h⟩
    simp [a01, this]

/-- Spectral cut bound: `e(S, V \ S) ≥ λ D |S| (1 − |S|/n)`. -/
lemma cut_bound {G : SimpleGraph ℕ} {V S : Finset ℕ} {D : ℕ} {lam : ℝ}
    (hreg : IsRegularOn G V D) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hD : 0 < D)
    (hgap : HasAbsGapAtLeast G V D lam) (hSV : S ⊆ V) (hV : 0 < V.card) :
    lam * D * S.card * (1 - (S.card : ℝ) / V.card) ≤ ∑ u ∈ S, ∑ w ∈ V \ S, a01 G u w := by
  classical
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hn : (0 : ℝ) < V.card := by exact_mod_cast hV
  set n : ℝ := (V.card : ℝ) with hn_def
  set s : ℝ := (S.card : ℝ) with hs_def
  set c : ℝ := s / n with hc
  set ind : ℕ → ℝ := fun u => if u ∈ S then (1 : ℝ) else 0 with hind
  set f : ℕ → ℝ := fun u => ind u - c with hf_def
  have hsumV : ∑ u ∈ V, ind u = s := by
    have := sum_ind hSV (fun _ => (1 : ℝ)); simp only [mul_one] at this
    rw [this]; simp [s]
  have hf0 : ∑ u ∈ V, f u = 0 := by
    simp only [f, Finset.sum_sub_distrib, hsumV, Finset.sum_const, nsmul_eq_mul]
    rw [hc]; field_simp; ring
  have hq := quad_le G V D ((1 - lam) * D) hreg (by nlinarith) (by nlinarith) hgap f hf0
  set dS : ℕ → ℝ := fun u => ∑ w ∈ S, a01 G u w with hdS
  have hrow : ∀ u ∈ V, ∑ w ∈ V, a01 G u w * (f u * f w) = (ind u - c) * (dS u - c * D) := by
    intro u hu
    calc ∑ w ∈ V, a01 G u w * (f u * f w)
        = ∑ w ∈ V, ((ind u - c) * (ind w * a01 G u w) - (ind u - c) * c * a01 G u w) :=
          Finset.sum_congr rfl (fun w _ => by simp only [f]; ring)
      _ = (ind u - c) * ∑ w ∈ V, ind w * a01 G u w - (ind u - c) * c * ∑ w ∈ V, a01 G u w := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = (ind u - c) * (dS u - c * D) := by
          rw [sum_ind hSV (fun w => a01 G u w), deg_sum hreg hu]; ring
  have hQ : ∑ u ∈ V, ∑ w ∈ V, a01 G u w * (f u * f w)
      = ∑ u ∈ S, dS u - s * c * D - c * ∑ u ∈ V, dS u + c * c * D * n := by
    rw [Finset.sum_congr rfl hrow]
    calc ∑ u ∈ V, (ind u - c) * (dS u - c * D)
        = ∑ u ∈ V, ind u * (dS u - c * D) - c * (∑ u ∈ V, dS u - ∑ u ∈ V, c * D) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun u _ => by ring)
      _ = _ := by
          rw [sum_ind hSV (fun u => dS u - c * D), Finset.sum_sub_distrib]
          simp only [Finset.sum_const, nsmul_eq_mul, s, n]; ring
  have hcol : ∑ u ∈ V, dS u = s * D := by
    have hc1 : ∀ w ∈ S, ∑ u ∈ V, a01 G u w = D := by
      intro w hw
      have := deg_sum hreg (hSV hw)
      rwa [Finset.sum_congr rfl (fun u _ => a01_comm G w u)] at this
    simp only [dS]
    rw [Finset.sum_comm, Finset.sum_congr rfl hc1]
    simp [s]
  have hin : ∑ u ∈ S, dS u = s * D - ∑ u ∈ S, ∑ w ∈ V \ S, a01 G u w := by
    have : ∀ u ∈ S, dS u = D - ∑ w ∈ V \ S, a01 G u w := by
      intro u hu
      have h1 := Finset.sum_sdiff (f := a01 G u) hSV
      rw [deg_sum hreg (hSV hu)] at h1
      simp only [dS]; linarith
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
    simp [s]
  have hsq : ∑ u ∈ V, f u ^ 2 = s - c * s := by
    have : ∀ u, f u ^ 2 = ind u * (1 - 2 * c) + c ^ 2 := by
      intro u; simp only [f, ind]; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul, hsumV]
    rw [hc]; field_simp; ring
  rw [hQ, hcol, hin, hsq] at hq
  have hcn : c * n = s := by rw [hc]; field_simp
  have : lam * D * s * (1 - c) = lam * D * (s - c * s) := by ring
  have h2 : c * c * D * n = c * s * D := by rw [← hcn]; ring
  rw [this]
  linarith

end CharonChurnLemma9Aux

open CharonChurnLemma9Aux in
open Classical in
theorem solution (P : Params) (N : Network) (r : ℕ) (hP : ParamsOK P) (hround : RoundOK P N r)
    (hB : N.B.card ≤ P.t) (S : Finset ℕ) (hS : S ⊆ correctSet N r)
    (hsize : (S.card : ℝ) ≤ (P.n : ℝ) / 2) :
    P.lam * S.card / 2 - P.t ≤
        ((S.filter (fun u => ∃ w ∈ correctSet N r \ S, (N.G r).Adj u w)).card : ℝ) ∧
      P.lam * S.card / 2 - P.t ≤
        (((correctSet N r \ S).filter (fun v => ∃ u ∈ S, (N.G r).Adj v u)).card : ℝ) := by
  have hreg := hround.regular
  have hD : 0 < P.D := by have := hP.degree_bound; omega
  have hDr : (0 : ℝ) < P.D := by exact_mod_cast hD
  have hlam0 := hP.lam_pos
  have hlam1 := hP.lam_le_one
  have hCV : correctSet N r ⊆ N.V r := Finset.sdiff_subset
  have hSV : S ⊆ N.V r := hS.trans hCV
  have hCSV : correctSet N r \ S ⊆ N.V r := Finset.sdiff_subset.trans hCV
  have hA := filter_bound hreg hSV hCSV
  have hBs := filter_bound hreg hCSV hSV
  have hswap : ∑ u ∈ S, ∑ w ∈ correctSet N r \ S, a01 (N.G r) u w =
      ∑ v ∈ correctSet N r \ S, ∑ u ∈ S, a01 (N.G r) v u := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => a01_comm _ _ _
  have hnonneg : 0 ≤ ∑ u ∈ S, ∑ w ∈ correctSet N r \ S, a01 (N.G r) u w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => a01_nonneg _ _ _
  have hkey : P.lam * P.D * S.card / 2 - P.t * P.D ≤
      ∑ u ∈ S, ∑ w ∈ correctSet N r \ S, a01 (N.G r) u w := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0]
      have : (0 : ℝ) ≤ P.t * P.D := by positivity
      simp only [Nat.cast_zero, mul_zero, zero_div]
      linarith
    have hspos : (0 : ℝ) < S.card := by exact_mod_cast hpos
    have hnpos : (0 : ℝ) < P.n := by linarith
    have hV : 0 < (N.V r).card := by
      rw [hround.card_eq]; exact_mod_cast hnpos
    have hcut := cut_bound hreg hlam0 hlam1 hD hround.gap hSV hV
    have hset : N.V r \ S = (correctSet N r \ S) ∪ N.B := by
      ext x
      have h1 : x ∈ N.B → x ∈ N.V r := fun h => hround.byz_present h
      have h2 : x ∈ N.B → x ∉ S := fun h hx => (Finset.mem_sdiff.mp (hS hx)).2 h
      simp only [correctSet, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hdisj : Disjoint (correctSet N r \ S) N.B := by
      rw [Finset.disjoint_left]
      intro x hx
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
    have hsplit : ∑ u ∈ S, ∑ w ∈ N.V r \ S, a01 (N.G r) u w =
        ∑ u ∈ S, ∑ w ∈ correctSet N r \ S, a01 (N.G r) u w +
          ∑ u ∈ S, ∑ w ∈ N.B, a01 (N.G r) u w := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [hset, Finset.sum_union hdisj]
    have hBcut : ∑ u ∈ S, ∑ w ∈ N.B, a01 (N.G r) u w ≤ P.t * P.D := by
      rw [Finset.sum_comm]
      calc ∑ w ∈ N.B, ∑ u ∈ S, a01 (N.G r) u w ≤ ∑ w ∈ N.B, (P.D : ℝ) := by
            refine Finset.sum_le_sum fun w hw => ?_
            rw [← deg_sum hreg (hround.byz_present hw)]
            rw [Finset.sum_congr rfl (fun u _ => a01_comm (N.G r) u w)]
            exact Finset.sum_le_sum_of_subset_of_nonneg hSV (fun _ _ _ => a01_nonneg _ _ _)
        _ = N.B.card * P.D := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ P.t * P.D := by
            apply mul_le_mul_of_nonneg_right _ hDr.le; exact_mod_cast hB
    have hratio : (S.card : ℝ) / (N.V r).card ≤ 1 / 2 := by
      rw [hround.card_eq, div_le_iff₀ hnpos]; linarith
    have hprod : 0 ≤ P.lam * P.D * S.card := by positivity
    have : P.lam * P.D * S.card / 2 ≤
        P.lam * P.D * S.card * (1 - (S.card : ℝ) / (N.V r).card) := by
      nlinarith
    linarith
  constructor
  · have h := hkey.trans hA
    refine le_of_mul_le_mul_left ?_ hDr
    linarith
  · have h := (hswap ▸ hkey).trans hBs
    refine le_of_mul_le_mul_left ?_ hDr
    linarith
