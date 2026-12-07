-- Prove2me | solution 1 for IncentiveFinNet.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:12:15.399638+00:00
-- url     : https://prove2.me/submissions/2d4278c6-cd63-4bf0-9781-ee2e404a2bcd

import Mathlib
import Definitions.hex_8b.hex_e0.Def_IncentiveFinNet_NetworkSetting
import Definitions.hex_32.hex_39.Def_IncentiveFinNet_Stable
import Definitions.hex_b0.hex_45.Def_IncentiveFinNet_Q
import Definitions.hex_71.hex_24.Def_DDROCS_frobNorm
import Definitions.hex_86.hex_ac.Def_IncentiveFinNet_Supplement_negotiate
import Definitions.hex_be.hex_64.Def_IncentiveFinNet_Supplement_GloballyAsymptoticallyStable
import Definitions.hex_e8.hex_e1.Def_IncentiveFinNet_Supplement_matK
import Definitions.hex_b7.hex_f7.Def_IncentiveFinNet_Supplement_lamMax

open Matrix Filter Topology

open IncentiveFinNet
open IncentiveFinNet.Supplement

/-- **Theorem 4 (Convergence Conditions and Rate)**, Jalan, Chakrabarti, Sarkar,
arXiv:2212.06808v3, pp.15–16 (proved in A.8 as Propositions 5–6, pp.41–42). With `K`, `L`, `L†`,
`(L†K)|_R`, `λ_max`, `λ_min` as printed and `η* = 2/λ_max`:
1. "For all `η ∈ (0, η*)`, pairwise negotiations with `η` are globally asymptotically stable."
2. "For such an `η`, the convergence is exponential in the number of rounds `t`:
   `‖P(t) − P⋆‖_F ≤ αᵗ/(1 − α) · ‖P(1) − P(0)‖_F`, where `α = max{|1 − ηλ_min|, |1 − ηλ_max|}`.
   Here, `P⋆` is the stable point to which the negotiation converges."

Stated for every network setting with at least one permitted pair, every `η ∈ (0, 2/λ_max)` and
every skew-symmetric `P(0)`:
1. `GloballyAsymptoticallyStable S η` (Definition 6);
2. for every limit `P⋆` of `P(t)` in Frobenius norm and every `t ≥ 0`,
   `‖P(t) − P⋆‖_L ≤ αᵗ/(1 − α) · ‖P(1) − P(0)‖_L`;
3. if `P(0)` vanishes on the prohibited pairs, `P⋆` is the price matrix of a stable point:
   `(W, P⋆)` is stable (Definition 3) with `W` the best-response network
   `W_ij = e_iᵀ Q_j (M − P⋆) e_j`.

**Formalization Note**
* Part 2 is stated in the weighted norm `‖X‖_L² = Σ_{j ∈ J_i} (Q_{i;j,j} + Q_{j;i,i}) X_ij²`
  (`normL`), not in the Frobenius norm. The printed Frobenius bound is false: for `n = 3`,
  `J_1 = {1, 2}`, `J_2 = {1, 3}`, `J_3 = {2, 3}`, the integer covariances, `γ = (4, 2, 1/2)` and
  `M` of `missions/02-supplement/theorem4_part2_check.py`, `η = η*/2` and `P(0) = 0`, one has
  `‖P(0) − P⋆‖_F ≈ 2.937 > 2.812 ≈ α⁰/(1 − α)·‖P(1) − P(0)‖_F`. The proof (p.41) bounds
  `‖Δ_{t+1}‖_F ≤ |β| ‖Δ_t‖_F` with the spectral radius `|β|` of the non-symmetric
  `R(I − ηL†K)`; the bound holds in `‖·‖_L`, in which that matrix is self-adjoint on the permitted
  positions, with the paper's `α` and factor `αᵗ/(1 − α)`.
* Part 3 needs `P(0)` to vanish on prohibited pairs: prohibited entries never change (A.8), so
  otherwise `P⋆` is nonzero on a prohibited pair and no feasible point has price `P⋆`.
* `∃ i j, j ∈ J_i` makes `(L†K)|_R` nonempty, so that `λ_max` exists.
* `P(t)` is `negotiate S η P₀ t`; `‖·‖_F` is `DDROCS.frobNorm`. -/
theorem solution {n : ℕ} (S : NetworkSetting n) (hR : ∃ i j, j ∈ S.J i) (η : ℝ) (hη0 : 0 < η)
    (hη : η < 2 / lamMax S) :
    GloballyAsymptoticallyStable S η ∧
      ∀ P₀ : Matrix (Fin n) (Fin n) ℝ, P₀ᵀ = -P₀ →
        ∀ Pstar : Matrix (Fin n) (Fin n) ℝ,
          Tendsto (fun t => DDROCS.frobNorm (negotiate S η P₀ t - Pstar)) atTop (𝓝 0) →
          (∀ t : ℕ, normL S (negotiate S η P₀ t - Pstar) ≤
              convRate S η ^ t / (1 - convRate S η) * normL S (negotiate S η P₀ 1 - P₀)) ∧
          ((∀ i k, k ∉ S.J i → P₀ i k = 0) → Stable S (bestResponse S Pstar) Pstar) := by
            classical
            -- structure of Q
            have hPsiMul : ∀ i (x : Fin n → ℝ), S.Psi i *ᵥ x = fun a => x a.1 := by
              intro i x; funext a; simp [NetworkSetting.Psi, mulVec, dotProduct]
            have hPsiT : ∀ i (z : {k // k ∈ S.J i} → ℝ) (k : Fin n),
                ((S.Psi i)ᵀ *ᵥ z) k = if h : k ∈ S.J i then z ⟨k, h⟩ else 0 := by
              intro i z k
              simp only [mulVec, dotProduct, transpose_apply, NetworkSetting.Psi, of_apply]
              split_ifs with h
              · rw [Finset.sum_eq_single ⟨k, h⟩]
                · simp
                · intro b _ hb; rw [if_neg]; · simp
                  intro hk; exact hb (Subtype.ext hk.symm)
                · simp
              · apply Finset.sum_eq_zero; intro b _; rw [if_neg]; · simp
                intro hk; exact h (hk ▸ b.2)
            have hA : ∀ i, ((2 * S.γ i) • (S.Psi i * S.Sig i * (S.Psi i)ᵀ)).PosDef := by
              intro i
              have : S.Psi i * S.Sig i * (S.Psi i)ᵀ = (S.Sig i).submatrix Subtype.val Subtype.val := by
                ext a b
                simp only [mul_apply, NetworkSetting.Psi, of_apply, transpose_apply, submatrix_apply]
                simp [Finset.sum_ite_eq']
              rw [this]
              exact ((S.Sig_posDef i).submatrix Subtype.val_injective).smul (by linarith [S.γ_pos i])
            set C : ∀ i, Matrix {k // k ∈ S.J i} {k // k ∈ S.J i} ℝ :=
              fun i => ((2 * S.γ i) • (S.Psi i * S.Sig i * (S.Psi i)ᵀ))⁻¹ with hCdef
            have hCpd : ∀ i, (C i).PosDef := fun i => (hA i).inv
            have hQeq : ∀ i, Q S i = (S.Psi i)ᵀ * C i * S.Psi i := fun i => rfl
            have hQmul : ∀ i (x : Fin n → ℝ), Q S i *ᵥ x = (S.Psi i)ᵀ *ᵥ (C i *ᵥ (fun a => x a.1)) := by
              intro i x; rw [hQeq, ← mulVec_mulVec, ← mulVec_mulVec, hPsiMul]
            have hQentry : ∀ i k l, Q S i k l =
                if h : k ∈ S.J i ∧ l ∈ S.J i then C i ⟨k, h.1⟩ ⟨l, h.2⟩ else 0 := by
              intro i k l
              have h1 : Q S i k l = (Q S i *ᵥ Pi.single l 1) k := by rw [mulVec_single_one]; rfl
              rw [h1, hQmul, hPsiT]
              by_cases hk : k ∈ S.J i
              · by_cases hl : l ∈ S.J i
                · rw [dif_pos hk, dif_pos ⟨hk, hl⟩]
                  simp only [mulVec, dotProduct]
                  rw [Finset.sum_eq_single ⟨l, hl⟩]
                  · simp
                  · intro b _ hb; rw [Pi.single_apply, if_neg]; · simp
                    intro h; exact hb (Subtype.ext h)
                  · simp
                · rw [dif_pos hk, dif_neg (fun h => hl h.2)]
                  simp only [mulVec, dotProduct]
                  apply Finset.sum_eq_zero; intro b _; rw [Pi.single_apply, if_neg]; · simp
                  intro h; exact hl (h ▸ b.2)
              · rw [dif_neg hk, dif_neg (fun h => hk h.1)]
            have hQ0 : ∀ i k l, (k ∉ S.J i ∨ l ∉ S.J i) → Q S i k l = 0 := by
              intro i k l h; rw [hQentry, dif_neg]; tauto
            have hQdiag : ∀ i k, k ∈ S.J i → 0 < Q S i k k := by
              intro i k hk; rw [hQentry, dif_pos ⟨hk, hk⟩]; exact (hCpd i).diag_pos
            have hQsymm : ∀ i k l, Q S i k l = Q S i l k := by
              intro i k l; rw [hQentry, hQentry]
              by_cases h : k ∈ S.J i ∧ l ∈ S.J i
              · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩]
                have := (hCpd i).isHermitian.apply ⟨k, h.1⟩ ⟨l, h.2⟩
                simpa using this.symm
              · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.2, h'.1⟩)]
            have hQquad : ∀ i (x : Fin n → ℝ), x ⬝ᵥ (Q S i *ᵥ x) =
                (fun a : {k // k ∈ S.J i} => x a.1) ⬝ᵥ (C i *ᵥ (fun a => x a.1)) := by
              intro i x
              rw [hQmul, dotProduct_mulVec, vecMul_transpose, hPsiMul]
            have hQnn : ∀ i (x : Fin n → ℝ), 0 ≤ x ⬝ᵥ (Q S i *ᵥ x) := by
              intro i x; rw [hQquad]
              simpa using (hCpd i).posSemidef.dotProduct_mulVec_nonneg (fun a : {k // k ∈ S.J i} => x a.1)
            have hQpos : ∀ i (x : Fin n → ℝ) k, k ∈ S.J i → x k ≠ 0 → 0 < x ⬝ᵥ (Q S i *ᵥ x) := by
              intro i x k hk hx; rw [hQquad]
              have hne : (fun a : {k // k ∈ S.J i} => x a.1) ≠ 0 := by
                intro h; exact hx (congrFun h ⟨k, hk⟩)
              simpa using (hCpd i).dotProduct_mulVec_pos hne
            have hQ5 : ∀ i (u v : Fin n → ℝ), (∀ k, k ∉ S.J i → v k = 0) →
                v ⬝ᵥ ((2 * S.γ i) • (S.Sig i *ᵥ (Q S i *ᵥ u))) = v ⬝ᵥ u := by
              intro i u v hv
              have hvv : v = (S.Psi i)ᵀ *ᵥ (fun a => v a.1) := by
                funext k; rw [hPsiT]; split_ifs with h; · rfl
                · exact hv k h
              have key : (2 * S.γ i) • (S.Psi i * S.Sig i * Q S i) = S.Psi i := by
                rw [hQeq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← smul_mul, ← smul_mul]
                simp only [hCdef]
                rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA i).isUnit), Matrix.one_mul]
              have e : ∀ (a : {k // k ∈ S.J i} → ℝ) y, ((S.Psi i)ᵀ *ᵥ a) ⬝ᵥ y = (S.Psi i *ᵥ y) ⬝ᵥ a := by
                intro a y; rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
              rw [hvv, e, e]; congr 1; conv_rhs => rw [← key]
              simp [Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mul_assoc]
            -- weights and K
            obtain ⟨w, hwdef⟩ : ∃ w : Fin n → Fin n → ℝ, w = fun a b => Q S a b b + Q S b a a := ⟨_, rfl⟩
            have hw0 : ∀ a b, b ∉ S.J a → w a b = 0 := by
              intro a b h
              have h' : a ∉ S.J b := fun h2 => h ((S.J_symm b a).mp h2)
              simp only [hwdef, hQ0 a b b (Or.inl h), hQ0 b a a (Or.inl h'), add_zero]
            have hwpos : ∀ a b, b ∈ S.J a → 0 < w a b := by
              intro a b h
              have h' : a ∈ S.J b := (S.J_symm a b).mp h
              rw [hwdef]; exact add_pos (hQdiag a b h) (hQdiag b a h')
            have hK : ∀ i j k l, matK S (i, j) (k, l) =
                (if i = k then Q S i j l else 0) + (if j = l then Q S j i k else 0) := by
              intro i j k l
              simp only [matK, Matrix.sum_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
                vecMulVec_apply, Pi.single_apply, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
                mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
              by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp only [h1, h2, if_true, if_false]
            have hLKR : ∀ p q : PermIdx S, LKR S p q = (w p.1.1 p.1.2)⁻¹ * matK S p.1 q.1 := by
              intro p q
              rw [LKR, submatrix_apply, matLpinv, diagonal_mul, hwdef]
            have hKz : ∀ a b k l, b ∈ S.J a → l ∉ S.J k → matK S (a, b) (k, l) = 0 := by
              intro a b k l hab hkl
              rw [hK]
              have hlk : k ∉ S.J l := fun h => hkl ((S.J_symm l k).mp h)
              split_ifs with h1 h2 h2
              · subst h1; subst h2; rw [hQ0 _ _ _ (Or.inr hkl), hQ0 _ _ _ (Or.inr hlk)]; simp
              · subst h1; rw [hQ0 _ _ _ (Or.inr hkl)]; simp
              · subst h2; rw [hQ0 _ _ _ (Or.inr hlk)]; simp
              · simp
            have hsumι : ∀ f : Fin n × Fin n → ℝ, (∀ p : Fin n × Fin n, p.2 ∉ S.J p.1 → f p = 0) →
                ∑ p : PermIdx S, f p.1 = ∑ p, f p := by
              intro f hf
              rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.2 ∈ S.J p.1)
                (by simp) f, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro p _; split_ifs with h; · rfl
              · exact (hf p h).symm
            have hKpos : ∀ x : PermIdx S → ℝ, x ≠ 0 →
                0 < ∑ p : PermIdx S, ∑ q : PermIdx S, x p * matK S p.1 q.1 * x q := by
              intro x hx
              obtain ⟨X, hXdef⟩ : ∃ X : Fin n → Fin n → ℝ,
                  X = fun a b => if h : b ∈ S.J a then x ⟨(a, b), h⟩ else 0 := ⟨_, rfl⟩
              have hxX : ∀ p : PermIdx S, x p = X p.1.1 p.1.2 := by
                intro p; simp only [hXdef, dif_pos p.2]
              have hX0 : ∀ a b, b ∉ S.J a → X a b = 0 := by intro a b h; simp only [hXdef, dif_neg h]
              have e1 : ∑ p : PermIdx S, ∑ q : PermIdx S, x p * matK S p.1 q.1 * x q =
                  ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, X p.1 p.2 * matK S p q * X q.1 q.2 := by
                simp_rw [hxX]
                rw [← hsumι (fun p => ∑ q : Fin n × Fin n, X p.1 p.2 * matK S p q * X q.1 q.2)]
                · apply Finset.sum_congr rfl; intro p _
                  exact hsumι (fun q => X p.1.1 p.1.2 * matK S p.1 q * X q.1 q.2)
                    (fun q hq => by simp only [hX0 _ _ hq, mul_zero])
                · intro p hp; simp only [hX0 _ _ hp, zero_mul, Finset.sum_const_zero]
              have e2 : ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, X p.1 p.2 * matK S p q * X q.1 q.2 =
                  ∑ a, X a ⬝ᵥ (Q S a *ᵥ X a) + ∑ b, (fun a => X a b) ⬝ᵥ (Q S b *ᵥ fun a => X a b) := by
                simp only [Fintype.sum_prod_type, hK, mul_add, add_mul, Finset.sum_add_distrib, mul_ite,
                  ite_mul, mul_zero, zero_mul, dotProduct, mulVec, Finset.mul_sum]
                congr 1
                · apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
                  rw [Finset.sum_eq_single a (by
                    intro c _ hc; apply Finset.sum_eq_zero; intro l _; rw [if_neg (Ne.symm hc)]) (by simp)]
                  simp [mul_assoc]
                · rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro a _
                  apply Finset.sum_congr rfl; intro k _
                  simp [Finset.sum_ite_eq, mul_assoc]
              rw [e1, e2]
              obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
                by_contra h; push Not at h; exact hx (funext h)
              apply add_pos_of_pos_of_nonneg
              · apply Finset.sum_pos' (fun a _ => hQnn a _) ⟨p.1.1, Finset.mem_univ _, ?_⟩
                exact hQpos _ _ p.1.2 p.2 (by rw [← hxX]; exact hp)
              · exact Finset.sum_nonneg (fun b _ => hQnn b _)
            -- spectral part
            have hKsymm : ∀ p q, matK S p q = matK S q p := by
              rintro ⟨i, j⟩ ⟨k, l⟩
              rw [hK, hK]
              by_cases h1 : i = k <;> by_cases h2 : j = l
              · subst h1; subst h2; rw [if_pos rfl, if_pos rfl]
              · subst h1; rw [if_pos rfl, if_pos rfl, if_neg h2, if_neg (Ne.symm h2), hQsymm]
              · subst h2; rw [if_pos rfl, if_pos rfl, if_neg h1, if_neg (Ne.symm h1), hQsymm]
              · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]
            obtain ⟨s, hsdef⟩ : ∃ s : PermIdx S → ℝ, s = fun p => Real.sqrt (w p.1.1 p.1.2) := ⟨_, rfl⟩
            have hspos : ∀ p, 0 < s p := fun p => by rw [hsdef]; exact Real.sqrt_pos.mpr (hwpos _ _ p.2)
            have hss : ∀ p : PermIdx S, s p * s p = w p.1.1 p.1.2 := fun p => by
              rw [hsdef]; exact Real.mul_self_sqrt (hwpos _ _ p.2).le
            obtain ⟨B, hBdef⟩ : ∃ B : Matrix (PermIdx S) (PermIdx S) ℝ,
                B = Matrix.of fun p q => matK S p.1 q.1 / (s p * s q) := ⟨_, rfl⟩
            have hBapp : ∀ p q, B p q = matK S p.1 q.1 / (s p * s q) := fun p q => by rw [hBdef]; rfl
            have hBh : B.IsHermitian := by
              ext p q; rw [conjTranspose_apply, hBapp, hBapp, hKsymm, mul_comm (s q)]; rfl
            have hT : (Matrix.toEuclideanLin B).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hBh
            have hn : Module.finrank ℝ (EuclideanSpace ℝ (PermIdx S)) = Fintype.card (PermIdx S) :=
              finrank_euclideanSpace
            set T := Matrix.toEuclideanLin B with hTdef
            have hTapp : ∀ y : EuclideanSpace ℝ (PermIdx S), ∀ p, T y p = ∑ q, B p q * y q := by
              intro y p; rfl
            set bb := hT.eigenvectorBasis hn with hbb
            set μ := hT.eigenvalues hn with hμ
            have hspec1 : ∀ m : ℝ, m ∈ spectrum ℝ (LKR S) ↔ ∃ x ≠ 0, LKR S *ᵥ x = m • x := by
              intro m
              rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
                ← Matrix.exists_mulVec_eq_zero_iff, Algebra.algebraMap_eq_smul_one]
              apply exists_congr; intro x; apply and_congr_right; intro _
              rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]
            have hLKRmul : ∀ (x : PermIdx S → ℝ) p, (LKR S *ᵥ x) p =
                (w p.1.1 p.1.2)⁻¹ * ∑ q, matK S p.1 q.1 * x q := by
              intro x p; simp only [mulVec, dotProduct, hLKR, Finset.mul_sum, mul_assoc]
            have hE2 : ∀ (m : ℝ) (x : PermIdx S → ℝ), x ≠ 0 → LKR S *ᵥ x = m • x → 0 < m := by
              intro m x hx h
              have hrow : ∀ p, ∑ q, x p * matK S p.1 q.1 * x q = m * (w p.1.1 p.1.2 * x p ^ 2) := by
                intro p
                have h1 := congrFun h p
                rw [hLKRmul, Pi.smul_apply, smul_eq_mul] at h1
                have hw := (hwpos _ _ p.2).ne'
                have h2 : ∑ q, matK S p.1 q.1 * x q = w p.1.1 p.1.2 * (m * x p) := by
                  rw [← h1]; field_simp
                simp only [mul_assoc, ← Finset.mul_sum, h2]; ring
              have := hKpos x hx
              simp only [hrow] at this
              by_contra hm; push Not at hm
              have : ∑ p : PermIdx S, m * (w p.1.1 p.1.2 * x p ^ 2) ≤ 0 :=
                Finset.sum_nonpos (fun p _ => mul_nonpos_of_nonpos_of_nonneg hm
                  (mul_nonneg (hwpos _ _ p.2).le (sq_nonneg _)))
              linarith
            have hE3 : ∀ i, μ i ∈ spectrum ℝ (LKR S) := by
              intro i
              rw [hspec1]
              refine ⟨fun p => bb i p / s p, ?_, ?_⟩
              · intro h0
                have hne : bb i ≠ 0 := bb.orthonormal.ne_zero i
                apply hne; ext p
                have := congrFun h0 p
                simp only [Pi.zero_apply, div_eq_zero_iff, (hspos p).ne', or_false] at this
                simpa using this
              · funext p
                have h1 := congrArg (fun v => v p) (hT.apply_eigenvectorBasis hn i)
                simp only [hTapp, hBapp] at h1
                rw [hLKRmul, Pi.smul_apply, smul_eq_mul, ← hss p]
                have hsp := (hspos p).ne'
                have h3 : ∑ q, matK S p.1 q.1 * (bb i q / s q) =
                    s p * ∑ q, matK S p.1 q.1 / (s p * s q) * bb i q := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
                  have := (hspos q).ne'; field_simp
                rw [h3, h1]
                simp only [PiLp.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id]
                field_simp
                rfl
            have hE4 : ∀ m ∈ spectrum ℝ (LKR S), ∃ i, m = μ i := by
              intro m hm
              obtain ⟨x, hx, hxm⟩ := (hspec1 m).mp hm
              set y : EuclideanSpace ℝ (PermIdx S) := WithLp.toLp 2 (fun p => s p * x p) with hy
              have hyne : y ≠ 0 := by
                intro h0; apply hx; funext p
                have := congrArg (fun v => v p) h0
                simp only [hy, PiLp.toLp_apply, PiLp.zero_apply] at this
                simpa [(hspos p).ne'] using this
              have hTy : T y = m • y := by
                ext p
                rw [hTapp, PiLp.smul_apply, smul_eq_mul]
                have h1 := congrFun hxm p
                rw [hLKRmul, Pi.smul_apply, smul_eq_mul, ← hss p] at h1
                simp only [hy, PiLp.toLp_apply, hBapp]
                have hsp := (hspos p).ne'
                have h3 : ∑ q, matK S p.1 q.1 / (s p * s q) * (s q * x q) =
                    (s p)⁻¹ * ∑ q, matK S p.1 q.1 * x q := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
                  have := (hspos q).ne'; field_simp
                rw [h3]
                have h4 : ∑ q, matK S p.1 q.1 * x q = s p * s p * (m * x p) := by
                  rw [← h1]; field_simp
                rw [h4]; field_simp
              have hrep : bb.repr y ≠ 0 := by
                intro h0; apply hyne; simpa using congrArg bb.repr.symm h0
              obtain ⟨i, hi⟩ : ∃ i, bb.repr y i ≠ 0 := by
                by_contra h; push Not at h; apply hrep; ext i; exact h i
              refine ⟨i, ?_⟩
              have := hT.eigenvectorBasis_apply_self_apply hn y i
              rw [hTy, map_smul, PiLp.smul_apply, smul_eq_mul] at this
              exact mul_right_cancel₀ hi this
            -- the rate
            have hspecEq : spectrum ℝ (LKR S) = Set.range μ := by
              ext m; constructor
              · intro hm; obtain ⟨i, hi⟩ := hE4 m hm; exact ⟨i, hi.symm⟩
              · rintro ⟨i, rfl⟩; exact hE3 i
            obtain ⟨a0, b0, hab0⟩ := hR
            have hcard : 0 < Fintype.card (PermIdx S) := Fintype.card_pos_iff.mpr ⟨⟨(a0, b0), hab0⟩⟩
            have hfin : (spectrum ℝ (LKR S)).Finite := by rw [hspecEq]; exact Set.finite_range μ
            have hsne : (spectrum ℝ (LKR S)).Nonempty := ⟨_, hE3 ⟨0, hcard⟩⟩
            have hlmin_pos : 0 < lamMin S := by
              have hm := Set.Nonempty.csInf_mem hsne hfin
              obtain ⟨x, hx, hxm⟩ := (hspec1 _).mp hm
              exact hE2 _ x hx hxm
            have hle : ∀ i, lamMin S ≤ μ i ∧ μ i ≤ lamMax S := fun i =>
              ⟨csInf_le hfin.bddBelow (hE3 i), le_csSup hfin.bddAbove (hE3 i)⟩
            have hlmm : lamMin S ≤ lamMax S := le_trans (hle ⟨0, hcard⟩).1 (hle ⟨0, hcard⟩).2
            have hlmax_pos : 0 < lamMax S := lt_of_lt_of_le hlmin_pos hlmm
            have hηmax : η * lamMax S < 2 := (lt_div_iff₀ hlmax_pos).mp hη
            have hηmin : 0 < η * lamMin S := mul_pos hη0 hlmin_pos
            have hηmm : η * lamMin S ≤ η * lamMax S := mul_le_mul_of_nonneg_left hlmm hη0.le
            set α := convRate S η with hαdef
            have hα : ∀ i, |1 - η * μ i| ≤ α := by
              intro i
              have h1 : η * lamMin S ≤ η * μ i := mul_le_mul_of_nonneg_left (hle i).1 hη0.le
              have h2 : η * μ i ≤ η * lamMax S := mul_le_mul_of_nonneg_left (hle i).2 hη0.le
              rw [hαdef, convRate]
              apply abs_le.mpr; constructor
              · have := neg_abs_le (1 - η * lamMax S)
                have := le_max_right |1 - η * lamMin S| |1 - η * lamMax S|
                linarith
              · have := le_abs_self (1 - η * lamMin S)
                have := le_max_left |1 - η * lamMin S| |1 - η * lamMax S|
                linarith
            have hα0 : 0 ≤ α := le_trans (abs_nonneg _) (hα ⟨0, hcard⟩)
            have hα1 : α < 1 := by
              rw [hαdef, convRate]
              apply max_lt
              · rw [abs_lt]; constructor <;> linarith
              · rw [abs_lt]; constructor <;> linarith
            have hcontr : ∀ y : EuclideanSpace ℝ (PermIdx S), ‖y - η • T y‖ ≤ α * ‖y‖ := by
              intro y
              rw [← bb.repr.norm_map, ← bb.repr.norm_map y]
              have hsq : ‖bb.repr (y - η • T y)‖ ^ 2 ≤ (α * ‖bb.repr y‖) ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
                apply Finset.sum_le_sum; intro i _
                rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hbb,
                  hT.eigenvectorBasis_apply_self_apply hn y i, Real.norm_eq_abs, Real.norm_eq_abs,
                  sq_abs, sq_abs]
                have h := pow_le_pow_left₀ (abs_nonneg _) (hα i) 2
                rw [sq_abs] at h
                calc ((bb.repr y) i - η * (μ i * (bb.repr y) i)) ^ 2
                    = (1 - η * μ i) ^ 2 * (bb.repr y) i ^ 2 := by ring
                  _ ≤ α ^ 2 * (bb.repr y) i ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
              have h0 : 0 ≤ ‖bb.repr (y - η • T y)‖ := norm_nonneg _
              have h1 : 0 ≤ α * ‖bb.repr y‖ := mul_nonneg hα0 (norm_nonneg _)
              nlinarith
            -- coordinates
            obtain ⟨Y, hYdef⟩ : ∃ Y : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (PermIdx S),
                Y = fun X => WithLp.toLp 2 (fun p => s p * X p.1.1 p.1.2) := ⟨_, rfl⟩
            have hYapp : ∀ X p, Y X p = s p * X p.1.1 p.1.2 := fun X p => by rw [hYdef]
            have hYsub : ∀ X Z, Y (X - Z) = Y X - Y Z := by
              intro X Z; ext p; rw [PiLp.sub_apply, hYapp, hYapp, hYapp, Matrix.sub_apply, mul_sub]
            have hnormL : ∀ X, normL S X = ‖Y X‖ := by
              intro X
              rw [EuclideanSpace.norm_eq, normL]; congr 1
              have e1 : ∀ p : PermIdx S, ‖Y X p‖ ^ 2 =
                  (fun q : Fin n × Fin n => if q.2 ∈ S.J q.1 then
                    ((Q S q.1) q.2 q.2 + (Q S q.2) q.1 q.1) * X q.1 q.2 ^ 2 else 0) p.1 := by
                intro p
                simp only [Real.norm_eq_abs, sq_abs, hYapp, if_pos p.2]
                rw [mul_pow, sq (s p), hss, hwdef]
              simp only [e1]
              have := hsumι (fun q : Fin n × Fin n => if q.2 ∈ S.J q.1 then
                    ((Q S q.1) q.2 q.2 + (Q S q.2) q.1 q.1) * X q.1 q.2 ^ 2 else 0) (fun q hq => if_neg hq)
              rw [this, Fintype.sum_prod_type]
            obtain ⟨F, hFdef⟩ : ∃ F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ,
                F = fun P => (1 - η) • P + η • negotiatedPrice S P := ⟨_, rfl⟩
            have hnegS : ∀ P₀ t, negotiate S η P₀ (t + 1) = F (negotiate S η P₀ t) := by
              intro P₀ t; rw [hFdef]; rfl
            have hFapp : ∀ P a b, F P a b = P a b +
                η * (((Q S b * (S.M - P)) a b - (Q S a * (S.M - P)) b a) / w a b) := by
              intro P a b
              rw [hFdef, hwdef]
              simp only [Matrix.add_apply, Matrix.smul_apply, negotiatedPrice, Matrix.of_apply, smul_eq_mul]
              ring
            have hD1 : ∀ P a b, b ∉ S.J a → F P a b = P a b := by
              intro P a b h; rw [hFapp, hw0 a b h, div_zero, mul_zero, add_zero]
            have hD2 : ∀ P P' : Matrix (Fin n) (Fin n) ℝ, Pᵀ = -P → P'ᵀ = -P' →
                Y (F P - F P') = Y (P - P') - η • T (Y (P - P')) := by
              intro P P' hP hP'
              ext p
              obtain ⟨⟨a, b⟩, hab⟩ := p
              have hPs : ∀ k, P k a = -P a k := fun k => by
                have := congrFun (congrFun hP a) k; simpa using this
              have hP's : ∀ k, P' k a = -P' a k := fun k => by
                have := congrFun (congrFun hP' a) k; simpa using this
              have e1 : ∑ k, Q S a b k * P k a = -∑ k, Q S a b k * P a k := by
                rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _; rw [hPs]; ring
              have e2 : ∑ k, Q S a b k * P' k a = -∑ k, Q S a b k * P' a k := by
                rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _; rw [hP's]; ring
              set KD := ∑ l, Q S a b l * (P - P') a l + ∑ k, Q S b a k * (P - P') k b with hKD
              have hN : ((Q S b * (S.M - P)) a b - (Q S a * (S.M - P)) b a) -
                  ((Q S b * (S.M - P')) a b - (Q S a * (S.M - P')) b a) = -KD := by
                simp only [hKD, Matrix.mul_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, e1, e2]
                ring
              have hTs : ∑ q, B ⟨(a, b), hab⟩ q * Y (P - P') q = (s ⟨(a, b), hab⟩)⁻¹ * KD := by
                have hsp := (hspos ⟨(a, b), hab⟩).ne'
                have h3 : ∑ q, B ⟨(a, b), hab⟩ q * Y (P - P') q =
                    (s ⟨(a, b), hab⟩)⁻¹ * ∑ q : PermIdx S, matK S (a, b) q.1 * (P - P') q.1.1 q.1.2 := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
                  rw [hBapp, hYapp]
                  have := (hspos q).ne'; field_simp
                rw [h3]; congr 1
                rw [hsumι (fun q => matK S (a, b) q * (P - P') q.1 q.2)
                  (fun q hq => by rw [hKz a b q.1 q.2 hab hq, zero_mul])]
                simp only [Fintype.sum_prod_type, hK, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
                  Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
                  hKD]
              rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hTapp, hTs, hYapp, hYapp, Matrix.sub_apply,
                Matrix.sub_apply, hFapp, hFapp]
              simp only
              have hsp := (hspos ⟨(a, b), hab⟩).ne'
              have hw : w a b = s ⟨(a, b), hab⟩ * s ⟨(a, b), hab⟩ := (hss ⟨(a, b), hab⟩).symm
              have hN' : η * (((Q S b * (S.M - P)) a b - (Q S a * (S.M - P)) b a) / w a b) -
                  η * (((Q S b * (S.M - P')) a b - (Q S a * (S.M - P')) b a) / w a b) = η * (-KD / w a b) := by
                rw [← mul_sub, ← sub_div, hN]
              rw [show ∀ x y z u : ℝ, x + z - (y + u) = (x - y) + (z - u) from fun _ _ _ _ => by ring, hN', hw]
              field_simp
              ring
            -- assembly
            have hcL : ∀ P P' : Matrix (Fin n) (Fin n) ℝ, Pᵀ = -P → P'ᵀ = -P' →
                normL S (F P - F P') ≤ α * normL S (P - P') := by
              intro P P' hP hP'; rw [hnormL, hnormL, hD2 P P' hP hP']; exact hcontr _
            have hFskew : ∀ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = -P → (F P)ᵀ = -(F P) := by
              intro P hP; ext a b
              have hPba : P b a = -P a b := by have := congrFun (congrFun hP a) b; simpa using this
              have hwba : w b a = w a b := by rw [hwdef]; exact add_comm _ _
              rw [transpose_apply, Matrix.neg_apply, hFapp, hFapp, hwba, hPba]; ring
            have hskew : ∀ P₀ : Matrix (Fin n) (Fin n) ℝ, P₀ᵀ = -P₀ → ∀ t,
                (negotiate S η P₀ t)ᵀ = -(negotiate S η P₀ t) := by
              intro P₀ hP₀ t; induction t with
              | zero => exact hP₀
              | succ t ih => rw [hnegS]; exact hFskew _ ih
            have hconst : ∀ P₀ : Matrix (Fin n) (Fin n) ℝ, ∀ a b, b ∉ S.J a → ∀ t,
                negotiate S η P₀ t a b = P₀ a b := by
              intro P₀ a b h t; induction t with
              | zero => rfl
              | succ t ih => rw [hnegS, hD1 _ a b h, ih]
            have hdiff : ∀ P₀ : Matrix (Fin n) (Fin n) ℝ, P₀ᵀ = -P₀ → ∀ t,
                normL S (negotiate S η P₀ (t + 1) - negotiate S η P₀ t) ≤
                  α ^ t * normL S (negotiate S η P₀ 1 - P₀) := by
              intro P₀ hP₀ t; induction t with
              | zero => rw [pow_zero, one_mul]; rfl
              | succ t ih =>
                calc normL S (negotiate S η P₀ (t + 1 + 1) - negotiate S η P₀ (t + 1))
                    = normL S (F (negotiate S η P₀ (t + 1)) - F (negotiate S η P₀ t)) := by
                      rw [hnegS _ (t + 1), hnegS _ t]
                  _ ≤ α * normL S (negotiate S η P₀ (t + 1) - negotiate S η P₀ t) :=
                      hcL _ _ (hskew _ hP₀ _) (hskew _ hP₀ _)
                  _ ≤ α * (α ^ t * normL S (negotiate S η P₀ 1 - P₀)) :=
                      mul_le_mul_of_nonneg_left ih hα0
                  _ = α ^ (t + 1) * normL S (negotiate S η P₀ 1 - P₀) := by ring
            have hentry : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (p : PermIdx S),
                |X p.1.1 p.1.2| ≤ normL S X / s p := by
              intro X p
              rw [le_div_iff₀ (hspos p), hnormL]
              have := PiLp.norm_apply_le (Y X) p
              rw [hYapp, Real.norm_eq_abs, abs_mul, abs_of_pos (hspos p)] at this
              linarith
            have hfe : ∀ (X : Matrix (Fin n) (Fin n) ℝ) a b, |X a b| ≤ DDROCS.frobNorm X := by
              intro X a b
              rw [DDROCS.frobNorm, ← Real.sqrt_sq_eq_abs]
              apply Real.sqrt_le_sqrt
              exact (Finset.single_le_sum (f := fun j => X a j ^ 2) (fun j _ => sq_nonneg _)
                (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun i => ∑ j, X i j ^ 2)
                (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)) (Finset.mem_univ a))
            have hFcont : ∀ (u : ℕ → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
                (∀ a b, Tendsto (fun t => u t a b) atTop (𝓝 (P a b))) →
                ∀ a b, Tendsto (fun t => F (u t) a b) atTop (𝓝 (F P a b)) := by
              intro u P hu a b
              simp only [hFapp, Matrix.mul_apply, Matrix.sub_apply]
              exact (hu a b).add ((((tendsto_finsetSum _ fun k _ => ((hu k b).const_sub _).const_mul _).sub
                (tendsto_finsetSum _ fun k _ => ((hu k a).const_sub _).const_mul _)).div_const _).const_mul η)
            refine ⟨?_, ?_⟩
            · -- global asymptotic stability
              intro P₀ hP₀
              have hcs : ∀ a b, ∃ L : ℝ, Tendsto (fun t => negotiate S η P₀ t a b) atTop (𝓝 L) := by
                intro a b
                apply cauchySeq_tendsto_of_complete
                by_cases hab : b ∈ S.J a
                · apply cauchySeq_of_le_geometric α (normL S (negotiate S η P₀ 1 - P₀) / s ⟨(a, b), hab⟩) hα1
                  intro t
                  rw [Real.dist_eq, abs_sub_comm]
                  have h1 := hentry (negotiate S η P₀ (t + 1) - negotiate S η P₀ t) ⟨(a, b), hab⟩
                  have h2 := div_le_div_of_nonneg_right (hdiff P₀ hP₀ t) (hspos ⟨(a, b), hab⟩).le
                  exact le_trans h1 (le_trans h2 (le_of_eq (by ring)))
                · apply cauchySeq_of_le_geometric α 0 hα1
                  intro t
                  rw [hconst P₀ a b hab, hconst P₀ a b hab, dist_self, zero_mul]
              choose L hL using hcs
              refine ⟨Matrix.of fun a b => L a b, ?_⟩
              have h1 : ∀ a b, Tendsto (fun t => (negotiate S η P₀ t - Matrix.of fun a b => L a b) a b ^ 2)
                  atTop (𝓝 0) := by
                intro a b
                have := ((hL a b).sub_const (L a b)).pow 2
                rw [sub_self, zero_pow two_ne_zero] at this
                exact this
              have h2 := tendsto_finsetSum Finset.univ
                (fun a _ => tendsto_finsetSum Finset.univ (fun b _ => h1 a b))
              simp only [Finset.sum_const_zero] at h2
              have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
              rw [Real.sqrt_zero] at h3
              exact h3
            · intro P₀ hP₀ Pstar hlim
              have hent : ∀ a b, Tendsto (fun t => negotiate S η P₀ t a b) atTop (𝓝 (Pstar a b)) := by
                intro a b
                apply tendsto_iff_norm_sub_tendsto_zero.mpr
                refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hlim
                rw [Real.norm_eq_abs]; exact hfe (negotiate S η P₀ t - Pstar) a b
              have hPskew : Pstarᵀ = -Pstar := by
                ext a b
                rw [transpose_apply, Matrix.neg_apply]
                refine tendsto_nhds_unique (hent b a) (((hent a b).neg).congr (fun t => ?_))
                have := congrFun (congrFun (hskew P₀ hP₀ t) a) b
                rw [transpose_apply, Matrix.neg_apply] at this
                exact this.symm
              have hFix : F Pstar = Pstar := by
                ext a b
                refine tendsto_nhds_unique (hFcont _ _ hent a b) ?_
                refine ((hent a b).comp (tendsto_add_atTop_nat 1)).congr (fun t => ?_)
                simp only [Function.comp, hnegS]
              have hΔ : ∀ t, normL S (negotiate S η P₀ t - Pstar) ≤ α ^ t * normL S (P₀ - Pstar) := by
                intro t; induction t with
                | zero => rw [pow_zero, one_mul]; rfl
                | succ t ih =>
                  rw [hnegS]
                  conv_lhs => rw [← hFix]
                  calc normL S (F (negotiate S η P₀ t) - F Pstar)
                      ≤ α * normL S (negotiate S η P₀ t - Pstar) := hcL _ _ (hskew _ hP₀ _) hPskew
                    _ ≤ α * (α ^ t * normL S (P₀ - Pstar)) := mul_le_mul_of_nonneg_left ih hα0
                    _ = α ^ (t + 1) * normL S (P₀ - Pstar) := by ring
              refine ⟨?_, ?_⟩
              · intro t
                have htri : normL S (P₀ - Pstar) ≤
                    normL S (negotiate S η P₀ 1 - P₀) + normL S (negotiate S η P₀ 1 - Pstar) := by
                  rw [hnormL, hnormL, hnormL, hYsub, hYsub, hYsub, norm_sub_rev (Y (negotiate S η P₀ 1))]
                  exact norm_sub_le_norm_sub_add_norm_sub _ _ _
                have h1 := hΔ 1
                rw [pow_one] at h1
                have hN0 : normL S (P₀ - Pstar) ≤ normL S (negotiate S η P₀ 1 - P₀) / (1 - α) := by
                  rw [le_div_iff₀ (sub_pos.mpr hα1)]; nlinarith
                calc normL S (negotiate S η P₀ t - Pstar) ≤ α ^ t * normL S (P₀ - Pstar) := hΔ t
                  _ ≤ α ^ t * (normL S (negotiate S η P₀ 1 - P₀) / (1 - α)) :=
                    mul_le_mul_of_nonneg_left hN0 (pow_nonneg hα0 t)
                  _ = α ^ t / (1 - α) * normL S (negotiate S η P₀ 1 - P₀) := by ring
              · intro hP0z
                have hPz : ∀ a b, b ∉ S.J a → Pstar a b = 0 := by
                  intro a b h
                  rw [← hP0z a b h]
                  exact tendsto_nhds_unique (hent a b)
                    (tendsto_const_nhds.congr (fun t => (hconst P₀ a b h t).symm))
                have hN0 : ∀ a b, b ∈ S.J a →
                    (Q S b * (S.M - Pstar)) a b = (Q S a * (S.M - Pstar)) b a := by
                  intro a b h
                  have h1 := congrFun (congrFun hFix a) b
                  rw [hFapp] at h1
                  have h2 : η * (((Q S b * (S.M - Pstar)) a b - (Q S a * (S.M - Pstar)) b a) / w a b) = 0 := by
                    linarith
                  rcases mul_eq_zero.mp h2 with h3 | h3
                  · exact absurd h3 hη0.ne'
                  · rw [div_eq_zero_iff] at h3
                    rcases h3 with h3 | h3
                    · exact sub_eq_zero.mp h3
                    · exact absurd h3 (hwpos a b h).ne'
                have hBR0 : ∀ i j, i ∉ S.J j → bestResponse S Pstar i j = 0 := by
                  intro i j h
                  show (Q S j * (S.M - Pstar)) i j = 0
                  rw [Matrix.mul_apply]
                  exact Finset.sum_eq_zero (fun k _ => by rw [hQ0 j i k (Or.inl h), zero_mul])
                refine ⟨⟨?_, hPskew, ?_⟩, ?_⟩
                · ext i j
                  rw [transpose_apply]
                  by_cases h : j ∈ S.J i
                  · exact (hN0 i j h).symm
                  · rw [hBR0 j i h, hBR0 i j (fun h' => h ((S.J_symm j i).mp h'))]
                · intro i k h
                  exact ⟨hBR0 i k (fun h' => h ((S.J_symm k i).mp h')), hPz i k h⟩
                · intro i W' hW'
                  set u : Fin n → ℝ := fun k => S.M k i - Pstar k i with hu
                  set ws : Fin n → ℝ := Q S i *ᵥ u with hws
                  set v : Fin n → ℝ := fun k => W' k i with hv
                  have hWcol : (fun j => bestResponse S Pstar j i) = ws := rfl
                  have hvz : ∀ k, k ∉ S.J i → v k = 0 := by
                    intro k h
                    exact (hW'.2.2 k i (fun h' => h ((S.J_symm i k).mpr h'))).1
                  have hwsz : ∀ k, k ∉ S.J i → ws k = 0 := by
                    intro k h
                    show ∑ l, Q S i k l * u l = 0
                    exact Finset.sum_eq_zero (fun l _ => by rw [hQ0 i k l (Or.inl h), zero_mul])
                  have k1 := hQ5 i u v hvz
                  have k2 := hQ5 i u ws hwsz
                  rw [dotProduct_smul, smul_eq_mul] at k1 k2
                  have hherm : (S.Sig i)ᵀ = S.Sig i := by
                    have := (S.Sig_posDef i).isHermitian
                    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
                    exact this
                  have hsym : ws ⬝ᵥ (S.Sig i *ᵥ v) = v ⬝ᵥ (S.Sig i *ᵥ ws) := by
                    rw [dotProduct_mulVec, ← mulVec_transpose, hherm, dotProduct_comm]
                  have hpsd := (S.Sig_posDef i).posSemidef.dotProduct_mulVec_nonneg (v - ws)
                  rw [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub] at hpsd
                  have hγ := S.γ_pos i
                  have hprod := mul_nonneg hγ.le hpsd
                  show v ⬝ᵥ u - S.γ i * (v ⬝ᵥ (S.Sig i *ᵥ v)) ≤
                    (fun j => bestResponse S Pstar j i) ⬝ᵥ u -
                      S.γ i * ((fun j => bestResponse S Pstar j i) ⬝ᵥ (S.Sig i *ᵥ fun j => bestResponse S Pstar j i))
                  rw [hWcol]
                  nlinarith
