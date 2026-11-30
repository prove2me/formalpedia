-- Prove2me | solution 1 for IncentiveFinNet.Supplement.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T00:45:01.267519+00:00
-- url     : https://prove2.me/submissions/d5b06413-b70d-4d83-979e-b802b0e08497

import Definitions.hex_8b.hex_e0.Def_IncentiveFinNet_NetworkSetting
import Definitions.hex_b0.hex_45.Def_IncentiveFinNet_Q
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix IncentiveFinNet

theorem aux_gram {n : ℕ} (S : NetworkSetting n) (j : Fin n) :
    IsUnit (((2 * S.γ j) • (S.Psi j * S.Sig j * (S.Psi j).transpose)).det) := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  have hinj : Function.Injective (S.Psi j).vecMul := by
    intro x y h
    funext a
    have key : ∀ z : {k // k ∈ S.J j} → ℝ, Matrix.vecMul z (S.Psi j) a.1 = z a := by
      intro z
      simp only [Matrix.vecMul, dotProduct, IncentiveFinNet.NetworkSetting.Psi, Matrix.of_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        have : ¬ a.1 = b.1 := fun e => hb (Subtype.ext e).symm
        simp [this]
      · simp
    have h' : Matrix.vecMul x (S.Psi j) a.1 = Matrix.vecMul y (S.Psi j) a.1 := congrFun h a.1
    rwa [key, key] at h'
  have hpd : (S.Psi j * S.Sig j * (S.Psi j).transpose).PosDef := by
    have h := (S.Sig_posDef j).mul_mul_conjTranspose_same hinj
    have e : (S.Psi j).conjTranspose = (S.Psi j).transpose := Matrix.conjTranspose_eq_transpose_of_trivial _
    rwa [e] at h
  have : ((2 * S.γ j) • (S.Psi j * S.Sig j * (S.Psi j).transpose)).PosDef :=
    hpd.smul (by have := S.γ_pos j; positivity)
  exact this.isUnit

theorem aux_psi_mulVec {n : ℕ} (S : NetworkSetting n) (j : Fin n) (x : Fin n → ℝ) (a : {k // k ∈ S.J j}) :
    (S.Psi j).mulVec x a = x a.1 := by
  simp only [Matrix.mulVec, dotProduct, IncentiveFinNet.NetworkSetting.Psi, Matrix.of_apply]
  rw [Finset.sum_eq_single a.1]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem aux_psiT_zero {n : ℕ} (S : NetworkSetting n) (j : Fin n) (y : {k // k ∈ S.J j} → ℝ) (k : Fin n) (hk : k ∉ S.J j) :
    (S.Psi j).transpose.mulVec y k = 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, IncentiveFinNet.NetworkSetting.Psi, Matrix.of_apply]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  have : ¬ k = a.1 := fun e => hk (e ▸ a.2)
  simp [this]

theorem aux_Qsupp {n : ℕ} (S : NetworkSetting n) (j : Fin n) (v : Fin n → ℝ) (k : Fin n) (hk : k ∉ S.J j) :
    (Q S j).mulVec v k = 0 := by
  unfold IncentiveFinNet.Q
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact aux_psiT_zero S j _ k hk

theorem aux_foc {n : ℕ} (S : NetworkSetting n) (j : Fin n) (v : Fin n → ℝ) (k : Fin n) (hk : k ∈ S.J j) :
    2 * S.γ j * ((S.Sig j).mulVec ((Q S j).mulVec v)) k = v k := by
  set G := (2 * S.γ j) • (S.Psi j * S.Sig j * (S.Psi j).transpose) with hG
  have hu := aux_gram S j
  rw [← hG] at hu
  have e : (S.Psi j).mulVec ((2 * S.γ j) • (S.Sig j).mulVec ((Q S j).mulVec v)) = (S.Psi j).mulVec v := by
    have : (2 * S.γ j) • (S.Psi j * S.Sig j * Q S j) = G * G⁻¹ * S.Psi j := by
      unfold IncentiveFinNet.Q
      rw [← hG, hG]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mul] at this
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, this]
  have := congrFun e ⟨k, hk⟩
  rw [aux_psi_mulVec, aux_psi_mulVec] at this
  simpa using this

theorem aux_complete {n : ℕ} (S : NetworkSetting n) (j : Fin n) (v w : Fin n → ℝ) (hw : ∀ k, k ∉ S.J j → w k = 0) :
    dotProduct w v - S.γ j * dotProduct w ((S.Sig j).mulVec w)
      = (dotProduct ((Q S j).mulVec v) v - S.γ j * dotProduct ((Q S j).mulVec v) ((S.Sig j).mulVec ((Q S j).mulVec v)))
        - S.γ j * dotProduct (w - (Q S j).mulVec v) ((S.Sig j).mulVec (w - (Q S j).mulVec v)) := by
  set s := (Q S j).mulVec v with hs
  set d := w - s with hd
  have hwd : w = s + d := by rw [hd]; abel
  have hdsupp : ∀ k, k ∉ S.J j → d k = 0 := by
    intro k hk
    rw [hd, Pi.sub_apply, hw k hk, hs, aux_Qsupp S j v k hk, sub_zero]
  have sym : (S.Sig j).transpose = S.Sig j := by
    have := (S.Sig_posDef j).isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have cross : dotProduct s ((S.Sig j).mulVec d) = dotProduct d ((S.Sig j).mulVec s) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sym, dotProduct_comm]
  have dv : dotProduct d v = 2 * S.γ j * dotProduct d ((S.Sig j).mulVec s) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : k ∈ S.J j
    · have := aux_foc S j v k hk
      rw [← hs] at this
      rw [← this]; ring
    · rw [hdsupp k hk]; ring
  rw [hwd]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [cross, dv]; ring

theorem aux_br {n : ℕ} (S : NetworkSetting n) (P : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (fun k => bestResponse S P k j) = (Q S j).mulVec (fun l => S.M l j - P l j) := by
  funext k
  rfl

theorem aux_main {n : ℕ} (S : NetworkSetting n) (P : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : (∀ k, k ∉ S.J j → bestResponse S P k j = 0) ∧ ∀ W' : Matrix (Fin n) (Fin n) ℝ, (∀ k, k ∉ S.J j → W' k j = 0) → S.utility j W' P ≤ S.utility j (bestResponse S P) P ∧ (S.utility j W' P = S.utility j (bestResponse S P) P → ∀ k, W' k j = bestResponse S P k j) := by
  refine ⟨fun k hk => ?_, fun W' hW' => ?_⟩
  · have : bestResponse S P k j = (Q S j).mulVec (fun l => S.M l j - P l j) k := congrFun (aux_br S P j) k
    rw [this]; exact aux_Qsupp S j _ k hk
  have U : ∀ X : Matrix (Fin n) (Fin n) ℝ, S.utility j X P = dotProduct (fun k => X k j) (fun l => S.M l j - P l j)
      - S.γ j * dotProduct (fun k => X k j) ((S.Sig j).mulVec (fun k => X k j)) := fun X => rfl
  have key := aux_complete S j (fun l => S.M l j - P l j) (fun k => W' k j) hW'
  rw [← aux_br S P j] at key
  rw [U, U]
  set d := (fun k => W' k j) - (fun k => bestResponse S P k j) with hd
  have nonneg : 0 ≤ dotProduct d ((S.Sig j).mulVec d) := by
    have := (S.Sig_posDef j).posSemidef.dotProduct_mulVec_nonneg d
    simpa using this
  have γp := S.γ_pos j
  refine ⟨?_, fun he k => ?_⟩
  · rw [key]
    have := mul_nonneg γp.le nonneg
    linarith
  · rw [key] at he
    have h0 : dotProduct d ((S.Sig j).mulVec d) = 0 := by
      have : S.γ j * dotProduct d ((S.Sig j).mulVec d) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left γp.ne'
    have : d = 0 := by
      by_contra hne
      have := (S.Sig_posDef j).dotProduct_mulVec_pos hne
      simp only [star_trivial] at this
      linarith
    have := congrFun this k
    rw [hd, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this
end

open Matrix
namespace IncentiveFinNet.Supplement

/-- **Proposition 4 (Price after Pairwise Negotiation)**, Jalan, Chakrabarti, Sarkar,
arXiv:2212.06808v3, A.7, p.38: "Given a price matrix `P = −Pᵀ` and a pair of firms `(i, j)` that
are permitted to trade, let `P′` be another skew-symmetric price matrix such that (a) `P′` differs
from `P` only in the cells `(i, j)` and `(j, i)`, (b) `i` and `j` both maximize their utility at the
same contract size under `P′`, and (c) `i` and `j` can choose their optimal contract sizes with all
other agents given these prices. Then,
`P′_ij = (e_iᵀ Q_j (M − P) e_j − e_jᵀ Q_i (M − P) e_i) / (Q_{i;j,j} + Q_{j;i,i}) + P_ij`."

**Formalization Note**
* "Permitted to trade" is `j ∈ J_i`.
* Under (c) each of `i`, `j` plays its utility-maximizing contract vector given `P′`, which is the
  column of the published best-response matrix `bestResponse S P′` (`W_ab = e_aᵀ Q_b (M − P′) e_b`,
  A.1, p.33; unique by the base milestone `IncentiveFinNet.best_response`). Condition (b), "the same
  contract size", is then `w_{i;j} = w_{j;i}`, i.e. `bestResponse S P′ j i = bestResponse S P′ i j`.
* `e_iᵀ X e_j` is the entry `X i j`. -/
theorem _root_.solution {n : ℕ} (S : NetworkSetting n) (P P' : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ = -P) (i j : Fin n) (hij : j ∈ S.J i) (hP' : P'ᵀ = -P')
    (ha : ∀ a b, ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) → P' a b = P a b)
    (hbc : bestResponse S P' j i = bestResponse S P' i j) :
    P' i j = ((Q S j * (S.M - P)) i j - (Q S i * (S.M - P)) j i) /
        ((Q S i) j j + (Q S j) i i) + P i j  := by
  have hPa : ∀ a b, P a b = -P b a := fun a b => by
    have := congrFun (congrFun hP b) a; simpa [Matrix.transpose_apply] using this
  have hP'a : ∀ a b, P' a b = -P' b a := fun a b => by
    have := congrFun (congrFun hP' b) a; simpa [Matrix.transpose_apply] using this
  have Qsym : ∀ r, Matrix.transpose (Q S r) = Q S r := by
    intro r
    unfold IncentiveFinNet.Q
    have sym : Matrix.transpose (S.Sig r) = S.Sig r := by
      have := (S.Sig_posDef r).isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_smul, sym, Matrix.mul_assoc]
  have Qs : ∀ r a b, Q S r a b = Q S r b a := fun r a b => by
    have := congrFun (congrFun (Qsym r) b) a; simpa [Matrix.transpose_apply] using this
  have Qpos : ∀ a b, b ∈ S.J a → 0 < Q S a b b := by
    intro a b hb
    have foc := aux_foc S a (Pi.single b 1) b hb
    set s := (Q S a).mulVec (Pi.single b 1) with hs
    have sb : s b = Q S a b b := by rw [hs, Matrix.mulVec_single_one]; rfl
    have s0 : s ≠ 0 := by
      intro h
      rw [h] at foc
      simp at foc
    have pos := (S.Sig_posDef a).dotProduct_mulVec_pos s0
    simp only [star_trivial] at pos
    have key : 2 * S.γ a * dotProduct s ((S.Sig a).mulVec s) = s b := by
      have : 2 * S.γ a * dotProduct s ((S.Sig a).mulVec s) = dotProduct s (Pi.single b 1) := by
        unfold dotProduct
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        by_cases hk : k ∈ S.J a
        · have := aux_foc S a (Pi.single b 1) k hk
          rw [← hs] at this
          rw [← this]; ring
        · have : s k = 0 := by rw [hs]; exact aux_Qsupp S a _ k hk
          rw [this]; ring
      rw [this, dotProduct_single_one]
    rw [← sb, ← key]
    have := S.γ_pos a
    positivity
  have h1 : 0 < (Q S i) j j := Qpos i j hij
  have h2 : 0 < (Q S j) i i := Qpos j i ((S.J_symm i j).1 hij)
  have den : (Q S i) j j + (Q S j) i i ≠ 0 := by positivity
  have br : ∀ a b : Fin n, (∀ l, l ≠ a → P' l b = P l b) →
      bestResponse S P' a b = (Q S b * (S.M - P)) a b - Q S b a a * (P' a b - P a b) := by
    intro a b hl
    simp only [IncentiveFinNet.bestResponse, Matrix.of_apply, Matrix.mul_apply, Matrix.sub_apply]
    have : ∀ l, Q S b a l * (S.M l b - P' l b) = Q S b a l * (S.M l b - P l b) - (if l = a then Q S b a a * (P' a b - P a b) else 0) := by
      intro l
      by_cases h : l = a
      · subst h; rw [if_pos rfl]; ring
      · rw [if_neg h, hl l h]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hne : i = j
  · subst hne
    have z1 : P' i i = 0 := by have := hP'a i i; linarith
    have z2 : P i i = 0 := by have := hPa i i; linarith
    rw [z1, z2, sub_self, zero_div, add_zero]
  have e1 := br i j (fun l hl => by
    refine ha l j (fun h => ?_)
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · exact hl h
    · exact hne h.symm)
  have e2 := br j i (fun l hl => by
    refine ha l i (fun h => ?_)
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hne h
    · exact hl h)
  have e3 : bestResponse S P' j i = bestResponse S P' i j := hbc
  rw [e1, e2] at e3
  have f1 := hP'a j i
  have f2 := hPa j i
  rw [f1, f2] at e3
  rw [eq_comm, ← eq_sub_iff_add_eq, div_eq_iff den]
  linear_combination -e3


end IncentiveFinNet.Supplement

