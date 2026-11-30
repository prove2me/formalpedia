-- Prove2me | solution 1 for IncentiveFinNet.disallowed_edges
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T00:50:10.522523+00:00
-- url     : https://prove2.me/submissions/1a5e9cf1-7987-4915-9969-7b114d285cc7

import Definitions.hex_8b.hex_e0.Def_IncentiveFinNet_NetworkSetting
import Definitions.hex_b0.hex_45.Def_IncentiveFinNet_Q
import Definitions.hex_dc.hex_0e.Def_IncentiveFinNet_ZF
import Definitions.hex_e6.hex_17.Def_IncentiveFinNet_matC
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
namespace IncentiveFinNet

/-- **A.1 part (2), "Disallowed edges"**, Jalan, Chakrabarti, Sarkar, arXiv:2212.06808v3, p.34.

1. If `{i, j}` is a prohibited edge (`j ∉ J_i`), then `B_{(i,j)} = B_{(j,i)} = 0`, so
   `C_{(i,j)} = 0` (the row `(i, j)` of `Z` vanishes), and `A_ij = A_ji = 0`, so
   `uvec(A − Aᵀ)_{ij} = 0`.
2. For every skew-symmetric `P` vanishing on prohibited pairs, the system (6) for all `i < j` is
   equivalent to the reduced system `Z_F uvec(P)_F = uvec(A − Aᵀ)_F`.
3. Every `p_F ∈ ℝ^F` is `uvec(P)_F` for exactly one skew-symmetric `P` vanishing on prohibited
   pairs ("Each solution `p_F` corresponds to a skew-symmetric `P` by construction"). -/
theorem _root_.solution {n : ℕ} (S : NetworkSetting n) : (∀ i j : Fin n, j ∉ S.J i → matB (Q S) i j = 0 ∧ matB (Q S) j i = 0 ∧ matC (Q S) i j = 0 ∧ matA S i j = 0 ∧ matA S j i = 0 ∧ (matA S - (matA S)ᵀ) i j = 0) ∧ (∀ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = -P → (∀ i k, k ∉ S.J i → P i k = 0) → ((∀ i j : Fin n, i < j → (matA S - (matA S)ᵀ) i j = (Q S j * P - (Q S i * P)ᵀ) i j) ↔ ZF S *ᵥ uvecF S P = uvecF S (matA S - (matA S)ᵀ))) ∧ ∀ p : PermittedPairs S → ℝ, ∃! P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = -P ∧ (∀ i k, k ∉ S.J i → P i k = 0) ∧ uvecF S P = p  := by
  classical
  have Qrow : ∀ (r k l : Fin n), k ∉ S.J r → Q S r k l = 0 := by
    intro r k l hk
    have := aux_Qsupp S r (Pi.single l 1) k hk
    rwa [Matrix.mulVec_single_one] at this
  have Qsym : ∀ (r a b : Fin n), Q S r a b = Q S r b a := by
    intro r a b
    have h : Matrix.transpose (Q S r) = Q S r := by
      unfold IncentiveFinNet.Q
      have sym : Matrix.transpose (S.Sig r) = S.Sig r := by
        have := (S.Sig_posDef r).isHermitian
        rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_smul, sym, Matrix.mul_assoc]
    have := congrFun (congrFun h b) a
    simpa [Matrix.transpose_apply] using this
  have A : ∀ a b, matA S a b = ∑ l, Q S b a l * S.M l b := by
    intro a b
    simp only [IncentiveFinNet.matA, Matrix.of_apply, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply, Matrix.mul_apply]
  have Bap : ∀ i j a b, matB (Q S) i j a b = if a = i then Q S i j b else 0 := by
    intro i j a b
    unfold IncentiveFinNet.matB
    rw [Matrix.mul_apply]
    simp only [Matrix.vecMulVec_apply, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · split_ifs <;> simp_all
    · intro c _ hc; simp [hc]
    · simp
  have part1 : ∀ i j : Fin n, j ∉ S.J i → matB (Q S) i j = 0 ∧ matB (Q S) j i = 0 ∧ matC (Q S) i j = 0 ∧ matA S i j = 0 ∧ matA S j i = 0 ∧ (matA S - (matA S).transpose) i j = 0 := by
    intro i j hj
    have hi : i ∉ S.J j := fun h => hj ((S.J_symm j i).1 h)
    have b1 : matB (Q S) i j = 0 := by
      ext a b; rw [Bap, Qrow i j b hj]; simp
    have b2 : matB (Q S) j i = 0 := by
      ext a b; rw [Bap, Qrow j i b hi]; simp
    have a1 : matA S i j = 0 := by
      rw [A]; exact Finset.sum_eq_zero (fun l _ => by rw [Qrow j i l hi, zero_mul])
    have a2 : matA S j i = 0 := by
      rw [A]; exact Finset.sum_eq_zero (fun l _ => by rw [Qrow i j l hj, zero_mul])
    refine ⟨b1, b2, ?_, a1, a2, ?_⟩
    · unfold IncentiveFinNet.matC; rw [b1, b2]; simp
    · rw [Matrix.sub_apply, Matrix.transpose_apply, a1, a2, sub_zero]
  refine ⟨part1, ?_, ?_⟩
  · intro X hX hz
    have Xa : ∀ a b, X a b = -X b a := fun a b => by
      have := congrFun (congrFun hX b) a; simpa [Matrix.transpose_apply] using this
    have key : ∀ i j : Fin n, ∑ c : PermittedPairs S, matC (Q S) i j c.1.1 c.1.2 * X c.1.1 c.1.2
        = (Q S j * X - (Q S i * X).transpose) i j := by
      intro i j
      set C := matC (Q S) i j with hC
      set Y := matB (Q S) i j - matB (Q S) j i with hY
      have CY : ∀ a b, C a b = Y a b - Y b a := by
        intro a b; rw [hC, hY]; unfold IncentiveFinNet.matC; rw [Matrix.sub_apply, Matrix.transpose_apply]
      have Ca : ∀ a b, C a b = -C b a := fun a b => by rw [CY, CY]; ring
      set f : Fin n × Fin n → ℝ := fun p => C p.1 p.2 * X p.1 p.2 with hf
      have fsw : ∀ a b, f (b, a) = f (a, b) := by
        intro a b; simp only [hf]; rw [Ca b a, Xa b a]; ring
      have fdiag : ∀ a, f (a, a) = 0 := by
        intro a
        have : X a a = 0 := by have := Xa a a; linarith
        simp only [hf, this, mul_zero]
      have sub : ∑ c : PermittedPairs S, f c.1 = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f p := by
        have h1 : ∑ c : PermittedPairs S, f c.1 = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 ∈ S.J p.1), f p := by
          symm
          exact Finset.sum_subtype _ (fun p => by simp) f
        rw [h1]
        refine Finset.sum_subset (fun p hp => ?_) (fun p hp hn => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hn
          have : p.2 ∉ S.J p.1 := fun h => hn ⟨hp, h⟩
          simp only [hf]; rw [hz _ _ this, mul_zero]
      have all2 : ∑ p, f p = 2 * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f p := by
        have split : ∑ p, f p = (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f p)
            + ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2), f p :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have other : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2), f p
            = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), f p := by
          symm
          refine Finset.sum_subset (fun p hp => ?_) (fun p hp hn => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact not_lt.2 hp.le
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hn
            have : p.1 = p.2 := le_antisymm (not_lt.1 hn) (not_lt.1 hp)
            have e : p = (p.1, p.1) := by rw [Prod.ext_iff]; exact ⟨rfl, this.symm⟩
            rw [e]; exact fdiag _
        have swap : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), f p
            = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f p := by
          refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
          · intro p hp; simpa using hp
          · intro p hp; simpa using hp
          · intro p _; rfl
          · intro p _; rfl
          · intro p _; exact (fsw p.1 p.2).symm
        rw [split, other, swap]; ring
      have allY : ∑ p, f p = 2 * ∑ a, ∑ b, Y a b * X a b := by
        rw [Fintype.sum_prod_type]
        have e : ∀ a b, f (a,b) = Y a b * X a b + Y b a * X b a := by
          intro a b; simp only [hf]; rw [CY, Xa b a]; ring
        simp only [e, Finset.sum_add_distrib]
        rw [two_mul]
        congr 1
        rw [Finset.sum_comm]
      have valY : ∑ a, ∑ b, Y a b * X a b = ∑ b, Q S i j b * X i b - ∑ b, Q S j i b * X j b := by
        have e : ∀ a b, Y a b * X a b = (if a = i then Q S i j b * X a b else 0) - (if a = j then Q S j i b * X a b else 0) := by
          intro a b
          rw [hY, Matrix.sub_apply, Bap, Bap, sub_mul, ite_mul, ite_mul, zero_mul]
        simp only [e, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_ite_eq']; simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_ite_eq']; simp
      have : ∑ c : PermittedPairs S, f c.1 = ∑ a, ∑ b, Y a b * X a b := by
        rw [sub]; linarith
      show ∑ c : PermittedPairs S, f c.1 = _
      rw [this, valY, Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.mul_apply]
      have s1 : ∑ b, Q S i j b * X i b = - ∑ k, Q S i j k * X k i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun b _ => by rw [Xa i b]; ring)
      have s2 : ∑ b, Q S j i b * X j b = - ∑ k, Q S j i k * X k j := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun b _ => by rw [Xa j b]; ring)
      rw [s1, s2]; ring
    have Zr : ∀ r : PermittedPairs S, (ZF S).mulVec (uvecF S X) r = (Q S r.1.2 * X - (Q S r.1.1 * X).transpose) r.1.1 r.1.2 := by
      intro r
      rw [← key r.1.1 r.1.2]
      rfl
    constructor
    · intro h
      funext r
      rw [Zr]
      exact (h r.1.1 r.1.2 r.2.1).symm
    · intro h i j hij
      by_cases hj : j ∈ S.J i
      · have := congrFun h ⟨(i,j), hij, hj⟩
        rw [Zr] at this
        exact this.symm
      · rw [(part1 i j hj).2.2.2.2.2]
        have hi : i ∉ S.J j := fun h => hj ((S.J_symm j i).1 h)
        rw [Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.mul_apply,
          Finset.sum_eq_zero (fun l _ => by rw [Qrow j i l hi, zero_mul]),
          Finset.sum_eq_zero (fun l _ => by rw [Qrow i j l hj, zero_mul]), sub_zero]
  · intro p
    let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b =>
      if h : a < b ∧ b ∈ S.J a then p ⟨(a,b), h⟩ else if h' : b < a ∧ a ∈ S.J b then -p ⟨(b,a), h'⟩ else 0
    have Xv : ∀ a b, X a b = if h : a < b ∧ b ∈ S.J a then p ⟨(a,b), h⟩ else if h' : b < a ∧ a ∈ S.J b then -p ⟨(b,a), h'⟩ else 0 := fun _ _ => rfl
    have Xanti : X.transpose = -X := by
      ext a b
      rw [Matrix.transpose_apply, Matrix.neg_apply, Xv, Xv]
      by_cases h1 : a < b ∧ b ∈ S.J a
      · have h2 : ¬ (b < a ∧ a ∈ S.J b) := fun h => lt_asymm h1.1 h.1
        rw [dif_neg h2, dif_pos h1, dif_pos h1]
      · by_cases h2 : b < a ∧ a ∈ S.J b
        · rw [dif_pos h2, dif_neg h1, dif_pos h2, neg_neg]
        · rw [dif_neg h2, dif_neg h1, dif_neg h1, dif_neg h2, neg_zero]
    have Xz : ∀ i k, k ∉ S.J i → X i k = 0 := by
      intro i k hk
      rw [Xv, dif_neg (fun h => hk h.2), dif_neg (fun h => hk ((S.J_symm k i).1 h.2))]
    have Xu : uvecF S X = p := by
      funext r
      show X r.1.1 r.1.2 = p r
      rw [Xv, dif_pos r.2]
    refine ⟨X, ⟨Xanti, Xz, Xu⟩, ?_⟩
    rintro Y ⟨hY, hYz, hYu⟩
    have Ya : ∀ a b, Y a b = -Y b a := fun a b => by
      have := congrFun (congrFun hY b) a; simpa [Matrix.transpose_apply] using this
    ext a b
    have val : ∀ a b : Fin n, (h : a < b ∧ b ∈ S.J a) → Y a b = p ⟨(a,b), h⟩ := fun a b h => congrFun hYu ⟨(a,b), h⟩
    rw [Xv]
    split_ifs with h1 h2
    · exact val a b h1
    · rw [Ya, val b a h2]
    · by_cases hb : b ∈ S.J a
      · have e : a = b := by
          rcases lt_trichotomy a b with h | h | h
          · exact absurd ⟨h, hb⟩ h1
          · exact h
          · exact absurd ⟨h, (S.J_symm a b).1 hb⟩ h2
        subst e
        have := Ya a a; linarith
      · exact hYz a b hb


end IncentiveFinNet

