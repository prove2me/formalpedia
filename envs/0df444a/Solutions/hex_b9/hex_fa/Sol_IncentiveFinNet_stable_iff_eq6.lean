-- Prove2me | solution 1 for IncentiveFinNet.stable_iff_eq6
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T00:44:59.637789+00:00
-- url     : https://prove2.me/submissions/60253f89-f40f-4134-a449-56e00ce925bd

import Definitions.hex_8b.hex_e0.Def_IncentiveFinNet_NetworkSetting
import Definitions.hex_b0.hex_45.Def_IncentiveFinNet_Q
import Definitions.hex_32.hex_39.Def_IncentiveFinNet_Stable
import Definitions.hex_dc.hex_0e.Def_IncentiveFinNet_ZF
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

/-- **A.1, (5)–(6)**, Jalan, Chakrabarti, Sarkar, arXiv:2212.06808v3, p.33: "The tuple `(W, P)` is
stable if `W = Wᵀ`. So, for all `i < j`, we require `W_ij = W_ji` (5) `⇔ … ⇔
e_iᵀ(A − Aᵀ)e_j = e_iᵀ(Q_j P − (Q_i P)ᵀ)e_j` (6)."

Stated as the characterization the proof establishes: `(W, P)` is stable iff `P` is
skew-symmetric and vanishes on prohibited pairs, `W` is the best-response matrix
`W_ij = e_iᵀ Q_j (M − P) e_j`, and (6) holds for all `i < j`. -/
theorem _root_.solution {n : ℕ} (S : NetworkSetting n) (W P : Matrix (Fin n) (Fin n) ℝ) : Stable S W P ↔ (Pᵀ = -P ∧ (∀ i k, k ∉ S.J i → P i k = 0) ∧ W = bestResponse S P ∧ ∀ i j : Fin n, i < j → (matA S - (matA S)ᵀ) i j = (Q S j * P - (Q S i * P)ᵀ) i j)  := by
  have br := fun i => aux_main S P i
  have xfer : ∀ i j : Fin n, i < j → ((matA S - Matrix.transpose (matA S)) i j = (Q S j * P - Matrix.transpose (Q S i * P)) i j ↔ bestResponse S P i j = bestResponse S P j i) := by
    intro i j _
    have A : ∀ a b, matA S a b = (Q S b * S.M) a b := by
      intro a b
      simp only [IncentiveFinNet.matA, Matrix.of_apply, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]
    have B : ∀ a b, bestResponse S P a b = (Q S b * S.M) a b - (Q S b * P) a b := by
      intro a b
      simp only [IncentiveFinNet.bestResponse, Matrix.of_apply, Matrix.mul_sub, Matrix.sub_apply]
    simp only [Matrix.sub_apply, Matrix.transpose_apply]
    rw [A, A, B, B]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨⟨hW, hP, hz⟩, hmax⟩
    have hWs : ∀ a b, W a b = W b a := fun a b => by
      have := congrFun (congrFun hW b) a; simpa [Matrix.transpose_apply] using this
    have hWB : W = bestResponse S P := by
      ext k i
      set w : Fin n → ℝ := fun k => bestResponse S P k i with hw
      have wsupp : ∀ k, k ∉ S.J i → w k = 0 := fun k hk => (br i).1 k hk
      set W' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => if b = i then w a else if a = i then w b else W a b with hW'
      have col : (fun k => W' k i) = w := by funext k; simp [hW']
      have feas : IncentiveFinNet.Feasible S W' P := by
        refine ⟨?_, hP, fun a b hab => ⟨?_, (hz a b hab).2⟩⟩
        · ext a b
          simp only [Matrix.transpose_apply, hW', Matrix.of_apply]
          by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb, hWs b a]
        · simp only [hW', Matrix.of_apply]
          by_cases hb : b = i
          · rw [if_pos hb]; subst hb
            exact wsupp a (fun h => hab ((S.J_symm a b).2 h))
          · rw [if_neg hb]
            by_cases ha : a = i
            · rw [if_pos ha]; subst ha; exact wsupp b hab
            · rw [if_neg ha]; exact (hz a b hab).1
      have h1 := hmax i W' feas
      have Wsupp : ∀ k, k ∉ S.J i → W k i = 0 := fun k hk => by rw [hWs]; exact (hz i k hk).1
      have h2 := (br i).2 W Wsupp
      have eqU : S.utility i W' P = S.utility i (bestResponse S P) P := by
        unfold IncentiveFinNet.NetworkSetting.utility
        have c : ∀ k, W' k i = bestResponse S P k i := fun k => congrFun col k
        simp only [c]
      exact h2.2 (le_antisymm h2.1 (eqU ▸ h1)) k
    refine ⟨hP, fun i k hk => (hz i k hk).2, hWB, fun i j hij => (xfer i j hij).2 ?_⟩
    rw [← hWB]; exact hWs i j
  · rintro ⟨hP, hz, hWB, heq⟩
    have sym : ∀ a b, bestResponse S P a b = bestResponse S P b a := by
      intro a b
      rcases lt_trichotomy a b with h | h | h
      · exact (xfer a b h).1 (heq a b h)
      · rw [h]
      · exact ((xfer b a h).1 (heq b a h)).symm
    subst hWB
    refine ⟨⟨?_, hP, fun i k hk => ⟨?_, hz i k hk⟩⟩, fun i W' hf => ?_⟩
    · ext a b; rw [Matrix.transpose_apply]; exact sym b a
    · rw [sym]; exact (br i).1 k hk
    · refine ((br i).2 W' (fun k hk => ?_)).1
      have hs : W' k i = W' i k := by
        have := congrFun (congrFun hf.1 i) k; simpa [Matrix.transpose_apply] using this
      rw [hs]; exact (hf.2.2 i k hk).1


end IncentiveFinNet

