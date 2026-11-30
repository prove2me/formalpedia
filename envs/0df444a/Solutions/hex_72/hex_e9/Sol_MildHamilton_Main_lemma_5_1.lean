-- Prove2me | solution 1 for MildHamilton.Main.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:20:20.148131+00:00
-- url     : https://prove2.me/submissions/965523fd-a5be-4f32-8e6f-5eca89b0fc64

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral

open MildHamilton.Main
open Classical

namespace MHx_LM

theorem numeric (α η s t m : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hη : 0 ≤ η) (hηα : η ≤ α / 10)
    (h : α * (s + m - t) ≤ (m - t) * (1 + η) - s * (1 - η)) : α * s ≤ m - s - t := by
  set k := m - s - t with hk
  have h1 : α * (2 * s + k) ≤ k * (1 + η) + 2 * η * s := by
    have : m - t = k + s := by rw [hk]; ring
    have h' : s + m - t = 2 * s + k := by rw [hk]; ring
    rw [h', this] at h; linarith
  have h2 : k * (1 + η - α) ≥ 2 * s * (α - η) := by nlinarith
  have h3 : 2 * s * (α - η) ≥ 2 * s * (9 / 10 * α) := by nlinarith
  have hk0 : 0 ≤ k := by
    by_contra hneg
    push Not at hneg
    have : k * (1 + η - α) < 0 := by
      apply mul_neg_of_neg_of_pos hneg; linarith
    nlinarith [mul_nonneg hs hα0.le]
  have h4 : k * (1 + η - α) ≤ k * (21 / 20) := by
    apply mul_le_mul_of_nonneg_left _ hk0; linarith
  nlinarith [mul_nonneg hs hα0.le]

theorem sum_split_univ {U : Type*} [Fintype U] (L R : Finset U) (hLR : Disjoint L R)
    (hcov : ∀ v, v ∈ L ∨ v ∈ R) (f : U → ℝ) : ∑ w, f w = ∑ w ∈ L, f w + ∑ w ∈ R, f w := by
  rw [← Finset.sum_union hLR]
  congr 1
  ext w; simp [hcov w]

theorem claim_aux {U : Type*} [Fintype U] [DecidableEq U] (G : SimpleGraph U) (L R : Finset U)
    (hLR : Disjoint L R) (hcov : ∀ v, v ∈ L ∨ v ∈ R)
    (hbip : ∀ v w, G.Adj v w → (v ∈ L ∧ w ∈ R) ∨ (v ∈ R ∧ w ∈ L))
    (m : ℕ) (hL : L.card = m) (hR : R.card = m) (p η D : ℝ)
    (hcut : ∀ S : Finset U, p * S.card * Sᶜ.card ≤
      ∑ v ∈ S, ∑ w ∈ Sᶜ, if G.Adj v w then (1 : ℝ) else 0)
    (hdeg : ∀ v, |(∑ w, if G.Adj v w then (1 : ℝ) else 0) - D| ≤ η * D)
    (hD : 0 < D) (hη : 0 ≤ η) (hα0 : 0 < p * m / D) (hα1 : p * m / D ≤ 1 / 2)
    (hηα : η ≤ p * m / D / 10)
    (A B : Finset U) (hA : A ⊆ L) (hB : B ⊆ R) (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hst : A.card ≤ B.card) :
    p * m / D * A.card ≤ (m : ℝ) - A.card - B.card := by
  set e : U → U → ℝ := fun v w => if G.Adj v w then 1 else 0 with he
  have e_nn : ∀ v w, 0 ≤ e v w := by intro v w; simp only [he]; split_ifs <;> norm_num
  have e_symm : ∀ v w, e v w = e w v := by intro v w; simp only [he, G.adj_comm]
  have e_LL : ∀ v w, v ∈ L → w ∈ L → e v w = 0 := by
    intro v w hv hw; simp only [he]; rw [if_neg]; intro h
    rcases hbip v w h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Finset.disjoint_left.mp hLR hw h2
    · exact Finset.disjoint_left.mp hLR hv h1
  have e_RR : ∀ v w, v ∈ R → w ∈ R → e v w = 0 := by
    intro v w hv hw; simp only [he]; rw [if_neg]; intro h
    rcases hbip v w h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Finset.disjoint_left.mp hLR h1 hv
    · exact Finset.disjoint_left.mp hLR h2 hw
  have e_AB : ∀ v w, v ∈ A → w ∈ B → e v w = 0 := by
    intro v w hv hw; simp only [he]; rw [if_neg]; exact hAB v hv w hw
  set deg : U → ℝ := fun v => ∑ w, e v w with hdg
  have hdeg' : ∀ v, (1 - η) * D ≤ deg v ∧ deg v ≤ (1 + η) * D := by
    intro v; have := abs_le.mp (hdeg v)
    constructor <;> [skip; skip] <;> simp only [hdg, he] <;> linarith [this.1, this.2]
  have degR : ∀ v ∈ R, deg v = ∑ w ∈ L, e v w := by
    intro v hv; simp only [hdg]; rw [sum_split_univ L R hLR hcov]
    rw [Finset.sum_eq_zero (s := R) (fun w hw => e_RR v w hv hw)]; ring
  have degL : ∀ v ∈ L, deg v = ∑ w ∈ R, e v w := by
    intro v hv; simp only [hdg]; rw [sum_split_univ L R hLR hcov]
    rw [Finset.sum_eq_zero (s := L) (fun w hw => e_LL v w hv hw)]; ring
  set Z : Finset U := A ∪ (R \ B) with hZ
  have hAR : Disjoint A (R \ B) := by
    rw [Finset.disjoint_left]; intro a ha ha'
    exact Finset.disjoint_left.mp hLR (hA ha) (Finset.mem_sdiff.mp ha').1
  -- upper bound on e(Z, Zᶜ)
  have hA0 : ∀ v ∈ A, ∑ w ∈ Zᶜ, e v w = 0 := by
    intro v hv; apply Finset.sum_eq_zero; intro w hw
    rcases hcov w with hwL | hwR
    · exact e_LL v w (hA hv) hwL
    · apply e_AB v w hv
      by_contra hwB
      exact (Finset.mem_compl.mp hw) (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwR, hwB⟩))
  have hRB : ∀ v ∈ R \ B, ∑ w ∈ Zᶜ, e v w ≤ deg v - ∑ w ∈ A, e v w := by
    intro v hv
    have hvR := (Finset.mem_sdiff.mp hv).1
    have s1 : ∑ w ∈ Zᶜ, e v w = ∑ w ∈ Zᶜ.filter (· ∈ L), e v w := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro w hw hw'
      have : w ∉ L := fun h => hw' (Finset.mem_filter.mpr ⟨hw, h⟩)
      rcases hcov w with h | h
      · exact absurd h this
      · exact e_RR v w hvR h
    have s2 : Zᶜ.filter (· ∈ L) ⊆ L \ A := by
      intro w hw
      rw [Finset.mem_filter, Finset.mem_compl] at hw
      exact Finset.mem_sdiff.mpr ⟨hw.2, fun h => hw.1 (Finset.mem_union_left _ h)⟩
    have s3 : ∑ w ∈ L \ A, e v w = ∑ w ∈ L, e v w - ∑ w ∈ A, e v w := by
      rw [← Finset.sum_sdiff hA]; ring
    rw [s1, degR v hvR, ← s3]
    exact Finset.sum_le_sum_of_subset_of_nonneg s2 (fun w _ _ => e_nn v w)
  have hswap : ∑ v ∈ R \ B, ∑ w ∈ A, e v w = ∑ w ∈ A, deg w := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w hw
    rw [degL w (hA hw)]
    have : ∑ v ∈ R \ B, e v w = ∑ v ∈ R \ B, e w v :=
      Finset.sum_congr rfl (fun v _ => e_symm v w)
    rw [this, ← Finset.sum_sdiff hB, Finset.sum_eq_zero (s := B) (fun v hv => e_AB w v hw hv)]
    ring
  have hup : ∑ v ∈ Z, ∑ w ∈ Zᶜ, e v w ≤ ∑ v ∈ R \ B, deg v - ∑ w ∈ A, deg w := by
    rw [Finset.sum_union hAR, Finset.sum_eq_zero hA0, zero_add, ← hswap, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hRB
  have hsumR : ∑ v ∈ R \ B, deg v ≤ (R \ B).card * ((1 + η) * D) := by
    have := Finset.sum_le_card_nsmul (R \ B) deg ((1 + η) * D) (fun v _ => (hdeg' v).2)
    simpa using this
  have hsumA : (A.card : ℝ) * ((1 - η) * D) ≤ ∑ w ∈ A, deg w := by
    have := Finset.card_nsmul_le_sum A deg ((1 - η) * D) (fun v _ => (hdeg' v).1)
    simpa using this
  -- cardinalities
  have cRB : ((R \ B).card : ℝ) = m - B.card := by
    have := Finset.card_sdiff_add_card_eq_card hB
    rw [hR] at this
    have : (R \ B).card = m - B.card := by omega
    rw [this, Nat.cast_sub (by omega)]
  have hBm : (B.card : ℝ) ≤ m := by
    have := Finset.card_le_card hB; rw [hR] at this; exact_mod_cast this
  have cZ : (Z.card : ℝ) = A.card + (m - B.card) := by
    rw [hZ, Finset.card_union_of_disjoint hAR]; push_cast; rw [cRB]
  have cU : Fintype.card U = m + m := by
    have : (L ∪ R) = Finset.univ := Finset.eq_univ_of_forall (fun w => Finset.mem_union.mpr (hcov w))
    rw [← Finset.card_univ, ← this, Finset.card_union_of_disjoint hLR, hL, hR]
  have cZc : (Zᶜ.card : ℝ) = m - A.card + B.card := by
    rw [Finset.card_compl, cU]
    have hZle : Z.card ≤ m + m := by rw [← cU]; exact Finset.card_le_univ Z
    rw [Nat.cast_sub hZle, cZ]; push_cast; ring
  have hcutZ := hcut Z
  -- numerics
  have hm : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hα0; simp at hα0
    · exact_mod_cast h0
  have hp : 0 < p := by
    have : 0 < p * m := by
      have := mul_pos hα0 hD
      rwa [div_mul_cancel₀ _ hD.ne'] at this
    exact pos_of_mul_pos_left this hm.le
  set α := p * m / D with hα
  have hpm : p * m = α * D := by rw [hα, div_mul_cancel₀ _ hD.ne']
  have hst' : (A.card : ℝ) ≤ B.card := by exact_mod_cast hst
  have hZnn : (0 : ℝ) ≤ A.card + (m - B.card) := by
    have := Nat.cast_nonneg (α := ℝ) A.card; linarith
  have key : α * D * (A.card + (m - B.card)) ≤
      (m - B.card) * ((1 + η) * D) - A.card * ((1 - η) * D) := by
    have e1 : p * Z.card * Zᶜ.card ≤ (m - B.card) * ((1 + η) * D) - A.card * ((1 - η) * D) := by
      have := le_trans hcutZ hup
      rw [← cRB]; linarith
    rw [cZ, cZc] at e1
    have e2 : p * (A.card + (m - B.card)) * m ≤ p * (A.card + (m - B.card)) * (m - A.card + B.card) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp.le hZnn); linarith
    have e3 : p * (A.card + (m - B.card)) * m = α * D * (A.card + (m - B.card)) := by
      rw [← hpm]; ring
    linarith
  have key2 : α * (A.card + m - B.card) ≤ (m - B.card) * (1 + η) - A.card * (1 - η) := by
    have : D * (α * (A.card + m - B.card)) ≤ D * ((m - B.card) * (1 + η) - A.card * (1 - η)) := by
      nlinarith
    exact le_of_mul_le_mul_left this hD
  exact numeric α η A.card B.card m (Nat.cast_nonneg _) hst' hα0 hα1 hη hηα key2

theorem nbr_sum {W : Type*} (G : SimpleGraph W) (v : W) (A : Finset W) :
    (nbrCount G v A : ℝ) = ∑ w ∈ A, if G.Adj v w then (1 : ℝ) else 0 := by
  unfold nbrCount
  rw [Finset.card_filter]; push_cast; rfl

theorem dcount {W : Type*} (G : SimpleGraph W) (A B : Finset W) :
    ∑ v ∈ A, (nbrCount G v B : ℝ) = ∑ w ∈ B, (nbrCount G w A : ℝ) := by
  simp only [nbr_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  apply Finset.sum_congr rfl; intro v _
  simp only [G.adj_comm]

theorem nbr_mono {W : Type*} (G : SimpleGraph W) (v : W) {A B : Finset W} (h : A ⊆ B) :
    (nbrCount G v A : ℝ) ≤ nbrCount G v B := by
  unfold nbrCount
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem nbr_sdiff {W : Type*} (G : SimpleGraph W) (v : W) (A B : Finset W)
    (h : ∀ w ∈ B, ¬ G.Adj v w) : (nbrCount G v A : ℝ) ≤ nbrCount G v (A \ B) := by
  unfold nbrCount
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro w hw
  rw [Finset.mem_filter] at hw ⊢
  exact ⟨Finset.mem_sdiff.mpr ⟨hw.1, fun hB => h w hB hw.2⟩, hw.2⟩

/-- One side of Hall's condition. -/
theorem hall_side {W : Type*} [Fintype W] (H : SimpleGraph W) (L₀ R₀ X Y : Finset W) (m : ℕ)
    (α D : ℝ) (hRY : Disjoint R₀ Y)
    (hL : L₀.card = m) (hR : R₀.card = m) (hXYcard : X.card = Y.card)
    (hD : 0 < D) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hX : ∀ x ∈ X, D / 2 ≤ (nbrCount H x R₀ : ℝ))
    (hY : ∀ y ∈ Y, D / 2 ≤ (nbrCount H y L₀ : ℝ))
    (hRdeg : ∀ v ∈ R₀, (nbrCount H v X : ℝ) ≤ α * D / 20)
    (hLdeg : ∀ v ∈ L₀, (nbrCount H v Y : ℝ) ≤ α * D / 20)
    (hclaim : ∀ S ⊆ L₀, ∀ T ⊆ R₀, (∀ a ∈ S, ∀ b ∈ T, ¬ H.Adj a b) →
      α * min (S.card : ℝ) T.card ≤ (m : ℝ) - S.card - T.card) :
    ∀ S ⊆ L₀ ∪ X, S.card ≤ ((R₀ ∪ Y).filter fun w => ∃ v ∈ S, H.Adj v w).card := by
  intro S hS
  by_contra hlt
  push Not at hlt
  set N := (R₀ ∪ Y).filter fun w => ∃ v ∈ S, H.Adj v w with hN
  set T := (R₀ ∪ Y) \ N with hT
  have hTS : ∀ w ∈ T, ∀ v ∈ S, ¬ H.Adj v w := by
    intro w hw v hv hadj
    rw [hT, Finset.mem_sdiff] at hw
    exact hw.2 (Finset.mem_filter.mpr ⟨hw.1, v, hv, hadj⟩)
  set SL := S.filter (· ∈ L₀) with hSL
  set SX := S.filter (· ∉ L₀) with hSX
  set TR := T.filter (· ∈ R₀) with hTR
  set TY := T.filter (· ∉ R₀) with hTY
  have cS : S.card = SL.card + SX.card := (Finset.card_filter_add_card_filter_not _).symm
  have cT : T.card = TR.card + TY.card := (Finset.card_filter_add_card_filter_not _).symm
  have cTN : T.card + N.card = m + Y.card := by
    rw [hT, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _),
      Finset.card_union_of_disjoint hRY, hR]
  have SXX : SX ⊆ X := by
    intro v hv; rw [hSX, Finset.mem_filter] at hv
    rcases Finset.mem_union.mp (hS hv.1) with h | h
    · exact absurd h hv.2
    · exact h
  have TYY : TY ⊆ Y := by
    intro v hv; rw [hTY, Finset.mem_filter] at hv
    have := (Finset.mem_sdiff.mp hv.1).1
    rcases Finset.mem_union.mp this with h | h
    · exact absurd h hv.2
    · exact h
  have SLL : SL ⊆ L₀ := fun v hv => (Finset.mem_filter.mp hv).2
  have TRR : TR ⊆ R₀ := fun v hv => (Finset.mem_filter.mp hv).2
  have cSX : SX.card ≤ X.card := Finset.card_le_card SXX
  have cTY : TY.card ≤ Y.card := Finset.card_le_card TYY
  have cSL : SL.card ≤ m := hL ▸ Finset.card_le_card SLL
  have cTR : TR.card ≤ m := hR ▸ Finset.card_le_card TRR
  -- x-bound
  have hx : (SX.card : ℝ) * (D / 2) ≤ (m - TR.card) * (α * D / 20) := by
    have h1 : (SX.card : ℝ) * (D / 2) ≤ ∑ v ∈ SX, (nbrCount H v (R₀ \ TR) : ℝ) := by
      have := Finset.card_nsmul_le_sum SX (fun v => (nbrCount H v (R₀ \ TR) : ℝ)) (D / 2) (by
        intro v hv
        refine le_trans (hX v (SXX hv)) (nbr_sdiff H v R₀ TR ?_)
        intro w hw
        exact hTS w (Finset.mem_filter.mp hw).1 v (Finset.mem_filter.mp hv).1)
      simpa using this
    have h2 : ∑ v ∈ SX, (nbrCount H v (R₀ \ TR) : ℝ) ≤ (R₀ \ TR).card * (α * D / 20) := by
      rw [dcount]
      have := Finset.sum_le_card_nsmul (R₀ \ TR) (fun w => (nbrCount H w SX : ℝ)) (α * D / 20) (by
        intro w hw
        exact le_trans (nbr_mono H w SXX) (hRdeg w (Finset.mem_sdiff.mp hw).1))
      simpa using this
    have h3 : ((R₀ \ TR).card : ℝ) = m - TR.card := by
      have := Finset.card_sdiff_add_card_eq_card TRR
      rw [hR] at this
      have : (R₀ \ TR).card = m - TR.card := by omega
      rw [this, Nat.cast_sub cTR]
    rw [h3] at h2
    linarith
  have hy : (TY.card : ℝ) * (D / 2) ≤ (m - SL.card) * (α * D / 20) := by
    have h1 : (TY.card : ℝ) * (D / 2) ≤ ∑ v ∈ TY, (nbrCount H v (L₀ \ SL) : ℝ) := by
      have := Finset.card_nsmul_le_sum TY (fun v => (nbrCount H v (L₀ \ SL) : ℝ)) (D / 2) (by
        intro v hv
        refine le_trans (hY v (TYY hv)) (nbr_sdiff H v L₀ SL ?_)
        intro w hw hadj
        exact hTS v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1 hadj.symm)
      simpa using this
    have h2 : ∑ v ∈ TY, (nbrCount H v (L₀ \ SL) : ℝ) ≤ (L₀ \ SL).card * (α * D / 20) := by
      rw [dcount]
      have := Finset.sum_le_card_nsmul (L₀ \ SL) (fun w => (nbrCount H w TY : ℝ)) (α * D / 20) (by
        intro w hw
        exact le_trans (nbr_mono H w TYY) (hLdeg w (Finset.mem_sdiff.mp hw).1))
      simpa using this
    have h3 : ((L₀ \ SL).card : ℝ) = m - SL.card := by
      have := Finset.card_sdiff_add_card_eq_card SLL
      rw [hL] at this
      have : (L₀ \ SL).card = m - SL.card := by omega
      rw [this, Nat.cast_sub cSL]
    rw [h3] at h2
    linarith
  have hc := hclaim SL SLL TR TRR (fun a ha b hb => hTS b (Finset.mem_filter.mp hb).1 a
    (Finset.mem_filter.mp ha).1)
  -- counting: |S| + |T| > m + |X|
  have hbig : m + X.card + 1 ≤ SL.card + SX.card + TR.card + TY.card := by omega
  have r1 : (m : ℝ) + X.card + 1 ≤ SL.card + SX.card + TR.card + TY.card := by exact_mod_cast hbig
  have rX : (SX.card : ℝ) ≤ X.card := by exact_mod_cast cSX
  have rY : (TY.card : ℝ) ≤ X.card := by rw [hXYcard]; exact_mod_cast cTY
  set h := (m : ℝ) - SL.card - TR.card with hh
  have hx' : (SX.card : ℝ) ≤ α / 10 * (h + SL.card) := by
    have : (SX.card : ℝ) * (D / 2) ≤ (α / 10 * (h + SL.card)) * (D / 2) := by
      rw [hh]; nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  have hy' : (TY.card : ℝ) ≤ α / 10 * (h + TR.card) := by
    have : (TY.card : ℝ) * (D / 2) ≤ (α / 10 * (h + TR.card)) * (D / 2) := by
      rw [hh]; nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  have xh : h + 1 ≤ SX.card := by rw [hh]; linarith
  have yh : h + 1 ≤ TY.card := by rw [hh]; linarith
  have sl0 : (0 : ℝ) ≤ SL.card := Nat.cast_nonneg _
  have tr0 : (0 : ℝ) ≤ TR.card := Nat.cast_nonneg _
  rcases le_total (SL.card : ℝ) TR.card with hle | hle
  · rw [min_eq_left hle] at hc
    have h0 : 0 ≤ h := le_trans (mul_nonneg hα0.le sl0) hc
    nlinarith
  · rw [min_eq_right hle] at hc
    have h0 : 0 ≤ h := le_trans (mul_nonneg hα0.le tr0) hc
    nlinarith

/-- Global Hall condition from the two one-sided conditions. -/
theorem global_hall {W : Type*} [Fintype W] (H : SimpleGraph W) (P Q : Finset W)
    (hPQ : Disjoint P Q) (hcov : ∀ v, v ∈ P ∨ v ∈ Q)
    (hbip : ∀ v w, H.Adj v w → (v ∈ P ∧ w ∈ Q) ∨ (v ∈ Q ∧ w ∈ P))
    (h1 : ∀ S ⊆ P, S.card ≤ (Q.filter fun w => ∃ v ∈ S, H.Adj v w).card)
    (h2 : ∀ S ⊆ Q, S.card ≤ (P.filter fun w => ∃ v ∈ S, H.Adj v w).card) :
    ∀ s : Set W, s.ncard ≤ (⋃ x ∈ s, H.neighborSet x).ncard := by
  intro s
  set F := s.toFinset with hF
  set F1 := F.filter (· ∈ P)
  set F2 := F.filter (· ∉ P)
  have hF2 : F2 ⊆ Q := by
    intro v hv
    rcases hcov v with h | h
    · exact absurd h (Finset.mem_filter.mp hv).2
    · exact h
  set N1 := Q.filter fun w => ∃ v ∈ F1, H.Adj v w
  set N2 := P.filter fun w => ∃ v ∈ F2, H.Adj v w
  have hdis : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact Finset.disjoint_left.mp hPQ (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h1).1
  have hsub : (↑(N1 ∪ N2) : Set W) ⊆ ⋃ x ∈ s, H.neighborSet x := by
    intro w hw
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hw
    simp only [Set.mem_iUnion, SimpleGraph.mem_neighborSet]
    rcases hw with hw | hw
    · obtain ⟨v, hv, hadj⟩ := (Finset.mem_filter.mp hw).2
      exact ⟨v, by simpa [hF] using (Finset.mem_filter.mp hv).1, hadj⟩
    · obtain ⟨v, hv, hadj⟩ := (Finset.mem_filter.mp hw).2
      exact ⟨v, by simpa [hF] using (Finset.mem_filter.mp hv).1, hadj⟩
  have e1 : s.ncard = F.card := by rw [hF, Set.ncard_eq_toFinset_card']
  have e2 : (N1 ∪ N2).card ≤ (⋃ x ∈ s, H.neighborSet x).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have e3 : F.card = F1.card + F2.card := (Finset.card_filter_add_card_filter_not _).symm
  have e4 : F1.card ≤ N1.card := h1 F1 (fun v hv => (Finset.mem_filter.mp hv).2)
  have e5 : F2.card ≤ N2.card := h2 F2 hF2
  rw [Finset.card_union_of_disjoint hdis] at e2
  omega

end MHx_LM

namespace MHx_LM

theorem card_sub {W : Type*} (S Q : Finset W) (h : S ⊆ Q) :
    (S.subtype (· ∈ Q)).card = S.card := by
  rw [Finset.card_subtype, Finset.filter_true_of_mem h]

theorem interedges_sum {U : Type*} (G : SimpleGraph U) [DecidableRel G.Adj] (S T : Finset U) :
    ((G.interedges S T).card : ℝ) = ∑ v ∈ S, ∑ w ∈ T, if G.Adj v w then (1 : ℝ) else 0 := by
  rw [SimpleGraph.interedges_def, Finset.card_filter, Finset.sum_product]; push_cast; rfl

theorem degree_sum {U : Type*} [Fintype U] (G : SimpleGraph U) (v : U) :
    (G.degree v : ℝ) = ∑ w, if G.Adj v w then (1 : ℝ) else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  push_cast; rfl

end MHx_LM

open MHx_LM in
theorem solution {W : Type*} [Fintype W] (L₀ R₀ X Y : Finset W) (m : ℕ) (p η D : ℝ)
    (hLR : Disjoint L₀ R₀) (hLX : Disjoint L₀ X) (hLY : Disjoint L₀ Y) (hRX : Disjoint R₀ X)
    (hRY : Disjoint R₀ Y) (hXY : Disjoint X Y) (hcover : L₀ ∪ R₀ ∪ X ∪ Y = Finset.univ)
    (hL : L₀.card = m) (hR : R₀.card = m) (hXYcard : X.card = Y.card)
    (H₀ : SimpleGraph {v // v ∈ L₀ ∪ R₀}) (H : SimpleGraph W)
    (hH₀bip : H₀.IsBipartiteWith {v | (v : W) ∈ L₀} {v | (v : W) ∈ R₀})
    (hHbip : H.IsBipartiteWith (↑(L₀ ∪ X) : Set W) (↑(R₀ ∪ Y) : Set W))
    (hsub : ∀ u v, H₀.Adj u v → H.Adj (u : W) (v : W))
    (hcut : IsCutDense H₀ p) (hD : 0 < D) (hη : 0 ≤ η)
    (hdeg : ∀ v, |(H₀.degree v : ℝ) - D| ≤ η * D)
    (hα0 : 0 < p * m / D) (hα1 : p * m / D ≤ 1 / 2) (hηα : η ≤ p * m / D / 10)
    (hX : ∀ x ∈ X, D / 2 ≤ (nbrCount H x R₀ : ℝ))
    (hY : ∀ y ∈ Y, D / 2 ≤ (nbrCount H y L₀ : ℝ))
    (hRdeg : ∀ v ∈ R₀, (nbrCount H v X : ℝ) ≤ p * m / D * D / 20)
    (hLdeg : ∀ v ∈ L₀, (nbrCount H v Y : ℝ) ≤ p * m / D * D / 20) :
    ∃ M : H.Subgraph, M.IsPerfectMatching := by
  letI instU : DecidableEq {v // v ∈ L₀ ∪ R₀} := fun a b => Classical.propDecidable (a = b)
  let Lu : Finset {v // v ∈ L₀ ∪ R₀} := L₀.subtype (· ∈ L₀ ∪ R₀)
  let Ru : Finset {v // v ∈ L₀ ∪ R₀} := R₀.subtype (· ∈ L₀ ∪ R₀)
  have cLu : Lu.card = m := by
    rw [card_sub _ _ Finset.subset_union_left, hL]
  have cRu : Ru.card = m := by
    rw [card_sub _ _ Finset.subset_union_right, hR]
  have hLRu : Disjoint Lu Ru := by
    rw [Finset.disjoint_left]; intro a ha hb
    rw [Finset.mem_subtype] at ha hb
    exact Finset.disjoint_left.mp hLR ha hb
  have hcovu : ∀ v, v ∈ Lu ∨ v ∈ Ru := by
    intro v; simp only [Lu, Ru, Finset.mem_subtype]; exact Finset.mem_union.mp v.2
  have hbipu : ∀ v w, H₀.Adj v w → (v ∈ Lu ∧ w ∈ Ru) ∨ (v ∈ Ru ∧ w ∈ Lu) := by
    intro v w h
    have := hH₀bip.mem_of_adj h
    simp only [Lu, Ru, Finset.mem_subtype]
    simpa using this
  have hcutu : ∀ S : Finset {v // v ∈ L₀ ∪ R₀}, p * S.card * Sᶜ.card ≤
      ∑ v ∈ S, ∑ w ∈ Sᶜ, if H₀.Adj v w then (1 : ℝ) else 0 := by
    intro S
    have := hcut S
    rw [interedges_sum] at this
    exact this
  have hdegu : ∀ v, |(∑ w, if H₀.Adj v w then (1 : ℝ) else 0) - D| ≤ η * D := by
    intro v
    rw [← degree_sum]
    convert hdeg v
  set α := p * m / D with hα
  have hclaimW : ∀ S ⊆ L₀, ∀ T ⊆ R₀, (∀ a ∈ S, ∀ b ∈ T, ¬ H.Adj a b) →
      α * min (S.card : ℝ) T.card ≤ (m : ℝ) - S.card - T.card := by
    intro S hS T hT hno
    let A := S.subtype (· ∈ L₀ ∪ R₀)
    let B := T.subtype (· ∈ L₀ ∪ R₀)
    have cA : A.card = S.card := card_sub _ _ (hS.trans Finset.subset_union_left)
    have cB : B.card = T.card := card_sub _ _ (hT.trans Finset.subset_union_right)
    have hA : A ⊆ Lu := by
      intro a ha; simp only [A, Lu, Finset.mem_subtype] at ha ⊢; exact hS ha
    have hB : B ⊆ Ru := by
      intro a ha; simp only [B, Ru, Finset.mem_subtype] at ha ⊢; exact hT ha
    have hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ H₀.Adj a b := by
      intro a ha b hb h
      exact hno a (Finset.mem_subtype.mp ha) b (Finset.mem_subtype.mp hb) (hsub a b h)
    rcases le_total S.card T.card with hle | hle
    · have := claim_aux H₀ Lu Ru hLRu hcovu hbipu m cLu cRu p η D hcutu hdegu hD hη hα0 hα1 hηα
        A B hA hB hAB (by rw [cA, cB]; exact hle)
      rw [cA, cB] at this
      rw [min_eq_left (by exact_mod_cast hle)]
      exact this
    · have := claim_aux H₀ Ru Lu hLRu.symm (fun v => (hcovu v).symm)
        (fun v w h => (hbipu v w h).symm) m cRu cLu p η D hcutu hdegu hD hη hα0 hα1 hηα
        B A hB hA (fun b hb a ha h => hAB a ha b hb h.symm) (by rw [cA, cB]; exact hle)
      rw [cA, cB] at this
      rw [min_eq_right (by exact_mod_cast hle)]
      linarith
  have hclaimW' : ∀ S ⊆ R₀, ∀ T ⊆ L₀, (∀ a ∈ S, ∀ b ∈ T, ¬ H.Adj a b) →
      α * min (S.card : ℝ) T.card ≤ (m : ℝ) - S.card - T.card := by
    intro S hS T hT hno
    have := hclaimW T hT S hS (fun a ha b hb h => hno b hb a ha h.symm)
    rw [min_comm]; linarith
  have h1 := hall_side H L₀ R₀ X Y m α D hRY hL hR hXYcard hD hα0 hα1 hX hY hRdeg hLdeg hclaimW
  have h2 := hall_side H R₀ L₀ Y X m α D hLX hR hL hXYcard.symm hD hα0 hα1 hY hX hLdeg hRdeg
    hclaimW'
  have hPQ : Disjoint (L₀ ∪ X) (R₀ ∪ Y) := by
    have := hHbip.disjoint
    exact Finset.disjoint_coe.mp this
  have hcov : ∀ v, v ∈ L₀ ∪ X ∨ v ∈ R₀ ∪ Y := by
    intro v
    have : v ∈ L₀ ∪ R₀ ∪ X ∪ Y := by rw [hcover]; exact Finset.mem_univ v
    simp only [Finset.mem_union] at this ⊢
    tauto
  have hbip : ∀ v w, H.Adj v w → (v ∈ L₀ ∪ X ∧ w ∈ R₀ ∪ Y) ∨ (v ∈ R₀ ∪ Y ∧ w ∈ L₀ ∪ X) := by
    intro v w h
    have := hHbip.mem_of_adj h
    simpa only [Finset.mem_coe] using this
  exact SimpleGraph.exists_isPerfectMatching_of_forall_ncard_le hHbip
    (global_hall H (L₀ ∪ X) (R₀ ∪ Y) hPQ hcov hbip h1 h2)
