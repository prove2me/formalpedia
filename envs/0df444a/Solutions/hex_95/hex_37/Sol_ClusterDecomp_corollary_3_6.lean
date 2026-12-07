-- Prove2me | solution 1 for ClusterDecomp.corollary_3_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:35:18.222716+00:00
-- url     : https://prove2.me/submissions/28ea7345-821d-4ea2-8fad-72489eb9c79f

import Mathlib
import Definitions.hex_6c.hex_e2.Def_ClusterDecomp_Alg1Run

open Finset
open scoped ENNReal

namespace ClusterDecomp

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma l33_sum_backbone (A : Finset V) (S : Finset (↥A ⊕ Bool)) (F : V → ℝ) :
    ∑ v ∈ backboneOf A S, F v = ∑ a : ↥A, if Sum.inl a ∈ S then 0 else F a := by
  unfold backboneOf
  rw [Finset.sum_map, Finset.sum_filter, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp_all

lemma l33_sum_compl_backbone (A : Finset V) (S : Finset (↥A ⊕ Bool)) (F : V → ℝ) :
    ∑ v ∈ (backboneOf A S)ᶜ, F v =
      ∑ v ∈ Aᶜ, F v + ∑ a : ↥A, if Sum.inl a ∈ S then F a else 0 := by
  have hA : ∑ v ∈ A, F v = ∑ a : ↥A, F a := by
    rw [← Finset.sum_coe_sort]
  have hB : ∑ v ∈ backboneOf A S, F v + ∑ v ∈ (backboneOf A S)ᶜ, F v = ∑ v, F v :=
    Finset.sum_add_sum_compl _ _
  have hA' : ∑ v ∈ A, F v + ∑ v ∈ Aᶜ, F v = ∑ v, F v := Finset.sum_add_sum_compl _ _
  have hsplit : ∑ a : ↥A, F a =
      (∑ a : ↥A, if Sum.inl a ∈ S then 0 else F a) + ∑ a : ↥A, if Sum.inl a ∈ S then F a else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [l33_sum_backbone] at hB
  linarith

omit [Fintype V] in
lemma l33_sum_sub (A U : Finset V) (hUA : U ⊆ A) (F : V → ℝ) :
    ∑ v ∈ U, F v = ∑ a : ↥A, if (a : V) ∈ U then F a else 0 := by
  have h : ∑ v ∈ U, F v = ∑ v ∈ A, if v ∈ U then F v else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hUA]
  rw [h, ← Finset.sum_coe_sort A]

theorem cl35_lemma_3_3 {V : Type*} [Fintype V] [DecidableEq V] (G : WGraph V) (hG : G.PosDeg) (A : Finset V)
    (ε p : ℝ) (hε : 0 < ε) (hp : 0 < p) (B : Finset V) (hB : Alg1Run G A ε p B)
    (U : Finset V) (hU : U ⊆ B) :
    G.cut U Bᶜ ≤ (1 + ε / 16) * (G.cut U (B \ U) + (1 + ε / 10) * p * G.vol U) := by
  classical
  obtain ⟨S, ⟨hs, ht, f, hskew, hfeas, hcons, hfair⟩, rfl⟩ := hB
  set α := 1 + ε / 16 with hα_def
  set β := (1 + ε / 10) * p with hβ_def
  have hα : 0 < α := by positivity
  set c := HAcap G A β with hc
  have hBA : backboneOf A S ⊆ A := by
    intro v hv
    unfold backboneOf at hv
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype] at hv
    obtain ⟨a, _, rfl⟩ := hv
    exact a.2
  have hUA : U ⊆ A := hU.trans hBA
  have hUS : ∀ a : ↥A, (a : V) ∈ U → Sum.inl a ∉ S := by
    intro a ha hS
    have := hU ha
    unfold backboneOf at this
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype] at this
    obtain ⟨b, hb, hba⟩ := this
    have : b = a := Subtype.ext hba
    subst this
    exact hb.2 hS
  let P : ↥A ⊕ Bool → Prop := Sum.elim (fun a => (a : V) ∈ U) (fun _ => False)
  -- Conservation: the net flow out of `P` is zero.
  have h1 : ∑ x, (if P x then ∑ v, f x v else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · rcases x with a | b
      · exact hcons _ (by simp) (by simp)
      · exact hx.elim
    · rfl
  have h2 : ∑ x, ∑ v, (if P x ∧ P v then f x v else 0) = 0 := by
    have e : ∑ x, ∑ v, (if P x ∧ P v then f x v else 0) =
        -∑ x, ∑ v, (if P x ∧ P v then f x v else 0) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hskew v x]
      by_cases hx : P x <;> by_cases hv : P v <;> simp [hx, hv]
    linarith
  have h3 : ∑ x, ∑ v, (if P x ∧ ¬ P v then f x v else 0) = 0 := by
    have e : ∑ x, (if P x then ∑ v, f x v else 0) =
        ∑ x, ∑ v, (if P x ∧ P v then f x v else 0) +
          ∑ x, ∑ v, (if P x ∧ ¬ P v then f x v else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      split_ifs with hx
      · refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : P v <;> simp [hx, hv]
      · simp [hx]
    linarith
  -- Fairness and feasibility bound each crossing term.
  let g : ↥A ⊕ Bool → ↥A ⊕ Bool → ℝ := fun x v => if v ∈ S then -(c v x / α) else c x v
  have h4 : ∑ x, ∑ v, (if P x ∧ ¬ P v then f x v else 0) ≤
      ∑ x, ∑ v, (if P x ∧ ¬ P v then g x v else 0) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs with hxv
    · have hxS : x ∉ S := by
        rcases x with a | b
        · exact hUS a hxv.1
        · exact hxv.1.elim
      simp only [g]
      split_ifs with hvS
      · have := hfair v hvS x hxS
        rw [hskew x v]
        linarith
      · exact (le_abs_self _).trans (hfeas x v)
    · exact le_rfl
  -- Evaluate the bound.
  have h5 : ∑ x, ∑ v, (if P x ∧ ¬ P v then g x v else 0) =
      ∑ a : ↥A, if (a : V) ∈ U then
        (-(G.cut {(a : V)} Aᶜ / α) + β * G.deg a +
          ∑ b : ↥A, if (b : V) ∈ U then 0 else
            (if Sum.inl b ∈ S then -(G.w b a / α) else G.w a b)) else 0 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool]
    simp [P, g, c, HAcap, hs, ht]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (a : V) ∈ U
    · simp only [ha, if_true, true_and]
      have hT : ∀ b : ↥A, (if (b : V) ∉ U then
          (if Sum.inl b ∈ S then -(G.w b a / α) else G.w a b) else 0) =
          if (b : V) ∈ U then 0 else
            (if Sum.inl b ∈ S then -(G.w b a / α) else G.w a b) := by
        intro b; by_cases hb : (b : V) ∈ U <;> simp [hb]
      simp only [hT]
      ring
    · simp [ha]
  have hsing : ∀ x : V, G.cut {x} Aᶜ = ∑ v ∈ Aᶜ, G.w x v := by
    intro x
    unfold WGraph.cut cutCap
    rw [Finset.sum_singleton]
  have hcut1 : G.cut U (backboneOf A S)ᶜ = ∑ a : ↥A, if (a : V) ∈ U then
      (∑ v ∈ Aᶜ, G.w a v + ∑ b : ↥A, if Sum.inl b ∈ S then G.w a b else 0) else 0 := by
    unfold WGraph.cut cutCap
    rw [l33_sum_sub A U hUA]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [l33_sum_compl_backbone]
  have hcut2 : G.cut U (backboneOf A S \ U) = ∑ a : ↥A, if (a : V) ∈ U then
      (∑ b : ↥A, if Sum.inl b ∈ S then 0 else if (b : V) ∈ U then 0 else G.w a b) else 0 := by
    unfold WGraph.cut cutCap
    rw [l33_sum_sub A U hUA]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [Finset.sdiff_eq_filter, Finset.sum_filter, l33_sum_backbone]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : (b : V) ∈ U <;> simp [hb]
    · rfl
  have hvol : G.vol U = ∑ a : ↥A, if (a : V) ∈ U then G.deg a else 0 := by
    unfold WGraph.vol
    rw [l33_sum_sub A U hUA]
  have key : ∑ a : ↥A, (if (a : V) ∈ U then
        (-(G.cut {(a : V)} Aᶜ / α) + β * G.deg a +
          ∑ b : ↥A, if (b : V) ∈ U then 0 else
            (if Sum.inl b ∈ S then -(G.w b a / α) else G.w a b)) else 0) =
      -(G.cut U (backboneOf A S)ᶜ / α) + G.cut U (backboneOf A S \ U) + β * G.vol U := by
    rw [hcut1, hcut2, hvol, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (a : V) ∈ U
    · simp only [ha, if_true, hsing]
      have hb : ∀ b : ↥A, (if (b : V) ∈ U then 0 else
            (if Sum.inl b ∈ S then -(G.w b a / α) else G.w a b)) =
          -((if Sum.inl b ∈ S then G.w a b else 0) / α) +
            (if Sum.inl b ∈ S then 0 else if (b : V) ∈ U then 0 else G.w a b) := by
        intro b
        by_cases hbU : (b : V) ∈ U
        · simp [hbU, hUS b hbU]
        · by_cases hbS : Sum.inl b ∈ S
          · simp [hbU, hbS, G.symm b a]
          · simp [hbU, hbS]
      simp only [hb, Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_div]
      simp only [Finset.sum_neg_distrib, div_eq_mul_inv]
      rw [← Finset.sum_mul]
      ring
    · simp [ha]
  have hfinal : 0 ≤ -(G.cut U (backboneOf A S)ᶜ / α) + G.cut U (backboneOf A S \ U) +
      β * G.vol U := by
    have h := h4
    rw [h3, h5, key] at h
    exact h
  have : G.cut U (backboneOf A S)ᶜ / α ≤ G.cut U (backboneOf A S \ U) + β * G.vol U := by
    linarith
  rw [div_le_iff₀ hα] at this
  linarith

lemma cl35_cut_split (G : WGraph V) {X B : Finset V} (hX : X ⊆ B) :
    G.cut X Xᶜ = G.cut X (B \ X) + G.cut X Bᶜ := by
  have h : Xᶜ = (B \ X) ∪ Bᶜ := by
    ext v; simp only [mem_compl, mem_union, mem_sdiff]
    constructor
    · intro hv; by_cases hb : v ∈ B <;> simp_all
    · rintro (⟨_, h⟩ | h)
      · exact h
      · exact fun hv => h (hX hv)
  have hd : Disjoint (B \ X) Bᶜ := Finset.disjoint_left.mpr fun v hv hc =>
    (mem_compl.mp hc) (mem_sdiff.mp hv).1
  unfold WGraph.cut cutCap
  rw [h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_union hd

lemma cl35_cut_comm (G : WGraph V) (X Y : Finset V) : G.cut X Y = G.cut Y X := by
  unfold WGraph.cut cutCap
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => G.symm _ _

lemma cl35_backbone_sub {G : WGraph V} {A B : Finset V} {ε p : ℝ} (hB : Alg1Run G A ε p B) :
    B ⊆ A := by
  obtain ⟨S, _, rfl⟩ := hB
  intro v hv
  unfold backboneOf at hv
  simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype] at hv
  obtain ⟨a, _, rfl⟩ := hv
  exact a.2

theorem cl35_claim_3_5 {V : Type*} [Fintype V] [DecidableEq V] (G : WGraph V) {k : ℕ} {A : Fin k → Finset V}
    {ε p : ℝ} (hF : Family G k A ε p) (i : Fin k) {B : Finset V} (hB : Alg1Run G (A i) ε p B)
    {U : Finset V} (hU : U ⊆ B) (hU0 : 0 < G.vol U) (hUB : G.vol U < G.vol B)
    (r : ℝ) (hr : ENNReal.ofReal r ≤ G.rho (k + 1)) (hr' : (1 + ε) * p ≤ r)
    (σ : ℝ) (hσ : σ = (r - (1 + ε / 16) * ((1 + ε / 10) * p)) / (1 + (1 + ε / 16))) :
    σ * min (G.vol U) (G.vol (B \ U)) ≤ G.cut U (B \ U) ∧ 2 / 5 * ε * p ≤ σ := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hp := hF.p_pos
  have hσ2 : 2 / 5 * ε * p ≤ σ := by
    rw [hσ, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hε hp, mul_pos (mul_pos hε hε) hp, mul_nonneg (sub_nonneg.mpr hε1) (mul_pos hε hp).le]
  refine ⟨?_, hσ2⟩
  have hσ0 : 0 ≤ σ := le_trans (by positivity) hσ2
  set T := B \ U with hT
  have hBA : B ⊆ A i := cl35_backbone_sub hB
  have hvolB : G.vol B = G.vol U + G.vol T := by
    unfold WGraph.vol
    rw [hT, ← Finset.sum_sdiff hU]; ring
  have hT0 : 0 < G.vol T := by linarith
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr'
  by_contra hcon
  rw [not_le] at hcon
  -- Both sides would have outer conductance below `r`.
  have hside : ∀ X : Finset V, X ⊆ B → 0 < G.vol X → G.cut X (B \ X) = G.cut U T →
      σ * min (G.vol U) (G.vol T) ≤ σ * G.vol X → G.phiOut X < r := by
    intro X hX hX0 hcX hmin
    have h33 := cl35_lemma_3_3 G hF.posDeg (A i) ε p hε hp B hB X hX
    have hsplit := cl35_cut_split G hX
    unfold WGraph.phiOut
    rw [div_lt_iff₀ hX0, hsplit]
    rw [hcX] at h33 ⊢
    have h1 : G.cut U T < σ * G.vol X := lt_of_lt_of_le hcon hmin
    have hrr : r = (1 + (1 + ε / 16)) * σ + (1 + ε / 16) * ((1 + ε / 10) * p) := by
      rw [hσ]; field_simp; ring
    rw [hrr]
    nlinarith
  have hUphi : G.phiOut U < r :=
    hside U hU hU0 rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) hσ0)
  have hTB : B \ T = U := by rw [hT]; exact Finset.sdiff_sdiff_eq_self hU
  have hTphi : G.phiOut T < r :=
    hside T Finset.sdiff_subset hT0 (by rw [hTB, cl35_cut_comm])
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hσ0)
  -- The `k + 1` sets: `A j` for `j ≠ i`, `U` in place of `A i`, and `T`.
  set D : Fin k → Finset V := Function.update A i U with hD
  have hDA : ∀ j, D j ⊆ A j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [hD, hU.trans hBA]
    · simp [hD, hj]
  have hTA : T ⊆ A i := Finset.sdiff_subset.trans hBA
  let F : Fin (k + 1) → Finset V := fun j => if h : (j : ℕ) < k then D ⟨j, h⟩ else T
  have hFdisj : Pairwise fun a b => Disjoint (F a) (F b) := by
    have hDT : ∀ j, Disjoint (D j) T := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [hD, Function.update_self]
        exact Finset.disjoint_sdiff
      · exact (hF.disjoint hj).mono (hDA j) hTA
    intro a b hab
    simp only [F]
    split_ifs with ha hb hb
    · refine (hF.disjoint ?_).mono (hDA _) (hDA _)
      intro h; apply hab; ext; simpa using congrArg Fin.val h
    · exact hDT _
    · exact (hDT _).symm
    · exact absurd (Fin.ext (by omega)) hab
  have hFpos : ∀ j, 0 < G.vol (F j) := by
    intro j
    simp only [F]
    split_ifs with h
    · by_cases hj : (⟨j, h⟩ : Fin k) = i
      · rw [hj]; simpa [hD] using hU0
      · simpa [hD, hj] using hF.vol_pos _
    · exact hT0
  have hFphi : ∀ j, G.phiOut (F j) < r := by
    intro j
    simp only [F]
    split_ifs with h
    · by_cases hj : (⟨j, h⟩ : Fin k) = i
      · rw [hj]; simpa [hD] using hUphi
      · have := hF.phi_le ⟨j, h⟩
        simp only [hD, Function.update_of_ne hj]
        nlinarith
    · exact hTphi
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => G.phiOut (F j))
    Finset.univ_nonempty
  have hsup : (⨆ j, ENNReal.ofReal (G.phiOut (F j))) < ENNReal.ofReal r := by
    refine lt_of_le_of_lt (iSup_le fun j => ENNReal.ofReal_le_ofReal (hj0 j (Finset.mem_univ _))) ?_
    exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr (hFphi j0)
  have hrho : G.rho (k + 1) ≤ ⨆ j, ENNReal.ofReal (G.phiOut (F j)) := by
    unfold WGraph.rho
    exact iInf_le_of_le F (iInf_le_of_le hFdisj (iInf_le _ hFpos))
  exact absurd (hr.trans hrho) (not_le.mpr hsup)



theorem cl36_lemma_3_4 {V : Type*} [Fintype V] [DecidableEq V] (G : WGraph V) {k : ℕ} {A : Fin k → Finset V}
    {ε p : ℝ} (hF : Family G k A ε p) (i : Fin k) {B : Finset V} (hB : Alg1Run G (A i) ε p B)
    {U : Finset V} (hU : U ⊆ B) (hU0 : 0 < G.vol U) (hUB : G.vol U < G.vol B) :
    ENNReal.ofReal (ε / 4) ≤ G.relExp U B ∧
      ε / 4 * (G.vol (B \ U) / G.vol B) * G.cut U Bᶜ ≤ G.cut U (B \ U) := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hp := hF.p_pos
  obtain ⟨h35, hσ⟩ := cl35_claim_3_5 G hF i hB hU hU0 hUB ((1 + ε) * p) hF.gap le_rfl _ rfl
  have h33 := cl35_lemma_3_3 G hF.posDeg (A i) ε p hε hp B hB U hU
  set σ := ((1 + ε) * p - (1 + ε / 16) * ((1 + ε / 10) * p)) / (1 + (1 + ε / 16))
  set c := G.cut U (B \ U)
  set W := G.cut U Bᶜ
  set vU := G.vol U
  set vT := G.vol (B \ U)
  set vB := G.vol B
  have hvB : vB = vU + vT := by
    simp only [vB, vU, vT]
    unfold WGraph.vol
    rw [← Finset.sum_sdiff hU]; ring
  have hvT : 0 < vT := by linarith
  have hvBp : 0 < vB := by linarith
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => G.nonneg _ _
  set x := vT / vB with hx
  have hx0 : 0 < x := div_pos hvT hvBp
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hvBp]; linarith
  have hxU : x * vU ≤ min vU vT := by
    refine le_min (by nlinarith) ?_
    have : x * vU = vT * (vU / vB) := by rw [hx]; ring
    rw [this]
    have : vU / vB ≤ 1 := by rw [div_le_one hvBp]; linarith
    nlinarith
  have hm0 : 0 ≤ min vU vT := le_min hU0.le hvT.le
  have hc : 2 / 5 * ε * p * min vU vT ≤ c :=
    le_trans (mul_le_mul_of_nonneg_right hσ hm0) h35
  have hkey : ε / 4 * x * W ≤ c := by
    have h1 : ε / 4 * x * W ≤ ε / 4 * x * ((1 + ε / 16) * (c + (1 + ε / 10) * p * vU)) :=
      mul_le_mul_of_nonneg_left h33 (by positivity)
    have hc0 : 0 ≤ c := le_trans (by positivity) hc
    have hpoly : (1 + ε / 16) * ((1 + ε / 10) * p) ≤ 4 * (2 / 5 * p) * (1 - ε * (1 + ε / 16) / 4) := by
      nlinarith [mul_pos hε hp, mul_pos (mul_pos hε hε) hp]
    have h2 : ε / 4 * x * (1 + ε / 16) * c ≤ ε / 4 * (1 + ε / 16) * c := by
      have : 0 ≤ ε / 4 * (1 + ε / 16) * c := by positivity
      nlinarith
    have h3 : ε / 4 * (1 + ε / 16) * ((1 + ε / 10) * p) * (x * vU) ≤
        ε / 4 * (1 + ε / 16) * ((1 + ε / 10) * p) * min vU vT :=
      mul_le_mul_of_nonneg_left hxU (by positivity)
    have h4 : ε / 4 * ((1 + ε / 16) * ((1 + ε / 10) * p)) * min vU vT ≤
        ε / 4 * (4 * (2 / 5 * p) * (1 - ε * (1 + ε / 16) / 4)) * min vU vT :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by positivity)) hm0
    have h5 : ε / 4 * (4 * (2 / 5 * p) * (1 - ε * (1 + ε / 16) / 4)) * min vU vT =
        (1 - ε * (1 + ε / 16) / 4) * (2 / 5 * ε * p * min vU vT) := by ring
    have h6 : (1 - ε * (1 + ε / 16) / 4) * (2 / 5 * ε * p * min vU vT) ≤
        (1 - ε * (1 + ε / 16) / 4) * c :=
      mul_le_mul_of_nonneg_left hc (by nlinarith)
    nlinarith
  refine ⟨?_, hkey⟩
  unfold WGraph.relExp
  split_ifs with hW0
  · exact le_top
  · have hWp : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity)]
    calc ε / 4 * (vT / vB * W) = ε / 4 * x * W := by rw [hx]; ring
      _ ≤ c := hkey

lemma cl36_vol_split (G : WGraph V) {U B : Finset V} (hU : U ⊆ B) :
    G.vol B = G.vol U + G.vol (B \ U) := by
  unfold WGraph.vol
  rw [← Finset.sum_sdiff hU]; ring

end ClusterDecomp

open ClusterDecomp in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : WGraph V) {k : ℕ} {A : Fin k → Finset V}
    {ε p : ℝ} (hF : Family G k A ε p) (i : Fin k) {B : Finset V} (hB : Alg1Run G (A i) ε p B)
    {U : Finset V} (hU : U ⊆ B) (hU0 : 0 < G.vol U) (hUB : G.vol U ≤ G.vol B / 2) :
    ε / 9 * max (G.phiOut U) (G.phiOut (B \ U)) ≤ G.cut U (B \ U) / G.vol U := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hvB := cl36_vol_split G hU
  have hTB : B \ U ⊆ B := Finset.sdiff_subset
  have hBT : B \ (B \ U) = U := Finset.sdiff_sdiff_eq_self hU
  set vU := G.vol U
  set vT := G.vol (B \ U)
  set vB := G.vol B
  have hvUT : vU ≤ vT := by linarith
  have hvT0 : 0 < vT := by linarith
  have hvB0 : 0 < vB := by linarith
  have h1 := (cl36_lemma_3_4 G hF i hB hU hU0 (by linarith)).2
  have h2 := (cl36_lemma_3_4 G hF i hB hTB hvT0 (by linarith)).2
  rw [hBT, cl35_cut_comm G (B \ U) U] at h2
  have hWU : 0 ≤ G.cut U Bᶜ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => G.nonneg _ _
  have hWT : 0 ≤ G.cut (B \ U) Bᶜ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => G.nonneg _ _
  have hsU := cl35_cut_split G (Finset.Subset.refl U |>.trans hU)
  have hsT := cl35_cut_split G hTB
  rw [hBT, cl35_cut_comm G (B \ U) U] at hsT
  set WU := G.cut U Bᶜ
  set WT := G.cut (B \ U) Bᶜ
  have e1 : ε / 4 * (vT / vB) * WU = ε / 4 * vT * WU / vB := by ring
  have e2 : ε / 4 * (vU / vB) * WT = ε / 4 * vU * WT / vB := by ring
  rw [e1, div_le_iff₀ hvB0] at h1
  rw [e2, div_le_iff₀ hvB0] at h2
  set c := G.cut U (B \ U)
  have hc0 : 0 ≤ c := by
    have : 0 ≤ ε / 4 * vT * WU := by positivity
    nlinarith
  unfold WGraph.phiOut
  rw [hsU, hsT, mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ ε / 9), max_le_iff]
  constructor
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right hU0]
    have hB2 : c * vB ≤ c * (2 * vT) := mul_le_mul_of_nonneg_left (by linarith) hc0
    have h8 : ε * WU ≤ 8 * c := by
      have : vT * (ε * WU) ≤ vT * (8 * c) := by nlinarith
      exact le_of_mul_le_mul_left this hvT0
    nlinarith [mul_le_mul_of_nonneg_right hε1 hc0]
  · rw [← mul_div_assoc, div_le_div_iff₀ hvT0 hU0]
    nlinarith [mul_le_mul_of_nonneg_left hvUT (mul_nonneg hε.le hc0), mul_nonneg hc0 hvT0.le]
