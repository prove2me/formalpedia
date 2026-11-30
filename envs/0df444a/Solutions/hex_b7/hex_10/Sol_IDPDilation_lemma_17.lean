-- Prove2me | solution 1 for IDPDilation.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:05:45.528098+00:00
-- url     : https://prove2.me/submissions/c0dbd868-eddc-4b54-b75c-e768e665c6bf

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions
import Theorems.hex_f8.hex_28.Thm_IPProximity_Eisenbrand_steinitz
open scoped Pointwise
namespace FourBlockIP.FPT.L4
open FourBlockIP.FPT
lemma ereal_le_of_forall_pos {a : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((c + ε : ℝ) : EReal)) : a ≤ (c : EReal) := by
  rw [← EReal.le_of_forall_lt_iff_le]
  intro z hz
  have hz' : c < z := EReal.coe_lt_coe_iff.mp hz
  have := h (z - c) (by linarith)
  simpa using this
lemma le_of_forall_real_ge {F H : EReal} (h : ∀ s : ℝ, H ≤ (s : EReal) → F ≤ (s : EReal)) :
    F ≤ H := by
  induction H using EReal.rec with
  | bot =>
    rw [← EReal.le_of_forall_lt_iff_le]
    intro z _
    exact h z bot_le
  | coe c => exact h c le_rfl
  | top => exact le_top
lemma castVec_injective {m : ℕ} : Function.Injective (castVec : (Fin m → ℤ) → (Fin m → ℝ)) := by
  intro x y hxy
  funext i
  have := congrFun hxy i
  simp only [castVec] at this
  exact_mod_cast this
lemma le_wsum {κ : Type*} [Fintype κ] (wt val : κ → ℝ) (hw : ∀ k, 0 ≤ wt k)
    (h1 : ∑ k, wt k = 1) (H : EReal) (hH : ∀ k, 0 < wt k → H ≤ (val k : EReal)) :
    H ≤ ((∑ k, wt k * val k : ℝ) : EReal) := by
  classical
  set T := Finset.univ.filter (fun k => 0 < wt k) with hT
  have hne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∀ k, wt k = 0 := by
      intro k
      by_contra hk
      have : k ∈ T := by
        rw [hT, Finset.mem_filter]; exact ⟨Finset.mem_univ _, lt_of_le_of_ne (hw k) (Ne.symm hk)⟩
      rw [hemp] at this; simp at this
    simp [this] at h1
  obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image T val hne
  have hk0' : 0 < wt k0 := (Finset.mem_filter.mp hk0).2
  refine le_trans (hH k0 hk0') ?_
  rw [EReal.coe_le_coe_iff]
  calc val k0 = ∑ k, wt k * val k0 := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ ∑ k, wt k * val k := by
      apply Finset.sum_le_sum
      intro k _
      rcases (hw k).lt_or_eq with hk | hk
      · exact mul_le_mul_of_nonneg_left (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
          (hw k)
      · rw [← hk]; simp
section Ext
variable {m : ℕ}
def Ep (S : Set (Fin m → ℤ)) (h : (Fin m → ℤ) → EReal) : Set ((Fin m → ℝ) × ℝ) :=
  {q | ∃ z ∈ S, q.1 = castVec z ∧ h z ≤ (q.2 : EReal)}
noncomputable def Fext (S : Set (Fin m → ℤ)) (h : (Fin m → ℤ) → EReal) (y : Fin m → ℝ) : EReal :=
  sInf ((fun s : ℝ => (s : EReal)) '' {s | (y, s) ∈ convexHull ℝ (Ep S h)})
def MultiIneq (S : Set (Fin m → ℤ)) (h : (Fin m → ℤ) → EReal) : Prop :=
  ∀ (ι : Type) [Fintype ι] (w : ι → ℝ) (z : ι → Fin m → ℤ) (t : ι → ℝ) (z0 : Fin m → ℤ),
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, z i ∈ S) → (∀ i, h (z i) ≤ (t i : EReal)) → z0 ∈ S →
    ∑ i, w i • castVec (z i) = castVec z0 → h z0 ≤ ((∑ i, w i * t i : ℝ) : EReal)
lemma hull_up {S : Set (Fin m → ℤ)} {h : (Fin m → ℤ) → EReal} {y : Fin m → ℝ} {s s' : ℝ}
    (hs : (y, s) ∈ convexHull ℝ (Ep S h)) (hss : s ≤ s') : (y, s') ∈ convexHull ℝ (Ep S h) := by
  obtain ⟨ι, _, w, q, hw0, hw1, hq, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hs
  refine mem_convexHull_of_exists_fintype w (fun i => q i + ((0 : Fin m → ℝ), s' - s)) hw0 hw1 ?_ ?_
  · intro i
    obtain ⟨z, hz, h1, h2⟩ := hq i
    refine ⟨z, hz, by simpa using h1, ?_⟩
    refine le_trans h2 ?_
    simp only [Prod.snd_add]
    exact_mod_cast (by linarith : (q i).2 ≤ (q i).2 + (s' - s))
  · simp only [smul_add, Finset.sum_add_distrib, hsum, ← Finset.sum_smul, hw1, one_smul]
    ext <;> simp
lemma Fext_le_iff {S : Set (Fin m → ℤ)} {h : (Fin m → ℤ) → EReal} (y : Fin m → ℝ) (t : ℝ) :
    Fext S h y ≤ (t : EReal) ↔ ∀ ε : ℝ, 0 < ε → (y, t + ε) ∈ convexHull ℝ (Ep S h) := by
  constructor
  · intro hF ε hε
    have hlt : Fext S h y < ((t + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hF (EReal.coe_lt_coe_iff.mpr (by linarith))
    unfold Fext at hlt
    obtain ⟨v, ⟨s, hs, rfl⟩, hv⟩ := sInf_lt_iff.mp hlt
    exact hull_up hs (le_of_lt (EReal.coe_lt_coe_iff.mp hv))
  · intro H
    apply ereal_le_of_forall_pos
    intro ε hε
    exact sInf_le ⟨t + ε, H ε hε, rfl⟩
theorem ext_of_multi (S : Set (Fin m → ℤ)) (h : (Fin m → ℤ) → EReal) (hM : MultiIneq S h) :
    ConvexExtensibleOnExt h S := by
  refine ⟨Fext S h, ?_, ?_⟩
  · intro q1 hq1 q2 hq2 a b ha hb hab
    simp only [Set.mem_setOf_eq] at hq1 hq2 ⊢
    have e1 := (Fext_le_iff _ _).mp hq1
    have e2 := (Fext_le_iff _ _).mp hq2
    rw [show (a • q1 + b • q2).1 = a • q1.1 + b • q2.1 from rfl,
      show (a • q1 + b • q2).2 = a * q1.2 + b * q2.2 from rfl]
    rw [Fext_le_iff]
    intro ε hε
    have := (convex_convexHull ℝ (Ep S h)) (e1 ε hε) (e2 ε hε) ha hb hab
    convert this using 1
    ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination (-ε) * hab
  · intro z hz
    apply le_antisymm
    · apply le_of_forall_real_ge
      intro s hs
      exact sInf_le ⟨s, subset_convexHull ℝ _ ⟨z, hz, rfl, hs⟩, rfl⟩
    · apply le_sInf
      rintro v ⟨s, hs, rfl⟩
      obtain ⟨ι, _, w, q, hw0, hw1, hq, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hs
      choose zz hzz hz1 hz2 using hq
      have h1 : ∑ i, w i • castVec (zz i) = castVec z := by
        have := congrArg Prod.fst hsum
        simp only [Prod.fst_sum, Prod.smul_fst] at this
        rw [← this]
        exact Finset.sum_congr rfl (fun i _ => by rw [hz1 i])
      have h2 : ∑ i, w i * (q i).2 = s := by
        have := congrArg Prod.snd hsum
        simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using this
      have := hM ι w zz (fun i => (q i).2) z hw0 hw1 hzz hz2 hz h1
      rwa [h2] at this
end Ext
section Line
variable {m : ℕ}
def TwoPoint (h : (Fin m → ℤ) → EReal) : Prop :=
  ∀ zA zB z0 : Fin m → ℤ, ∀ a : ℝ, 0 < a → a < 1 →
    castVec z0 = a • castVec zA + (1 - a) • castVec zB →
    ∀ tA tB : ℝ, h zA ≤ (tA : EReal) → h zB ≤ (tB : EReal) →
      h z0 ≤ ((a * tA + (1 - a) * tB : ℝ) : EReal)
lemma split3 (w s : ℝ) : w = (if s = 0 then w else 0) + (if s < 0 then w else 0) +
    (if 0 < s then w else 0) := by
  rcases lt_trichotomy s 0 with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]
lemma split_ws (w s : ℝ) : w * s = (if 0 < s then w * s else 0) - (if s < 0 then w * -s else 0) := by
  rcases lt_trichotomy s 0 with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]
lemma pair_row {ι : Type} [Fintype ι] (a : ℝ) (w s : ι → ℝ) (si P : ℝ) :
    ∑ j, (if 0 < s j then a * w j * (s j - si) / P else 0) =
      (a * ∑ j, (if 0 < s j then w j * s j else 0) +
        a * (-si) * ∑ j, (if 0 < s j then w j else 0)) / P := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> ring
lemma pair_val {ι : Type} [Fintype ι] (a ti : ℝ) (w s t : ι → ℝ) (si P : ℝ) :
    ∑ j, (if 0 < s j then a * w j * (s j * ti - si * t j) / P else 0) =
      (a * ti * ∑ j, (if 0 < s j then w j * s j else 0) +
        a * (-si) * ∑ j, (if 0 < s j then w j * t j else 0)) / P := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> ring
theorem multi_of_two (h : (Fin m → ℤ) → EReal) (L : AffineSubspace ℝ (Fin m → ℝ))
    (hL : Module.finrank ℝ L.direction = 1) (h2 : TwoPoint h) :
    MultiIneq {z | castVec z ∈ L} h := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp hL
  intro ι _ w z t z0 hw0 hw1 hz ht hz0 hsum
  classical
  set V : Fin m → ℝ := (v : Fin m → ℝ) with hVdef
  have hV : V ≠ 0 := by
    intro h0; apply hv0; exact Subtype.ext h0
  have hs : ∀ i, ∃ c : ℝ, castVec (z i) = castVec z0 + c • V := by
    intro i
    have hd : castVec (z i) -ᵥ castVec z0 ∈ L.direction :=
      AffineSubspace.vsub_mem_direction (hz i) hz0
    obtain ⟨c, hc⟩ := hv ⟨_, hd⟩
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simp only [SetLike.val_smul, vsub_eq_sub] at this
    rw [hVdef, this]; abel
  choose s hs using hs
  have hws : ∑ i, w i * s i = 0 := by
    have e : ∑ i, w i • castVec (z i) = castVec z0 + (∑ i, w i * s i) • V := by
      simp_rw [hs, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw1, one_smul, smul_smul,
        ← Finset.sum_smul]
    rw [hsum] at e
    have h0 : (∑ i, w i * s i) • V = 0 := by
      have := congrArg (fun x => x - castVec z0) e
      simpa using this.symm
    rcases smul_eq_zero.mp h0 with h' | h'
    · exact h'
    · exact absurd h' hV
  set H := h z0 with hH
  have hpair : ∀ i j, s i < 0 → 0 < s j →
      H ≤ ((s j / (s j - s i) * t i + (1 - s j / (s j - s i)) * t j : ℝ) : EReal) := by
    intro i j hi hj
    have hd : 0 < s j - s i := by linarith
    apply h2 (z i) (z j) z0 (s j / (s j - s i)) (div_pos hj hd)
      ((div_lt_one hd).mpr (by linarith)) _ (t i) (t j) (ht i) (ht j)
    rw [hs i, hs j]
    have key : s j / (s j - s i) * s i + (1 - s j / (s j - s i)) * s j = 0 := by
      field_simp; ring
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(V k)) * key
  have hsingle : ∀ i, s i = 0 → H ≤ (t i : EReal) := by
    intro i hi
    have : z i = z0 := castVec_injective (by rw [hs i, hi, zero_smul, add_zero])
    rw [hH, ← this]; exact ht i
  set P : ℝ := ∑ j, (if 0 < s j then w j * s j else 0) with hP
  have hN : ∑ i, (if s i < 0 then w i * -s i else 0) = P := by
    have : ∑ i, w i * s i = P - ∑ i, (if s i < 0 then w i * -s i else 0) := by
      rw [hP, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => split_ws (w i) (s i))
    linarith
  have hP0 : 0 ≤ P := Finset.sum_nonneg (fun j _ => by
    split_ifs with hj
    · exact mul_nonneg (hw0 j) hj.le
    · exact le_refl _)
  let pw : ι → ι → ℝ := fun i j =>
    if s i < 0 ∧ 0 < s j then w i * w j * (s j - s i) / P else 0
  let pv : ι → ι → ℝ := fun i j => s j / (s j - s i) * t i + (1 - s j / (s j - s i)) * t j
  let sw : ι → ℝ := fun i => if s i = 0 then w i else 0
  let wt : ι ⊕ (ι × ι) → ℝ := fun k => match k with
    | .inl i => sw i
    | .inr p => pw p.1 p.2
  let vl : ι ⊕ (ι × ι) → ℝ := fun k => match k with
    | .inl i => t i
    | .inr p => pv p.1 p.2
  have hpwv : ∀ i j, pw i j * pv i j =
      if s i < 0 ∧ 0 < s j then w i * w j * (s j * t i - s i * t j) / P else 0 := by
    intro i j
    simp only [pw, pv]
    split_ifs with hc
    · have hd : s j - s i ≠ 0 := by linarith [hc.1, hc.2]
      field_simp
      ring
    · simp
  have hpair_sum : ∀ F : ι → ι → ℝ, (∑ p : ι × ι, (if s p.1 < 0 ∧ 0 < s p.2 then F p.1 p.2 else 0))
      = ∑ i, ∑ j, (if s i < 0 then (if 0 < s j then F i j else 0) else 0) := by
    intro F
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases h1 : s i < 0 <;> by_cases h2 : 0 < s j <;> simp [h1, h2]
  have hsplit : ∀ i, w i = sw i + (if s i < 0 then w i else 0) + (if 0 < s i then w i else 0) :=
    fun i => split3 (w i) (s i)
  have hsplitT : ∀ i, w i * t i = sw i * t i + (if s i < 0 then w i * t i else 0) +
      (if 0 < s i then w i * t i else 0) := by
    intro i; simp only [sw]
    rcases lt_trichotomy (s i) 0 with h' | h' | h'
    · simp [h', h'.ne, not_lt.mpr h'.le]
    · simp [h']
    · simp [h', h'.ne', not_lt.mpr h'.le]
  rcases hP0.lt_or_eq with hPpos | hPz
  · 
    have hW1 : ∑ k, wt k = 1 := by
      rw [Fintype.sum_sum_type]
      simp only [wt, pw]
      rw [hpair_sum (fun i j => w i * w j * (s j - s i) / P)]
      have : ∀ i, (∑ j, (if s i < 0 then (if 0 < s j then w i * w j * (s j - s i) / P else 0) else 0))
          = (if s i < 0 then w i else 0) +
            (if s i < 0 then w i * -s i else 0) * (∑ j, if 0 < s j then w j else 0) / P := by
        intro i
        split_ifs with hi
        · rw [pair_row (w i) w s (s i) P, ← hP]
          field_simp
        · simp
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.sum_mul, hN, mul_div_cancel_left₀ _ hPpos.ne']
      rw [← hw1, ← add_assoc]
      rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hWV : ∑ k, wt k * vl k = ∑ i, w i * t i := by
      rw [Fintype.sum_sum_type]
      simp only [wt, vl]
      have hpwv' : ∑ p : ι × ι, pw p.1 p.2 * pv p.1 p.2 = ∑ p : ι × ι,
          (if s p.1 < 0 ∧ 0 < s p.2 then w p.1 * w p.2 * (s p.2 * t p.1 - s p.1 * t p.2) / P
            else 0) := Finset.sum_congr rfl (fun p _ => hpwv p.1 p.2)
      rw [hpwv']
      rw [hpair_sum (fun i j => w i * w j * (s j * t i - s i * t j) / P)]
      have : ∀ i, (∑ j, (if s i < 0 then (if 0 < s j then w i * w j * (s j * t i - s i * t j) / P
          else 0) else 0)) = (if s i < 0 then w i * t i else 0) +
            (if s i < 0 then w i * -s i else 0) * (∑ j, if 0 < s j then w j * t j else 0) / P := by
        intro i
        split_ifs with hi
        · rw [pair_val (w i) (t i) w s t (s i) P, ← hP]
          field_simp
        · simp
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.sum_mul, hN, mul_div_cancel_left₀ _ hPpos.ne']
      rw [← add_assoc]
      rw [Finset.sum_congr rfl (fun i _ => hsplitT i)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← hWV]
    apply le_wsum wt vl _ hW1 H
    · intro k hk
      match k with
      | .inl i =>
        simp only [wt, vl, sw] at hk ⊢
        split_ifs at hk with hi
        · exact hsingle i hi
        · exact absurd hk (lt_irrefl 0)
      | .inr (i, j) =>
        simp only [wt, vl, pw, pv] at hk ⊢
        split_ifs at hk with hc
        · exact hpair i j hc.1 hc.2
        · exact absurd hk (lt_irrefl 0)
    · intro k
      match k with
      | .inl i => simp only [wt, sw]; split_ifs <;> simp [hw0 i]
      | .inr (i, j) =>
        simp only [wt, pw]
        split_ifs with hc
        · exact div_nonneg (mul_nonneg (mul_nonneg (hw0 i) (hw0 j)) (by linarith [hc.1, hc.2]))
            hPpos.le
        · exact le_refl _
  · 
    have hpos0 : ∀ j, 0 < s j → w j = 0 := by
      intro j hj
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
        split_ifs with hj
        · exact mul_nonneg (hw0 j) hj.le
        · exact le_refl (0:ℝ))).mp hPz.symm j (Finset.mem_univ _)
      rw [if_pos hj] at this
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' hj.ne'
    have hneg0 : ∀ j, s j < 0 → w j = 0 := by
      intro j hj
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
        split_ifs with hj
        · exact mul_nonneg (hw0 j) (by linarith)
        · exact le_refl (0:ℝ))).mp (hN.trans hPz.symm) j (Finset.mem_univ _)
      rw [if_pos hj] at this
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' (by linarith)
    have hsw : ∀ i, sw i = w i := by
      intro i; simp only [sw]; split_ifs with hi
      · rfl
      · rcases lt_or_gt_of_ne hi with h' | h'
        · exact (hneg0 i h').symm
        · exact (hpos0 i h').symm
    have := le_wsum sw t (fun i => by rw [hsw]; exact hw0 i)
      (by simp_rw [hsw]; exact hw1) H (fun i hi => by
        simp only [sw] at hi
        split_ifs at hi with h0
        · exact hsingle i h0
        · exact absurd hi (lt_irrefl 0))
    simpa [hsw] using this
end Line
section EvalLemmas
variable {n : ℕ}
lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    ((∑ i ∈ s, c i : ℝ) : EReal) = ∑ i ∈ s, (c i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
lemma sum_ne_bot {ι : Type*} (s : Finset ι) (g : ι → EReal) (h : ∀ i ∈ s, g i ≠ ⊥) :
    ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr ⟨h a (by simp), ih (fun i hi => h i (by simp [hi]))⟩
lemma coord_ne_top (f : SepConvexExt n) (x : Fin n → ℝ) (hx : f.eval x ≠ ⊤) (j : Fin n) :
    f.coord j (x j) ≠ ⊤ := by
  intro htop; apply hx
  unfold SepConvexExt.eval
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), htop]
  exact EReal.top_add_of_ne_bot (sum_ne_bot _ _ (fun i _ => f.no_bot i _))
lemma coord_eq_real (f : SepConvexExt n) (x : Fin n → ℝ) (hx : f.eval x ≠ ⊤) (j : Fin n) :
    f.coord j (x j) = (((f.coord j (x j)).toReal : ℝ) : EReal) :=
  (EReal.coe_toReal (coord_ne_top f x hx j) (f.no_bot j _)).symm
lemma eval_eq_real (f : SepConvexExt n) (x : Fin n → ℝ) (hx : f.eval x ≠ ⊤) :
    f.eval x = ((∑ j, (f.coord j (x j)).toReal : ℝ) : EReal) := by
  rw [ereal_coe_sum]; unfold SepConvexExt.eval
  exact Finset.sum_congr rfl (fun j _ => coord_eq_real f x hx j)
lemma eval_le (f : SepConvexExt n) (x : Fin n → ℝ) (c : Fin n → ℝ)
    (h : ∀ j, f.coord j (x j) ≤ (c j : EReal)) : f.eval x ≤ ((∑ j, c j : ℝ) : EReal) := by
  rw [ereal_coe_sum]; unfold SepConvexExt.eval
  exact Finset.sum_le_sum (fun j _ => h j)
lemma coord_convex (f : SepConvexExt n) (j : Fin n) (u v α β θ : ℝ)
    (hu : f.coord j u ≤ (α : EReal)) (hv : f.coord j v ≤ (β : EReal)) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    f.coord j (u + θ * (v - u)) ≤ (((1 - θ) * α + θ * β : ℝ) : EReal) := by
  have := f.convex_epi j (show (u, α) ∈ {q : ℝ × ℝ | f.coord j q.1 ≤ (q.2 : EReal)} from hu)
    (show (v, β) ∈ {q : ℝ × ℝ | f.coord j q.1 ≤ (q.2 : EReal)} from hv) (sub_nonneg.mpr hθ1) hθ0
    (by ring)
  have e1 : ((1 - θ) • (u, α) + θ • (v, β) : ℝ × ℝ) = (u + θ * (v - u), (1 - θ) * α + θ * β) := by
    ext <;> simp <;> ring
  rw [e1] at this
  exact this
end EvalLemmas
section IDP
variable {m n : ℕ}
def mv (A : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) : Fin m → ℤ := fun i => ∑ j, A i j * x j
def Pb (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧ (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b}
lemma mem_smul_Pb (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {c : ℝ} (hc : 0 < c)
    (v : Fin n → ℝ) :
    v ∈ c • Pb A b ↔ (∀ j, 0 ≤ v j) ∧ ∀ i, ∑ j, (A i j : ℝ) * v j = c * b i := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [Pb, Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, funext_iff, castVec]
  have e : ∀ i, ∑ j, (A i j : ℝ) * (c⁻¹ * v j) = c⁻¹ * ∑ j, (A i j : ℝ) * v j := by
    intro i; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [e]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun i => ?_⟩
    · exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hc)).mp (h1 j)
    · have := h2 i; field_simp at this; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => mul_nonneg (inv_nonneg.mpr hc.le) (h1 j), fun i => ?_⟩
    rw [h2 i]; field_simp
lemma mem_smul_Pb_int (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {c : ℕ} (hc : 0 < c)
    (x : Fin n → ℤ) :
    castVec x ∈ (c : ℝ) • Pb A b ↔ (∀ j, 0 ≤ x j) ∧ mv A x = (c : ℤ) • b := by
  rw [mem_smul_Pb A b (by exact_mod_cast hc)]
  simp only [castVec, Int.cast_nonneg, mv, funext_iff, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j => by exact_mod_cast h1 j, fun i => by have := h2 i; exact_mod_cast this⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun j => by exact_mod_cast h1 j, fun i => by have := h2 i; exact_mod_cast this⟩
def sgn (y : Fin n → ℤ) (j : Fin n) : ℤ := if 0 ≤ y j then 1 else -1
def invertSet (A : Matrix (Fin m) (Fin n) ℤ) (T : Finset (Fin n)) : Matrix (Fin m) (Fin n) ℤ :=
  fun a c => if c ∈ T then -A a c else A a c
lemma invertSet_mem {cls : MatrixClass} (hcls : ClosedUnderInvertingColumns cls)
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (T : Finset (Fin n)) :
    (⟨m, n, invertSet A T⟩ : SizedMatrix) ∈ cls := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have : invertSet A ∅ = A := by funext a c; simp [invertSet]
    rw [this]; exact hA
  | @insert j T hj ih =>
    have : invertSet A (insert j T) = invertColumn (invertSet A T) j := by
      funext a c; simp only [invertSet, invertColumn, Finset.mem_insert]
      by_cases hc : c = j
      · subst hc; simp [hj]
      · simp [hc]
    rw [this]; exact hcls _ _ _ ih j
lemma obs5 {cls : MatrixClass} {M : ℕ} (hIDP : IDPAfterDilation cls M)
    (hcls : ClosedUnderInvertingColumns cls) (hM : 0 < M) {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (k : ℕ) (hk : 0 < k) (b : Fin m → ℤ)
    (y : Fin n → ℤ) (hy : mv A y = ((k * M : ℕ) : ℤ) • b) :
    ∃ w : Fin k → Fin n → ℤ, (∀ i j, 0 ≤ w i j) ∧ (∀ j, ∑ i, w i j = |y j|) ∧
      ∀ i, mv A (fun j => sgn y j * w i j) = (M : ℤ) • b := by
  classical
  set T := Finset.univ.filter (fun j => y j < 0) with hT
  set A' := invertSet A T with hA'def
  have hA' := invertSet_mem hcls A hA T
  have hA'j : ∀ a j, A' a j = sgn y j * A a j := by
    intro a j
    simp only [hA'def, invertSet, sgn, hT, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : y j < 0
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  have habs : ∀ j, sgn y j * |y j| = y j := by
    intro j; simp only [sgn]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (not_le.mp h)]
  have hmv : ∀ x : Fin n → ℤ, mv A' x = mv A (fun j => sgn y j * x j) := by
    intro x; funext a; simp only [mv, hA'j]; exact Finset.sum_congr rfl (fun j _ => by ring)
  have hy' : mv A' (fun j => |y j|) = ((k * M : ℕ) : ℤ) • b := by
    rw [hmv]; simp only [habs]; exact hy
  have hkM : 0 < k * M := Nat.mul_pos hk hM
  have hmem : castVec (fun j => |y j|) ∈ (k : ℝ) • ((M : ℝ) • Pb A' b) := by
    rw [smul_smul, show ((k : ℝ) * (M : ℝ)) = ((k * M : ℕ) : ℝ) by push_cast; ring]
    rw [mem_smul_Pb_int A' b hkM]
    exact ⟨fun j => abs_nonneg _, hy'⟩
  obtain ⟨xs, hxs, hsum⟩ := hIDP m n A' hA' b k _ hmem
  refine ⟨xs, ?_, ?_, ?_⟩
  · intro i j; exact ((mem_smul_Pb_int A' b hM (xs i)).mp (hxs i)).1 j
  · intro j
    have := congrFun hsum j
    simp only [Finset.sum_apply] at this
    exact this.symm
  · intro i; rw [← hmv]; exact ((mem_smul_Pb_int A' b hM (xs i)).mp (hxs i)).2
end IDP
section Two
variable {m n : ℕ}
lemma sum_sub_le {K p : ℕ} (e : Fin p → Fin K) (he : Function.Injective e) (g : Fin K → ℤ)
    (hg : ∀ i, 0 ≤ g i) : ∑ s, g (e s) ≤ ∑ i, g i := by
  classical
  have : ∑ s, g (e s) = ∑ i ∈ Finset.univ.map ⟨e, he⟩, g i := by rw [Finset.sum_map]; rfl
  rw [this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hg i)
theorem twoPoint_of_IDP {cls : MatrixClass} {M : ℕ} (hIDP : IDPAfterDilation cls M)
    (hcls : ClosedUnderInvertingColumns cls) {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (f : SepConvexExt n) (r : Fin m → ℤ) :
    TwoPoint (valueFn A f r M) := by
  classical
  intro zA zB z0 a ha0 ha1 hz tA tB hAt hBt
  have triv : valueFn A f r M z0 ≤ (tA : EReal) → valueFn A f r M z0 ≤ (tB : EReal) →
      valueFn A f r M z0 ≤ ((a * tA + (1 - a) * tB : ℝ) : EReal) := by
    intro h1 h2
    rcases le_total tA tB with h | h
    · refine le_trans h1 (EReal.coe_le_coe_iff.mpr ?_); nlinarith
    · refine le_trans h2 (EReal.coe_le_coe_iff.mpr ?_); nlinarith
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · have hc : ∀ z, valueFn A f r M z = valueFn A f r M 0 := by
      intro z; subst hM0; simp [valueFn]
    exact triv (by rw [hc, ← hc zA]; exact hAt) (by rw [hc, ← hc zB]; exact hBt)
  by_cases hAB : zA = zB
  · subst hAB
    have : z0 = zA := castVec_injective (by rw [hz, ← add_smul]; simp)
    subst this; exact triv hAt hBt
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hAB
  have hzi : ∀ i, (z0 i : ℝ) = a * zA i + (1 - a) * zB i := by
    intro i; have := congrFun hz i; simpa [castVec] using this
  set d : Fin m → ℤ := fun i => zB i - zA i with hd
  set e : Fin m → ℤ := fun i => z0 i - zA i with he
  have hde : ∀ i, (e i : ℝ) = (1 - a) * d i := by
    intro i; simp only [he, hd]; push_cast; linarith [hzi i]
  have hd0 : d i0 ≠ 0 := by simp only [hd]; omega
  set q : ℚ := (e i0 : ℚ) / (d i0 : ℚ) with hqdef
  have hq : (q : ℝ) = 1 - a := by
    rw [hqdef]; push_cast
    rw [div_eq_iff (by exact_mod_cast hd0)]; linarith [hde i0]
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := by rw [hq]; linarith
    exact_mod_cast this
  have hq1 : q < 1 := by
    have : (q : ℝ) < 1 := by rw [hq]; linarith
    exact_mod_cast this
  have hqi : ∀ i, q * (d i : ℚ) = (e i : ℚ) := by
    intro i
    have : ((q * (d i : ℚ) : ℚ) : ℝ) = ((e i : ℚ) : ℝ) := by
      push_cast; rw [hq]; linarith [hde i]
    exact_mod_cast this
  set K : ℕ := q.den with hK
  set Pn : ℤ := q.num with hPn
  have hKpos : 0 < K := q.den_pos
  have hnum : ∀ i, Pn * d i = (K : ℤ) * e i := by
    intro i
    have h1 : (Pn : ℚ) * d i = (K : ℚ) * e i := by
      rw [hPn, hK, ← Rat.mul_den_eq_num, ← hqi i]; ring
    exact_mod_cast h1
  have hcop : IsCoprime (K : ℤ) Pn := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [hK, hPn] using q.reduced.symm
  have hdvd : ∀ i, (K : ℤ) ∣ d i := fun i =>
    IsCoprime.dvd_of_dvd_mul_left hcop ⟨e i, by rw [hnum i]⟩
  set bv : Fin m → ℤ := fun i => d i / K with hbv
  have hdb : ∀ i, d i = (K : ℤ) * bv i := fun i => (Int.mul_ediv_cancel' (hdvd i)).symm
  have heb : ∀ i, e i = Pn * bv i := by
    intro i
    have h1 := hnum i
    rw [hdb i] at h1
    have hK0 : (K : ℤ) ≠ 0 := by exact_mod_cast hKpos.ne'
    apply mul_left_cancel₀ hK0
    linarith
  have hPpos : 0 < Pn := Rat.num_pos.mpr hq0
  have hPK : Pn < K := Rat.num_lt_denom_iff.mpr hq1
  set p : ℕ := Pn.toNat with hp
  have hpP : (p : ℤ) = Pn := Int.toNat_of_nonneg hPpos.le
  have hpK : p < K := by omega
  have hppos : 0 < p := by omega
  have hpKr : (p : ℝ) / K = 1 - a := by
    rw [← hq, Rat.cast_def, ← hPn, ← hK, ← hpP]; push_cast; ring
  haveI : NeZero K := ⟨hKpos.ne'⟩
  apply ereal_le_of_forall_pos
  intro ε hε
  have hltA : valueFn A f r M zA < ((tA + ε : ℝ) : EReal) :=
    lt_of_le_of_lt hAt (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hltB : valueFn A f r M zB < ((tB + ε : ℝ) : EReal) :=
    lt_of_le_of_lt hBt (EReal.coe_lt_coe_iff.mpr (by linarith))
  unfold valueFn at hltA hltB
  obtain ⟨vA, ⟨xA, hxA, hvA⟩, hltA'⟩ := sInf_lt_iff.mp hltA
  obtain ⟨vB, ⟨xB, hxB, hvB⟩, hltB'⟩ := sInf_lt_iff.mp hltB
  subst hvA hvB
  have hFA : f.eval (castVec xA) ≠ ⊤ := ne_top_of_lt hltA'
  have hFB : f.eval (castVec xB) ≠ ⊤ := ne_top_of_lt hltB'
  set α : Fin n → ℝ := fun j => (f.coord j (castVec xA j)).toReal with hα
  set β : Fin n → ℝ := fun j => (f.coord j (castVec xB j)).toReal with hβ
  have hαs : ∑ j, α j < tA + ε := by
    have := hltA'; rw [eval_eq_real f _ hFA] at this; exact EReal.coe_lt_coe_iff.mp this
  have hβs : ∑ j, β j < tB + ε := by
    have := hltB'; rw [eval_eq_real f _ hFB] at this; exact EReal.coe_lt_coe_iff.mp this
  have hαj : ∀ j, f.coord j (xA j) ≤ (α j : EReal) := fun j => le_of_eq (coord_eq_real f _ hFA j)
  have hβj : ∀ j, f.coord j (xB j) ≤ (β j : EReal) := fun j => le_of_eq (coord_eq_real f _ hFB j)
  set y : Fin n → ℤ := xB - xA with hy
  have hmvA : ∀ i, ∑ j, A i j * xA j = r i + (M : ℤ) * zA i := by
    intro i; have := congrFun hxA i; simpa [nsmul_eq_mul] using this
  have hmvB : ∀ i, ∑ j, A i j * xB j = r i + (M : ℤ) * zB i := by
    intro i; have := congrFun hxB i; simpa [nsmul_eq_mul] using this
  have hyA : mv A y = ((K * M : ℕ) : ℤ) • bv := by
    funext i
    simp only [mv, hy, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hmvA, hmvB, Pi.smul_apply,
      smul_eq_mul]
    have := hdb i
    simp only [hd] at this
    push_cast
    linear_combination (M : ℤ) * this
  obtain ⟨w, hw0, hwsum, hwA⟩ := obs5 hIDP hcls hMpos hA K hKpos bv y hyA
  let emb : Fin K → Fin p → Fin K := fun t s => t + Fin.castLE hpK.le s
  have hemb : ∀ t, Function.Injective (emb t) := by
    intro t s1 s2 h12
    have : Fin.castLE hpK.le s1 = Fin.castLE hpK.le s2 := add_left_cancel h12
    exact Fin.castLE_injective _ this
  set S : Fin K → Fin n → ℤ := fun t j => ∑ s, w (emb t s) j with hS
  have hS0 : ∀ t j, 0 ≤ S t j := fun t j => Finset.sum_nonneg (fun s _ => hw0 _ _)
  have hSle : ∀ t j, S t j ≤ |y j| := by
    intro t j; rw [← hwsum j]; exact sum_sub_le (emb t) (hemb t) (fun i => w i j) (fun i => hw0 i j)
  have hSsum : ∀ j, ∑ t, S t j = (p : ℤ) * |y j| := by
    intro j
    simp only [hS]
    rw [Finset.sum_comm]
    have : ∀ s : Fin p, ∑ t : Fin K, w (emb t s) j = |y j| := by
      intro s
      rw [← hwsum j]
      exact Fintype.sum_equiv (Equiv.addRight (Fin.castLE hpK.le s)) _ _ (fun t => rfl)
    rw [Finset.sum_congr rfl (fun s _ => this s)]
    simp
  set xt : Fin K → Fin n → ℤ := fun t j => xA j + sgn y j * S t j with hxt
  have hz0e : ∀ i, z0 i = zA i + Pn * bv i := by
    intro i; have := heb i; simp only [he] at this; linarith
  have hmvt : ∀ t, (fun i => ∑ j, A i j * xt t j) = r + M • z0 := by
    intro t; funext i
    show ∑ j, A i j * xt t j = r i + M • z0 i
    simp only [hxt, hS, mul_add, Finset.sum_add_distrib, hmvA, Pi.add_apply, Pi.smul_apply,
      nsmul_eq_mul, Finset.mul_sum]
    have h2 : ∑ j, ∑ s, A i j * (sgn y j * w (emb t s) j) = ∑ s : Fin p, (M : ℤ) * bv i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      have := congrFun (hwA (emb t s)) i
      simpa [mv] using this
    rw [h2, hz0e i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hpP]; ring
  let θ : Fin K → Fin n → ℝ := fun t j =>
    if y j = 0 then (p : ℝ) / K else (S t j : ℝ) / (|y j| : ℤ)
  have hθ : ∀ t j, 0 ≤ θ t j ∧ θ t j ≤ 1 := by
    intro t j
    simp only [θ]
    split_ifs with hyj
    · refine ⟨by positivity, ?_⟩
      rw [div_le_one (by exact_mod_cast hKpos)]; exact_mod_cast hpK.le
    · have hpos : (0 : ℝ) < ((|y j| : ℤ) : ℝ) := by exact_mod_cast abs_pos.mpr hyj
      refine ⟨div_nonneg (by exact_mod_cast hS0 t j) hpos.le, ?_⟩
      rw [div_le_one hpos]; exact_mod_cast hSle t j
  have hpt : ∀ t j, (xt t j : ℝ) = xA j + θ t j * (xB j - xA j) := by
    intro t j
    simp only [hxt, θ]
    split_ifs with hyj
    · have hS00 : S t j = 0 := le_antisymm (by have := hSle t j; rwa [hyj, abs_zero] at this)
        (hS0 t j)
      have hxx : xB j = xA j := by
        have : y j = xB j - xA j := rfl
        omega
      rw [hS00, hxx]; simp
    · have hpos : ((|y j| : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (abs_pos.mpr hyj).ne'
      have hsy : ((sgn y j : ℤ) : ℝ) * ((|y j| : ℤ) : ℝ) = ((xB j : ℤ) : ℝ) - xA j := by
        have : sgn y j * |y j| = y j := by
          simp only [sgn]; split_ifs with h
          · simp [abs_of_nonneg h]
          · simp [abs_of_neg (not_le.mp h)]
        have h2 : y j = xB j - xA j := rfl
        rw [h2] at this
        exact_mod_cast this
      have hpos' : |((y j : ℤ) : ℝ)| ≠ 0 := by rw [← Int.cast_abs]; exact hpos
      push_cast at hsy ⊢
      rw [← hsy]
      field_simp
  set G : Fin K → ℝ := fun t => ∑ j, ((1 - θ t j) * α j + θ t j * β j) with hG
  have hval : ∀ t, valueFn A f r M z0 ≤ (G t : EReal) := by
    intro t
    refine le_trans (sInf_le ⟨xt t, hmvt t, rfl⟩) ?_
    apply eval_le
    intro j
    have hcv := coord_convex f j (xA j) (xB j) (α j) (β j) (θ t j) (hαj j) (hβj j)
      (hθ t j).1 (hθ t j).2
    have : castVec (xt t) j = (xA j : ℝ) + θ t j * ((xB j : ℝ) - xA j) := hpt t j
    rw [this]; exact hcv
  have hθsum : ∀ j, ∑ t, θ t j = p := by
    intro j
    by_cases hyj : y j = 0
    · simp only [θ, hyj, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    · simp only [θ, hyj, if_false]
      rw [← Finset.sum_div]
      have hpos : ((|y j| : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (abs_pos.mpr hyj).ne'
      rw [div_eq_iff hpos]
      have := hSsum j
      exact_mod_cast this
  have hGsum : ∑ t, G t = K * ∑ j, α j + p * (∑ j, β j - ∑ j, α j) := by
    simp only [hG]
    rw [Finset.sum_comm]
    have : ∀ j, ∑ t, ((1 - θ t j) * α j + θ t j * β j) = K * α j + p * (β j - α j) := by
      intro j
      have e1 : ∀ t, (1 - θ t j) * α j + θ t j * β j = α j + θ t j * (β j - α j) := fun t => by ring
      simp only [e1, Finset.sum_add_distrib, ← Finset.sum_mul, hθsum j, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
  obtain ⟨t0, _, ht0⟩ := Finset.exists_min_image Finset.univ G Finset.univ_nonempty
  have hKG : (K : ℝ) * G t0 ≤ ∑ t, G t := by
    have : ∑ t : Fin K, G t0 ≤ ∑ t, G t := Finset.sum_le_sum (fun t _ => ht0 t (Finset.mem_univ _))
    simpa using this
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hGb : G t0 ≤ a * (∑ j, α j) + (1 - a) * ∑ j, β j := by
    rw [hGsum] at hKG
    have h2 : G t0 ≤ (K * ∑ j, α j + p * (∑ j, β j - ∑ j, α j)) / K := by
      rw [le_div_iff₀ hKr]; linarith
    have h1 : G t0 ≤ ∑ j, α j + ((p : ℝ) / K) * (∑ j, β j - ∑ j, α j) := by
      calc G t0 ≤ _ := h2
        _ = _ := by field_simp
    rw [hpKr] at h1; linarith
  refine le_trans (hval t0) (EReal.coe_le_coe_iff.mpr ?_)
  nlinarith
end Two
section Back
variable {m n : ℕ}
noncomputable def indic (x : Fin n → ℤ) : SepConvexExt n where
  coord j t := if 0 ≤ t ∧ t ≤ (x j : ℝ) then 0 else ⊤
  no_bot j t := by split_ifs <;> simp
  convex_epi j := by
    have : {q : ℝ × ℝ | (if 0 ≤ q.1 ∧ q.1 ≤ (x j : ℝ) then (0 : EReal) else ⊤) ≤ (q.2 : EReal)} =
        {q | 0 ≤ q.1 ∧ q.1 ≤ (x j : ℝ) ∧ 0 ≤ q.2} := by
      ext q; simp only [Set.mem_setOf_eq]; split_ifs with h
      · simp [h, EReal.coe_nonneg]
      · simp only [top_le_iff, EReal.coe_ne_top, false_iff]; tauto
    rw [this]
    intro q1 h1 q2 h2 a b ha hb hab
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at *
    obtain ⟨h11, h12, h13⟩ := h1
    obtain ⟨h21, h22, h23⟩ := h2
    refine ⟨by positivity, ?_, by positivity⟩
    nlinarith
lemma indic_eval_ne_top (x y : Fin n → ℤ) (h : (indic x).eval (castVec y) ≠ ⊤) :
    ∀ j, 0 ≤ y j ∧ y j ≤ x j := by
  intro j
  have := coord_ne_top (indic x) (castVec y) h j
  simp only [indic, castVec] at this
  split_ifs at this with hc
  · exact ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩
  · exact absurd rfl this
lemma indic_eval_zero (x y : Fin n → ℤ) (h : ∀ j, 0 ≤ y j ∧ y j ≤ x j) :
    (indic x).eval (castVec y) = 0 := by
  unfold SepConvexExt.eval
  apply Finset.sum_eq_zero
  intro j _
  simp only [indic, castVec]
  rw [if_pos ⟨by exact_mod_cast (h j).1, by exact_mod_cast (h j).2⟩]
lemma peel {M : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (H : ∀ (f : SepConvexExt n) (r : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ)),
      Module.finrank ℝ L.direction = 1 →
        ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ L})
    (b : Fin m → ℤ) (k : ℕ) (hk : 1 ≤ k) (x : Fin n → ℤ) (hx0 : ∀ j, 0 ≤ x j)
    (hx : mv A x = ((k * M : ℕ) : ℤ) • b) :
    ∃ x' : Fin n → ℤ, (∀ j, 0 ≤ x' j ∧ x' j ≤ x j) ∧ mv A x' = (M : ℤ) • b := by
  classical
  by_cases hb : b = 0
  · refine ⟨0, fun j => ⟨le_refl _, hx0 j⟩, ?_⟩
    subst hb; funext i; simp [mv]
  set L : AffineSubspace ℝ (Fin m → ℝ) := AffineSubspace.mk' 0 (Submodule.span ℝ {castVec b})
    with hLdef
  have hbne : castVec b ≠ 0 := by
    intro h; apply hb; apply castVec_injective; rw [h]; funext i; simp [castVec]
  have hL : Module.finrank ℝ L.direction = 1 := by
    rw [hLdef, AffineSubspace.direction_mk']; exact finrank_span_singleton hbne
  obtain ⟨F, hFc, hF⟩ := H (indic x) 0 L hL
  have hcv : ∀ c : ℤ, castVec (c • b) = (c : ℝ) • castVec b := by
    intro c; funext i; simp [castVec]
  have memL : ∀ c : ℤ, castVec (c • b) ∈ L := by
    intro c
    rw [hLdef, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, hcv]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have h0 : valueFn A (indic x) 0 M 0 ≤ 0 := by
    refine sInf_le ⟨0, ?_, ?_⟩
    · funext i; simp
    · rw [indic_eval_zero x 0 (fun j => ⟨le_refl _, hx0 j⟩)]
  have hkb : valueFn A (indic x) 0 M ((k : ℤ) • b) ≤ 0 := by
    refine sInf_le ⟨x, ?_, ?_⟩
    · funext i
      have := congrFun hx i
      simp only [mv, Pi.smul_apply, smul_eq_mul] at this
      show ∑ j, A i j * x j = (0 : Fin m → ℤ) i + M • (((k : ℤ) • b) i)
      rw [this, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
      push_cast; ring
    · rw [indic_eval_zero x x (fun j => ⟨hx0 j, le_refl _⟩)]
  have e0 : F (castVec (0 : Fin m → ℤ)) ≤ ((0 : ℝ) : EReal) := by
    rw [hF 0 (by simpa using memL 0)]; simpa using h0
  have ek : F (castVec ((k : ℤ) • b)) ≤ ((0 : ℝ) : EReal) := by
    rw [hF _ (memL k)]; simpa using hkb
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have := hFc (show (castVec (0 : Fin m → ℤ), (0 : ℝ)) ∈ {q | F q.1 ≤ (q.2 : EReal)} from e0)
    (show (castVec ((k : ℤ) • b), (0 : ℝ)) ∈ {q | F q.1 ≤ (q.2 : EReal)} from ek)
    (a := 1 - 1 / (k : ℝ)) (b := 1 / (k : ℝ))
    (by rw [sub_nonneg, div_le_one hkr]; exact_mod_cast hk) (by positivity) (by ring)
  have hpt : ((1 - 1 / (k : ℝ)) • (castVec (0 : Fin m → ℤ), (0 : ℝ)) +
      (1 / (k : ℝ)) • (castVec ((k : ℤ) • b), (0 : ℝ)) : (Fin m → ℝ) × ℝ) =
      (castVec ((1 : ℤ) • b), 0) := by
    rw [hcv, hcv]
    ext i
    · simp [castVec]; field_simp
    · simp
  rw [hpt] at this
  simp only [Set.mem_setOf_eq] at this
  rw [hF _ (memL 1), one_smul] at this
  have hlt : valueFn A (indic x) 0 M b < 1 := lt_of_le_of_lt this (by simp)
  unfold valueFn at hlt
  obtain ⟨v, ⟨x', hx', hv⟩, hvlt⟩ := sInf_lt_iff.mp hlt
  subst hv
  refine ⟨x', indic_eval_ne_top x x' (ne_top_of_lt (lt_of_lt_of_le hvlt le_top)) , ?_⟩
  · funext i
    have := congrFun hx' i
    change ∑ j, A i j * x' j = (0 : Fin m → ℤ) i + M • b i at this
    show ∑ j, A i j * x' j = (M : ℤ) * b i
    rw [this, Pi.zero_apply, zero_add, nsmul_eq_mul]
lemma decomp {M : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (H : ∀ (f : SepConvexExt n) (r : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ)),
      Module.finrank ℝ L.direction = 1 →
        ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ L})
    (b : Fin m → ℤ) : ∀ k : ℕ, ∀ x : Fin n → ℤ, (∀ j, 0 ≤ x j) →
      mv A x = (((k + 1) * M : ℕ) : ℤ) • b →
      ∃ xs : Fin (k + 1) → Fin n → ℤ, (∀ i, (∀ j, 0 ≤ xs i j) ∧ mv A (xs i) = (M : ℤ) • b) ∧
        x = ∑ i, xs i := by
  intro k
  induction k with
  | zero =>
    intro x hx0 hx
    refine ⟨fun _ => x, fun _ => ⟨hx0, by simpa using hx⟩, by simp⟩
  | succ k ih =>
    intro x hx0 hx
    obtain ⟨x', hx'b, hx'⟩ := peel H b (k + 2) (by omega) x hx0 hx
    have hr0 : ∀ j, 0 ≤ (x - x') j := fun j => by simp [(hx'b j).2]
    have hr : mv A (x - x') = (((k + 1) * M : ℕ) : ℤ) • b := by
      have e : mv A (x - x') = mv A x - mv A x' := by
        funext i; simp [mv, mul_sub, Finset.sum_sub_distrib]
      rw [e, hx, hx']
      funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    obtain ⟨xs, hxs, hsum⟩ := ih (x - x') hr0 hr
    refine ⟨Fin.cons x' xs, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; exact ⟨fun j => (hx'b j).1, hx'⟩
      · simp only [Fin.cons_succ]; exact hxs i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hsum]; abel
theorem idp_of_ext (cls : MatrixClass) (M : ℕ)
    (H : ∀ m n (A : Matrix (Fin m) (Fin n) ℤ), (⟨m, n, A⟩ : SizedMatrix) ∈ cls →
      ∀ (f : SepConvexExt n) (r : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ)),
        Module.finrank ℝ L.direction = 1 →
          ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ L}) :
    IDPAfterDilation cls M := by
  intro m n A hA b k x hx
  change castVec x ∈ (k : ℝ) • ((M : ℝ) • Pb A b) at hx
  change ∃ xs : Fin k → Fin n → ℤ, (∀ j, castVec (xs j) ∈ (M : ℝ) • Pb A b) ∧ x = ∑ j, xs j
  by_cases hne : (Pb A b).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hx; simp at hx
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0
    simp only [Nat.cast_zero, Set.zero_smul_set hne, smul_zero] at hx
    have hx0 : x = 0 := by
      apply castVec_injective
      rw [Set.mem_zero] at hx; rw [hx]; funext i; simp [castVec]
    refine ⟨fun _ => 0, fun _ => ?_, by simp [hx0]⟩
    simp only [Nat.cast_zero, Set.zero_smul_set hne, Set.mem_zero]
    funext i; simp [castVec]
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
    have hQ : ((M : ℝ) • Pb A b).Nonempty := hne.smul_set
    simp only [Nat.cast_zero, Set.zero_smul_set hQ, Set.mem_zero] at hx
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    apply castVec_injective; rw [hx]; funext i; simp [castVec]
  rw [smul_smul, show ((k : ℝ) * (M : ℝ)) = ((k * M : ℕ) : ℝ) by push_cast; ring,
    mem_smul_Pb_int A b (Nat.mul_pos hkpos hMpos)] at hx
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨xs, hxs, hsum⟩ := decomp (H m n A hA) b k' x hx.1 hx.2
  refine ⟨xs, fun i => (mem_smul_Pb_int A b hMpos (xs i)).mpr (hxs i), hsum⟩
end Back
end FourBlockIP.FPT.L4
open FourBlockIP.FPT FourBlockIP.FPT.L4 in
theorem L4_solution_unused (cls : MatrixClass) (M : ℕ) (hcls : ClosedUnderInvertingColumns cls) :
    IDPAfterDilation cls M ↔
      ∀ m n (A : Matrix (Fin m) (Fin n) ℤ), (⟨m,n,A⟩ : SizedMatrix) ∈ cls →
        ∀ (f : SepConvexExt n) (r : Fin m → ℤ)
          (L : AffineSubspace ℝ (Fin m → ℝ)), Module.finrank ℝ L.direction = 1 →
          ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ L} := by
  constructor
  · intro hIDP m n A hA f r L hL
    exact ext_of_multi _ _ (multi_of_two _ L hL (twoPoint_of_IDP hIDP hcls hA f r))
  · intro H
    exact idp_of_ext cls M H
section
namespace IDPDilation.OLAux
open FourBlockIP.FPT FourBlockIP.FPT.L4
theorem observation_5 (cls : MatrixClass) (M : ℕ) (hM : 0 < M) (hIDP : IDPAfterDilation cls M)
    (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (x : Fin n → ℤ) (k : ℕ) (hk : 0 < k) (b : Fin m → ℤ)
    (hx : (fun i => ∑ j, A i j * x j) = ((k * M : ℕ) : ℤ) • b) :
    ∃ xs : Fin k → Fin n → ℤ, (∀ i j, 0 ≤ xs i j * x j ∧ |xs i j| ≤ |x j|) ∧
      (∀ i, (fun a => ∑ j, A a j * xs i j) = (M : ℤ) • b) ∧ ∑ i, xs i = x := by
  obtain ⟨w, hw0, hwsum, hwA⟩ := obs5 hIDP hcls hM hA k hk b x hx
  refine ⟨fun i j => sgn x j * w i j, ?_, ?_, ?_⟩
  · intro i j
    have h1 := hw0 i j
    have h2 : w i j ≤ |x j| := by
      rw [← hwsum j]
      exact Finset.single_le_sum (f := fun i => w i j) (fun i _ => hw0 i j) (Finset.mem_univ i)
    simp only [sgn]
    split_ifs with h
    · rw [abs_of_nonneg h] at h2
      refine ⟨by nlinarith, ?_⟩
      rw [one_mul, abs_of_nonneg h1, abs_of_nonneg h]; exact h2
    · push Not at h
      rw [abs_of_neg h] at h2
      refine ⟨by nlinarith, ?_⟩
      rw [abs_of_neg h, neg_one_mul, abs_neg, abs_of_nonneg h1]; exact h2
  · intro i; exact hwA i
  · funext j
    rw [Finset.sum_apply]
    rw [← Finset.mul_sum, hwsum j]
    simp only [sgn]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
theorem pairwise_average (cls : MatrixClass) (M : ℕ) (hM : 0 < M) (hIDP : IDPAfterDilation cls M)
    (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (r z : Fin m → ℤ) (xA xB : Fin n → ℤ)
    (hxA : (fun i => ∑ j, A i j * xA j) = r + (M : ℤ) • (-z))
    (hxB : (fun i => ∑ j, A i j * xB j) = r + (M : ℤ) • z) :
    ∃ yA yB : Fin n → ℤ, (fun i => ∑ j, A i j * yA j) = r ∧ (fun i => ∑ j, A i j * yB j) = r ∧
      yA + yB = xA + xB ∧
      ∀ j, (min (xA j) (xB j) ≤ yA j ∧ yA j ≤ max (xA j) (xB j)) ∧
        (min (xA j) (xB j) ≤ yB j ∧ yB j ≤ max (xA j) (xB j)) := by
  have hy : (fun i => ∑ j, A i j * (xB - xA) j) = ((2 * M : ℕ) : ℤ) • z := by
    funext i
    have h1 := congrFun hxA i
    have h2 := congrFun hxB i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.sub_apply] at h1 h2 ⊢
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]
    push_cast; ring
  obtain ⟨ys, hconf, hAys, hsum⟩ :=
    observation_5 cls M hM hIDP hcls A hA (xB - xA) 2 (by norm_num) z hy
  refine ⟨xA + ys 0, xB - ys 0, ?_, ?_, ?_, ?_⟩
  · funext i
    have h1 := congrFun hxA i
    have h3 := congrFun (hAys 0) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h1 h3 ⊢
    simp only [mul_add, Finset.sum_add_distrib, h1, h3]; ring
  · have h01 : ys 0 + ys 1 = xB - xA := by rw [← hsum, Fin.sum_univ_two]
    funext i
    have h2 := congrFun hxB i
    have h3 := congrFun (hAys 1) i
    have e : xB - ys 0 = xA + ys 1 := by rw [← sub_eq_iff_eq_add'.mpr h01.symm]; abel
    rw [e]
    have h1 := congrFun hxA i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h1 h3 ⊢
    simp only [mul_add, Finset.sum_add_distrib, h1, h3]; ring
  · abel
  · intro j
    have := hconf 0 j
    simp only [Pi.sub_apply] at this
    obtain ⟨c1, c2⟩ := this
    simp only [Pi.add_apply, Pi.sub_apply]
    rcases le_total (xA j) (xB j) with h | h
    · rw [min_eq_left h, max_eq_right h]
      rw [abs_of_nonneg (by linarith : (0:ℤ) ≤ xB j - xA j)] at c2
      have : 0 ≤ ys 0 j := by
        rcases lt_or_eq_of_le h with h' | h'
        · nlinarith
        · have hb := abs_le.mp c2; linarith [hb.1]
      have hab := le_abs_self (ys 0 j)
      constructor <;> constructor <;> linarith
    · rw [min_eq_right h, max_eq_left h]
      rw [abs_of_nonpos (by linarith : xB j - xA j ≤ 0)] at c2
      have : ys 0 j ≤ 0 := by
        rcases lt_or_eq_of_le h with h' | h'
        · nlinarith
        · have hb := abs_le.mp c2; linarith [hb.2]
      have hab := neg_abs_le (ys 0 j)
      constructor <;> constructor <;> linarith
end IDPDilation.OLAux
end
section
open scoped Pointwise
namespace IDPDilation.DAAux
open FourBlockIP.FPT
theorem sum_mem_smul_of_convex {n : ℕ} {Q : Set (Fin n → ℝ)} (hQ : Convex ℝ Q) (c : ℕ) (hc : 0 < c)
    (q : Fin c → Fin n → ℝ) (hq : ∀ t, q t ∈ Q) : ∑ t, q t ∈ (c : ℝ) • Q := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hcR.ne']
  have : (c : ℝ)⁻¹ • ∑ t, q t = ∑ t, (c : ℝ)⁻¹ • q t := Finset.smul_sum
  rw [this]
  apply hQ.sum_mem
  · intro t _; positivity
  · simp [Finset.card_univ, Fintype.card_fin]; field_simp
  · intro t _; exact hq t
theorem idp_mul (cls : MatrixClass) (N c : ℕ) (hc : 0 < c) (h : IDPAfterDilation cls N) :
    IDPAfterDilation cls (c * N) := by
  intro m n A hA b
  have hP := h m n A hA b
  set P : Set (Fin n → ℝ) := {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
        (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b} with hPdef
  have hPc : Convex ℝ P := by
    intro x hx y hy a b' ha hb hab
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hx.1 j; have := hy.1 j; positivity
    · funext i
      have e1 := congrFun hx.2 i; have e2 := congrFun hy.2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
      have : ∑ j, (A i j : ℝ) * (a * x j + b' * y j) =
          a * ∑ j, (A i j : ℝ) * x j + b' * ∑ j, (A i j : ℝ) * y j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [this, e1, e2, ← add_mul, hab, one_mul]
  have hQc : Convex ℝ ((N : ℝ) • P) := hPc.smul _
  intro k x hx
  have hx' : castVec x ∈ ((k * c : ℕ) : ℝ) • ((N : ℝ) • P) := by
    rw [smul_smul]; push_cast at hx ⊢; rw [smul_smul] at hx; rwa [mul_assoc]
  obtain ⟨xs, hxs, hsum⟩ := hP (k * c) x hx'
  refine ⟨fun l => ∑ t : Fin c, xs (finProdFinEquiv (l, t)), ?_, ?_⟩
  · intro l
    have := sum_mem_smul_of_convex hQc c hc (fun t => castVec (xs (finProdFinEquiv (l, t))))
      (fun t => hxs _)
    have hcv : castVec (∑ t : Fin c, xs (finProdFinEquiv (l, t))) =
        ∑ t, castVec (xs (finProdFinEquiv (l, t))) := by
      funext j; simp [castVec, Finset.sum_apply]
    rw [hcv]
    push_cast
    rw [smul_smul] at this
    exact this
  · rw [hsum, ← Finset.sum_product', ← (finProdFinEquiv).sum_comp]
    simp [Finset.univ_product_univ]
theorem dyadic_averaging (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (r : Fin m → ℤ) (ℓ : ℕ)
    (x : (Fin ℓ → Bool) → Fin n → ℤ) (z : (Fin ℓ → Bool) → Fin m → ℤ) (hz : ∑ s, z s = 0)
    (hx : ∀ s, (fun i => ∑ j, A i j * x s j) = r + ((2 ^ ℓ * N : ℕ) : ℤ) • z s) :
    ∃ y : (Fin ℓ → Bool) → Fin n → ℤ, (∀ s, (fun i => ∑ j, A i j * y s j) = r) ∧
      ∑ s, y s = ∑ s, x s ∧
      ∀ j (lo hi : ℤ), (∀ s, lo ≤ x s j ∧ x s j ≤ hi) → ∀ s, lo ≤ y s j ∧ y s j ≤ hi := by
  classical
  induction ℓ generalizing r with
  | zero =>
    refine ⟨x, fun s => ?_, rfl, fun j lo hi h s => h s⟩
    have hs : ∀ s' : Fin 0 → Bool, s' = s := fun s' => funext (fun i => i.elim0)
    have : z s = 0 := by
      rw [← hz, Fintype.sum_eq_single s (fun s' h' => absurd (hs s') h')]
    rw [hx s, this]; simp
  | succ ℓ ih =>
    set M' : ℕ := 2 ^ ℓ * N with hM'
    have hM'pos : 0 < M' := Nat.mul_pos (by positivity) hN
    have hIDP' : IDPAfterDilation cls M' := idp_mul cls N (2 ^ ℓ) (by positivity) hIDP
    let s0 : (Fin ℓ → Bool) → (Fin (ℓ + 1) → Bool) := fun t => Fin.cons false t
    let s1 : (Fin ℓ → Bool) → (Fin (ℓ + 1) → Bool) := fun t => Fin.cons true t
    have hsplit : ∀ (F : (Fin (ℓ + 1) → Bool) → Fin n → ℤ), ∑ s, F s = ∑ t, (F (s0 t) + F (s1 t)) := by
      intro F
      rw [← (Fin.consEquiv (fun _ : Fin (ℓ + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Fin.consEquiv]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun t _ => add_comm _ _)
    have hsplitz : ∀ (F : (Fin (ℓ + 1) → Bool) → Fin m → ℤ), ∑ s, F s = ∑ t, (F (s0 t) + F (s1 t)) := by
      intro F
      rw [← (Fin.consEquiv (fun _ : Fin (ℓ + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Fin.consEquiv]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun t _ => add_comm _ _)
    set w : (Fin ℓ → Bool) → Fin m → ℤ := fun t => z (s0 t) + z (s1 t) with hw
    have hwsum : ∑ t, w t = 0 := by rw [← hsplitz z]; exact hz
    have hpair : ∀ t, ∃ y0 y1 : Fin n → ℤ,
        (fun i => ∑ j, A i j * y0 j) = r + ((M' : ℕ) : ℤ) • w t ∧
        (fun i => ∑ j, A i j * y1 j) = r + ((M' : ℕ) : ℤ) • w t ∧
        y0 + y1 = x (s0 t) + x (s1 t) ∧
        ∀ j, (min (x (s0 t) j) (x (s1 t) j) ≤ y0 j ∧ y0 j ≤ max (x (s0 t) j) (x (s1 t) j)) ∧
          (min (x (s0 t) j) (x (s1 t) j) ≤ y1 j ∧ y1 j ≤ max (x (s0 t) j) (x (s1 t) j)) := by
      intro t
      have e2 : ((2 ^ (ℓ + 1) * N : ℕ) : ℤ) = 2 * (M' : ℤ) := by rw [hM']; push_cast; ring
      apply IDPDilation.OLAux.pairwise_average cls M' hM'pos hIDP' hcls A hA
        (r + ((M' : ℕ) : ℤ) • w t) (z (s1 t) - z (s0 t))
      · rw [hx (s0 t), e2]; funext i; simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.neg_apply, Pi.sub_apply]; ring
      · rw [hx (s1 t), e2]; funext i; simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.sub_apply]; ring
    choose y0 y1 hy0 hy1 hysum hybd using hpair
    obtain ⟨g0, hg0, hg0s, hg0b⟩ := ih r y0 w hwsum hy0
    obtain ⟨g1, hg1, hg1s, hg1b⟩ := ih r y1 w hwsum hy1
    let y : (Fin (ℓ + 1) → Bool) → Fin n → ℤ := fun s => if s 0 then g1 (Fin.tail s) else g0 (Fin.tail s)
    have hy_s0 : ∀ t, y (s0 t) = g0 t := by intro t; simp [y, s0]
    have hy_s1 : ∀ t, y (s1 t) = g1 t := by intro t; simp [y, s1]
    have hcover : ∀ s : Fin (ℓ + 1) → Bool, s = s0 (Fin.tail s) ∨ s = s1 (Fin.tail s) := by
      intro s
      cases h : s 0
      · left; simp only [s0]; rw [← h]; exact (Fin.cons_self_tail s).symm
      · right; simp only [s1]; rw [← h]; exact (Fin.cons_self_tail s).symm
    refine ⟨y, ?_, ?_, ?_⟩
    · intro s
      rcases hcover s with h | h <;> rw [h]
      · rw [hy_s0]; exact hg0 _
      · rw [hy_s1]; exact hg1 _
    · rw [hsplit y, hsplit x]
      simp only [hy_s0, hy_s1]
      rw [Finset.sum_add_distrib, hg0s, hg1s, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun t _ => hysum t)
    · intro j lo hi hb
      have h0 : ∀ t, lo ≤ y0 t j ∧ y0 t j ≤ hi := by
        intro t
        obtain ⟨⟨a1, a2⟩, _⟩ := hybd t j
        have b0 := hb (s0 t); have b1 := hb (s1 t)
        constructor
        · exact le_trans (le_min b0.1 b1.1) a1
        · exact le_trans a2 (max_le b0.2 b1.2)
      have h1 : ∀ t, lo ≤ y1 t j ∧ y1 t j ≤ hi := by
        intro t
        obtain ⟨_, ⟨a1, a2⟩⟩ := hybd t j
        have b0 := hb (s0 t); have b1 := hb (s1 t)
        constructor
        · exact le_trans (le_min b0.1 b1.1) a1
        · exact le_trans a2 (max_le b0.2 b1.2)
      intro s
      rcases hcover s with h | h <;> rw [h]
      · rw [hy_s0]; exact hg0b j lo hi h0 _
      · rw [hy_s1]; exact hg1b j lo hi h1 _
end IDPDilation.DAAux
end
section
open Matrix
namespace FourBlockIP.FPT.L5
def Conf {τ : Type*} (y x : τ → ℤ) : Prop := ∀ j, 0 ≤ y j * x j ∧ |y j| ≤ |x j|
def GraverDecomp {ρ τ : Type*} [Fintype τ] (A : Matrix ρ τ ℤ) (U : ℕ) : Prop :=
  ∀ x : τ → ℤ, A *ᵥ x = 0 → ∃ gs : List (τ → ℤ),
    (∀ g ∈ gs, A *ᵥ g = 0 ∧ Conf g x ∧ ∀ j, |g j| ≤ (U : ℤ)) ∧ gs.sum = x
def IDPInt {σ τ : Type*} [Fintype τ] (D : Matrix σ τ ℤ) (N : ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (b : σ → ℤ) (x : τ → ℤ), 0 ≤ x → D *ᵥ x = ((k * N : ℕ) : ℤ) • b →
    ∃ xs : Fin k → τ → ℤ, (∀ i, 0 ≤ xs i ∧ D *ᵥ xs i = (N : ℤ) • b) ∧ ∑ i, xs i = x
def lcmUpTo (K : ℕ) : ℕ := (Finset.Icc 1 K).lcm id
def kbar (r U : ℕ) : ℕ := (2 * (4 * r + 1) * U + 1) ^ r
def Mprime (K : ℕ) : ℕ := K * lcmUpTo K
end FourBlockIP.FPT.L5
end
section
open Matrix
namespace FourBlockIP.FPT.L5.K3
theorem conf_iff (a b : ℤ) :
    (0 ≤ a * b ∧ |a| ≤ |b|) ↔ ((0 ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb] at h2; exact Or.inl ⟨ha, h2⟩
    · rcases eq_or_lt_of_le ha with h | h
      · right; omega
      · have : b = 0 := by nlinarith
        subst this; simp at h2; omega
    · rcases eq_or_lt_of_le ha with h | h
      · left; omega
      · have : b = 0 := by nlinarith
        subst this; simp at h2; omega
    · rw [abs_of_nonpos ha, abs_of_nonpos hb] at h2; exact Or.inr ⟨by linarith, ha⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨mul_nonneg h1 (by linarith), by
        rw [abs_of_nonneg h1, abs_of_nonneg (by linarith : (0:ℤ) ≤ b)]; exact h2⟩
    · exact ⟨mul_nonneg_of_nonpos_of_nonpos h2 (by linarith), by
        rw [abs_of_nonpos h2, abs_of_nonpos (by linarith : b ≤ 0)]; linarith⟩
theorem conf_iff' {τ : Type*} (y x : τ → ℤ) :
    Conf y x ↔ ∀ j, (0 ≤ y j ∧ y j ≤ x j) ∨ (x j ≤ y j ∧ y j ≤ 0) := by
  simp only [Conf, conf_iff]
theorem conf_trans {τ : Type*} {g y x : τ → ℤ} (h1 : Conf g y) (h2 : Conf y x) : Conf g x := by
  rw [conf_iff'] at *
  intro j; have := h1 j; have := h2 j; omega
theorem conf_sub {τ : Type*} {y x : τ → ℤ} (h : Conf y x) : Conf (x - y) x := by
  rw [conf_iff'] at *
  intro j; have := h j; simp only [Pi.sub_apply]; omega
theorem conf_refl {τ : Type*} (x : τ → ℤ) : Conf x x := by
  rw [conf_iff']; intro j; omega
section
variable {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq τ]
theorem minimal_bound (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ))
    (x : τ → ℤ) (hx : A *ᵥ x = 0)
    (hmin : ∀ y, A *ᵥ y = 0 → Conf y x → y ≠ 0 → y = x) :
    ∑ j, (x j).natAbs ≤ (2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ := by
  classical
  by_contra hlt
  push Not at hlt
  set T := ∑ j, (x j).natAbs with hT
  set S := Σ j : τ, Fin (x j).natAbs
  have hS : Fintype.card S = T := by simp [S, Fintype.card_sigma, hT]
  set e : Fin T ≃ S := (Fintype.equivFinOfCardEq hS).symm
  set sg : τ → ℤ := fun j => Int.sign (x j)
  set vZ : Fin T → ρ → ℤ := fun k r => A r (e k).1 * sg (e k).1
  set v : Fin T → (ρ → ℝ) := fun k r => (vZ k r : ℝ)
  have hvZsum : ∀ r, ∑ k, vZ k r = 0 := by
    intro r
    have h1 : ∑ k, vZ k r = ∑ s : S, A r s.1 * sg s.1 := by
      exact Equiv.sum_comp e (fun s : S => A r s.1 * sg s.1)
    rw [h1]
    have h2 : ∑ s : S, A r s.1 * sg s.1 = ∑ j : τ, ∑ _f : Fin (x j).natAbs, A r j * sg j :=
      Fintype.sum_sigma (fun s : S => A r s.1 * sg s.1)
    rw [h2]
    have h3 : ∑ j : τ, ∑ _f : Fin (x j).natAbs, A r j * sg j = (A *ᵥ x) r := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro j _
      have := Int.sign_mul_natAbs (x j)
      simp only [sg]; linear_combination (A r j) * this
    rw [h3, hx]; rfl
  have hvsum : ∑ k, v k = 0 := by
    funext r; simp only [Finset.sum_apply, v, Pi.zero_apply]
    rw [← Int.cast_sum, hvZsum r]; simp
  have hvZb : ∀ k r, |vZ k r| ≤ (Δ : ℤ) := by
    intro k r
    simp only [vZ, sg, abs_mul]
    have : |Int.sign (x (e k).1)| ≤ 1 := by
      rcases Int.sign_trichotomy (x (e k).1) with h | h | h <;> rw [h] <;> simp
    have h0 := hA r (e k).1
    calc |A r (e k).1| * |Int.sign (x (e k).1)| ≤ Δ * 1 := by
          apply mul_le_mul h0 this (abs_nonneg _) (by positivity)
      _ = Δ := by ring
  have hvnorm : ∀ k, ‖v k‖ ≤ (Δ : ℝ) := by
    intro k
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r; simp only [v, Real.norm_eq_abs]
    rw [← Int.cast_abs]; exact_mod_cast hvZb k r
  set m := Fintype.card ρ
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin T), ∀ k : ℕ, 1 ≤ k → k ≤ T →
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < k), v (σ j)‖ ≤ (m : ℝ) * Δ := by
    rcases Nat.eq_zero_or_pos Δ with hΔ | hΔ
    · refine ⟨1, fun k _ _ => ?_⟩
      have hv0 : ∀ j, v j = 0 := by
        intro j; have := hvnorm j; rw [hΔ] at this; simpa using this
      simp [hv0]; positivity
    · have hdim : Module.finrank ℝ (ρ → ℝ) = m := Module.finrank_fintype_fun_eq_card ℝ
      have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
      obtain ⟨σ, hσ⟩ := IPProximity.Eisenbrand.steinitz hdim (fun k => (Δ : ℝ)⁻¹ • v k)
        (by rw [← Finset.smul_sum, hvsum, smul_zero])
        (by
          intro k; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr]
          rw [inv_mul_le_iff₀ hΔr, mul_one]; exact hvnorm k)
      refine ⟨σ, fun k h1 h2 => ?_⟩
      have := hσ k h1 h2
      rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr,
        inv_mul_le_iff₀ hΔr] at this
      linarith
  set p : Fin T → ρ → ℤ := fun k r =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), vZ (σ i) r
  have hpb : ∀ k r, |p k r| ≤ ((m * Δ : ℕ) : ℤ) := by
    intro k r
    have h := hσ (k.val + 1) (by omega) (by omega)
    have hf : Finset.univ.filter (fun j : Fin T => (j : ℕ) < k.val + 1) =
        Finset.univ.filter (fun i : Fin T => i ≤ k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hf] at h
    set F : ρ → ℝ := ∑ j ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), v (σ j) with hF
    have h2 : ‖F r‖ ≤ (m : ℝ) * Δ := (norm_le_pi_norm F r).trans h
    rw [hF] at h2
    rw [Finset.sum_apply, Real.norm_eq_abs] at h2
    simp only [v] at h2
    rw [← Int.cast_sum, ← Int.cast_abs] at h2
    apply (Int.cast_le (R := ℝ)).mp
    calc _ ≤ (m : ℝ) * Δ := h2
      _ = _ := by push_cast; ring
  set Bd : ℤ := ((m * Δ : ℕ) : ℤ)
  set box : Finset (ρ → ℤ) := Fintype.piFinset (fun _ : ρ => Finset.Icc (-Bd) Bd)
  have hbox : box.card = (2 * m * Δ + 1) ^ m := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
    congr 1
    simp only [Bd]; push_cast
    have : (↑m * ↑Δ + 1 - -(↑m * ↑Δ) : ℤ) = ((2 * m * Δ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hcard : box.card < (Finset.univ : Finset (Fin T)).card := by
    rw [hbox, Finset.card_univ, Fintype.card_fin]; exact hlt
  have hmaps : Set.MapsTo p (Finset.univ : Finset (Fin T)) box := by
    intro k _
    simp only [box, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
      Finset.coe_Icc, Set.mem_Icc, forall_const]
    intro r; have := hpb k r; rw [abs_le] at this; exact this
  obtain ⟨k1, -, k2, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hT0 : 0 < T := by
    have : 0 < (2 * m * Δ + 1) ^ m := by positivity
    omega
  obtain ⟨a, b, hab, hpab⟩ : ∃ a b : Fin T, a < b ∧ p a = p b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k1, k2, h, heq⟩
    · exact ⟨k2, k1, h, heq.symm⟩
  set W := Finset.univ.filter (fun i : Fin T => a < i ∧ i ≤ b)
  have hWsum : ∀ r, ∑ i ∈ W, vZ (σ i) r = 0 := by
    intro r
    have hu : Finset.univ.filter (fun i : Fin T => i ≤ b) =
        Finset.univ.filter (fun i : Fin T => i ≤ a) ∪ W := by
      ext i; simp only [W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_def, Fin.lt_def]; have := Fin.lt_def.mp hab; omega
    have hd : Disjoint (Finset.univ.filter (fun i : Fin T => i ≤ a)) W := by
      rw [Finset.disjoint_left]; intro i hi hi'
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def] at hi hi'
      omega
    have h1 : p b r = p a r + ∑ i ∈ W, vZ (σ i) r := by
      simp only [p]; rw [hu, Finset.sum_union hd]
    rw [hpab] at h1; linarith
  set φ : Fin T → τ := fun i => (e (σ i)).1
  set cnt : τ → ℕ := fun j => (W.filter (fun i => φ i = j)).card
  have hfull : ∀ j, (Finset.univ.filter (fun i : Fin T => φ i = j)).card = (x j).natAbs := by
    intro j
    rw [← Fintype.card_subtype]
    have e1 : {i : Fin T // φ i = j} ≃ {s : S // s.1 = j} :=
      Equiv.subtypeEquiv ((σ.trans e)) (fun i => by simp [φ])
    rw [Fintype.card_congr (e1.trans (Equiv.sigmaSubtype j)), Fintype.card_fin]
  have hcnt_le : ∀ j, cnt j ≤ (x j).natAbs := by
    intro j; rw [← hfull j]
    apply Finset.card_le_card; intro i; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  set y : τ → ℤ := fun j => sg j * (cnt j : ℤ)
  have hyker : A *ᵥ y = 0 := by
    funext r
    simp only [mulVec, dotProduct, y, Pi.zero_apply]
    rw [← hWsum r, ← Finset.sum_fiberwise W φ (fun i => vZ (σ i) r)]
    apply Finset.sum_congr rfl; intro j _
    have : ∀ i ∈ W.filter (fun i => φ i = j), vZ (σ i) r = A r j * sg j := by
      intro i hi; simp only [Finset.mem_filter] at hi; simp only [vZ]; rw [← hi.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; simp only [cnt]; ring
  have hyconf : Conf y x := by
    rw [conf_iff']; intro j
    have hc := hcnt_le j
    simp only [y, sg]
    rcases Int.sign_trichotomy (x j) with h | h | h <;> rw [h]
    · have : 0 < x j := Int.sign_eq_one_iff_pos.mp h
      left; constructor <;> omega
    · have : x j = 0 := Int.sign_eq_zero_iff_zero.mp h
      simp [this]
    · have : x j < 0 := Int.sign_eq_neg_one_iff_neg.mp h
      right; constructor <;> omega
  have hy0 : y ≠ 0 := by
    intro h0
    have hbW : b ∈ W := by simp [W, hab]
    have hpos : 1 ≤ cnt (φ b) := by
      apply Finset.card_pos.mpr; exact ⟨b, by simp [hbW]⟩
    have hx0 : x (φ b) ≠ 0 := by have := hcnt_le (φ b); omega
    have := congrFun h0 (φ b)
    simp only [y, sg, Pi.zero_apply] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hx0 (Int.sign_eq_zero_iff_zero.mp h)
    · omega
  have hyx : y ≠ x := by
    intro hyx
    set z : Fin T := ⟨0, hT0⟩
    have hzW : z ∉ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, z]; omega
    have hlt2 : cnt (φ z) < (x (φ z)).natAbs := by
      rw [← hfull (φ z)]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨z, by simp, by simp [hzW]⟩
      · intro i; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have := congrFun hyx (φ z)
    simp only [y, sg] at this
    have h2 := Int.sign_mul_natAbs (x (φ z))
    rcases Int.sign_trichotomy (x (φ z)) with h | h | h <;> rw [h] at this h2 <;> omega
  exact hyx (hmin y hyker hyconf hy0)
end
end FourBlockIP.FPT.L5.K3
namespace FourBlockIP.FPT.L5
open FourBlockIP.FPT.L5.K3 in
theorem graver_decomp {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq τ]
    (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) :
    GraverDecomp A ((2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ) := by
  classical
  intro x
  induction hn : (∑ j, (x j).natAbs) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  intro hx
  by_cases hsplit : ∃ y, A *ᵥ y = 0 ∧ Conf y x ∧ y ≠ 0 ∧ y ≠ x
  · obtain ⟨y, hy, hc, hy0, hyx⟩ := hsplit
    have hc' := (conf_iff' y x).mp hc
    have hsplitN : ∀ j, (x j).natAbs = (y j).natAbs + ((x - y) j).natAbs := by
      intro j; have := hc' j; simp only [Pi.sub_apply]; omega
    have hsum : n = ∑ j, (y j).natAbs + ∑ j, ((x - y) j).natAbs := by
      rw [← hn, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hsplitN j)
    have hpos : ∀ z : τ → ℤ, z ≠ 0 → 0 < ∑ j, (z j).natAbs := by
      intro z hz
      obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
        by_contra h; push Not at h; exact hz (funext h)
      have : 0 < (z j).natAbs := Int.natAbs_pos.mpr hj
      exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => (z j).natAbs)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ j))
    have hxy0 : x - y ≠ 0 := by
      intro h; apply hyx; funext j; have := congrFun h j; simp at this; omega
    obtain ⟨g1, hg1, hs1⟩ := ih _ (by have := hpos _ hxy0; omega) y rfl hy
    obtain ⟨g2, hg2, hs2⟩ := ih _ (by have := hpos _ hy0; omega) (x - y) rfl
      (by rw [Matrix.mulVec_sub, hx, hy, sub_zero])
    refine ⟨g1 ++ g2, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · obtain ⟨a1, a2, a3⟩ := hg1 g h; exact ⟨a1, conf_trans a2 hc, a3⟩
      · obtain ⟨a1, a2, a3⟩ := hg2 g h; exact ⟨a1, conf_trans a2 (conf_sub hc), a3⟩
    · rw [List.sum_append, hs1, hs2]; abel
  · push Not at hsplit
    have hmin : ∀ y, A *ᵥ y = 0 → Conf y x → y ≠ 0 → y = x := hsplit
    have hb := minimal_bound A Δ hA x hx hmin
    refine ⟨[x], ?_, by simp⟩
    intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    refine ⟨hx, conf_refl _, fun j => ?_⟩
    have h1 : (g j).natAbs ≤ ∑ j, (g j).natAbs :=
      Finset.single_le_sum (f := fun j => (g j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ((g j).natAbs : ℤ) ≤ ((2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ : ℕ) := by
      exact_mod_cast h1.trans hb
    rw [Int.abs_eq_natAbs]; exact h2
open FourBlockIP.FPT.L5.K3 in
theorem graver_decomp_col {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (B : Matrix ρ (Fin 1) ℤ) (Δ : ℕ) (hB : ∀ i j, |B i j| ≤ (Δ : ℤ)) :
    GraverDecomp (Matrix.fromBlocks B (1 : Matrix ρ ρ ℤ) (0 : Matrix (Fin 0) (Fin 1) ℤ)
      (0 : Matrix (Fin 0) ρ ℤ)) (max Δ 1) := by
  intro x hx
  set t := x (Sum.inl 0)
  have hw : ∀ i, x (Sum.inr i) = - (t * B i 0) := by
    intro i
    have := congrFun hx (Sum.inl i)
    rw [Matrix.fromBlocks_mulVec] at this
    simp only [Sum.elim_inl, Pi.add_apply, Matrix.one_mulVec, Function.comp_apply,
      Pi.zero_apply] at this
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Function.comp_apply] at this
    have ht : t = x (Sum.inl 0) := rfl
    rw [← ht] at this; linarith
  set g : Fin 1 ⊕ ρ → ℤ := Sum.elim (fun _ => Int.sign t) (fun i => - (Int.sign t * B i 0))
  have hgx : x = (t.natAbs : ℤ) • g := by
    funext j
    rcases j with j | i
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      simp only [g, Pi.smul_apply, Sum.elim_inl, smul_eq_mul]
      have := Int.sign_mul_natAbs t; rw [mul_comm] at this; exact this.symm
    · simp only [g, Pi.smul_apply, Sum.elim_inr, smul_eq_mul]
      rw [hw i]
      have := Int.sign_mul_natAbs t
      calc -(t * B i 0) = -((Int.sign t * (t.natAbs : ℤ)) * B i 0) := by rw [this]
        _ = (t.natAbs : ℤ) * -(Int.sign t * B i 0) := by ring
  have hgk : Matrix.fromBlocks B (1 : Matrix ρ ρ ℤ) (0 : Matrix (Fin 0) (Fin 1) ℤ)
      (0 : Matrix (Fin 0) ρ ℤ) *ᵥ g = 0 := by
    funext j
    rcases j with i | i
    · rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_inl, Pi.add_apply, Matrix.one_mulVec, Function.comp_apply, g,
        Sum.elim_inr, Pi.zero_apply]
      simp only [mulVec, dotProduct, Fin.sum_univ_one, Function.comp_apply, Sum.elim_inl]
      ring
    · exact Fin.elim0 i
  refine ⟨List.replicate t.natAbs g, ?_, ?_⟩
  · intro g' hg'
    rw [List.eq_of_mem_replicate hg']
    refine ⟨hgk, ?_, ?_⟩
    · rw [conf_iff']
      intro j
      rcases j with j | i
      · have : j = 0 := Subsingleton.elim _ _
        subst this
        simp only [g, Sum.elim_inl]
        show (0 ≤ t.sign ∧ t.sign ≤ t) ∨ (t ≤ t.sign ∧ t.sign ≤ 0)
        rcases Int.sign_trichotomy t with h | h | h <;> rw [h]
        · have := Int.sign_eq_one_iff_pos.mp h; omega
        · have := Int.sign_eq_zero_iff_zero.mp h; omega
        · have := Int.sign_eq_neg_one_iff_neg.mp h; omega
      · simp only [g, Sum.elim_inr]
        rw [hw i]
        rcases Int.sign_trichotomy t with h | h | h <;> rw [h]
        · have := Int.sign_eq_one_iff_pos.mp h
          rcases le_total 0 (B i 0) with hb | hb
          · right; constructor <;> nlinarith
          · left; constructor <;> nlinarith
        · have := Int.sign_eq_zero_iff_zero.mp h; rw [this]; simp
        · have := Int.sign_eq_neg_one_iff_neg.mp h
          rcases le_total 0 (B i 0) with hb | hb
          · left; constructor <;> nlinarith
          · right; constructor <;> nlinarith
    · intro j
      have hs : |Int.sign t| ≤ 1 := by
        rcases Int.sign_trichotomy t with h | h | h <;> rw [h] <;> simp
      rcases j with j | i
      · simp only [g, Sum.elim_inl]
        calc |Int.sign t| ≤ 1 := hs
          _ ≤ ((max Δ 1 : ℕ) : ℤ) := by exact_mod_cast le_max_right Δ 1
      · simp only [g, Sum.elim_inr, abs_neg, abs_mul]
        calc |Int.sign t| * |B i 0| ≤ 1 * Δ := mul_le_mul hs (hB i 0) (abs_nonneg _) (by norm_num)
          _ ≤ ((max Δ 1 : ℕ) : ℤ) := by rw [one_mul]; exact_mod_cast le_max_left Δ 1
  · rw [List.sum_replicate, hgx, natCast_zsmul]
end FourBlockIP.FPT.L5
end
section
open Matrix
namespace IDPDilation.ZSAux
open FourBlockIP.FPT.L5 FourBlockIP.FPT.L5.K3
theorem graver_decomp_l1 {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq τ]
    (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (x : τ → ℤ) (hx : A *ᵥ x = 0) :
    ∃ gs : List (τ → ℤ), (∀ g ∈ gs, A *ᵥ g = 0 ∧ Conf g x ∧
      ∑ j, (g j).natAbs ≤ (2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ) ∧ gs.sum = x := by
  classical
  induction hn : (∑ j, (x j).natAbs) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hsplit : ∃ y, A *ᵥ y = 0 ∧ Conf y x ∧ y ≠ 0 ∧ y ≠ x
  · obtain ⟨y, hy, hc, hy0, hyx⟩ := hsplit
    have hc' := (conf_iff' y x).mp hc
    have hsplitN : ∀ j, (x j).natAbs = (y j).natAbs + ((x - y) j).natAbs := by
      intro j; have := hc' j; simp only [Pi.sub_apply]; omega
    have hsum : n = ∑ j, (y j).natAbs + ∑ j, ((x - y) j).natAbs := by
      rw [← hn, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hsplitN j)
    have hpos : ∀ z : τ → ℤ, z ≠ 0 → 0 < ∑ j, (z j).natAbs := by
      intro z hz
      obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
        by_contra h; push Not at h; exact hz (funext h)
      have : 0 < (z j).natAbs := Int.natAbs_pos.mpr hj
      exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => (z j).natAbs)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ j))
    have hxy0 : x - y ≠ 0 := by
      intro h; apply hyx; funext j; have := congrFun h j; simp at this; omega
    obtain ⟨g1, hg1, hs1⟩ := ih _ (by have := hpos _ hxy0; omega) y hy rfl
    obtain ⟨g2, hg2, hs2⟩ := ih _ (by have := hpos _ hy0; omega) (x - y)
      (by rw [Matrix.mulVec_sub, hx, hy, sub_zero]) rfl
    refine ⟨g1 ++ g2, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · obtain ⟨a1, a2, a3⟩ := hg1 g h; exact ⟨a1, conf_trans a2 hc, a3⟩
      · obtain ⟨a1, a2, a3⟩ := hg2 g h; exact ⟨a1, conf_trans a2 (conf_sub hc), a3⟩
    · rw [List.sum_append, hs1, hs2]; abel
  · push Not at hsplit
    have hmin : ∀ y, A *ᵥ y = 0 → Conf y x → y ≠ 0 → y = x := hsplit
    have hb := minimal_bound A Δ hA x hx hmin
    refine ⟨[x], ?_, by simp⟩
    intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    exact ⟨hx, conf_refl _, hb⟩
theorem list_sum_apply {τ : Type} : ∀ (L : List (τ → ℤ)) (i : τ),
    L.sum i = ∑ l : Fin L.length, L.get l i
  | [], i => by simp
  | a :: L, i => by
    rw [List.sum_cons, Pi.add_apply, list_sum_apply L i]
    exact (Fin.sum_univ_succ (f := fun l : Fin (L.length + 1) => (a :: L).get l i)).symm
theorem zero_sum_partition {d k : ℕ} (B : ℕ) (z : Fin k → Fin d → ℤ) (hz : ∀ i j, |z i j| ≤ (B : ℤ))
    (hsum : ∑ i, z i = 0) :
    ∃ (c : ℕ) (part : Fin k → Fin c), (∀ l, ∑ i ∈ Finset.univ.filter (fun i => part i = l), z i = 0) ∧
      ∀ l, (Finset.univ.filter (fun i => part i = l)).card ≤ (2 * d * B + 1) ^ d := by
  classical
  set Z : Matrix (Fin d) (Fin k) ℤ := Matrix.of fun j i => z i j with hZ
  have hZb : ∀ j i, |Z j i| ≤ (B : ℤ) := fun j i => hz i j
  have h1 : Z *ᵥ (fun _ => (1 : ℤ)) = 0 := by
    funext j
    have := congrFun hsum j
    simp only [Finset.sum_apply, Pi.zero_apply] at this
    simp [Matrix.mulVec, dotProduct, hZ, this]
  obtain ⟨gs, hgs, hgsum⟩ := graver_decomp_l1 Z B hZb _ h1
  simp only [Fintype.card_fin] at hgs
  set G : Fin gs.length → Fin k → ℤ := fun l => gs.get l with hG
  have hGs : ∀ l, Z *ᵥ G l = 0 ∧ Conf (G l) (fun _ => (1 : ℤ)) ∧
      ∑ j, (G l j).natAbs ≤ (2 * d * B + 1) ^ d := fun l => hgs _ (List.get_mem gs l)
  have h01 : ∀ l i, G l i = 0 ∨ G l i = 1 := by
    intro l i
    obtain ⟨_, hc, _⟩ := hGs l
    have := hc i
    simp only [mul_one, abs_one] at this
    rcases this with ⟨h1, h2⟩
    rw [abs_le] at h2; omega
  have hcol : ∀ i, ∑ l, G l i = 1 := by
    intro i
    have := congrFun hgsum i
    rw [← this, list_sum_apply]
  have hex : ∀ i, ∃ l, G l i = 1 := by
    intro i
    by_contra h
    push Not at h
    have : ∑ l, G l i = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      rcases h01 l i with h' | h'
      · exact h'
      · exact absurd h' (h l)
    rw [hcol i] at this; exact one_ne_zero this
  have huniq : ∀ i l l', G l i = 1 → G l' i = 1 → l = l' := by
    intro i l l' hl hl'
    by_contra hne
    have hle : G l i + G l' i ≤ ∑ m, G m i := by
      have hp : ∑ m ∈ ({l, l'} : Finset _), G m i = G l i + G l' i := Finset.sum_pair hne
      rw [← hp]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro m _ _
      rcases h01 m i with h' | h' <;> omega
    rw [hcol i, hl, hl'] at hle; omega
  choose part hpart using hex
  have hind : ∀ l i, G l i = if part i = l then 1 else 0 := by
    intro l i
    split_ifs with h
    · rw [← h]; exact hpart i
    · rcases h01 l i with h' | h'
      · exact h'
      · exact absurd (huniq i _ _ (hpart i) h') h
  refine ⟨gs.length, part, ?_, ?_⟩
  · intro l
    obtain ⟨hk, _, _⟩ := hGs l
    funext j
    have := congrFun hk j
    simp only [Matrix.mulVec, dotProduct, hZ, Matrix.of_apply, Pi.zero_apply] at this
    rw [Finset.sum_apply, Finset.sum_filter, Pi.zero_apply]
    refine Eq.trans ?_ this
    apply Finset.sum_congr rfl
    intro i _
    rw [hind l i]
    split_ifs <;> simp
  · intro l
    obtain ⟨_, _, hb⟩ := hGs l
    calc (Finset.univ.filter (fun i => part i = l)).card
        = ∑ i, (G l i).natAbs := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro i _
          rw [hind l i]; split_ifs <;> simp
      _ ≤ _ := hb
end IDPDilation.ZSAux
end
section
namespace IDPDilation.DCAux
open FourBlockIP.FPT
theorem pair_convex_le (g : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) (a b c d : ℤ) (hs : a + b = c + d)
    (hcd : c ≤ d) (ha1 : c ≤ a) (ha2 : a ≤ d) : g a + g b ≤ g c + g d := by
  rcases eq_or_lt_of_le hcd with h | h
  · have h1 : a = c := by omega
    have h2 : b = d := by omega
    rw [h1, h2]
  · have hcdR : (c : ℝ) < d := by exact_mod_cast h
    have haR1 : (c : ℝ) ≤ a := by exact_mod_cast ha1
    have haR2 : (a : ℝ) ≤ d := by exact_mod_cast ha2
    have hpos : (0 : ℝ) < (d : ℝ) - c := by linarith
    set t : ℝ := ((d : ℝ) - a) / ((d : ℝ) - c) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hpos]; linarith
    have hbR : (b : ℝ) = c + d - a := by
      have : ((a + b : ℤ) : ℝ) = ((c + d : ℤ) : ℝ) := by rw [hs]
      push_cast at this; linarith
    have hA : (a : ℝ) = t * c + (1 - t) * d := by
      rw [ht]; field_simp; ring
    have hB : (b : ℝ) = (1 - t) * c + t * d := by
      rw [hbR, ht]; field_simp; ring
    have e1 := hg.2 (Set.mem_univ (c : ℝ)) (Set.mem_univ (d : ℝ)) ht0 (by linarith : 0 ≤ 1 - t)
      (by ring : t + (1 - t) = 1)
    have e2 := hg.2 (Set.mem_univ (c : ℝ)) (Set.mem_univ (d : ℝ)) (by linarith : 0 ≤ 1 - t) ht0
      (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul] at e1 e2
    rw [hA, hB]; linarith
theorem pair_convex (g : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) (a b c d : ℤ) (hs : a + b = c + d)
    (ha : min c d ≤ a ∧ a ≤ max c d) : g a + g b ≤ g c + g d := by
  rcases le_total c d with hcd | hcd
  · rw [min_eq_left hcd, max_eq_right hcd] at ha
    exact pair_convex_le g hg a b c d hs hcd ha.1 ha.2
  · rw [min_eq_right hcd, max_eq_left hcd] at ha
    have := pair_convex_le g hg a b d c (by omega) hcd ha.1 ha.2
    linarith
theorem dyadic_averaging_convex (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (r : Fin m → ℤ) (ℓ : ℕ)
    (x : (Fin ℓ → Bool) → Fin n → ℤ) (z : (Fin ℓ → Bool) → Fin m → ℤ) (hz : ∑ s, z s = 0)
    (hx : ∀ s, (fun i => ∑ j, A i j * x s j) = r + ((2 ^ ℓ * N : ℕ) : ℤ) • z s) :
    ∃ y : (Fin ℓ → Bool) → Fin n → ℤ, (∀ s, (fun i => ∑ j, A i j * y s j) = r) ∧
      ∑ s, y s = ∑ s, x s ∧
      ∀ g : Fin n → ℝ → ℝ, (∀ j, ConvexOn ℝ Set.univ (g j)) →
        ∑ s, ∑ j, g j (y s j) ≤ ∑ s, ∑ j, g j (x s j) := by
  classical
  induction ℓ generalizing r with
  | zero =>
    refine ⟨x, fun s => ?_, rfl, fun g _ => le_rfl⟩
    have hs : ∀ s' : Fin 0 → Bool, s' = s := fun s' => funext (fun i => i.elim0)
    have : z s = 0 := by
      rw [← hz, Fintype.sum_eq_single s (fun s' h' => absurd (hs s') h')]
    rw [hx s, this]; simp
  | succ ℓ ih =>
    set M' : ℕ := 2 ^ ℓ * N with hM'
    have hM'pos : 0 < M' := Nat.mul_pos (by positivity) hN
    have hIDP' : IDPAfterDilation cls M' := IDPDilation.DAAux.idp_mul cls N (2 ^ ℓ) (by positivity) hIDP
    let s0 : (Fin ℓ → Bool) → (Fin (ℓ + 1) → Bool) := fun t => Fin.cons false t
    let s1 : (Fin ℓ → Bool) → (Fin (ℓ + 1) → Bool) := fun t => Fin.cons true t
    have hsplitG : ∀ {β : Type} [AddCommMonoid β] (F : (Fin (ℓ + 1) → Bool) → β),
        ∑ s, F s = ∑ t, (F (s0 t) + F (s1 t)) := by
      intro β _ F
      rw [← (Fin.consEquiv (fun _ : Fin (ℓ + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Fin.consEquiv]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun t _ => add_comm _ _)
    set w : (Fin ℓ → Bool) → Fin m → ℤ := fun t => z (s0 t) + z (s1 t) with hw
    have hwsum : ∑ t, w t = 0 := by rw [← hsplitG z]; exact hz
    have hpair : ∀ t, ∃ y0 y1 : Fin n → ℤ,
        (fun i => ∑ j, A i j * y0 j) = r + ((M' : ℕ) : ℤ) • w t ∧
        (fun i => ∑ j, A i j * y1 j) = r + ((M' : ℕ) : ℤ) • w t ∧
        y0 + y1 = x (s0 t) + x (s1 t) ∧
        ∀ j, (min (x (s0 t) j) (x (s1 t) j) ≤ y0 j ∧ y0 j ≤ max (x (s0 t) j) (x (s1 t) j)) ∧
          (min (x (s0 t) j) (x (s1 t) j) ≤ y1 j ∧ y1 j ≤ max (x (s0 t) j) (x (s1 t) j)) := by
      intro t
      have e2 : ((2 ^ (ℓ + 1) * N : ℕ) : ℤ) = 2 * (M' : ℤ) := by rw [hM']; push_cast; ring
      apply IDPDilation.OLAux.pairwise_average cls M' hM'pos hIDP' hcls A hA
        (r + ((M' : ℕ) : ℤ) • w t) (z (s1 t) - z (s0 t))
      · rw [hx (s0 t), e2]; funext i; simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.neg_apply, Pi.sub_apply]; ring
      · rw [hx (s1 t), e2]; funext i; simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.sub_apply]; ring
    choose y0 y1 hy0 hy1 hysum hybd using hpair
    obtain ⟨g0, hg0, hg0s, hg0c⟩ := ih r y0 w hwsum hy0
    obtain ⟨g1, hg1, hg1s, hg1c⟩ := ih r y1 w hwsum hy1
    let y : (Fin (ℓ + 1) → Bool) → Fin n → ℤ := fun s => if s 0 then g1 (Fin.tail s) else g0 (Fin.tail s)
    have hy_s0 : ∀ t, y (s0 t) = g0 t := by intro t; simp [y, s0]
    have hy_s1 : ∀ t, y (s1 t) = g1 t := by intro t; simp [y, s1]
    have hcover : ∀ s : Fin (ℓ + 1) → Bool, s = s0 (Fin.tail s) ∨ s = s1 (Fin.tail s) := by
      intro s
      cases h : s 0
      · left; simp only [s0]; rw [← h]; exact (Fin.cons_self_tail s).symm
      · right; simp only [s1]; rw [← h]; exact (Fin.cons_self_tail s).symm
    refine ⟨y, ?_, ?_, ?_⟩
    · intro s
      rcases hcover s with h | h <;> rw [h]
      · rw [hy_s0]; exact hg0 _
      · rw [hy_s1]; exact hg1 _
    · rw [hsplitG y, hsplitG x]
      simp only [hy_s0, hy_s1]
      rw [Finset.sum_add_distrib, hg0s, hg1s, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun t _ => hysum t)
    · intro g hg
      rw [hsplitG (fun s => ∑ j, g j (y s j)), hsplitG (fun s => ∑ j, g j (x s j))]
      simp only [hy_s0, hy_s1]
      rw [Finset.sum_add_distrib]
      calc ∑ t, ∑ j, g j (g0 t j) + ∑ t, ∑ j, g j (g1 t j)
          ≤ ∑ t, ∑ j, g j (y0 t j) + ∑ t, ∑ j, g j (y1 t j) := add_le_add (hg0c g hg) (hg1c g hg)
        _ = ∑ t, ∑ j, (g j (y0 t j) + g j (y1 t j)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun t _ => (Finset.sum_add_distrib).symm)
        _ ≤ ∑ t, ∑ j, (g j (x (s0 t) j) + g j (x (s1 t) j)) := by
            apply Finset.sum_le_sum; intro t _; apply Finset.sum_le_sum; intro j _
            have hs := congrFun (hysum t) j
            simp only [Pi.add_apply] at hs
            exact pair_convex (g j) (hg j) _ _ _ _ hs (hybd t j).1
        _ = ∑ t, (∑ j, g j (x (s0 t) j) + ∑ j, g j (x (s1 t) j)) :=
            Finset.sum_congr rfl (fun t _ => Finset.sum_add_distrib)
end IDPDilation.DCAux
end
section
namespace IDPDilation.C17Aux
open FourBlockIP.FPT
theorem sum_extend {S T β : Type} [Fintype S] [Fintype T] [AddCommMonoid β] [DecidableEq T]
    (e : S ↪ T) (f : S → β) (d : β) :
    ∑ t, Function.extend e f (fun _ => d) t = ∑ s, f s + (Fintype.card T - Fintype.card S) • d := by
  classical
  rw [← Finset.sum_add_sum_compl (Finset.univ.map e)]
  congr 1
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun s _ => e.injective.extend_apply f _ s)
  · have hc : (Finset.univ.map e)ᶜ.card = Fintype.card T - Fintype.card S := by
      rw [Finset.card_compl, Finset.card_map, Finset.card_univ]
    rw [← hc, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro t ht
    apply Function.extend_apply'
    rintro ⟨a, rfl⟩
    simp at ht
theorem claim_17_1 (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (E : Matrix (Fin m) (Fin d) ℤ) (r : Fin m → ℤ)
    (B ℓ : ℕ) (hℓ : (2 * d * B + 1) ^ d ≤ 2 ^ ℓ) (k : ℕ) (x : Fin k → Fin n → ℤ)
    (z : Fin k → Fin d → ℤ) (hzB : ∀ i j, |z i j| ≤ (B : ℤ)) (hz : ∑ i, z i = 0)
    (hx : ∀ i, (fun a => ∑ j, A a j * x i j) = r + ((2 ^ ℓ * N : ℕ) : ℤ) • (E.mulVec (z i)))
    (xs : Fin n → ℤ) (hxs : (fun a => ∑ j, A a j * xs j) = r) :
    ∃ (K : ℕ) (y : Fin K → Fin n → ℤ), k ≤ K ∧ (∀ s, (fun a => ∑ j, A a j * y s j) = r) ∧
      ∑ s, y s = ∑ i, x i + (K - k) • xs ∧
      ∀ g : Fin n → ℝ → ℝ, (∀ j, ConvexOn ℝ Set.univ (g j)) →
        ∑ s, ∑ j, g j (y s j) ≤ ∑ i, ∑ j, g j (x i j) + ((K - k : ℕ) : ℝ) * ∑ j, g j (xs j) := by
  classical
  obtain ⟨c, part, hpz, hpc⟩ := IDPDilation.ZSAux.zero_sum_partition B z hzB hz
  let S : Fin c → Finset (Fin k) := fun l => Finset.univ.filter (fun i => part i = l)
  have hcard : ∀ l, Fintype.card (S l) ≤ Fintype.card (Fin ℓ → Bool) := by
    intro l; simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact (hpc l).trans hℓ
  have hemb : ∀ l, Nonempty (S l ↪ (Fin ℓ → Bool)) := fun l => Function.Embedding.nonempty_of_card_le (hcard l)
  let e : ∀ l, S l ↪ (Fin ℓ → Bool) := fun l => (hemb l).some
  let px : Fin c → (Fin ℓ → Bool) → Fin n → ℤ := fun l =>
    Function.extend (e l) (fun i => x i.1) (fun _ => xs)
  let pz : Fin c → (Fin ℓ → Bool) → Fin m → ℤ := fun l =>
    Function.extend (e l) (fun i => E.mulVec (z i.1)) (fun _ => 0)
  have hpzsum : ∀ l, ∑ s, pz l s = 0 := by
    intro l
    simp only [pz]
    rw [sum_extend, smul_zero, add_zero]
    have : ∑ i : S l, E.mulVec (z i.1) = E.mulVec (∑ i : S l, z i.1) := by
      rw [Matrix.mulVec_sum]
    rw [this, Finset.sum_coe_sort (S l) (fun i => z i), hpz l, Matrix.mulVec_zero]
  have hpx : ∀ l s, (fun a => ∑ j, A a j * px l s j) = r + ((2 ^ ℓ * N : ℕ) : ℤ) • pz l s := by
    intro l s
    by_cases h : ∃ i, e l i = s
    · obtain ⟨i, rfl⟩ := h
      simp only [px, pz]
      rw [(e l).injective.extend_apply, (e l).injective.extend_apply]
      exact hx i.1
    · simp only [px, pz]
      rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, smul_zero, add_zero]
      exact hxs
  have hblk := fun l => IDPDilation.DCAux.dyadic_averaging_convex cls N hN hIDP hcls A hA r ℓ
    (px l) (pz l) (hpzsum l) (hpx l)
  choose yb hyb hybs hybc using hblk
  let eqv : Fin c × (Fin ℓ → Bool) ≃ Fin (c * 2 ^ ℓ) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]))
  let y : Fin (c * 2 ^ ℓ) → Fin n → ℤ := fun q => yb (eqv.symm q).1 (eqv.symm q).2
  have hcS : ∀ l, Fintype.card (S l) ≤ 2 ^ ℓ := by
    intro l; have := hcard l; simpa [Fintype.card_fun] using this
  have hsumcard : ∑ l, Fintype.card (S l) = k := by
    simp only [Fintype.card_coe, S]
    rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (part i))]
    simp
  have hkK : k ≤ c * 2 ^ ℓ := by
    rw [← hsumcard]
    calc ∑ l, Fintype.card (S l) ≤ ∑ _l : Fin c, 2 ^ ℓ := Finset.sum_le_sum (fun l _ => hcS l)
      _ = c * 2 ^ ℓ := by simp
  have hpad : ∑ l, (2 ^ ℓ - Fintype.card (S l)) = c * 2 ^ ℓ - k := by
    have h1 : ∑ l, (2 ^ ℓ - Fintype.card (S l)) + ∑ l, Fintype.card (S l) = c * 2 ^ ℓ := by
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl (fun l _ => Nat.sub_add_cancel (hcS l))]
      simp
    omega
  have htot : ∀ {β : Type} [AddCommMonoid β] (F : (Fin n → ℤ) → β),
      ∑ l, ∑ s, F (px l s) = ∑ i, F (x i) + (c * 2 ^ ℓ - k) • F xs := by
    intro β _ F
    have h1 : ∀ l, ∑ s, F (px l s) = ∑ i : S l, F (x i.1) + (2 ^ ℓ - Fintype.card (S l)) • F xs := by
      intro l
      have : (fun s => F (px l s)) =
          Function.extend (e l) (fun i : S l => F (x i.1)) (fun _ => F xs) := by
        funext s
        by_cases h : ∃ i, e l i = s
        · obtain ⟨i, rfl⟩ := h
          simp only [px]; rw [(e l).injective.extend_apply, (e l).injective.extend_apply]
        · simp only [px]; rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
      rw [this, sum_extend]
      simp
    rw [Finset.sum_congr rfl (fun l _ => h1 l), Finset.sum_add_distrib, ← Finset.sum_smul, hpad]
    congr 1
    rw [← Finset.sum_fiberwise Finset.univ part (fun i => F (x i))]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_coe_sort (S l) (fun i => F (x i)))
  have hreidx : ∀ {β : Type} [AddCommMonoid β] (F : (Fin n → ℤ) → β),
      ∑ q, F (y q) = ∑ l, ∑ s, F (yb l s) := by
    intro β _ F
    rw [← eqv.sum_comp, Fintype.sum_prod_type]
    simp [y]
  refine ⟨c * 2 ^ ℓ, y, hkK, fun q => hyb _ _, ?_, ?_⟩
  · have := hreidx (fun v => v)
    rw [this, Finset.sum_congr rfl (fun l _ => hybs l)]
    exact htot (fun v => v)
  · intro g hg
    rw [hreidx (fun v => ∑ j, g j (v j))]
    calc ∑ l, ∑ s, ∑ j, g j (yb l s j) ≤ ∑ l, ∑ s, ∑ j, g j (px l s j) :=
          Finset.sum_le_sum (fun l _ => hybc l g hg)
      _ = ∑ i, ∑ j, g j (x i j) + (c * 2 ^ ℓ - k) • ∑ j, g j (xs j) :=
          htot (fun v => ∑ j, g j (v j))
      _ = _ := by rw [nsmul_eq_mul]
end IDPDilation.C17Aux
end
section
namespace IDPDilation.XSAux
open FourBlockIP.FPT
theorem exists_solution_at_center (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (r : Fin m → ℤ) (c k : ℕ) (hk : 0 < k)
    (x : Fin k → Fin n → ℤ) (w : Fin k → Fin m → ℤ) (hw : ∑ i, w i = 0)
    (hx : ∀ i, (fun a => ∑ j, A a j * x i j) = r + ((c * N : ℕ) : ℤ) • w i) :
    ∃ xs : Fin n → ℤ, (fun a => ∑ j, A a j * xs j) = r := by
  classical
  let i0 : Fin k := ⟨0, hk⟩
  let v : Fin n → ℤ := (k : ℤ) • x i0 - ∑ i, x i
  have hv : (fun a => ∑ j, A a j * v j) = ((k * N : ℕ) : ℤ) • ((c : ℤ) • w i0) := by
    funext a
    have h0 := congrFun (hx i0) a
    have hs : ∑ j, A a j * (∑ i, x i) j = ∑ i, (r a + ((c * N : ℕ) : ℤ) * w i a) := by
      rw [Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_apply, Finset.mul_sum])]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => by
        have := congrFun (hx i) a; simpa using this)
    have hw' : ∑ i, w i a = 0 := by rw [← Finset.sum_apply, hw]; rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, hw']
    have : ∑ j, A a j * ((k : ℤ) * x i0 j) = (k : ℤ) * ∑ j, A a j * x i0 j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [this, h0]
    simp [Finset.sum_const, Finset.card_univ]
    push_cast; ring
  obtain ⟨vs, -, hvs, -⟩ := IDPDilation.OLAux.observation_5 cls N hN hIDP hcls A hA v k hk _ hv
  refine ⟨x i0 - vs i0, ?_⟩
  funext a
  have h1 := congrFun (hvs i0) a
  have h0 := congrFun (hx i0) a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 ⊢
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h0, h1]; push_cast; ring
end IDPDilation.XSAux
end
section
namespace IDPDilation.J17Aux
open FourBlockIP.FPT
theorem claim_17_1_uniformK (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (E : Matrix (Fin m) (Fin d) ℤ) (r : Fin m → ℤ)
    (B ℓ : ℕ) (hℓ : (2 * d * B + 1) ^ d ≤ 2 ^ ℓ) (k : ℕ) (x : Fin k → Fin n → ℤ)
    (z : Fin k → Fin d → ℤ) (hzB : ∀ i j, |z i j| ≤ (B : ℤ)) (hz : ∑ i, z i = 0)
    (hx : ∀ i, (fun a => ∑ j, A a j * x i j) = r + ((2 ^ ℓ * N : ℕ) : ℤ) • (E.mulVec (z i)))
    :
    ∃ K : ℕ, k ≤ K ∧ ∀ (xs : Fin n → ℤ), (fun a => ∑ j, A a j * xs j) = r →
    ∃ (y : Fin K → Fin n → ℤ), (∀ s, (fun a => ∑ j, A a j * y s j) = r) ∧
      ∑ s, y s = ∑ i, x i + (K - k) • xs ∧
      ∀ g : Fin n → ℝ → ℝ, (∀ j, ConvexOn ℝ Set.univ (g j)) →
        ∑ s, ∑ j, g j (y s j) ≤ ∑ i, ∑ j, g j (x i j) + ((K - k : ℕ) : ℝ) * ∑ j, g j (xs j) := by
  classical
  obtain ⟨c, part, hpz, hpc⟩ := IDPDilation.ZSAux.zero_sum_partition B z hzB hz
  let S : Fin c → Finset (Fin k) := fun l => Finset.univ.filter (fun i => part i = l)
  have hcard : ∀ l, Fintype.card (S l) ≤ Fintype.card (Fin ℓ → Bool) := by
    intro l; simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact (hpc l).trans hℓ
  have hemb : ∀ l, Nonempty (S l ↪ (Fin ℓ → Bool)) := fun l => Function.Embedding.nonempty_of_card_le (hcard l)
  let e : ∀ l, S l ↪ (Fin ℓ → Bool) := fun l => (hemb l).some
  have hcS : ∀ l, Fintype.card (S l) ≤ 2 ^ ℓ := by
    intro l; have := hcard l; simpa [Fintype.card_fun] using this
  have hsumcard : ∑ l, Fintype.card (S l) = k := by
    simp only [Fintype.card_coe, S]
    rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (part i))]
    simp
  have hkK : k ≤ c * 2 ^ ℓ := by
    rw [← hsumcard]
    calc ∑ l, Fintype.card (S l) ≤ ∑ _l : Fin c, 2 ^ ℓ := Finset.sum_le_sum (fun l _ => hcS l)
      _ = c * 2 ^ ℓ := by simp
  have hpad : ∑ l, (2 ^ ℓ - Fintype.card (S l)) = c * 2 ^ ℓ - k := by
    have h1 : ∑ l, (2 ^ ℓ - Fintype.card (S l)) + ∑ l, Fintype.card (S l) = c * 2 ^ ℓ := by
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl (fun l _ => Nat.sub_add_cancel (hcS l))]
      simp
    omega
  refine ⟨c * 2 ^ ℓ, hkK, fun xs hxs => ?_⟩
  let px : Fin c → (Fin ℓ → Bool) → Fin n → ℤ := fun l =>
    Function.extend (e l) (fun i => x i.1) (fun _ => xs)
  let pz : Fin c → (Fin ℓ → Bool) → Fin m → ℤ := fun l =>
    Function.extend (e l) (fun i => E.mulVec (z i.1)) (fun _ => 0)
  have hpzsum : ∀ l, ∑ s, pz l s = 0 := by
    intro l
    simp only [pz]
    rw [IDPDilation.C17Aux.sum_extend, smul_zero, add_zero]
    have : ∑ i : S l, E.mulVec (z i.1) = E.mulVec (∑ i : S l, z i.1) := by
      rw [Matrix.mulVec_sum]
    rw [this, Finset.sum_coe_sort (S l) (fun i => z i), hpz l, Matrix.mulVec_zero]
  have hpx : ∀ l s, (fun a => ∑ j, A a j * px l s j) = r + ((2 ^ ℓ * N : ℕ) : ℤ) • pz l s := by
    intro l s
    by_cases h : ∃ i, e l i = s
    · obtain ⟨i, rfl⟩ := h
      simp only [px, pz]
      rw [(e l).injective.extend_apply, (e l).injective.extend_apply]
      exact hx i.1
    · simp only [px, pz]
      rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, smul_zero, add_zero]
      exact hxs
  have hblk := fun l => IDPDilation.DCAux.dyadic_averaging_convex cls N hN hIDP hcls A hA r ℓ
    (px l) (pz l) (hpzsum l) (hpx l)
  choose yb hyb hybs hybc using hblk
  let eqv : Fin c × (Fin ℓ → Bool) ≃ Fin (c * 2 ^ ℓ) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]))
  let y : Fin (c * 2 ^ ℓ) → Fin n → ℤ := fun q => yb (eqv.symm q).1 (eqv.symm q).2
  have htot : ∀ {β : Type} [AddCommMonoid β] (F : (Fin n → ℤ) → β),
      ∑ l, ∑ s, F (px l s) = ∑ i, F (x i) + (c * 2 ^ ℓ - k) • F xs := by
    intro β _ F
    have h1 : ∀ l, ∑ s, F (px l s) = ∑ i : S l, F (x i.1) + (2 ^ ℓ - Fintype.card (S l)) • F xs := by
      intro l
      have : (fun s => F (px l s)) =
          Function.extend (e l) (fun i : S l => F (x i.1)) (fun _ => F xs) := by
        funext s
        by_cases h : ∃ i, e l i = s
        · obtain ⟨i, rfl⟩ := h
          simp only [px]; rw [(e l).injective.extend_apply, (e l).injective.extend_apply]
        · simp only [px]; rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
      rw [this, IDPDilation.C17Aux.sum_extend]
      simp
    rw [Finset.sum_congr rfl (fun l _ => h1 l), Finset.sum_add_distrib, ← Finset.sum_smul, hpad]
    congr 1
    rw [← Finset.sum_fiberwise Finset.univ part (fun i => F (x i))]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_coe_sort (S l) (fun i => F (x i)))
  have hreidx : ∀ {β : Type} [AddCommMonoid β] (F : (Fin n → ℤ) → β),
      ∑ q, F (y q) = ∑ l, ∑ s, F (yb l s) := by
    intro β _ F
    rw [← eqv.sum_comp, Fintype.sum_prod_type]
    simp [y]
  refine ⟨y, fun q => hyb _ _, ?_, ?_⟩
  · have := hreidx (fun v => v)
    rw [this, Finset.sum_congr rfl (fun l _ => hybs l)]
    exact htot (fun v => v)
  · intro g hg
    rw [hreidx (fun v => ∑ j, g j (v j))]
    calc ∑ l, ∑ s, ∑ j, g j (yb l s j) ≤ ∑ l, ∑ s, ∑ j, g j (px l s j) :=
          Finset.sum_le_sum (fun l _ => hybc l g hg)
      _ = ∑ i, ∑ j, g j (x i j) + (c * 2 ^ ℓ - k) • ∑ j, g j (xs j) :=
          htot (fun v => ∑ j, g j (v j))
      _ = _ := by rw [nsmul_eq_mul]
theorem uniform_jensen (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (E : Matrix (Fin m) (Fin d) ℤ) (r : Fin m → ℤ)
    (B ℓ : ℕ) (hℓ : (2 * d * B + 1) ^ d ≤ 2 ^ ℓ) (k : ℕ) (hk : 0 < k) (x : Fin k → Fin n → ℤ)
    (z : Fin k → Fin d → ℤ) (hzB : ∀ i j, |z i j| ≤ (B : ℤ)) (hz : ∑ i, z i = 0)
    (hx : ∀ i, (fun a => ∑ j, A a j * x i j) = r + ((2 ^ ℓ * N : ℕ) : ℤ) • (E.mulVec (z i)))
    (g : Fin n → ℝ → ℝ) (hg : ∀ j, ConvexOn ℝ Set.univ (g j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ xh : Fin n → ℤ, (fun a => ∑ j, A a j * xh j) = r ∧
      (k : ℝ) * ∑ j, g j (xh j) ≤ ∑ i, ∑ j, g j (x i j) + ε := by
  classical
  obtain ⟨K, hkK, hK⟩ := claim_17_1_uniformK cls N hN hIDP hcls A hA E r B ℓ hℓ k x z hzB hz hx
  have hw : ∑ i, E.mulVec (z i) = 0 := by rw [← Matrix.mulVec_sum, hz, Matrix.mulVec_zero]
  obtain ⟨x0, hx0⟩ := IDPDilation.XSAux.exists_solution_at_center cls N hN hIDP hcls A hA r (2 ^ ℓ) k hk
    x (fun i => E.mulVec (z i)) hw hx
  set F : (Fin n → ℤ) → ℝ := fun v => ∑ j, g j (v j) with hF
  set S : ℝ := ∑ i, ∑ j, g j (x i j) with hS
  set T : Set ℝ := F '' {v | (fun a => ∑ j, A a j * v j) = r} with hT
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hb : BddBelow T
  · have hne : T.Nonempty := ⟨F x0, x0, hx0, rfl⟩
    set t := sInf T with ht
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    set δ := ε / ((K : ℝ) + 1) with hδ
    have hδpos : 0 < δ := div_pos hε hKpos
    obtain ⟨v, ⟨xs, hxs, rfl⟩, hv⟩ := Real.lt_sInf_add_pos hne hδpos
    obtain ⟨y, hy, -, hyc⟩ := hK xs hxs
    have hyc' := hyc g hg
    have hlow : ∀ s, t ≤ F (y s) := fun s => csInf_le hb ⟨y s, hy s, rfl⟩
    have htx : t ≤ F xs := csInf_le hb ⟨xs, hxs, rfl⟩
    have hKt : (K : ℝ) * t ≤ ∑ s, F (y s) := by
      have := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hlow s)
      simpa [Finset.sum_const, Finset.card_univ] using this
    have hcast : ((K - k : ℕ) : ℝ) = (K : ℝ) - k := by rw [Nat.cast_sub hkK]
    rw [hcast] at hyc'
    refine ⟨xs, hxs, ?_⟩
    have hK0 : (0 : ℝ) ≤ K := by positivity
    have h1 : (K : ℝ) * t ≤ S + ((K : ℝ) - k) * F xs := le_trans hKt hyc'
    have h2 : (K : ℝ) * (F xs - t) ≤ (K : ℝ) * δ := mul_le_mul_of_nonneg_left (by linarith) hK0
    have h3 : (K : ℝ) * δ < ε := by
      rw [hδ, mul_div_assoc', div_lt_iff₀ hKpos]; nlinarith
    show (k : ℝ) * F xs ≤ S + ε
    nlinarith
  · rw [not_bddBelow_iff] at hb
    obtain ⟨v, ⟨xs, hxs, rfl⟩, hv⟩ := hb ((S + ε) / k)
    refine ⟨xs, hxs, ?_⟩
    have := (lt_div_iff₀ hkR).mp hv
    show (k : ℝ) * F xs ≤ S + ε
    linarith
end IDPDilation.J17Aux
end
section
section
open Matrix
namespace IDPDilation.L16Aux
theorem abs_pair_le (e1 e2 δ : ℤ) (h : (0 ≤ δ ∧ δ ≤ e2 - e1) ∨ (e2 - e1 ≤ δ ∧ δ ≤ 0)) :
    |e1 + δ| + |e2 - δ| ≤ |e1| + |e2| := by
  rcases abs_cases (e1 + δ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (e2 - δ) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases e1 with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases e2 with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
theorem abs_pair_lt (e1 e2 δ : ℤ) (he1 : e1 < 0) (he2 : 0 < e2) (hδ : 0 < δ)
    (hδ2 : δ < e2 - e1) :
    |e1 + δ| + |e2 - δ| < |e1| + |e2| := by
  rcases abs_cases (e1 + δ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (e2 - δ) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases e1 with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases e2 with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
theorem conf_between (g x : ℤ) (h1 : 0 ≤ g * x) (h2 : |g| ≤ |x|) :
    (0 ≤ g ∧ g ≤ x) ∨ (x ≤ g ∧ g ≤ 0) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · right
    have : g ≤ 0 := by
      by_contra hg; push Not at hg
      have := mul_neg_of_pos_of_neg hg hx; omega
    rcases abs_cases g with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases x with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
  · subst hx; simp at h2; omega
  · left
    have : 0 ≤ g := by
      by_contra hg; push Not at hg
      have := mul_neg_of_neg_of_pos hg hx; omega
    rcases abs_cases g with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases x with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
section fam
variable {ι : Type} [Fintype ι]
theorem fam_nonneg (a : ι → ℤ) (Y : ℤ) (hc : ∀ i, 0 ≤ a i * Y ∧ |a i| ≤ |Y|) (hY : 0 ≤ Y) :
    ∀ i, 0 ≤ a i := by
  intro i
  rcases conf_between (a i) Y (hc i).1 (hc i).2 with h | h <;> omega
theorem fam_nonpos (a : ι → ℤ) (Y : ℤ) (hc : ∀ i, 0 ≤ a i * Y ∧ |a i| ≤ |Y|) (hY : Y ≤ 0) :
    ∀ i, a i ≤ 0 := by
  intro i
  rcases conf_between (a i) Y (hc i).1 (hc i).2 with h | h <;> omega
theorem fam_abs_sum (a : ι → ℤ) (Y : ℤ) (hc : ∀ i, 0 ≤ a i * Y ∧ |a i| ≤ |Y|)
    (hs : ∑ i, a i = Y) : ∑ i, |a i| = |Y| := by
  rcases le_total 0 Y with hY | hY
  · have h := fam_nonneg a Y hc hY
    rw [abs_of_nonneg hY, ← hs]
    exact Finset.sum_congr rfl (fun i _ => abs_of_nonneg (h i))
  · have h := fam_nonpos a Y hc hY
    rw [abs_of_nonpos hY, ← hs, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => abs_of_nonpos (h i))
theorem fam_partial (a : ι → ℤ) (Y : ℤ) (hc : ∀ i, 0 ≤ a i * Y ∧ |a i| ≤ |Y|)
    (hs : ∑ i, a i = Y) (S : Finset ι) :
    (0 ≤ ∑ i ∈ S, a i ∧ ∑ i ∈ S, a i ≤ Y) ∨ (Y ≤ ∑ i ∈ S, a i ∧ ∑ i ∈ S, a i ≤ 0) := by
  rcases le_total 0 Y with hY | hY
  · have h := fam_nonneg a Y hc hY
    left
    refine ⟨Finset.sum_nonneg (fun i _ => h i), ?_⟩
    rw [← hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => h i)
  · have h := fam_nonpos a Y hc hY
    right
    refine ⟨?_, Finset.sum_nonpos (fun i _ => h i)⟩
    rw [← hs]
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (f := fun i => -a i) (fun i _ _ => by have := h i; linarith)
    simp only [Finset.sum_neg_distrib] at this
    linarith
end fam
theorem list_to_fam {V : Type} [AddCommMonoid V] (P : V → Prop) (gs : List V) (y : V)
    (h1 : ∀ g ∈ gs, P g) (h2 : gs.sum = y) :
    ∃ (L : ℕ) (q : Fin L → V), (∀ i, P (q i)) ∧ ∑ i, q i = y := by
  refine ⟨gs.length, gs.get, fun i => h1 _ (List.get_mem gs i), ?_⟩
  rw [← h2, ← List.sum_ofFn, List.ofFn_get]
end IDPDilation.L16Aux
end
section
open Matrix
namespace IDPDilation.L16Aux
def aug {ρ' τ : Type} {d : ℕ} (A : Matrix (Fin d ⊕ ρ') τ ℤ) : Matrix (Fin d ⊕ ρ') (τ ⊕ Fin d) ℤ :=
  Matrix.fromCols A (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix ρ' (Fin d) ℤ))
theorem aug_mulVec {ρ' τ : Type} [Fintype τ] {d : ℕ} (A : Matrix (Fin d ⊕ ρ') τ ℤ)
    (v : τ ⊕ Fin d → ℤ) :
    aug A *ᵥ v = A *ᵥ (fun t => v (Sum.inl t)) + Sum.elim (fun j => v (Sum.inr j)) 0 := by
  simp only [aug, fromCols_mulVec, fromRows_mulVec, one_mulVec, zero_mulVec]
  rfl
theorem claim {ρ' τ : Type} [Fintype τ] {d : ℕ} (A : Matrix (Fin d ⊕ ρ') τ ℤ) (G : ℕ)
    (hG : ∀ y : τ ⊕ Fin d → ℤ, aug A *ᵥ y = 0 → ∃ gs : List (τ ⊕ Fin d → ℤ),
      (∀ g ∈ gs, aug A *ᵥ g = 0 ∧ (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧
        gs.sum = y)
    (M : ℕ) (hM : 1 ≤ M) (y : τ → ℤ) (z : Fin d → ℤ) (hy : A *ᵥ y = (M : ℤ) • Sum.elim z 0)
    (j0 : Fin d) (hz : (((2 * G + 1) ^ d * G : ℕ) : ℤ) < |z j0|) :
    ∃ (s : τ → ℤ) (p : Fin d → ℤ), A *ᵥ s = (M : ℤ) • Sum.elim p 0 ∧
      (∀ j, (0 ≤ p j ∧ p j ≤ z j) ∨ (z j ≤ p j ∧ p j ≤ 0)) ∧ 0 < |p j0| ∧ |p j0| ≤ G ∧
      (∀ t, (0 ≤ s t ∧ s t ≤ y t) ∨ (y t ≤ s t ∧ s t ≤ 0)) := by
  classical
  set Y : τ ⊕ Fin d → ℤ := Sum.elim y (-(M : ℤ) • z) with hYdef
  have hY : aug A *ᵥ Y = 0 := by
    rw [aug_mulVec]
    have h1 : (fun t => Y (Sum.inl t)) = y := rfl
    rw [h1, hy]
    ext (i | i) <;> simp [Y]
  obtain ⟨gs, h1, h2⟩ := hG Y hY
  obtain ⟨L, q, hq, hqs⟩ := list_to_fam _ gs Y h1 h2
  have hcoord : ∀ c, ∑ i, q i c = Y c := fun c => by rw [← hqs, Finset.sum_apply]
  have hconf : ∀ c i, 0 ≤ q i c * Y c ∧ |q i c| ≤ |Y c| := fun c i => (hq i).2.1 c
  set w : Fin L → Fin d → ℤ := fun i j => q i (Sum.inr j) with hwdef
  have hker : ∀ i, A *ᵥ (fun t => q i (Sum.inl t)) = - Sum.elim (w i) 0 := by
    intro i
    have := (hq i).1
    rw [aug_mulVec] at this
    exact eq_neg_of_add_eq_zero_left this
  set F : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(G : ℤ)) G) with hFdef
  have hwF : ∀ i, w i ∈ F := by
    intro i
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    exact abs_le.mp ((hq i).2.2 _)
  have hcardF : F.card = (2 * G + 1) ^ d := by
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  have hMpos : (0 : ℤ) < M := by exact_mod_cast hM
  have habs : ∑ i, |w i j0| = (M : ℤ) * |z j0| := by
    have := fam_abs_sum (fun i => q i (Sum.inr j0)) (Y (Sum.inr j0)) (fun i => hconf _ i)
      (hcoord _)
    rw [this]
    simp only [Y, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_of_pos hMpos]
  obtain ⟨g, hgF, hg0, hgM⟩ : ∃ g ∈ F, g j0 ≠ 0 ∧
      M ≤ (Finset.univ.filter (fun i => w i = g)).card := by
    by_contra hno
    push Not at hno
    have hfib : ∑ g ∈ F, ∑ i ∈ Finset.univ.filter (fun i => w i = g), |w i j0| =
        ∑ i, |w i j0| :=
      Finset.sum_fiberwise_of_maps_to (fun i _ => hwF i) _
    have hle : ∀ g ∈ F, ∑ i ∈ Finset.univ.filter (fun i => w i = g), |w i j0| ≤
        ((M : ℤ) - 1) * G := by
      intro g hg
      have e : ∑ i ∈ Finset.univ.filter (fun i => w i = g), |w i j0| =
          ((Finset.univ.filter (fun i => w i = g)).card : ℤ) * |g j0| := by
        rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])]
        simp
      rw [e]
      by_cases h0 : g j0 = 0
      · rw [h0]; simp only [abs_zero, mul_zero]
        have : (0 : ℤ) ≤ (M : ℤ) - 1 := by linarith
        positivity
      · have hc := hno g hg h0
        have hgG : |g j0| ≤ G := by
          have := (Fintype.mem_piFinset.1 hg) j0
          rw [Finset.mem_Icc] at this
          exact abs_le.mpr this
        have hc' : (((Finset.univ.filter (fun i => w i = g)).card : ℕ) : ℤ) ≤ (M : ℤ) - 1 := by
          omega
        exact mul_le_mul hc' hgG (abs_nonneg _) (by linarith)
    have htot : (M : ℤ) * |z j0| ≤ (F.card : ℤ) * (((M : ℤ) - 1) * G) := by
      rw [← habs, ← hfib]
      calc ∑ g ∈ F, ∑ i ∈ Finset.univ.filter (fun i => w i = g), |w i j0|
          ≤ ∑ g ∈ F, ((M : ℤ) - 1) * G := Finset.sum_le_sum hle
        _ = (F.card : ℤ) * (((M : ℤ) - 1) * G) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcardF] at htot
    push_cast at hz htot
    set K : ℤ := (2 * (G : ℤ) + 1) ^ d with hK
    have hK0 : 0 ≤ K := by positivity
    have hG0 : (0 : ℤ) ≤ G := by positivity
    have h3 : (M : ℤ) * (K * G + 1) ≤ (M : ℤ) * |z j0| :=
      mul_le_mul_of_nonneg_left (by linarith) hMpos.le
    nlinarith [mul_nonneg hK0 hG0]
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hgM
  have hSw : ∀ i ∈ S, w i = g := fun i hi => (Finset.mem_filter.1 (hSsub hi)).2
  refine ⟨fun t => ∑ i ∈ S, q i (Sum.inl t), -g, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : (fun t => ∑ i ∈ S, q i (Sum.inl t)) = ∑ i ∈ S, (fun t => q i (Sum.inl t)) := by
      ext t; simp [Finset.sum_apply]
    rw [e1, Matrix.mulVec_sum, Finset.sum_congr rfl (fun i _ => hker i),
      Finset.sum_congr rfl (fun i hi => by rw [hSw i hi]), Finset.sum_const, hScard]
    ext (j | j) <;> simp
  · intro j
    have hp := fam_partial (fun i => q i (Sum.inr j)) (Y (Sum.inr j)) (fun i => hconf _ i)
      (hcoord _) S
    have hsum : ∑ i ∈ S, q i (Sum.inr j) = (M : ℤ) * g j := by
      rw [Finset.sum_congr rfl (fun i hi => show q i (Sum.inr j) = g j from
        congrFun (hSw i hi) j)]
      simp [hScard]
    rw [hsum] at hp
    simp only [Y, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at hp
    simp only [Pi.neg_apply]
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩
    · right
      constructor
      · nlinarith
      · nlinarith
    · left
      constructor
      · nlinarith
      · nlinarith
  · simp only [Pi.neg_apply, abs_neg]
    exact abs_pos.mpr hg0
  · simp only [Pi.neg_apply, abs_neg]
    have := (Fintype.mem_piFinset.1 hgF) j0
    rw [Finset.mem_Icc] at this
    exact abs_le.mpr this
  · intro t
    have hp := fam_partial (fun i => q i (Sum.inl t)) (Y (Sum.inl t)) (fun i => hconf _ i)
      (hcoord _) S
    simpa [Y] using hp
end IDPDilation.L16Aux
end
section
open Matrix
namespace IDPDilation.L16Aux
theorem elim_add {ρ' : Type} {d : ℕ} (a b : Fin d → ℤ) :
    (Sum.elim (a + b) 0 : Fin d ⊕ ρ' → ℤ) = Sum.elim a 0 + Sum.elim b 0 := by
  ext (j | j) <;> simp
theorem elim_sub {ρ' : Type} {d : ℕ} (a b : Fin d → ℤ) :
    (Sum.elim (a - b) 0 : Fin d ⊕ ρ' → ℤ) = Sum.elim a 0 - Sum.elim b 0 := by
  ext (j | j) <;> simp
theorem main_aux {ρ' τ : Type} [Fintype τ] {d : ℕ} (A : Matrix (Fin d ⊕ ρ') τ ℤ) (G : ℕ)
    (hG : ∀ y : τ ⊕ Fin d → ℤ, aug A *ᵥ y = 0 → ∃ gs : List (τ ⊕ Fin d → ℤ),
      (∀ g ∈ gs, aug A *ᵥ g = 0 ∧ (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧
        gs.sum = y)
    (M : ℕ) (hM : 1 ≤ M) (r : Fin d ⊕ ρ' → ℤ) (k : ℕ) :
    ∀ (n : ℕ) (xs : Fin k → τ → ℤ) (zs : Fin k → Fin d → ℤ),
      (∑ i, ∑ j, |zs i j|).toNat = n → ∑ i, zs i = 0 →
      (∀ i, A *ᵥ xs i = r + (M : ℤ) • Sum.elim (zs i) 0) →
      ∃ (xs' : Fin k → τ → ℤ) (zs' : Fin k → Fin d → ℤ),
        (∀ i, A *ᵥ xs' i = r + (M : ℤ) • Sum.elim (zs' i) 0) ∧
        ∑ i, zs' i = 0 ∧ (∀ i j, |zs' i j| ≤ (((2 * G + 1) ^ d * G : ℕ) : ℤ)) ∧
        ∑ i, xs' i = ∑ i, xs i ∧
        (∀ t (lo hi : ℤ), (∀ i, lo ≤ xs i t ∧ xs i t ≤ hi) → ∀ i, lo ≤ xs' i t ∧ xs' i t ≤ hi) := by
  classical
  set B : ℤ := (((2 * G + 1) ^ d * G : ℕ) : ℤ) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hGB : (G : ℤ) ≤ B := by
    have : G ≤ (2 * G + 1) ^ d * G := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    rw [hBdef]; exact_mod_cast this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro xs zs hn hz hA
  by_cases hgood : ∀ i j, |zs i j| ≤ B
  · exact ⟨xs, zs, hA, hz, hgood, rfl, fun t lo hi h i => h i⟩
  push Not at hgood
  obtain ⟨i0, j0, hbad⟩ := hgood
  have hsumj : ∑ i, zs i j0 = 0 := by
    have := congrFun hz j0
    rw [Finset.sum_apply] at this
    simpa using this
  obtain ⟨iA, iB, h1, h2, hgap⟩ : ∃ iA iB, zs iA j0 < 0 ∧ 0 < zs iB j0 ∧
      B < zs iB j0 - zs iA j0 := by
    rcases abs_cases (zs i0 j0) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hpos : B < zs i0 j0 := by rw [ha] at hbad; exact hbad
      obtain ⟨i1, hi1⟩ : ∃ i1, zs i1 j0 < 0 := by
        by_contra hc'
        push Not at hc'
        have : (0 : ℤ) < ∑ i, zs i j0 :=
          Finset.sum_pos' (fun i _ => hc' i) ⟨i0, Finset.mem_univ _, by linarith⟩
        omega
      exact ⟨i1, i0, hi1, by linarith, by linarith⟩
    · have hneg : zs i0 j0 < -B := by rw [ha] at hbad; linarith
      obtain ⟨i2, hi2⟩ : ∃ i2, 0 < zs i2 j0 := by
        by_contra hc'
        push Not at hc'
        have : ∑ i, zs i j0 < 0 :=
          Finset.sum_neg' (fun i _ => hc' i) ⟨i0, Finset.mem_univ _, by linarith⟩
        omega
      exact ⟨i0, i2, by linarith, hi2, by linarith⟩
  have hAB : iA ≠ iB := by intro h; subst h; linarith
  set y : τ → ℤ := xs iB - xs iA with hydef
  set z : Fin d → ℤ := zs iB - zs iA with hzdef
  have hy : A *ᵥ y = (M : ℤ) • Sum.elim z 0 := by
    rw [hydef, Matrix.mulVec_sub, hA, hA, hzdef, elim_sub, smul_sub]
    abel
  have hzj : B < |z j0| := by
    have : z j0 = zs iB j0 - zs iA j0 := rfl
    rw [abs_of_pos (by rw [this]; linarith), this]; exact hgap
  obtain ⟨s, p, hs, hpconf, hp0, hpG, hsy⟩ := claim A G hG M hM y z hy j0 hzj
  have hzj0 : z j0 = zs iB j0 - zs iA j0 := rfl
  have hpj0 : 0 < p j0 := by
    rcases hpconf j0 with ⟨a, b⟩ | ⟨a, b⟩
    · rcases abs_cases (p j0) with ⟨c, _⟩ | ⟨c, _⟩ <;> omega
    · omega
  have hpj0' : p j0 < z j0 := by
    have : p j0 ≤ |p j0| := le_abs_self _
    omega
  set xs' : Fin k → τ → ℤ := fun i => xs i + (if i = iA then s else 0) - (if i = iB then s else 0)
    with hxs'
  set zs' : Fin k → Fin d → ℤ :=
    fun i => zs i + (if i = iA then p else 0) - (if i = iB then p else 0) with hzs'
  have hxA : xs' iA = xs iA + s := by simp [hxs', hAB]
  have hxB : xs' iB = xs iB - s := by simp [hxs', hAB.symm]
  have hxo : ∀ i, i ≠ iA → i ≠ iB → xs' i = xs i := by intro i h1 h2; simp [hxs', h1, h2]
  have hzA : zs' iA = zs iA + p := by simp [hzs', hAB]
  have hzB : zs' iB = zs iB - p := by simp [hzs', hAB.symm]
  have hzo : ∀ i, i ≠ iA → i ≠ iB → zs' i = zs i := by intro i h1 h2; simp [hzs', h1, h2]
  have hA' : ∀ i, A *ᵥ xs' i = r + (M : ℤ) • Sum.elim (zs' i) 0 := by
    intro i
    by_cases hia : i = iA
    · subst hia
      rw [hxA, hzA, Matrix.mulVec_add, hA, hs, elim_add, smul_add]; abel
    · by_cases hib : i = iB
      · subst hib
        rw [hxB, hzB, Matrix.mulVec_sub, hA, hs, elim_sub, smul_sub]; abel
      · rw [hxo i hia hib, hzo i hia hib, hA]
  have hz' : ∑ i, zs' i = 0 := by
    simp only [hzs', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hz]
    abel
  have hxsum : ∑ i, xs' i = ∑ i, xs i := by
    simp only [hxs', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    abel
  set φ : (Fin k → Fin d → ℤ) → Fin k → ℤ := fun w i => ∑ j, |w i j| with hφ
  have hpair : φ zs' iA + φ zs' iB < φ zs iA + φ zs iB := by
    simp only [hφ, ← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro j _
      rw [hzA, hzB]
      simp only [Pi.add_apply, Pi.sub_apply]
      exact abs_pair_le (zs iA j) (zs iB j) (p j) (hpconf j)
    · refine ⟨j0, Finset.mem_univ _, ?_⟩
      rw [hzA, hzB]
      simp only [Pi.add_apply, Pi.sub_apply]
      exact abs_pair_lt (zs iA j0) (zs iB j0) (p j0) h1 h2 hpj0 (by rw [← hzj0]; exact hpj0')
  have hdiff : ∑ i, (φ zs' i - φ zs i) = (φ zs' iA - φ zs iA) + (φ zs' iB - φ zs iB) := by
    apply Fintype.sum_eq_add iA iB hAB
    intro i ⟨h1, h2⟩
    show (∑ j, |zs' i j|) - ∑ j, |zs i j| = 0
    rw [hzo i h1 h2]; ring
  have hlt : ∑ i, φ zs' i < ∑ i, φ zs i := by
    have : ∑ i, φ zs' i - ∑ i, φ zs i < 0 := by
      rw [← Finset.sum_sub_distrib, hdiff]; linarith
    linarith
  have hnn : 0 ≤ ∑ i, φ zs' i := by
    apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _; exact abs_nonneg _
  have hlt' : (∑ i, ∑ j, |zs' i j|).toNat < n := by
    rw [← hn]
    have hh : ∑ i, φ zs' i = ∑ i, ∑ j, |zs' i j| := rfl
    have hh2 : ∑ i, φ zs i = ∑ i, ∑ j, |zs i j| := rfl
    rw [← hh, ← hh2]
    omega
  obtain ⟨xs'', zs'', h1'', h2'', h3'', h4'', h5''⟩ := ih _ hlt' xs' zs' rfl hz' hA'
  refine ⟨xs'', zs'', h1'', h2'', h3'', by rw [h4'', hxsum], ?_⟩
  intro t lo hi hlo
  apply h5'' t lo hi
  intro i
  by_cases hia : i = iA
  · subst hia
    rw [hxA]
    have hA1 := hlo i
    have hB1 := hlo iB
    simp only [Pi.add_apply]
    rcases hsy t with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [hydef, Pi.sub_apply] at a b <;>
      constructor <;> linarith
  · by_cases hib : i = iB
    · subst hib
      rw [hxB]
      have hA1 := hlo iA
      have hB1 := hlo i
      simp only [Pi.sub_apply]
      rcases hsy t with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [hydef, Pi.sub_apply] at a b <;>
        constructor <;> linarith
    · rw [hxo i hia hib]; exact hlo i
end IDPDilation.L16Aux
end
end
section
open Matrix
namespace IDPDilation.L16CAux
open IDPDilation.L16Aux
theorem main_aux_cvx {ρ' τ : Type} [Fintype τ] {d : ℕ} (A : Matrix (Fin d ⊕ ρ') τ ℤ) (G : ℕ)
    (hG : ∀ y : τ ⊕ Fin d → ℤ, aug A *ᵥ y = 0 → ∃ gs : List (τ ⊕ Fin d → ℤ),
      (∀ g ∈ gs, aug A *ᵥ g = 0 ∧ (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧
        gs.sum = y)
    (M : ℕ) (hM : 1 ≤ M) (r : Fin d ⊕ ρ' → ℤ) (k : ℕ) :
    ∀ (n : ℕ) (xs : Fin k → τ → ℤ) (zs : Fin k → Fin d → ℤ),
      (∑ i, ∑ j, |zs i j|).toNat = n → ∑ i, zs i = 0 →
      (∀ i, A *ᵥ xs i = r + (M : ℤ) • Sum.elim (zs i) 0) →
      ∃ (xs' : Fin k → τ → ℤ) (zs' : Fin k → Fin d → ℤ),
        (∀ i, A *ᵥ xs' i = r + (M : ℤ) • Sum.elim (zs' i) 0) ∧
        ∑ i, zs' i = 0 ∧ (∀ i j, |zs' i j| ≤ (((2 * G + 1) ^ d * G : ℕ) : ℤ)) ∧
        ∑ i, xs' i = ∑ i, xs i ∧
        (∀ t (lo hi : ℤ), (∀ i, lo ≤ xs i t ∧ xs i t ≤ hi) → ∀ i, lo ≤ xs' i t ∧ xs' i t ≤ hi) ∧
        (∀ g : τ → ℝ → ℝ, (∀ t, ConvexOn ℝ Set.univ (g t)) →
          ∑ i, ∑ t, g t (xs' i t) ≤ ∑ i, ∑ t, g t (xs i t)) := by
  classical
  set B : ℤ := (((2 * G + 1) ^ d * G : ℕ) : ℤ) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hGB : (G : ℤ) ≤ B := by
    have : G ≤ (2 * G + 1) ^ d * G := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    rw [hBdef]; exact_mod_cast this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro xs zs hn hz hA
  by_cases hgood : ∀ i j, |zs i j| ≤ B
  · exact ⟨xs, zs, hA, hz, hgood, rfl, fun t lo hi h i => h i, fun g _ => le_rfl⟩
  push Not at hgood
  obtain ⟨i0, j0, hbad⟩ := hgood
  have hsumj : ∑ i, zs i j0 = 0 := by
    have := congrFun hz j0
    rw [Finset.sum_apply] at this
    simpa using this
  obtain ⟨iA, iB, h1, h2, hgap⟩ : ∃ iA iB, zs iA j0 < 0 ∧ 0 < zs iB j0 ∧
      B < zs iB j0 - zs iA j0 := by
    rcases abs_cases (zs i0 j0) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hpos : B < zs i0 j0 := by rw [ha] at hbad; exact hbad
      obtain ⟨i1, hi1⟩ : ∃ i1, zs i1 j0 < 0 := by
        by_contra hc'
        push Not at hc'
        have : (0 : ℤ) < ∑ i, zs i j0 :=
          Finset.sum_pos' (fun i _ => hc' i) ⟨i0, Finset.mem_univ _, by linarith⟩
        omega
      exact ⟨i1, i0, hi1, by linarith, by linarith⟩
    · have hneg : zs i0 j0 < -B := by rw [ha] at hbad; linarith
      obtain ⟨i2, hi2⟩ : ∃ i2, 0 < zs i2 j0 := by
        by_contra hc'
        push Not at hc'
        have : ∑ i, zs i j0 < 0 :=
          Finset.sum_neg' (fun i _ => hc' i) ⟨i0, Finset.mem_univ _, by linarith⟩
        omega
      exact ⟨i0, i2, by linarith, hi2, by linarith⟩
  have hAB : iA ≠ iB := by intro h; subst h; linarith
  set y : τ → ℤ := xs iB - xs iA with hydef
  set z : Fin d → ℤ := zs iB - zs iA with hzdef
  have hy : A *ᵥ y = (M : ℤ) • Sum.elim z 0 := by
    rw [hydef, Matrix.mulVec_sub, hA, hA, hzdef, elim_sub, smul_sub]
    abel
  have hzj : B < |z j0| := by
    have : z j0 = zs iB j0 - zs iA j0 := rfl
    rw [abs_of_pos (by rw [this]; linarith), this]; exact hgap
  obtain ⟨s, p, hs, hpconf, hp0, hpG, hsy⟩ := claim A G hG M hM y z hy j0 hzj
  have hzj0 : z j0 = zs iB j0 - zs iA j0 := rfl
  have hpj0 : 0 < p j0 := by
    rcases hpconf j0 with ⟨a, b⟩ | ⟨a, b⟩
    · rcases abs_cases (p j0) with ⟨c, _⟩ | ⟨c, _⟩ <;> omega
    · omega
  have hpj0' : p j0 < z j0 := by
    have : p j0 ≤ |p j0| := le_abs_self _
    omega
  set xs' : Fin k → τ → ℤ := fun i => xs i + (if i = iA then s else 0) - (if i = iB then s else 0)
    with hxs'
  set zs' : Fin k → Fin d → ℤ :=
    fun i => zs i + (if i = iA then p else 0) - (if i = iB then p else 0) with hzs'
  have hxA : xs' iA = xs iA + s := by simp [hxs', hAB]
  have hxB : xs' iB = xs iB - s := by simp [hxs', hAB.symm]
  have hxo : ∀ i, i ≠ iA → i ≠ iB → xs' i = xs i := by intro i h1 h2; simp [hxs', h1, h2]
  have hzA : zs' iA = zs iA + p := by simp [hzs', hAB]
  have hzB : zs' iB = zs iB - p := by simp [hzs', hAB.symm]
  have hzo : ∀ i, i ≠ iA → i ≠ iB → zs' i = zs i := by intro i h1 h2; simp [hzs', h1, h2]
  have hA' : ∀ i, A *ᵥ xs' i = r + (M : ℤ) • Sum.elim (zs' i) 0 := by
    intro i
    by_cases hia : i = iA
    · subst hia
      rw [hxA, hzA, Matrix.mulVec_add, hA, hs, elim_add, smul_add]; abel
    · by_cases hib : i = iB
      · subst hib
        rw [hxB, hzB, Matrix.mulVec_sub, hA, hs, elim_sub, smul_sub]; abel
      · rw [hxo i hia hib, hzo i hia hib, hA]
  have hz' : ∑ i, zs' i = 0 := by
    simp only [hzs', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hz]
    abel
  have hxsum : ∑ i, xs' i = ∑ i, xs i := by
    simp only [hxs', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    abel
  set φ : (Fin k → Fin d → ℤ) → Fin k → ℤ := fun w i => ∑ j, |w i j| with hφ
  have hpair : φ zs' iA + φ zs' iB < φ zs iA + φ zs iB := by
    simp only [hφ, ← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro j _
      rw [hzA, hzB]
      simp only [Pi.add_apply, Pi.sub_apply]
      exact abs_pair_le (zs iA j) (zs iB j) (p j) (hpconf j)
    · refine ⟨j0, Finset.mem_univ _, ?_⟩
      rw [hzA, hzB]
      simp only [Pi.add_apply, Pi.sub_apply]
      exact abs_pair_lt (zs iA j0) (zs iB j0) (p j0) h1 h2 hpj0 (by rw [← hzj0]; exact hpj0')
  have hdiff : ∑ i, (φ zs' i - φ zs i) = (φ zs' iA - φ zs iA) + (φ zs' iB - φ zs iB) := by
    apply Fintype.sum_eq_add iA iB hAB
    intro i ⟨h1, h2⟩
    show (∑ j, |zs' i j|) - ∑ j, |zs i j| = 0
    rw [hzo i h1 h2]; ring
  have hlt : ∑ i, φ zs' i < ∑ i, φ zs i := by
    have : ∑ i, φ zs' i - ∑ i, φ zs i < 0 := by
      rw [← Finset.sum_sub_distrib, hdiff]; linarith
    linarith
  have hnn : 0 ≤ ∑ i, φ zs' i := by
    apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _; exact abs_nonneg _
  have hlt' : (∑ i, ∑ j, |zs' i j|).toNat < n := by
    rw [← hn]
    have hh : ∑ i, φ zs' i = ∑ i, ∑ j, |zs' i j| := rfl
    have hh2 : ∑ i, φ zs i = ∑ i, ∑ j, |zs i j| := rfl
    rw [← hh, ← hh2]
    omega
  obtain ⟨xs'', zs'', h1'', h2'', h3'', h4'', h5'', h6''⟩ := ih _ hlt' xs' zs' rfl hz' hA'
  refine ⟨xs'', zs'', h1'', h2'', h3'', by rw [h4'', hxsum], ?_, ?_⟩
  swap
  · intro g hg
    refine le_trans (h6'' g hg) ?_
    have hd : ∑ i, (∑ t, g t (xs' i t) - ∑ t, g t (xs i t)) =
        (∑ t, g t (xs' iA t) - ∑ t, g t (xs iA t)) + (∑ t, g t (xs' iB t) - ∑ t, g t (xs iB t)) := by
      apply Fintype.sum_eq_add iA iB hAB
      intro i ⟨h1, h2⟩
      rw [hxo i h1 h2]; ring
    have hle : (∑ t, g t (xs' iA t) - ∑ t, g t (xs iA t)) + (∑ t, g t (xs' iB t) - ∑ t, g t (xs iB t)) ≤ 0 := by
      have : ∑ t, (g t (xs' iA t) + g t (xs' iB t)) ≤ ∑ t, (g t (xs iA t) + g t (xs iB t)) := by
        apply Finset.sum_le_sum; intro t _
        rw [hxA, hxB]
        simp only [Pi.add_apply, Pi.sub_apply]
        apply IDPDilation.DCAux.pair_convex (g t) (hg t) _ _ _ _ (by ring)
        rcases hsy t with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [hydef, Pi.sub_apply] at a b
        · constructor
          · exact le_trans (min_le_left _ _) (by linarith)
          · exact le_trans (by linarith) (le_max_right _ _)
        · constructor
          · exact le_trans (min_le_right _ _) (by linarith)
          · exact le_trans (by linarith) (le_max_left _ _)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
      linarith
    have : ∑ i, ∑ t, g t (xs' i t) - ∑ i, ∑ t, g t (xs i t) ≤ 0 := by
      rw [← Finset.sum_sub_distrib, hd]; exact hle
    linarith
  intro t lo hi hlo
  apply h5'' t lo hi
  intro i
  by_cases hia : i = iA
  · subst hia
    rw [hxA]
    have hA1 := hlo i
    have hB1 := hlo iB
    simp only [Pi.add_apply]
    rcases hsy t with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [hydef, Pi.sub_apply] at a b <;>
      constructor <;> linarith
  · by_cases hib : i = iB
    · subst hib
      rw [hxB]
      have hA1 := hlo iA
      have hB1 := hlo i
      simp only [Pi.sub_apply]
      rcases hsy t with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [hydef, Pi.sub_apply] at a b <;>
        constructor <;> linarith
    · rw [hxo i hia hib]; exact hlo i
end IDPDilation.L16CAux
end
section
open Matrix
namespace IDPDilation.L17JAux
open FourBlockIP.FPT
theorem embed_mulVec {d m' : ℕ} (w : Fin d → ℤ) (a : Fin (d + m')) :
    (Matrix.of (fun (a : Fin (d + m')) (j : Fin d) =>
        if finSumFinEquiv.symm a = Sum.inl j then (1 : ℤ) else 0)).mulVec w a =
      Sum.elim w (0 : Fin m' → ℤ) (finSumFinEquiv.symm a) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rcases h : finSumFinEquiv.symm a with j | j
  · simp only [Sum.elim_inl, Sum.inl.injEq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]; simp
  · simp
theorem lemma_17_jensen (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {d m' n : ℕ} (A : Matrix (Fin (d + m')) (Fin n) ℤ)
    (hA : (⟨d + m', n, A⟩ : SizedMatrix) ∈ cls) (G : ℕ)
    (hG : ∀ y : Fin n ⊕ Fin d → ℤ,
      Matrix.fromCols (A.submatrix finSumFinEquiv id)
          (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ y = 0 →
      ∃ gs : List (Fin n ⊕ Fin d → ℤ),
        (∀ g ∈ gs, Matrix.fromCols (A.submatrix finSumFinEquiv id)
            (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y)
    (ℓ : ℕ) (hℓ : (2 * d * ((2 * G + 1) ^ d * G) + 1) ^ d ≤ 2 ^ ℓ) (r : Fin (d + m') → ℤ)
    (k : ℕ) (hk : 0 < k) (x : Fin k → Fin n → ℤ) (z : Fin k → Fin d → ℤ) (hz : ∑ i, z i = 0)
    (hx : ∀ i, (fun a => ∑ j, A a j * x i j) =
      r + ((2 ^ ℓ * N : ℕ) : ℤ) • (fun a => Sum.elim (z i) (0 : Fin m' → ℤ) (finSumFinEquiv.symm a)))
    (g : Fin n → ℝ → ℝ) (hg : ∀ j, ConvexOn ℝ Set.univ (g j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ xh : Fin n → ℤ, (fun a => ∑ j, A a j * xh j) = r ∧
      (k : ℝ) * ∑ j, g j (xh j) ≤ ∑ i, ∑ j, g j (x i j) + ε := by
  classical
  set A' : Matrix (Fin d ⊕ Fin m') (Fin n) ℤ := A.submatrix finSumFinEquiv id with hA'def
  set r' : Fin d ⊕ Fin m' → ℤ := fun q => r (finSumFinEquiv q) with hr'
  set M : ℕ := 2 ^ ℓ * N with hM
  have hM1 : 1 ≤ M := Nat.mul_pos (by positivity) hN
  have hxA' : ∀ i, A' *ᵥ x i = r' + (M : ℤ) • Sum.elim (z i) 0 := by
    intro i; funext q
    have := congrFun (hx i) (finSumFinEquiv q)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply] at this
    simp only [Matrix.mulVec, dotProduct, hA'def, Matrix.submatrix_apply, id, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hr']
    rw [this]
  obtain ⟨x', z', hx'A, hz', hzB', -, -, hcvx⟩ :=
    IDPDilation.L16CAux.main_aux_cvx A' G hG M hM1 r' k _ x z rfl hz hxA'
  set E : Matrix (Fin (d + m')) (Fin d) ℤ := Matrix.of (fun a j =>
    if finSumFinEquiv.symm a = Sum.inl j then (1 : ℤ) else 0) with hE
  have hx'' : ∀ i, (fun a => ∑ j, A a j * x' i j) = r + ((2 ^ ℓ * N : ℕ) : ℤ) • (E.mulVec (z' i)) := by
    intro i; funext a
    have := congrFun (hx'A i) (finSumFinEquiv.symm a)
    simp only [Matrix.mulVec, dotProduct, hA'def, Matrix.submatrix_apply, id, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hr', Equiv.apply_symm_apply] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [this, hE, embed_mulVec]
  obtain ⟨xh, hxh, hineq⟩ := IDPDilation.J17Aux.uniform_jensen cls N hN hIDP hcls A hA E r
    ((2 * G + 1) ^ d * G) ℓ hℓ k hk x' z' hzB' hz' hx'' g hg ε hε
  exact ⟨xh, hxh, le_trans hineq (by linarith [hcvx g hg])⟩
end IDPDilation.L17JAux
end
section
open Matrix
namespace IDPDilation.L17WAux
open FourBlockIP.FPT
theorem lemma_17_weighted (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {d m' n : ℕ} (A : Matrix (Fin (d + m')) (Fin n) ℤ)
    (hA : (⟨d + m', n, A⟩ : SizedMatrix) ∈ cls) (G : ℕ)
    (hG : ∀ y : Fin n ⊕ Fin d → ℤ,
      Matrix.fromCols (A.submatrix finSumFinEquiv id)
          (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ y = 0 →
      ∃ gs : List (Fin n ⊕ Fin d → ℤ),
        (∀ g ∈ gs, Matrix.fromCols (A.submatrix finSumFinEquiv id)
            (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y)
    (ℓ : ℕ) (hℓ : (2 * d * ((2 * G + 1) ^ d * G) + 1) ^ d ≤ 2 ^ ℓ) (r : Fin (d + m') → ℤ)
    (k : ℕ) (w : Fin k → ℕ) (hw : 0 < ∑ i, w i) (x : Fin k → Fin n → ℤ) (z : Fin k → Fin d → ℤ)
    (hz : ∑ i, w i • z i = 0)
    (hx : ∀ i, (fun a => ∑ j, A a j * x i j) =
      r + ((2 ^ ℓ * N : ℕ) : ℤ) • (fun a => Sum.elim (z i) (0 : Fin m' → ℤ) (finSumFinEquiv.symm a)))
    (g : Fin n → ℝ → ℝ) (hg : ∀ j, ConvexOn ℝ Set.univ (g j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ xh : Fin n → ℤ, (fun a => ∑ j, A a j * xh j) = r ∧
      ((∑ i, w i : ℕ) : ℝ) * ∑ j, g j (xh j) ≤ ∑ i, (w i : ℝ) * ∑ j, g j (x i j) + ε := by
  classical
  set W := ∑ i, w i with hW
  have hcard : Fintype.card (Σ i, Fin (w i)) = W := by simp [Fintype.card_sigma, hW]
  let eqv : (Σ i, Fin (w i)) ≃ Fin W := Fintype.equivFinOfCardEq hcard
  have hsum : ∀ {β : Type} [AddCommMonoid β] (F : Fin k → β),
      ∑ q : Fin W, F (eqv.symm q).1 = ∑ i, w i • F i := by
    intro β _ F
    rw [← eqv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_sigma]
    simp
  obtain ⟨xh, hxh, hineq⟩ := IDPDilation.L17JAux.lemma_17_jensen cls N hN hIDP hcls A hA G hG ℓ hℓ r
    W hw (fun q => x (eqv.symm q).1) (fun q => z (eqv.symm q).1)
    (by rw [hsum (fun i => z i)]; exact hz) (fun q => hx _) g hg ε hε
  refine ⟨xh, hxh, ?_⟩
  have h2 := hsum (fun i => ∑ j, g j (x i j))
  simp only [nsmul_eq_mul] at h2
  rw [← h2]
  exact hineq
end IDPDilation.L17WAux
end
section
namespace IDPDilation.L17FAux
theorem epi_comb (φ : ℝ → EReal) (hconv : Convex ℝ {q : ℝ × ℝ | φ q.1 ≤ (q.2 : EReal)})
    (x y vx vy θ : ℝ) (hx : φ x ≤ (vx : EReal)) (hy : φ y ≤ (vy : EReal)) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    φ (θ * x + (1 - θ) * y) ≤ ((θ * vx + (1 - θ) * vy : ℝ) : EReal) := by
  have := hconv (show (x, vx) ∈ {q : ℝ × ℝ | φ q.1 ≤ (q.2 : EReal)} from hx)
    (show (y, vy) ∈ {q : ℝ × ℝ | φ q.1 ≤ (q.2 : EReal)} from hy) h0 (by linarith : 0 ≤ 1 - θ)
    (by ring)
  simpa using this
theorem fin_val (φ : ℝ → EReal) (hbot : ∀ x, φ x ≠ ⊥) (x : ℝ) (hx : φ x ≠ ⊤) :
    φ x = (((φ x).toReal : ℝ) : EReal) := (EReal.coe_toReal hx (hbot x)).symm
theorem fin_between (φ : ℝ → EReal) (hbot : ∀ x, φ x ≠ ⊥)
    (hconv : Convex ℝ {q : ℝ × ℝ | φ q.1 ≤ (q.2 : EReal)})
    (L R a : ℤ) (hL : φ L ≠ ⊤) (hR : φ R ≠ ⊤) (h1 : L ≤ a) (h2 : a ≤ R) : φ a ≠ ⊤ := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h]; exact hL
  have hLR : (L : ℝ) < R := by exact_mod_cast lt_of_lt_of_le h h2
  set θ : ℝ := ((R : ℝ) - a) / ((R : ℝ) - L) with hθ
  have hpos : (0 : ℝ) < (R : ℝ) - L := by linarith
  have ha1 : (L : ℝ) ≤ a := by exact_mod_cast h1
  have ha2 : (a : ℝ) ≤ R := by exact_mod_cast h2
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hpos]; linarith
  have e := epi_comb φ hconv L R _ _ θ (le_of_eq (fin_val φ hbot _ hL))
    (le_of_eq (fin_val φ hbot _ hR)) hθ0 hθ1
  have harg : θ * (L : ℝ) + (1 - θ) * R = a := by
    rw [hθ]; field_simp; ring
  rw [harg] at e
  intro htop
  rw [htop] at e
  exact (EReal.coe_ne_top _) (top_le_iff.mp e)
theorem three_point (φ : ℝ → EReal) (hbot : ∀ x, φ x ≠ ⊥)
    (hconv : Convex ℝ {q : ℝ × ℝ | φ q.1 ≤ (q.2 : EReal)})
    (p q s : ℤ) (hp : φ p ≠ ⊤) (hs : φ s ≠ ⊤) (h1 : p < q) (h2 : q < s) :
    ((s : ℝ) - p) * (φ q).toReal ≤ ((s : ℝ) - q) * (φ p).toReal + ((q : ℝ) - p) * (φ s).toReal := by
  have hq : φ q ≠ ⊤ := fin_between φ hbot hconv p s q hp hs h1.le h2.le
  have hps : (p : ℝ) < s := by exact_mod_cast h1.trans h2
  have hq1 : (p : ℝ) < q := by exact_mod_cast h1
  have hq2 : (q : ℝ) < s := by exact_mod_cast h2
  set θ : ℝ := ((s : ℝ) - q) / ((s : ℝ) - p) with hθ
  have hpos : (0 : ℝ) < (s : ℝ) - p := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hpos]; linarith
  have e := epi_comb φ hconv p s _ _ θ (le_of_eq (fin_val φ hbot _ hp))
    (le_of_eq (fin_val φ hbot _ hs)) hθ0 hθ1
  have harg : θ * (p : ℝ) + (1 - θ) * s = q := by
    rw [hθ]; field_simp; ring
  rw [harg, fin_val φ hbot _ hq, EReal.coe_le_coe_iff] at e
  have : ((s : ℝ) - p) * (φ q).toReal ≤ ((s : ℝ) - p) *
      (θ * (φ p).toReal + (1 - θ) * (φ s).toReal) := mul_le_mul_of_nonneg_left e hpos.le
  have h3 : ((s : ℝ) - p) * (θ * (φ p).toReal + (1 - θ) * (φ s).toReal) =
      ((s : ℝ) - q) * (φ p).toReal + ((q : ℝ) - p) * (φ s).toReal := by
    rw [hθ]; field_simp; ring
  linarith
theorem sup_affine_convex {ι : Type} (s : Finset ι) (hs : s.Nonempty) (α β : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun t => s.sup' hs (fun a => α a * t + β a)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  apply Finset.sup'_le
  intro i hi
  have h1 : α i * x + β i ≤ s.sup' hs (fun a => α a * x + β a) := Finset.le_sup' (fun a => α a * x + β a) hi
  have h2 : α i * y + β i ≤ s.sup' hs (fun a => α a * y + β a) := Finset.le_sup' (fun a => α a * y + β a) hi
  have : α i * (a * x + b * y) + β i = a * (α i * x + β i) + b * (α i * y + β i) := by
    have : β i = (a + b) * β i := by rw [hab, one_mul]
    linear_combination this
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
theorem surrogate (φ : ℝ → EReal) (hbot : ∀ x, φ x ≠ ⊥)
    (hconv : Convex ℝ {q : ℝ × ℝ | φ q.1 ≤ (q.2 : EReal)})
    (L R : ℤ) (hLR : L ≤ R) (hL : φ L ≠ ⊤) (hR : φ R ≠ ⊤) (K : ℝ) (hK : 0 ≤ K) :
    ∃ g : ℝ → ℝ, ConvexOn ℝ Set.univ g ∧
      (∀ b : ℤ, L ≤ b → b ≤ R → φ b = ((g b : ℝ) : EReal)) ∧
      (∀ b : ℤ, (b < L ∨ R < b) → K ≤ g b) ∧
      (∀ b : ℤ, -(∑ a ∈ Finset.Icc L R, |(φ a).toReal|) ≤ g b) := by
  classical
  set fr : ℤ → ℝ := fun a => (φ a).toReal with hfr
  set T : ℝ := ∑ a ∈ Finset.Icc L R, |fr a| with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun a _ => abs_nonneg _)
  have hTa : ∀ a, L ≤ a → a ≤ R → |fr a| ≤ T := fun a h1 h2 =>
    Finset.single_le_sum (f := fun a => |fr a|) (fun a _ => abs_nonneg _)
      (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  set S : ℝ := 2 * T + K with hS
  let α : ℤ → ℝ := fun a => if a < L then -S else if R ≤ a then S else fr (a + 1) - fr a
  let β : ℤ → ℝ := fun a => if a < L then fr L + S * L else if R ≤ a then fr R - S * R
    else fr a - (fr (a + 1) - fr a) * a
  have hne : (Finset.Icc (L - 1) R).Nonempty := ⟨L - 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  set g : ℝ → ℝ := fun t => (Finset.Icc (L - 1) R).sup' hne (fun a => α a * t + β a) with hg
  have hfin : ∀ a, L ≤ a → a ≤ R → φ a ≠ ⊤ := fun a h1 h2 => fin_between φ hbot hconv L R a hL hR h1 h2
  have hbelow : ∀ b : ℤ, L ≤ b → b ≤ R → ∀ a ∈ Finset.Icc (L - 1) R, α a * b + β a ≤ fr b := by
    intro b hb1 hb2 a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    have hTb := hTa b hb1 hb2
    have hTL := hTa L le_rfl hLR
    have hTR := hTa R hLR le_rfl
    have hbL : (L : ℝ) ≤ b := by exact_mod_cast hb1
    have hbR : (b : ℝ) ≤ R := by exact_mod_cast hb2
    by_cases h1 : a < L
    · simp only [α, β, h1, if_true]
      rcases eq_or_lt_of_le hb1 with h | h
      · rw [← h]; ring_nf; rfl
      · have : (L : ℝ) + 1 ≤ b := by exact_mod_cast h
        have := abs_le.mp hTb; have := abs_le.mp hTL
        nlinarith
    · by_cases h2 : R ≤ a
      · simp only [α, β, h1, h2, if_false, if_true]
        rcases eq_or_lt_of_le hb2 with h | h
        · rw [h]; ring_nf; rfl
        · have : (b : ℝ) + 1 ≤ R := by exact_mod_cast h
          have := abs_le.mp hTb; have := abs_le.mp hTR
          nlinarith
      · simp only [α, β, h1, h2, if_false]
        push Not at h1 h2
        have hfa := hfin a h1 h2.le
        have hfa1 := hfin (a + 1) (by omega) (by omega)
        have hfb := hfin b hb1 hb2
        rcases lt_trichotomy b a with h | h | h
        · have e := three_point φ hbot hconv b a (a + 1) hfb hfa1 h (by omega)
          simp only [fr]; push_cast at e ⊢; nlinarith
        · rw [h]; ring_nf; rfl
        · rcases eq_or_lt_of_le (show a + 1 ≤ b by omega) with h' | h'
          · rw [← h']; push_cast; ring_nf; rfl
          · have e := three_point φ hbot hconv a (a + 1) b hfa hfb (by omega) h'
            simp only [fr]; push_cast at e ⊢; nlinarith
  have hval : ∀ b : ℤ, L ≤ b → b ≤ R → g b = fr b := by
    intro b hb1 hb2
    apply le_antisymm
    · exact Finset.sup'_le _ _ (hbelow b hb1 hb2)
    · rcases lt_or_eq_of_le hb2 with h | h
      · have hmem : b ∈ Finset.Icc (L - 1) R := Finset.mem_Icc.mpr ⟨by omega, hb2⟩
        refine le_trans ?_ (Finset.le_sup' (fun a => α a * (b : ℝ) + β a) hmem)
        simp only [α, β, show ¬ b < L by omega, show ¬ R ≤ b by omega, if_false]
        ring_nf; rfl
      · have hmem : R ∈ Finset.Icc (L - 1) R := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        refine le_trans ?_ (Finset.le_sup' (fun a => α a * (b : ℝ) + β a) hmem)
        simp only [α, β, show ¬ R < L by omega, le_refl, if_true, if_false]
        rw [h]; ring_nf; rfl
  refine ⟨g, sup_affine_convex _ hne α β, ?_, ?_, ?_⟩
  · intro b hb1 hb2
    rw [hval b hb1 hb2, fin_val φ hbot _ (hfin b hb1 hb2)]
  · intro b hb
    have hTL := hTa L le_rfl hLR
    have hTR := hTa R hLR le_rfl
    rcases hb with hb | hb
    · have hmem : L - 1 ∈ Finset.Icc (L - 1) R := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      refine le_trans ?_ (Finset.le_sup' (fun a => α a * (b : ℝ) + β a) hmem)
      simp only [α, β, show L - 1 < L by omega, if_true]
      have : (b : ℝ) + 1 ≤ L := by exact_mod_cast hb
      have := abs_le.mp hTL
      nlinarith
    · have hmem : R ∈ Finset.Icc (L - 1) R := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      refine le_trans ?_ (Finset.le_sup' (fun a => α a * (b : ℝ) + β a) hmem)
      simp only [α, β, show ¬ R < L by omega, le_refl, if_true, if_false]
      have : (R : ℝ) + 1 ≤ b := by exact_mod_cast hb
      have := abs_le.mp hTR
      nlinarith
  · intro b
    by_cases hb : L ≤ b ∧ b ≤ R
    · rw [hval b hb.1 hb.2]
      have := abs_le.mp (hTa b hb.1 hb.2)
      linarith
    · have hK' : K ≤ g b := by
        have hTL := hTa L le_rfl hLR
        have hTR := hTa R hLR le_rfl
        rcases (show b < L ∨ R < b by omega) with hb | hb
        · have hmem : L - 1 ∈ Finset.Icc (L - 1) R := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          refine le_trans ?_ (Finset.le_sup' (fun a => α a * (b : ℝ) + β a) hmem)
          simp only [α, β, show L - 1 < L by omega, if_true]
          have : (b : ℝ) + 1 ≤ L := by exact_mod_cast hb
          have := abs_le.mp hTL
          nlinarith
        · have hmem : R ∈ Finset.Icc (L - 1) R := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
          refine le_trans ?_ (Finset.le_sup' (fun a => α a * (b : ℝ) + β a) hmem)
          simp only [α, β, show ¬ R < L by omega, le_refl, if_true, if_false]
          have : (R : ℝ) + 1 ≤ b := by exact_mod_cast hb
          have := abs_le.mp hTR
          nlinarith
      linarith
end IDPDilation.L17FAux
end
section
namespace IDPDilation.L17FAux
theorem rat_of_indep {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ → ℤ) (c : κ → ℤ) (lam : ι → ℝ)
    (hc : ∀ ρ, ∑ i, lam i * (u i ρ : ℝ) = (c ρ : ℝ))
    (hind : ∀ m : ι → ℝ, (∀ i, lam i = 0 → m i = 0) → (∀ ρ, ∑ i, m i * (u i ρ : ℝ) = 0) → m = 0) :
    ∃ q : ι → ℚ, (∀ i, (q i : ℝ) = lam i) := by
  classical
  let u' : ι → κ → ℚ := fun i => if lam i = 0 then 0 else fun ρ => (u i ρ : ℚ)
  let c' : κ → ℚ := fun ρ => (c ρ : ℚ)
  have hmem : c' ∈ Submodule.span ℚ (Set.range u') := by
    by_contra hcn
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hcn inferInstance
    let y : κ → ℚ := fun ρ => f (fun j => if ρ = j then 1 else 0)
    have hfv : ∀ v : κ → ℚ, f v = ∑ ρ, v ρ * y ρ := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ f v]
      simp [y, smul_eq_mul]
    have hzero : ∀ i, lam i ≠ 0 → ∑ ρ, (u i ρ : ℚ) * y ρ = 0 := by
      intro i hi
      have h1 : u' i ∈ Submodule.span ℚ (Set.range u') := Submodule.subset_span ⟨i, rfl⟩
      have h2 : f (u' i) ∈ (Submodule.span ℚ (Set.range u')).map f := Submodule.mem_map_of_mem h1
      rw [hmap, Submodule.mem_bot] at h2
      rw [hfv] at h2
      simpa [u', hi] using h2
    apply hf
    rw [hfv]
    have hR : ((∑ ρ, c' ρ * y ρ : ℚ) : ℝ) = 0 := by
      push_cast
      simp only [c']
      push_cast
      calc ∑ ρ, (c ρ : ℝ) * (y ρ : ℝ) = ∑ ρ, (∑ i, lam i * (u i ρ : ℝ)) * (y ρ : ℝ) := by
            simp only [hc]
        _ = ∑ i, lam i * ∑ ρ, (u i ρ : ℝ) * (y ρ : ℝ) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ρ _ => by ring))
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            by_cases hi : lam i = 0
            · rw [hi, zero_mul]
            · have := hzero i hi
              have h' : ((∑ ρ, (u i ρ : ℚ) * y ρ : ℚ) : ℝ) = 0 := by rw [this]; simp
              push_cast at h'
              rw [h', mul_zero]
    exact_mod_cast hR
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  let q' : ι → ℚ := fun i => if lam i = 0 then 0 else q i
  have hq' : ∀ ρ, ∑ i, (q' i : ℝ) * (u i ρ : ℝ) = (c ρ : ℝ) := by
    intro ρ
    have := congrFun hq ρ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u', c'] at this
    have h2 : ∑ i, q' i * (u i ρ : ℚ) = (c ρ : ℚ) := by
      rw [← this]
      exact Finset.sum_congr rfl (fun i _ => by
        by_cases hi : lam i = 0 <;> simp [q', hi])
    exact_mod_cast h2
  have hm := hind (fun i => (q' i : ℝ) - lam i)
    (fun i hi => by simp [q', hi])
    (fun ρ => by
      simp only [sub_mul, Finset.sum_sub_distrib, hq', hc, sub_self])
  refine ⟨q', fun i => ?_⟩
  have := congrFun hm i
  simp only [Pi.zero_apply] at this
  linarith
theorem rat_weights {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (u : ι → κ → ℤ) (c : κ → ℤ) (ρ0 : κ) (hρ0 : ∀ i, u i ρ0 = 1) (γ : ι → ℝ) :
    ∀ (n : ℕ) (lam : ι → ℝ), (Finset.univ.filter (fun i => lam i ≠ 0)).card = n →
      (∀ i, 0 ≤ lam i) → (∀ ρ, ∑ i, lam i * (u i ρ : ℝ) = (c ρ : ℝ)) →
      ∃ μ : ι → ℚ, (∀ i, 0 ≤ μ i) ∧ (∀ ρ, ∑ i, μ i * (u i ρ : ℚ) = (c ρ : ℚ)) ∧
        ∑ i, (μ i : ℝ) * γ i ≤ ∑ i, lam i * γ i := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lam hn hlam hc
  by_cases hdep : ∃ m : ι → ℝ, (∀ i, lam i = 0 → m i = 0) ∧ (∀ ρ, ∑ i, m i * (u i ρ : ℝ) = 0) ∧ m ≠ 0
  · obtain ⟨m0, hsupp0, hker0, hne0⟩ := hdep
    obtain ⟨m, hsupp, hker, hne, hcost⟩ : ∃ m : ι → ℝ, (∀ i, lam i = 0 → m i = 0) ∧
        (∀ ρ, ∑ i, m i * (u i ρ : ℝ) = 0) ∧ m ≠ 0 ∧ ∑ i, m i * γ i ≤ 0 := by
      by_cases h : ∑ i, m0 i * γ i ≤ 0
      · exact ⟨m0, hsupp0, hker0, hne0, h⟩
      · refine ⟨-m0, fun i hi => by simp [hsupp0 i hi], fun ρ => ?_, neg_ne_zero.mpr hne0, ?_⟩
        · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hker0, neg_zero]
        · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; linarith
    have hsum0 : ∑ i, m i = 0 := by
      have := hker ρ0; simpa [hρ0] using this
    obtain ⟨i1, hi1⟩ : ∃ i, m i < 0 := by
      by_contra hcon
      push Not at hcon
      apply hne
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hcon i)).mp hsum0 i (Finset.mem_univ _)
      simpa using this
    have hNeg : (Finset.univ.filter (fun i => m i < 0)).Nonempty := ⟨i1, by simp [hi1]⟩
    obtain ⟨is, his, hmin⟩ := Finset.exists_min_image _ (fun i => lam i / (-m i)) hNeg
    have his' : m is < 0 := (Finset.mem_filter.mp his).2
    set s := lam is / (-m is) with hs
    have hs0 : 0 ≤ s := div_nonneg (hlam is) (by linarith)
    set lam' : ι → ℝ := fun i => lam i + s * m i with hlam'
    have hlam'0 : ∀ i, 0 ≤ lam' i := by
      intro i
      by_cases hmi : m i < 0
      · have := hmin i (by simp [hmi])
        have hpos : 0 < -m i := by linarith
        rw [le_div_iff₀ hpos] at this
        simp only [hlam']; nlinarith [this]
      · push Not at hmi; simp only [hlam']; nlinarith [hlam i]
    have hlam'is : lam' is = 0 := by
      have hm0 : m is ≠ 0 := ne_of_lt his'
      simp only [hlam', hs]; field_simp; ring
    have hc' : ∀ ρ, ∑ i, lam' i * (u i ρ : ℝ) = (c ρ : ℝ) := by
      intro ρ
      simp only [hlam', add_mul, Finset.sum_add_distrib, hc]
      have : ∑ i, s * m i * (u i ρ : ℝ) = s * ∑ i, m i * (u i ρ : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this, hker, mul_zero, add_zero]
    have hcost' : ∑ i, lam' i * γ i ≤ ∑ i, lam i * γ i := by
      simp only [hlam', add_mul, Finset.sum_add_distrib]
      have : ∑ i, s * m i * γ i = s * ∑ i, m i * γ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]; nlinarith
    have hsub : Finset.univ.filter (fun i => lam' i ≠ 0) ⊂ Finset.univ.filter (fun i => lam i ≠ 0) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨is, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro h; exact (ne_of_lt his') (hsupp is h)
        · simp [hlam'is]
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro h; apply hi; simp only [hlam', h, hsupp i h, mul_zero, add_zero]
    have hlt := Finset.card_lt_card hsub
    obtain ⟨μ, hμ0, hμc, hμcost⟩ := ih _ (hn ▸ hlt) lam' rfl hlam'0 hc'
    exact ⟨μ, hμ0, hμc, hμcost.trans hcost'⟩
  · push Not at hdep
    have hind : ∀ m : ι → ℝ, (∀ i, lam i = 0 → m i = 0) → (∀ ρ, ∑ i, m i * (u i ρ : ℝ) = 0) → m = 0 := by
      intro m h1 h2
      by_contra h3
      exact h3 (hdep m h1 h2)
    obtain ⟨q, hq⟩ := rat_of_indep u c lam hc hind
    refine ⟨q, fun i => ?_, fun ρ => ?_, le_of_eq ?_⟩
    · have := hlam i; rw [← hq i] at this; exact_mod_cast this
    · have h := hc ρ
      simp only [← hq] at h
      exact_mod_cast h
    · simp only [hq]
end IDPDilation.L17FAux
end
section
open Matrix
namespace IDPDilation.L17FAux
open FourBlockIP.FPT
theorem ereal_le_pos {a : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((c + ε : ℝ) : EReal)) : a ≤ (c : EReal) := by
  rw [← EReal.le_of_forall_lt_iff_le]
  intro z hz
  have hz' : c < z := EReal.coe_lt_coe_iff.mp hz
  have := h (z - c) (by linarith)
  simpa using this
theorem ereal_le_of_real_ge {F H : EReal} (h : ∀ s : ℝ, H ≤ (s : EReal) → F ≤ (s : EReal)) :
    F ≤ H := by
  induction H using EReal.rec with
  | bot =>
    rw [← EReal.le_of_forall_lt_iff_le]
    intro z _
    exact h z bot_le
  | coe c => exact h c le_rfl
  | top => exact le_top
theorem esum_ne_bot {ι : Type} (s : Finset ι) (a : ι → EReal) (h : ∀ i, a i ≠ ⊥) :
    ∑ i ∈ s, a i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact EReal.add_ne_bot_iff.mpr ⟨h j, ih⟩
theorem esum_coe {ι : Type} (s : Finset ι) (a : ι → ℝ) :
    ∑ i ∈ s, (a i : EReal) = ((∑ i ∈ s, a i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, EReal.coe_add]
theorem esum_fin {ι : Type} [Fintype ι] (a : ι → EReal) (h : ∀ i, a i ≠ ⊥)
    (hs : ∑ i, a i ≠ ⊤) : (∀ i, a i ≠ ⊤) ∧ ∑ i, a i = ((∑ i, (a i).toReal : ℝ) : EReal) := by
  classical
  have hfin : ∀ i, a i ≠ ⊤ := by
    intro i hi
    apply hs
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi]
    exact EReal.top_add_of_ne_bot (esum_ne_bot _ _ h)
  refine ⟨hfin, ?_⟩
  rw [← esum_coe]
  exact Finset.sum_congr rfl (fun i _ => (EReal.coe_toReal (hfin i) (h i)).symm)
def emb {d m' : ℕ} (z : Fin d → ℤ) : Fin (d + m') → ℤ :=
  fun a => Sum.elim z (0 : Fin m' → ℤ) (finSumFinEquiv.symm a)
theorem emb_sub {d m' : ℕ} (u v : Fin d → ℤ) : (emb (m' := m') (u - v)) = emb u - emb v := by
  funext a
  simp only [emb, Pi.sub_apply]
  rcases finSumFinEquiv.symm a with b | b <;> simp
theorem rat_jensen (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {d m' n : ℕ} (A : Matrix (Fin (d + m')) (Fin n) ℤ)
    (hA : (⟨d + m', n, A⟩ : SizedMatrix) ∈ cls) (G : ℕ)
    (hG : ∀ y : Fin n ⊕ Fin d → ℤ,
      Matrix.fromCols (A.submatrix finSumFinEquiv id)
          (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ y = 0 →
      ∃ gs : List (Fin n ⊕ Fin d → ℤ),
        (∀ g ∈ gs, Matrix.fromCols (A.submatrix finSumFinEquiv id)
            (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y)
    (ℓ : ℕ) (hℓ : (2 * d * ((2 * G + 1) ^ d * G) + 1) ^ d ≤ 2 ^ ℓ) (r : Fin (d + m') → ℤ)
    (f : SepConvexExt n)
    (k : ℕ) (μ : Fin k → ℚ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (zs : Fin k → Fin d → ℤ) (z : Fin d → ℤ) (hz : ∀ a, ∑ i, μ i * (zs i a : ℚ) = (z a : ℚ))
    (t : Fin k → ℝ)
    (ht : ∀ i, valueFn A f r (2 ^ ℓ * N) (emb (zs i)) ≤ (t i : EReal)) :
    valueFn A f r (2 ^ ℓ * N) (emb z) ≤ ((∑ i, (μ i : ℝ) * t i : ℝ) : EReal) := by
  classical
  set M : ℕ := 2 ^ ℓ * N with hM
  apply ereal_le_pos
  intro η hη
  set δ := η / 2 with hδ
  set ε := η / 2 with hε
  have hδ0 : 0 < δ := by positivity
  have hε0 : 0 < ε := by positivity
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hμ1
    · exact h
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  set Q : ℕ := ∏ i, (μ i).den with hQ
  have hQpos : 0 < Q := Finset.prod_pos (fun i _ => (μ i).den_pos)
  let w : Fin k → ℕ := fun i => (μ i).num.toNat * (Q / (μ i).den)
  have hwq : ∀ i, (w i : ℚ) = μ i * Q := by
    intro i
    have hdvd : (μ i).den ∣ Q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hnum : 0 ≤ (μ i).num := Rat.num_nonneg.mpr (hμ0 i)
    have hden : ((μ i).den : ℚ) ≠ 0 := by exact_mod_cast (μ i).den_nz
    have e1 : ((Q / (μ i).den : ℕ) : ℚ) = (Q : ℚ) / (μ i).den := by
      rw [Nat.cast_div hdvd hden]
    have e2 : (((μ i).num.toNat : ℕ) : ℚ) = ((μ i).num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
    simp only [w]
    rw [Nat.cast_mul, e2, e1]
    conv_rhs => rw [← Rat.num_div_den (μ i)]
    field_simp
  have hwr : ∀ i, (w i : ℝ) = (μ i : ℝ) * Q := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℝ)) (hwq i)
    push_cast at this; exact this
  have hwsum : ∑ i, w i = Q := by
    have : ((∑ i, w i : ℕ) : ℚ) = Q := by
      push_cast; simp only [hwq, ← Finset.sum_mul, hμ1, one_mul]
    exact_mod_cast this
  have hw : 0 < ∑ i, w i := by rw [hwsum]; exact hQpos
  have hzw : ∑ i, w i • (zs i - z) = 0 := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul, Pi.zero_apply]
    have hq : ((∑ i, ((w i : ℕ) : ℤ) * (zs i a - z a) : ℤ) : ℚ) = 0 := by
      push_cast
      simp only [hwq]
      have : ∑ i, μ i * (Q : ℚ) * ((zs i a : ℚ) - z a) =
          (Q : ℚ) * ∑ i, μ i * (zs i a : ℚ) - (Q : ℚ) * z a * ∑ i, μ i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this, hz a, hμ1]; ring
    exact_mod_cast hq
  have hpick : ∀ i, ∃ x : Fin n → ℤ, (fun a => ∑ j, A a j * x j) = r + M • emb (zs i) ∧
      f.eval (castVec x) < ((t i + δ : ℝ) : EReal) := by
    intro i
    have hlt : valueFn A f r M (emb (zs i)) < ((t i + δ : ℝ) : EReal) :=
      lt_of_le_of_lt (ht i) (EReal.coe_lt_coe_iff.mpr (by linarith))
    unfold valueFn at hlt
    obtain ⟨v, ⟨x, hx1, rfl⟩, hv⟩ := sInf_lt_iff.mp hlt
    exact ⟨x, hx1, hv⟩
  choose x hxA hxf using hpick
  have hfin : ∀ i, (∀ j, f.coord j (x i j : ℝ) ≠ ⊤) ∧
      f.eval (castVec (x i)) = ((∑ j, (f.coord j (x i j : ℝ)).toReal : ℝ) : EReal) := by
    intro i
    have hs : ∑ j, f.coord j (castVec (x i) j) ≠ ⊤ := by
      intro h; have := hxf i; unfold SepConvexExt.eval at this; rw [h] at this
      exact absurd this (by simp)
    have := esum_fin (fun j => f.coord j (castVec (x i) j)) (fun j => f.no_bot j _) hs
    exact ⟨this.1, this.2⟩
  set F : Fin k → ℝ := fun i => ∑ j, (f.coord j (x i j : ℝ)).toReal with hF
  have hFt : ∀ i, F i < t i + δ := by
    intro i
    have := hxf i
    rw [(hfin i).2] at this
    exact EReal.coe_lt_coe_iff.mp this
  set L : Fin n → ℤ := fun j => Finset.univ.inf' hne (fun i => x i j) with hL
  set R : Fin n → ℤ := fun j => Finset.univ.sup' hne (fun i => x i j) with hR
  have hLR : ∀ j, L j ≤ R j := fun j =>
    (Finset.inf'_le (fun i => x i j) (Finset.mem_univ (⟨0, hk⟩ : Fin k))).trans
      (Finset.le_sup' (fun i => x i j) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
  have hLfin : ∀ j, f.coord j (L j : ℝ) ≠ ⊤ := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne (fun i => x i j)
    have : L j = x i j := hi
    rw [this]; exact (hfin i).1 j
  have hRfin : ∀ j, f.coord j (R j : ℝ) ≠ ⊤ := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun i => x i j)
    have : R j = x i j := hi
    rw [this]; exact (hfin i).1 j
  set T : Fin n → ℝ := fun j => ∑ a ∈ Finset.Icc (L j) (R j), |(f.coord j (a : ℝ)).toReal| with hT
  have hT0 : ∀ j, 0 ≤ T j := fun j => Finset.sum_nonneg (fun a _ => abs_nonneg _)
  set Ttot := ∑ j, T j with hTtot
  set K : ℝ := Ttot + |∑ i, (w i : ℝ) * F i| + ε + 1 with hK
  have hTtot0 : 0 ≤ Ttot := Finset.sum_nonneg (fun j _ => hT0 j)
  have hK0 : 0 ≤ K := by positivity
  have hsur := fun j => surrogate (f.coord j) (f.no_bot j) (f.convex_epi j) (L j) (R j) (hLR j)
    (hLfin j) (hRfin j) K hK0
  choose g hgc hgbox hgout hglow using hsur
  have hgx : ∀ i, ∑ j, g j (x i j) = F i := by
    intro i
    apply Finset.sum_congr rfl
    intro j _
    have h1 : L j ≤ x i j := Finset.inf'_le _ (Finset.mem_univ i)
    have h2 : x i j ≤ R j := Finset.le_sup' (fun i => x i j) (Finset.mem_univ i)
    rw [hgbox j (x i j) h1 h2, EReal.toReal_coe]
  set r' : Fin (d + m') → ℤ := r + ((M : ℕ) : ℤ) • emb z with hr'
  have hx' : ∀ i, (fun a => ∑ j, A a j * x i j) =
      r' + ((2 ^ ℓ * N : ℕ) : ℤ) • (fun a => Sum.elim ((zs i - z)) (0 : Fin m' → ℤ)
        (finSumFinEquiv.symm a)) := by
    intro i
    have e := hxA i
    have h2 : (fun a => Sum.elim ((zs i - z)) (0 : Fin m' → ℤ) (finSumFinEquiv.symm a)) =
        emb (m' := m') (zs i - z) := rfl
    rw [h2, emb_sub, e, hr']
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul, smul_eq_mul, hM,
      Pi.mul_apply, Pi.natCast_apply]
    push_cast; ring
  obtain ⟨xh, hxhA, hJ⟩ := IDPDilation.L17WAux.lemma_17_weighted cls N hN hIDP hcls A hA G hG ℓ hℓ r'
    k w hw x (fun i => zs i - z) hzw hx' g hgc ε hε0
  rw [hwsum] at hJ
  simp only [hgx] at hJ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQpos
  have hbox : ∀ j, L j ≤ xh j ∧ xh j ≤ R j := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j0, hj0⟩ := hcon
    have hout : K ≤ g j0 (xh j0) := by
      apply hgout
      by_cases h : L j0 ≤ xh j0
      · right; exact hj0 h
      · left; push Not at h; exact h
    have hlow : ∑ j, g j (xh j) ≥ K - Ttot := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have h1 : ∑ j ∈ Finset.univ.erase j0, g j (xh j) ≥ ∑ j ∈ Finset.univ.erase j0, (-T j) :=
        Finset.sum_le_sum (fun j _ => hglow j (xh j))
      have h2 : ∑ j ∈ Finset.univ.erase j0, T j ≤ Ttot :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _ => hT0 j)
      rw [Finset.sum_neg_distrib] at h1
      linarith
    have hpos : 0 < K - Ttot := by
      rw [hK]; have := abs_nonneg (∑ i, (w i : ℝ) * F i); linarith
    have : (Q : ℝ) * ∑ j, g j (xh j) ≥ ∑ j, g j (xh j) := by nlinarith
    have habs := le_abs_self (∑ i, (w i : ℝ) * F i)
    rw [hK] at hlow
    linarith
  have hxh_val : f.eval (castVec xh) = ((∑ j, g j (xh j) : ℝ) : EReal) := by
    unfold SepConvexExt.eval
    rw [← esum_coe]
    exact Finset.sum_congr rfl (fun j _ => hgbox j (xh j) (hbox j).1 (hbox j).2)
  have hfeas : valueFn A f r M (emb z) ≤ f.eval (castVec xh) := by
    unfold valueFn
    apply sInf_le
    refine ⟨xh, ?_, rfl⟩
    rw [hxhA, hr']
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  rw [hxh_val] at hfeas
  refine hfeas.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hsumw : ∑ i, (w i : ℝ) * F i ≤ ∑ i, (w i : ℝ) * (t i + δ) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hFt i).le (by positivity))
  have hexp : ∑ i, (w i : ℝ) * (t i + δ) = (Q : ℝ) * (∑ i, (μ i : ℝ) * t i + δ) := by
    have h1 : ∑ i, (μ i : ℝ) = 1 := by exact_mod_cast hμ1
    simp only [hwr]
    rw [mul_add, Finset.mul_sum]
    have : (Q : ℝ) * δ = ∑ i, (μ i : ℝ) * Q * δ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, h1]; ring
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hQpos' : (0 : ℝ) < Q := by linarith
  have key : (Q : ℝ) * ∑ j, g j (xh j) ≤ (Q : ℝ) * (∑ i, (μ i : ℝ) * t i + δ) + ε := by
    push_cast at hJ
    linarith
  have : ∑ j, g j (xh j) ≤ ∑ i, (μ i : ℝ) * t i + δ + ε / Q := by
    rw [← sub_nonneg]
    have : ∑ i, (μ i : ℝ) * t i + δ + ε / Q - ∑ j, g j (xh j) =
        ((Q : ℝ) * (∑ i, (μ i : ℝ) * t i + δ) + ε - Q * ∑ j, g j (xh j)) / Q := by
      field_simp
    rw [this]; apply div_nonneg _ hQpos'.le; linarith
  have hεQ : ε / Q ≤ ε := div_le_self hε0.le hQ1
  linarith
end IDPDilation.L17FAux
end
section
open Matrix
open scoped Pointwise
namespace IDPDilation.L17FAux
open FourBlockIP.FPT
def Eset {d : ℕ} (h : (Fin d → ℤ) → EReal) : Set ((Fin d → ℝ) × ℝ) :=
  {q | ∃ z', q.1 = castVec z' ∧ h z' ≤ (q.2 : EReal)}
noncomputable def env {d : ℕ} (h : (Fin d → ℤ) → EReal) : (Fin d → ℝ) → EReal := fun y =>
  sInf ((fun t : ℝ => (t : EReal)) '' {t | (y, t) ∈ convexHull ℝ (Eset h)})
theorem up_closed {d : ℕ} (h : (Fin d → ℤ) → EReal) (y : Fin d → ℝ) (t t' : ℝ)
    (hmem : (y, t) ∈ convexHull ℝ (Eset h)) (htt : t ≤ t') : (y, t') ∈ convexHull ℝ (Eset h) := by
  set v : (Fin d → ℝ) × ℝ := (0, t' - t) with hv
  have h1 : (y, t) + v ∈ convexHull ℝ (Eset h) + {v} := Set.add_mem_add hmem rfl
  rw [← convexHull_singleton (𝕜 := ℝ) v, ← convexHull_add] at h1
  have hsub : Eset h + {v} ⊆ Eset h := by
    rintro _ ⟨q, ⟨z', hz1, hz2⟩, _, rfl, rfl⟩
    refine ⟨z', by simp [hv, hz1], ?_⟩
    simp only [Prod.snd_add, hv]
    refine hz2.trans (EReal.coe_le_coe_iff.mpr (by linarith))
  have h2 := convexHull_mono hsub h1
  have : (y, t) + v = (y, t') := by simp [hv]
  rwa [this] at h2
theorem env_le_iff {d : ℕ} (h : (Fin d → ℤ) → EReal) (y : Fin d → ℝ) (s : ℝ) :
    env h y ≤ (s : EReal) ↔ ∀ ε : ℝ, 0 < ε → (y, s + ε) ∈ convexHull ℝ (Eset h) := by
  constructor
  · intro hle ε hε
    have hlt : env h y < ((s + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨b, ⟨t, ht, rfl⟩, hb⟩ := sInf_lt_iff.mp hlt
    exact up_closed h y t _ ht (EReal.coe_lt_coe_iff.mp hb).le
  · intro H
    apply ereal_le_pos
    intro ε hε
    exact sInf_le ⟨s + ε, H ε hε, rfl⟩
theorem env_epi_convex {d : ℕ} (h : (Fin d → ℤ) → EReal) :
    Convex ℝ {q : (Fin d → ℝ) × ℝ | env h q.1 ≤ (q.2 : EReal)} := by
  intro q1 hq1 q2 hq2 a b ha hb hab
  show env h (a • q1 + b • q2).1 ≤ ((a • q1 + b • q2).2 : EReal)
  rw [env_le_iff]
  intro ε hε
  have h1 := (env_le_iff h q1.1 q1.2).mp hq1 ε hε
  have h2 := (env_le_iff h q2.1 q2.2).mp hq2 ε hε
  have h3 := (convex_convexHull ℝ (Eset h)) h1 h2 ha hb hab
  have : a • (q1.1, q1.2 + ε) + b • (q2.1, q2.2 + ε) = ((a • q1 + b • q2).1, (a • q1 + b • q2).2 + ε) := by
    ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
      linear_combination ε * hab
  rwa [this] at h3
theorem env_eq {d : ℕ} (h : (Fin d → ℤ) → EReal)
    (key : ∀ (z : Fin d → ℤ) (t : ℝ), (castVec z, t) ∈ convexHull ℝ (Eset h) → h z ≤ (t : EReal))
    (z : Fin d → ℤ) : env h (castVec z) = h z := by
  apply le_antisymm
  · apply ereal_le_of_real_ge
    intro s hs
    exact sInf_le ⟨s, subset_convexHull ℝ (Eset h) ⟨z, rfl, hs⟩, rfl⟩
  · apply le_sInf
    rintro b ⟨t, ht, rfl⟩
    exact key z t ht
theorem key (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {d m' n : ℕ} (A : Matrix (Fin (d + m')) (Fin n) ℤ)
    (hA : (⟨d + m', n, A⟩ : SizedMatrix) ∈ cls) (G : ℕ)
    (hG : ∀ y : Fin n ⊕ Fin d → ℤ,
      Matrix.fromCols (A.submatrix finSumFinEquiv id)
          (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ y = 0 →
      ∃ gs : List (Fin n ⊕ Fin d → ℤ),
        (∀ g ∈ gs, Matrix.fromCols (A.submatrix finSumFinEquiv id)
            (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y)
    (ℓ : ℕ) (hℓ : (2 * d * ((2 * G + 1) ^ d * G) + 1) ^ d ≤ 2 ^ ℓ) (r : Fin (d + m') → ℤ)
    (f : SepConvexExt n) (z : Fin d → ℤ) (t : ℝ)
    (hmem : (castVec z, t) ∈ convexHull ℝ
      (Eset (fun z' : Fin d → ℤ => valueFn A f r (2 ^ ℓ * N) (emb (m' := m') z')))) :
    valueFn A f r (2 ^ ℓ * N) (emb (m' := m') z) ≤ (t : EReal) := by
  classical
  obtain ⟨ι, hι, w, p, hw0, hw1, hpE, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hmem
  choose zs hzs1 hzs2 using hpE
  have hfst : ∀ a, ∑ i, w i * (zs i a : ℝ) = (z a : ℝ) := by
    intro a
    have := congrArg (fun q : (Fin d → ℝ) × ℝ => q.1 a) hsum
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [hzs1, castVec] at this
    exact this
  have hsnd : ∑ i, w i * (p i).2 = t := by
    have := congrArg (fun q : (Fin d → ℝ) × ℝ => q.2) hsum
    simpa [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using this
  let u : ι → Option (Fin d) → ℤ := fun i ρ => match ρ with
    | none => 1
    | some a => zs i a
  let c : Option (Fin d) → ℤ := fun ρ => match ρ with
    | none => 1
    | some a => z a
  have hc : ∀ ρ, ∑ i, w i * (u i ρ : ℝ) = (c ρ : ℝ) := by
    intro ρ
    rcases ρ with _ | a
    · simp [u, c, hw1]
    · exact hfst a
  obtain ⟨μ, hμ0, hμc, hcost⟩ := rat_weights u c none (fun i => rfl) (fun i => (p i).2) _ w rfl hw0 hc
  set e := Fintype.equivFin ι
  have hμ1 : ∑ q, μ (e.symm q) = 1 := by
    rw [e.symm.sum_comp (fun i => μ i)]
    have := hμc none
    simpa [u, c] using this
  have hz : ∀ a, ∑ q, μ (e.symm q) * (zs (e.symm q) a : ℚ) = (z a : ℚ) := by
    intro a
    rw [e.symm.sum_comp (fun i => μ i * (zs i a : ℚ))]
    exact hμc (some a)
  have hJ := rat_jensen cls N hN hIDP hcls A hA G hG ℓ hℓ r f (Fintype.card ι) (fun q => μ (e.symm q))
    (fun q => hμ0 _) hμ1 (fun q => zs (e.symm q)) z hz (fun q => (p (e.symm q)).2)
    (fun q => hzs2 (e.symm q))
  rw [e.symm.sum_comp (fun i => (μ i : ℝ) * (p i).2)] at hJ
  exact hJ.trans (EReal.coe_le_coe_iff.mpr (hcost.trans (le_of_eq hsnd)))
theorem lemma_17 (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {d m' n : ℕ} (A : Matrix (Fin (d + m')) (Fin n) ℤ)
    (hA : (⟨d + m', n, A⟩ : SizedMatrix) ∈ cls) (G : ℕ)
    (hG : ∀ y : Fin n ⊕ Fin d → ℤ,
      Matrix.fromCols (A.submatrix finSumFinEquiv id)
          (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ y = 0 →
      ∃ gs : List (Fin n ⊕ Fin d → ℤ),
        (∀ g ∈ gs, Matrix.fromCols (A.submatrix finSumFinEquiv id)
            (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y)
    (ℓ : ℕ) (hℓ : (2 * d * ((2 * G + 1) ^ d * G) + 1) ^ d ≤ 2 ^ ℓ) (r : Fin (d + m') → ℤ)
    (f : SepConvexExt n) :
    ConvexExtensibleOnExt (fun z : Fin d → ℤ => valueFn A f r (2 ^ ℓ * N)
      (fun a => Sum.elim z (0 : Fin m' → ℤ) (finSumFinEquiv.symm a))) Set.univ := by
  set h : (Fin d → ℤ) → EReal := fun z => valueFn A f r (2 ^ ℓ * N) (emb (m' := m') z) with hh
  refine ⟨env h, env_epi_convex h, fun z _ => ?_⟩
  exact env_eq h (fun z t ht => key cls N hN hIDP hcls A hA G hG ℓ hℓ r f z t ht) z
end IDPDilation.L17FAux
end
open FourBlockIP.FPT Matrix in
theorem solution (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {d m' n : ℕ} (A : Matrix (Fin (d + m')) (Fin n) ℤ)
    (hA : (⟨d + m', n, A⟩ : SizedMatrix) ∈ cls) (G : ℕ)
    (hG : ∀ y : Fin n ⊕ Fin d → ℤ,
      Matrix.fromCols (A.submatrix finSumFinEquiv id)
          (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ y = 0 →
      ∃ gs : List (Fin n ⊕ Fin d → ℤ),
        (∀ g ∈ gs, Matrix.fromCols (A.submatrix finSumFinEquiv id)
            (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y)
    (ℓ : ℕ) (hℓ : (2 * d * ((2 * G + 1) ^ d * G) + 1) ^ d ≤ 2 ^ ℓ) (r : Fin (d + m') → ℤ)
    (f : SepConvexExt n) :
    ConvexExtensibleOnExt (fun z : Fin d → ℤ => valueFn A f r (2 ^ ℓ * N)
      (fun a => Sum.elim z (0 : Fin m' → ℤ) (finSumFinEquiv.symm a))) Set.univ :=
  IDPDilation.L17FAux.lemma_17 cls N hN hIDP hcls A hA G hG ℓ hℓ r f
