-- Prove2me | solution 1 for SinkhornHall.Supplement.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:03:09.454208+00:00
-- url     : https://prove2.me/submissions/8273ba49-db0c-4130-863c-a9ef87c3c4ac

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL
import Definitions.hex_bd.hex_f7.Def_SinkhornHall_Supplement_Extreme

open Finset Filter Topology

open SinkhornHall
open SinkhornHall.Supplement

/-- **Lemma 3.1 (extreme stable sets are nested).**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Lemma 3.1, p.11: "For extreme stable sets X ⊔ Y,
X′ ⊔ Y′, if r(X) ≥ r(X′) and c(Y) ≤ c(Y′), then X ⊇ X′ and Y ⊆ Y′. In particular, the map (3.4) is
injective on the family of extreme stable sets."

Setting of §2 and §3 (pp.4–5, p.8, p.10): `A` is a nonnegative `n × m` matrix with neither zero
rows nor zero columns, `r`, `c` are positive vectors, `R := Σ r_i`, `C := Σ c_j`; `R = C` is not
assumed. `S` is the family of stable sets of `G(A)`.
The map (3.4) is `X ⊔ Y ↦ (r(X), c(Y))`; extreme stable sets are those mapped to a nonzero extreme
point of `Conv S` (p.11). -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) :
    (∀ (X X' : Finset ι) (Y Y' : Finset κ), IsExtremeStable A r c X Y →
      IsExtremeStable A r c X' Y' → ∑ i ∈ X', r i ≤ ∑ i ∈ X, r i →
      ∑ j ∈ Y, c j ≤ ∑ j ∈ Y', c j → X' ⊆ X ∧ Y ⊆ Y') ∧
    (∀ (X X' : Finset ι) (Y Y' : Finset κ), IsExtremeStable A r c X Y →
      IsExtremeStable A r c X' Y' →
      ((∑ i ∈ X, r i, ∑ j ∈ Y, c j) : ℝ × ℝ) = (∑ i ∈ X', r i, ∑ j ∈ Y', c j) →
      X = X' ∧ Y = Y') := by
        classical
        have hext2 : ∀ x y : ℝ, (x, y) ∈ (convS A r c).extremePoints ℝ → ∀ u1 u2 v1 v2 : ℝ,
            (u1, u2) ∈ convS A r c → (v1, v2) ∈ convS A r c → ∀ t : ℝ, 0 < t → t < 1 →
            t * u1 + (1 - t) * v1 = x → t * u2 + (1 - t) * v2 = y → u1 = x ∧ u2 = y := by
          intro x y hp u1 u2 v1 v2 hu hv t ht0 ht1 h1 h2
          have := ((mem_extremePoints.1 hp).2 (u1, u2) hu (v1, v2) hv
            ⟨t, 1 - t, ht0, by linarith, by ring, by ext <;> simp [h1, h2]⟩).1
          simp only [Prod.mk.injEq] at this
          exact this
        have hcomb : ∀ u1 u2 v1 v2 : ℝ, (u1, u2) ∈ convS A r c → (v1, v2) ∈ convS A r c →
            ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ((1 - s) * u1 + s * v1, (1 - s) * u2 + s * v2) ∈ convS A r c := by
          intro u1 u2 v1 v2 hu hv s hs0 hs1
          unfold convS at *
          have := convex_convexHull ℝ (stablePoints A r c) hu hv (by linarith : (0:ℝ) ≤ 1 - s) hs0
            (by ring)
          convert this using 1
          ext <;> simp
        have hmem : ∀ (X : Finset ι) (Y : Finset κ), SinkhornHall.IsStable A X Y →
            ((∑ i ∈ X, r i, ∑ j ∈ Y, c j) : ℝ × ℝ) ∈ convS A r c := by
          intro X Y h
          exact subset_convexHull ℝ _ ⟨X, Y, h, rfl⟩
        have hH : ∀ x y : ℝ, (x, y) ∈ (convS A r c).extremePoints ℝ → 0 < x →
            ((0:ℝ), y) ∈ convS A r c → ∀ qx : ℝ, (qx, y) ∈ convS A r c → x < qx → False := by
          intro x y hp hx h0 qx hq hlt
          have hqx : 0 < qx := by linarith
          have := hext2 x y hp qx y 0 y hq h0 (x / qx) (div_pos hx hqx) ((div_lt_one hqx).2 hlt)
            (by field_simp <;> ring) (by ring)
          linarith [this.1]
        have hV : ∀ x y : ℝ, (x, y) ∈ (convS A r c).extremePoints ℝ → 0 < y →
            (x, (0:ℝ)) ∈ convS A r c → ∀ qy : ℝ, (x, qy) ∈ convS A r c → y < qy → False := by
          intro x y hp hy h0 qy hq hlt
          have hqy : 0 < qy := by linarith
          have := hext2 x y hp x qy x 0 hq h0 (y / qy) (div_pos hy hqy) ((div_lt_one hqy).2 hlt)
            (by ring) (by field_simp <;> ring)
          linarith [this.2]
        have hmain : ∀ x y x' y' a1 a2 b1 b2 : ℝ, (x, y) ∈ (convS A r c).extremePoints ℝ →
            (x', y') ∈ (convS A r c).extremePoints ℝ → (a1, a2) ∈ convS A r c →
            (b1, b2) ∈ convS A r c → ((0:ℝ), y') ∈ convS A r c → (x, (0:ℝ)) ∈ convS A r c →
            0 < x' → 0 < y → a1 + b1 = x + x' → a2 + b2 = y + y' → x ≤ a1 → a2 ≤ y →
            x' ≤ x → y ≤ y' → a1 = x ∧ a2 = y := by
          intro x y x' y' a1 a2 b1 b2 hp hp' ha hb h0y h0x hx' hy hab1 hab2 hxa ha2 hxx hyy
          have hpK : (x, y) ∈ convS A r c := hp.1
          have hp'K : (x', y') ∈ convS A r c := hp'.1
          have hb1 : b1 = x + x' - a1 := by linarith
          have hb2 : b2 = y + y' - a2 := by linarith
          set D := (y - a2) * (x - x') - (a1 - x) * (y' - y) with hD
          rcases lt_trichotomy D 0 with hneg | hzero | hpos
          · -- D < 0
            exfalso
            have hden : 0 < a1 - x' := by
              by_contra hcon
              have h1 : a1 = x' := by linarith
              have h2 : x = x' := by linarith
              have : D = 0 := by rw [hD, h1, h2]; ring
              linarith
            set s := (x - x') / (a1 - x') with hs
            have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
            have hs1 : s ≤ 1 := (div_le_one hden).2 (by linarith)
            have hq := hcomb x' y' a1 a2 hp'K ha s hs0 hs1
            have hqx : (1 - s) * x' + s * a1 = x := by rw [hs]; field_simp; ring
            rw [hqx] at hq
            have hkey : ((1 - s) * y' + s * a2 - y) * (a1 - x') = -D := by
              rw [hs, hD]; field_simp; ring
            have : y < (1 - s) * y' + s * a2 := by
              by_contra hcon
              push Not at hcon
              have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hcon) hden.le
              linarith
            exact hV x y hp hy h0x _ hq this
          · -- D = 0
            by_cases hab : x - x' + (y' - y) = 0
            · have h1 : x = x' := by linarith
              have h2 : y = y' := by linarith
              exact hext2 x y hp a1 a2 b1 b2 ha hb (1/2) (by norm_num) (by norm_num)
                (by rw [hb1, ← h1]; ring) (by rw [hb2, ← h2]; ring)
            by_cases hde : a1 - x + (y - a2) = 0
            · constructor <;> linarith
            have hsum : 0 < x - x' + (y' - y) + (a1 - x + (y - a2)) := by
              have : 0 < x - x' + (y' - y) := lt_of_le_of_ne (by linarith) (Ne.symm hab)
              have : 0 < a1 - x + (y - a2) := lt_of_le_of_ne (by linarith) (Ne.symm hde)
              linarith
            have hnum : 0 < x - x' + (y' - y) := lt_of_le_of_ne (by linarith) (Ne.symm hab)
            have hnum2 : 0 < a1 - x + (y - a2) := lt_of_le_of_ne (by linarith) (Ne.symm hde)
            set t := (x - x' + (y' - y)) / (x - x' + (y' - y) + (a1 - x + (y - a2))) with ht
            have ht0 : 0 < t := div_pos hnum hsum
            have ht1 : t < 1 := (div_lt_one hsum).2 (by linarith)
            have e1 : t * a1 + (1 - t) * x' - x = -D / (x - x' + (y' - y) + (a1 - x + (y - a2))) := by
              rw [ht, hD]; field_simp; ring
            have e2 : t * a2 + (1 - t) * y' - y = -D / (x - x' + (y' - y) + (a1 - x + (y - a2))) := by
              rw [ht, hD]; field_simp; ring
            rw [hzero, neg_zero, zero_div] at e1 e2
            exact hext2 x y hp a1 a2 x' y' ha hp'K t ht0 ht1 (by linarith) (by linarith)
          · -- D > 0
            exfalso
            have hden : 0 < y' - a2 := by
              by_contra hcon
              have h1 : a2 = y' := by linarith
              have h2 : y = y' := by linarith
              have : D = 0 := by rw [hD, h1, h2]; ring
              linarith
            set s := (y' - y) / (y' - a2) with hs
            have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
            have hs1 : s ≤ 1 := (div_le_one hden).2 (by linarith)
            have hq := hcomb x y b1 b2 hpK hb s hs0 hs1
            have hqy : (1 - s) * y + s * b2 = y' := by rw [hs, hb2]; field_simp; ring
            rw [hqy] at hq
            have hkey : ((1 - s) * x + s * b1 - x') * (y' - a2) = D := by
              rw [hs, hD, hb1]; field_simp; ring
            have : x' < (1 - s) * x + s * b1 := by
              by_contra hcon
              push Not at hcon
              have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hcon) hden.le
              linarith
            exact hH x' y' hp' hx' h0y _ hq this
        have hrpos : ∀ X : Finset ι, X.Nonempty → 0 < ∑ i ∈ X, r i := fun X hX =>
          Finset.sum_pos (fun i _ => hr i) hX
        have hcpos : ∀ Y : Finset κ, Y.Nonempty → 0 < ∑ j ∈ Y, c j := fun Y hY =>
          Finset.sum_pos (fun j _ => hc j) hY
        have hst00 : SinkhornHall.IsStable A (∅ : Finset ι) (∅ : Finset κ) := by
          intro i hi; simp at hi
        have hXempty : ∀ (X : Finset ι) (Y : Finset κ), IsExtremeStable A r c X Y → X = ∅ →
            Y = Finset.univ := by
          intro X Y hE hX
          obtain ⟨hst, hne, hex⟩ := hE
          subst hX
          by_contra hY
          have hYne : Y.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            rintro rfl
            exact hne (by simp)
          obtain ⟨j, hj⟩ : ∃ j, j ∉ Y := by
            by_contra h; push Not at h; exact hY (Finset.eq_univ_iff_forall.2 h)
          have hlt : ∑ j ∈ Y, c j < ∑ j ∈ (Finset.univ : Finset κ), c j :=
            Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ j) hj (hc j)
              (fun k _ _ => (hc k).le)
          have h1 := hmem ∅ ∅ hst00
          have h2 := hmem ∅ Finset.univ (by intro i hi; simp at hi)
          simp only [Finset.sum_empty] at h1 h2 hex
          exact hV 0 _ hex (hcpos Y hYne) h1 _ h2 hlt
        have hYempty : ∀ (X : Finset ι) (Y : Finset κ), IsExtremeStable A r c X Y → Y = ∅ →
            X = Finset.univ := by
          intro X Y hE hY
          obtain ⟨hst, hne, hex⟩ := hE
          subst hY
          by_contra hX
          have hXne : X.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            rintro rfl
            exact hne (by simp)
          obtain ⟨i, hi⟩ : ∃ i, i ∉ X := by
            by_contra h; push Not at h; exact hX (Finset.eq_univ_iff_forall.2 h)
          have hlt : ∑ i ∈ X, r i < ∑ i ∈ (Finset.univ : Finset ι), r i :=
            Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ i) hi (hr i)
              (fun k _ _ => (hr k).le)
          have h1 := hmem ∅ ∅ hst00
          have h2 := hmem Finset.univ ∅ (by intro i _ j hj; simp at hj)
          simp only [Finset.sum_empty] at h1 h2 hex
          exact hH _ 0 hex (hrpos X hXne) h1 _ h2 hlt
        have part1 : ∀ (X X' : Finset ι) (Y Y' : Finset κ), IsExtremeStable A r c X Y →
            IsExtremeStable A r c X' Y' → ∑ i ∈ X', r i ≤ ∑ i ∈ X, r i →
            ∑ j ∈ Y, c j ≤ ∑ j ∈ Y', c j → X' ⊆ X ∧ Y ⊆ Y' := by
          intro X X' Y Y' hE hE' hx hy
          by_cases hX'e : X' = ∅
          · refine ⟨by simp [hX'e], ?_⟩
            rw [hXempty X' Y' hE' hX'e]; exact Finset.subset_univ _
          by_cases hYe : Y = ∅
          · refine ⟨?_, by simp [hYe]⟩
            rw [hYempty X Y hE hYe]; exact Finset.subset_univ _
          obtain ⟨hst, hne, hex⟩ := hE
          obtain ⟨hst', hne', hex'⟩ := hE'
          have hsa : SinkhornHall.IsStable A (X ∪ X') (Y ∩ Y') := by
            intro i hi j hj
            rw [Finset.mem_inter] at hj
            rcases Finset.mem_union.1 hi with h | h
            · exact hst i h j hj.1
            · exact hst' i h j hj.2
          have hsb : SinkhornHall.IsStable A (X ∩ X') (Y ∪ Y') := by
            intro i hi j hj
            rw [Finset.mem_inter] at hi
            rcases Finset.mem_union.1 hj with h | h
            · exact hst i hi.1 j h
            · exact hst' i hi.2 j h
          have hm1 := Finset.sum_union_inter (s₁ := X) (s₂ := X') (f := r)
          have hm2 := Finset.sum_union_inter (s₁ := Y) (s₂ := Y') (f := c)
          have hle1 : ∑ i ∈ X, r i ≤ ∑ i ∈ X ∪ X', r i :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ => (hr i).le)
          have hle2 : ∑ j ∈ Y ∩ Y', c j ≤ ∑ j ∈ Y, c j :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun j _ _ => (hc j).le)
          have h0y := hmem ∅ Y' (by intro i hi; simp at hi)
          have h0x := hmem X ∅ (by intro i _ j hj; simp at hj)
          simp only [Finset.sum_empty] at h0y h0x
          have hres := hmain _ _ _ _ _ _ _ _ hex hex' (hmem _ _ hsa) (hmem _ _ hsb) h0y h0x
            (hrpos X' (Finset.nonempty_iff_ne_empty.2 hX'e))
            (hcpos Y (Finset.nonempty_iff_ne_empty.2 hYe)) (by linarith) (by linarith) hle1 hle2 hx hy
          constructor
          · intro i hi
            by_contra hiX
            have : ∑ i ∈ X, r i < ∑ i ∈ X ∪ X', r i :=
              Finset.sum_lt_sum_of_subset Finset.subset_union_left (Finset.mem_union_right _ hi) hiX (hr i)
                (fun k _ _ => (hr k).le)
            linarith [hres.1]
          · intro j hj
            by_contra hjY
            have : ∑ j ∈ Y ∩ Y', c j < ∑ j ∈ Y, c j :=
              Finset.sum_lt_sum_of_subset Finset.inter_subset_left hj (fun h => hjY (Finset.mem_inter.1 h).2) (hc j)
                (fun k _ _ => (hc k).le)
            linarith [hres.2]
        refine ⟨part1, ?_⟩
        intro X X' Y Y' hE hE' heq
        simp only [Prod.mk.injEq] at heq
        have h1 := part1 X X' Y Y' hE hE' heq.1.ge heq.2.le
        have h2 := part1 X' X Y' Y hE' hE heq.1.le heq.2.ge
        exact ⟨Finset.Subset.antisymm h2.1 h1.1, Finset.Subset.antisymm h1.2 h2.2⟩
