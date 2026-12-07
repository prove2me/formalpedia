-- Prove2me | solution 1 for SinkhornHall.Supplement.proposition_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:03:51.448884+00:00
-- url     : https://prove2.me/submissions/c5b172ad-8ec9-4f9b-b391-a40961e04d96

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL
import Definitions.hex_bd.hex_f7.Def_SinkhornHall_Supplement_Extreme

open Finset Filter Topology

open SinkhornHall
open SinkhornHall.Supplement

/-- **Proposition 3.3 (ρ* solves (3.2)).**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Proposition 3.3, p.13: "ρ* is the unique minimizer of
(3.2)", where (3.2) (p.11) is "inf. D(p‖r) s.t. p ∈ P" with `P` of (2.9), and (3.7) (p.12)
"ρ*_i := (C_κ/R_κ) r_i for i ∈ I_κ".

Setting of §2 and §3 (pp.4–5, p.8, p.10): `A` is a nonnegative `n × m` matrix with neither zero
rows nor zero columns, `r`, `c` are positive vectors, `R := Σ r_i`, `C := Σ c_j`; `R = C` is not
assumed. `S` is the family of stable sets of `G(A)`.

**Formalization Note.** `D` is `klDiv` in `EReal`. "Unique minimizer" is: `ρ* ∈ P`, `ρ*` attains
the minimum, and every `p ∈ P` attaining it equals `ρ*`. `ρ*` is `ExtremeChain.rhoStar` of the
ordered family of extreme stable sets; the statement holds for every such enumeration. -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j)
    (ch : ExtremeChain A r c) :
    ch.rhoStar ∈ marginalPolytope A c ∧
      (∀ p ∈ marginalPolytope A c, SinkhornHall.klDiv ch.rhoStar r ≤ SinkhornHall.klDiv p r) ∧
      (∀ p ∈ marginalPolytope A c,
        SinkhornHall.klDiv p r ≤ SinkhornHall.klDiv ch.rhoStar r → p = ch.rhoStar) := by
          classical
          have comb : ∀ α β p q F : ℝ, 0 < α → 0 ≤ β → α + β = 1 → p ≤ F → q ≤ F →
              α * p + β * q = F → p = F := by
            intro α β p q F hα hβ hαβ hp hq he
            have h1 : α * (F - p) + β * (F - q) = 0 := by linear_combination F * hαβ - he
            have h2 : 0 ≤ α * (F - p) := mul_nonneg hα.le (by linarith)
            have h3 : 0 ≤ β * (F - q) := mul_nonneg hβ (by linarith)
            have h4 : α * (F - p) = 0 := by linarith
            rcases mul_eq_zero.1 h4 with h | h
            · linarith
            · linarith
          have lexExt : ∀ (S : Set (ℝ × ℝ)) (z : ℝ × ℝ), z ∈ S → ∀ a b c d : ℝ, a * d - b * c ≠ 0 →
              (∀ s ∈ S, a * s.1 + b * s.2 ≤ a * z.1 + b * z.2 ∧
                (a * s.1 + b * s.2 = a * z.1 + b * z.2 → c * s.1 + d * s.2 ≤ c * z.1 + d * z.2)) →
              z ∈ (convexHull ℝ S).extremePoints ℝ := by
            intro S z hz a b c d hdet hmax
            set F := a * z.1 + b * z.2 with hFdef
            set G := c * z.1 + d * z.2 with hGdef
            set L : Set (ℝ × ℝ) := {w | a * w.1 + b * w.2 ≤ F ∧
                (a * w.1 + b * w.2 = F → c * w.1 + d * w.2 ≤ G)} with hLdef
            have hL : Convex ℝ L := by
              intro u hu v hv α β hα hβ hαβ
              simp only [hLdef, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
                Prod.smul_snd, smul_eq_mul] at hu hv ⊢
              obtain ⟨hu1, hu2⟩ := hu
              obtain ⟨hv1, hv2⟩ := hv
              have e1 : a * (α * u.1 + β * v.1) + b * (α * u.2 + β * v.2)
                  = α * (a * u.1 + b * u.2) + β * (a * v.1 + b * v.2) := by ring
              have e2 : c * (α * u.1 + β * v.1) + d * (α * u.2 + β * v.2)
                  = α * (c * u.1 + d * u.2) + β * (c * v.1 + d * v.2) := by ring
              have i1 := mul_le_mul_of_nonneg_left hu1 hα
              have i2 := mul_le_mul_of_nonneg_left hv1 hβ
              have hF2 : α * F + β * F = F := by rw [← add_mul, hαβ, one_mul]
              have hG2 : α * G + β * G = G := by rw [← add_mul, hαβ, one_mul]
              refine ⟨by rw [e1]; linarith, fun heq => ?_⟩
              rw [e1] at heq
              rw [e2]
              have h1 : α * (c * u.1 + d * u.2) ≤ α * G := by
                rcases hα.eq_or_lt with h | h
                · rw [← h]; simp
                · exact mul_le_mul_of_nonneg_left (hu2 (comb α β _ _ F h hβ hαβ hu1 hv1 heq)) hα
              have h2 : β * (c * v.1 + d * v.2) ≤ β * G := by
                rcases hβ.eq_or_lt with h | h
                · rw [← h]; simp
                · exact mul_le_mul_of_nonneg_left
                    (hv2 (comb β α _ _ F h hα (by linarith) hv1 hu1 (by linarith))) hβ
              linarith
            have hSL : S ⊆ L := fun s hs => hmax s hs
            have hHL := convexHull_min hSL hL
            rw [mem_extremePoints]
            refine ⟨subset_convexHull ℝ S hz, fun x1 hx1 x2 hx2 hseg => ?_⟩
            obtain ⟨α, β, hα, hβ, hαβ, hzeq⟩ := hseg
            have hz1 : z.1 = α * x1.1 + β * x2.1 := by
              rw [← hzeq]; simp
            have hz2 : z.2 = α * x1.2 + β * x2.2 := by
              rw [← hzeq]; simp
            obtain ⟨h11, h12⟩ := hHL hx1
            obtain ⟨h21, h22⟩ := hHL hx2
            have eF : α * (a * x1.1 + b * x1.2) + β * (a * x2.1 + b * x2.2) = F := by
              rw [hFdef, hz1, hz2]; ring
            have eG : α * (c * x1.1 + d * x1.2) + β * (c * x2.1 + d * x2.2) = G := by
              rw [hGdef, hz1, hz2]; ring
            have f1 := comb α β _ _ F hα hβ.le hαβ h11 h21 eF
            have f2 := comb β α _ _ F hβ hα.le (by linarith) h21 h11 (by linarith)
            have g1 := comb α β _ _ G hα hβ.le hαβ (h12 f1) (h22 f2) eG
            have g2 := comb β α _ _ G hβ hα.le (by linarith) (h22 f2) (h12 f1) (by linarith)
            have solve : ∀ x : ℝ × ℝ, a * x.1 + b * x.2 = F →
                c * x.1 + d * x.2 = G → x = z := by
              intro x hf hg
              have e1 : (a * d - b * c) * (x.1 - z.1) = 0 := by linear_combination d * hf - b * hg
              have e2 : (a * d - b * c) * (x.2 - z.2) = 0 := by linear_combination a * hg - c * hf
              rcases mul_eq_zero.1 e1 with h | h
              · exact absurd h hdet
              rcases mul_eq_zero.1 e2 with h' | h'
              · exact absurd h' hdet
              exact Prod.ext (by linarith) (by linarith)
            exact ⟨solve x1 f1 g1, solve x2 f2 g2⟩
          have tri : ∀ (K : Set (ℝ × ℝ)), Convex ℝ K → (0 : ℝ × ℝ) ∈ K → ∀ u v w : ℝ × ℝ, u ∈ K → w ∈ K →
              v.1 < u.1 → w.1 < v.1 → 0 ≤ w.1 → 0 ≤ u.2 → u.2 < v.2 → v.2 < w.2 → ∀ a b : ℝ, 0 < a → 0 < b →
              a * v.1 + b * v.2 ≤ a * u.1 + b * u.2 → a * v.1 + b * v.2 ≤ a * w.1 + b * w.2 →
              (a * v.1 + b * v.2 < a * u.1 + b * u.2 ∨ a * v.1 + b * v.2 < a * w.1 + b * w.2) →
              v ∉ K.extremePoints ℝ := by
            intro K hK h0 u v w hu hw h1 h2 h3 h4 h5 h6 a b ha hb hfu hfw hstr hv
            rw [mem_extremePoints] at hv
            set D := u.1 * w.2 - w.1 * u.2 with hD
            set nA := v.1 * w.2 - w.1 * v.2 with hnA
            set nB := u.1 * v.2 - v.1 * u.2 with hnB
            have hv1 : 0 < v.1 := by linarith
            have hv2 : 0 < v.2 := by linarith
            have hnApos : 0 < nA := by nlinarith
            have hnBpos : 0 < nB := by nlinarith
            have hDpos : 0 < D := by nlinarith
            have hF : 0 < a * v.1 + b * v.2 := by nlinarith
            have key : D * (a * v.1 + b * v.2) = nA * (a * u.1 + b * u.2) + nB * (a * w.1 + b * w.2) := by
              simp only [hD, hnA, hnB]; ring
            have hlt : nA + nB < D := by
              rcases hstr with hs | hs
              · have := mul_lt_mul_of_pos_left hs hnApos
                have := mul_le_mul_of_nonneg_left hfw hnBpos.le
                nlinarith
              · have := mul_lt_mul_of_pos_left hs hnBpos
                have := mul_le_mul_of_nonneg_left hfu hnApos.le
                nlinarith
            have hDA : 0 < D - nA := by linarith
            set q : ℝ × ℝ := (nB / (D - nA)) • w with hq
            have hqK : q ∈ K := by
              refine hK.smul_mem_of_zero_mem h0 hw ⟨div_nonneg hnBpos.le hDA.le, ?_⟩
              rw [div_le_one hDA]; linarith
            have hmem : v ∈ openSegment ℝ u q := by
              refine ⟨nA / D, (D - nA) / D, div_pos hnApos hDpos, div_pos hDA hDpos, ?_, ?_⟩
              · field_simp; ring
              · have hDne : D ≠ 0 := hDpos.ne'
                have hDAne : D - nA ≠ 0 := hDA.ne'
                ext
                · simp only [hq, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                  field_simp
                  simp only [hD, hnA, hnB]; ring
                · simp only [hq, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                  field_simp
                  simp only [hD, hnA, hnB]; ring
            have := (hv.2 u hu q hqK hmem).1
            rw [this] at h1
            exact lt_irrefl _ h1
          rcases isEmpty_or_nonempty ι with hι | hι
          · have hκ : IsEmpty κ := ⟨fun j => by obtain ⟨i, _⟩ := hcol j; exact hι.false i⟩
            have hsub : ∀ p q : ι → ℝ, p = q := fun p q => funext fun i => (hι.false i).elim
            refine ⟨⟨0, ⟨⟨fun i => (hι.false i).elim, fun i => (hι.false i).elim⟩,
              fun j => (hκ.false j).elim⟩, fun i => (hι.false i).elim⟩, ?_, ?_⟩
            · intro p _; rw [hsub p ch.rhoStar]
            · intro p _ _; exact hsub _ _
          -- basic sum facts
          have hRle : ∀ X X' : Finset ι, X ⊆ X' → ∑ i ∈ X, r i ≤ ∑ i ∈ X', r i := fun X X' h =>
            Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (hr i).le)
          have hCle : ∀ Y Y' : Finset κ, Y ⊆ Y' → ∑ j ∈ Y, c j ≤ ∑ j ∈ Y', c j := fun Y Y' h =>
            Finset.sum_le_sum_of_subset_of_nonneg h (fun j _ _ => (hc j).le)
          have hR0 : ∀ X : Finset ι, 0 ≤ ∑ i ∈ X, r i := fun X => Finset.sum_nonneg (fun i _ => (hr i).le)
          have hC0 : ∀ Y : Finset κ, 0 ≤ ∑ j ∈ Y, c j := fun Y => Finset.sum_nonneg (fun j _ => (hc j).le)
          have hRlt : ∀ X X' : Finset ι, X ⊂ X' → ∑ i ∈ X, r i < ∑ i ∈ X', r i := by
            intro X X' h
            rw [← Finset.sum_sdiff h.1]
            have hne : (X' \ X).Nonempty := Finset.sdiff_nonempty.2 (fun h' => h.2 h')
            have := Finset.sum_pos (fun i _ => hr i) hne
            linarith
          have hClt : ∀ Y Y' : Finset κ, Y ⊂ Y' → ∑ j ∈ Y, c j < ∑ j ∈ Y', c j := by
            intro Y Y' h
            rw [← Finset.sum_sdiff h.1]
            have hne : (Y' \ Y).Nonempty := Finset.sdiff_nonempty.2 (fun h' => h.2 h')
            have := Finset.sum_pos (fun j _ => hc j) hne
            linarith
          have hXa : ∀ a b : Fin (ch.θ + 1), a ≤ b → ch.X b ⊆ ch.X a := fun a b h => ch.X_anti.antitone h
          have hYa : ∀ a b : Fin (ch.θ + 1), a ≤ b → ch.Y a ⊆ ch.Y b := fun a b h => ch.Y_mono.monotone h
          have hXs : ∀ a b : Fin (ch.θ + 1), a < b → ch.X b ⊂ ch.X a := fun a b h => ch.X_anti h
          have hYs : ∀ a b : Fin (ch.θ + 1), a < b → ch.Y a ⊂ ch.Y b := fun a b h => ch.Y_mono h
          have h0S : (0 : ℝ × ℝ) ∈ convS A r c := by
            apply subset_convexHull
            exact ⟨∅, ∅, fun i hi => by simp at hi, by ext <;> simp⟩
          have hptS : ∀ X Y, SinkhornHall.IsStable A X Y →
              ((∑ i ∈ X, r i, ∑ j ∈ Y, c j) : ℝ × ℝ) ∈ convS A r c :=
            fun X Y h => subset_convexHull ℝ _ ⟨X, Y, h, rfl⟩
          -- endpoints
          have hκ : Nonempty κ := by obtain ⟨i⟩ := hι; obtain ⟨j, _⟩ := hrow i; exact ⟨j⟩
          have hX0 : ch.X 0 = univ := by
            have hext : IsExtremeStable A r c univ ∅ := by
              refine ⟨fun i _ j hj => by simp at hj, ?_, ?_⟩
              · intro h
                have := congrArg Prod.fst h
                simp only [Prod.fst_zero] at this
                have := Finset.sum_pos (fun i _ => hr i) (univ_nonempty (α := ι))
                linarith
              · refine lexExt _ _ ⟨univ, ∅, fun i _ j hj => by simp at hj, rfl⟩ 1 0 0 (-1)
                  (by norm_num) ?_
                rintro s ⟨X', Y', hst, rfl⟩
                refine ⟨?_, fun _ => ?_⟩
                · simp only [one_mul, zero_mul, add_zero]; exact hRle _ _ (subset_univ _)
                · simp only [zero_mul, zero_add, neg_one_mul, Finset.sum_empty, neg_zero]
                  linarith [hC0 Y']
            obtain ⟨k, hk, _⟩ := ch.complete _ _ hext
            exact Finset.eq_univ_of_forall fun i => hXa 0 k (Fin.zero_le k) (hk ▸ mem_univ i)
          have hYl : ch.Y (Fin.last ch.θ) = univ := by
            have hext : IsExtremeStable A r c ∅ univ := by
              refine ⟨fun i hi j _ => by simp at hi, ?_, ?_⟩
              · intro h
                have := congrArg Prod.snd h
                simp only [Prod.snd_zero] at this
                have := Finset.sum_pos (fun j _ => hc j) (univ_nonempty (α := κ))
                linarith
              · refine lexExt _ _ ⟨∅, univ, fun i hi j _ => by simp at hi, rfl⟩ 0 1 (-1) 0
                  (by norm_num) ?_
                rintro s ⟨X', Y', hst, rfl⟩
                refine ⟨?_, fun _ => ?_⟩
                · simp only [one_mul, zero_mul, zero_add]; exact hCle _ _ (subset_univ _)
                · simp only [zero_mul, add_zero, neg_one_mul, Finset.sum_empty, neg_zero]
                  linarith [hR0 X']
            obtain ⟨k, _, hk⟩ := ch.complete _ _ hext
            exact Finset.eq_univ_of_forall fun j => hYa k _ (Fin.le_last k) (hk ▸ mem_univ j)
          have hXl : ch.X (Fin.last ch.θ) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro i hi
            obtain ⟨j, hj⟩ := hrow i
            exact (ch.extreme _).1 i hi j (hYl ▸ mem_univ j) hj
          have hY0 : ch.Y 0 = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro j hj
            obtain ⟨i, hi⟩ := hcol j
            exact (ch.extreme _).1 i (hX0 ▸ mem_univ i) j hj hi
          -- blocks
          have hIdef : ∀ k, ch.I k = ch.X k.castSucc \ ch.X k.succ := fun k => by
            unfold ExtremeChain.I; congr 1
          have hJdef : ∀ k, ch.J k = ch.Y k.succ \ ch.Y k.castSucc := fun k => by
            unfold ExtremeChain.J; congr 1
          have hmemI : ∀ i k, i ∈ ch.I k ↔ i ∈ ch.X k.castSucc ∧ i ∉ ch.X k.succ := fun i k => by
            rw [hIdef, Finset.mem_sdiff]
          have hmemJ : ∀ j k, j ∈ ch.J k ↔ j ∈ ch.Y k.succ ∧ j ∉ ch.Y k.castSucc := fun j k => by
            rw [hJdef, Finset.mem_sdiff]
          have hcs_lt : ∀ k : Fin ch.θ, k.castSucc < k.succ := fun k => Fin.castSucc_lt_succ
          have hRsplit : ∀ k, ∑ i ∈ ch.X k.castSucc, r i = ch.Rk k + ∑ i ∈ ch.X k.succ, r i := by
            intro k
            unfold ExtremeChain.Rk
            rw [hIdef, Finset.sum_sdiff (hXs _ _ (hcs_lt k)).1]
          have hCsplit : ∀ k, ∑ j ∈ ch.Y k.succ, c j = ch.Ck k + ∑ j ∈ ch.Y k.castSucc, c j := by
            intro k
            unfold ExtremeChain.Ck
            rw [hJdef, Finset.sum_sdiff (hYs _ _ (hcs_lt k)).1]
          have hRk : ∀ k, 0 < ch.Rk k := by
            intro k
            have := hRlt _ _ (hXs _ _ (hcs_lt k))
            linarith [hRsplit k]
          have hCk : ∀ k, 0 < ch.Ck k := by
            intro k
            have := hClt _ _ (hYs _ _ (hcs_lt k))
            linarith [hCsplit k]
          have hFeq : ∀ k, ch.Ck k * ∑ i ∈ ch.X k.castSucc, r i + ch.Rk k * ∑ j ∈ ch.Y k.castSucc, c j =
              ch.Ck k * ∑ i ∈ ch.X k.succ, r i + ch.Rk k * ∑ j ∈ ch.Y k.succ, c j := by
            intro k; rw [hRsplit k, hCsplit k]; ring
          -- edge lemma
          have edge : ∀ k (X : Finset ι) (Y : Finset κ), SinkhornHall.IsStable A X Y →
              ch.Ck k * ∑ i ∈ X, r i + ch.Rk k * ∑ j ∈ Y, c j ≤
                ch.Ck k * ∑ i ∈ ch.X k.succ, r i + ch.Rk k * ∑ j ∈ ch.Y k.succ, c j := by
            intro k X Y hXY
            by_contra hcon
            push_neg at hcon
            set fP : Finset ι × Finset κ → ℝ := fun P => ch.Ck k * ∑ i ∈ P.1, r i + ch.Rk k * ∑ j ∈ P.2, c j
              with hfP
            set T := (univ : Finset (Finset ι × Finset κ)).filter (fun P => SinkhornHall.IsStable A P.1 P.2)
              with hT
            have hXYT : (X, Y) ∈ T := by simp [hT, hXY]
            obtain ⟨z1, hz1T, hz1max⟩ := T.exists_max_image fP ⟨_, hXYT⟩
            set T' := T.filter (fun P => fP P = fP z1) with hT'
            have hz1T' : z1 ∈ T' := by simp [hT', hz1T]
            obtain ⟨z2, hz2T', hz2max⟩ := T'.exists_max_image (fun P => ∑ i ∈ P.1, r i) ⟨_, hz1T'⟩
            have hz2T : z2 ∈ T := (Finset.mem_filter.1 hz2T').1
            have hz2f : fP z2 = fP z1 := (Finset.mem_filter.1 hz2T').2
            have hz2st : SinkhornHall.IsStable A z2.1 z2.2 := (Finset.mem_filter.1 hz2T).2
            have hbig : fP (X, Y) ≤ fP z2 := hz2f ▸ hz1max _ hXYT
            have hFnn : 0 ≤ ch.Ck k * ∑ i ∈ ch.X k.succ, r i + ch.Rk k * ∑ j ∈ ch.Y k.succ, c j := by
              have := mul_nonneg (hCk k).le (hR0 (ch.X k.succ))
              have := mul_nonneg (hRk k).le (hC0 (ch.Y k.succ))
              linarith
            have hfz2 : ch.Ck k * ∑ i ∈ ch.X k.succ, r i + ch.Rk k * ∑ j ∈ ch.Y k.succ, c j < fP z2 := by
              have : fP (X, Y) = ch.Ck k * ∑ i ∈ X, r i + ch.Rk k * ∑ j ∈ Y, c j := rfl
              linarith
            have hext : IsExtremeStable A r c z2.1 z2.2 := by
              refine ⟨hz2st, ?_, ?_⟩
              · intro h0
                have e1 := congrArg Prod.fst h0
                have e2 := congrArg Prod.snd h0
                simp only [Prod.fst_zero, Prod.snd_zero] at e1 e2
                have : fP z2 = 0 := by simp only [hfP]; rw [e1, e2]; ring
                linarith
              · refine lexExt _ _ ⟨z2.1, z2.2, hz2st, rfl⟩ (ch.Ck k) (ch.Rk k) 1 0
                  (by have := hRk k; intro h; nlinarith) ?_
                rintro s ⟨X', Y', hst, rfl⟩
                have hT0 : (X', Y') ∈ T := by simp [hT, hst]
                refine ⟨?_, fun heq => ?_⟩
                · have := hz1max _ hT0
                  have h2 : fP (X', Y') = ch.Ck k * ∑ i ∈ X', r i + ch.Rk k * ∑ j ∈ Y', c j := rfl
                  have h3 : fP z2 = ch.Ck k * ∑ i ∈ z2.1, r i + ch.Rk k * ∑ j ∈ z2.2, c j := rfl
                  dsimp only
                  linarith
                · have hT0' : (X', Y') ∈ T' := by
                    rw [hT', Finset.mem_filter]
                    refine ⟨hT0, ?_⟩
                    rw [← hz2f]; exact heq
                  have := hz2max _ hT0'
                  dsimp only at this ⊢
                  linarith
            obtain ⟨m, hmX, hmY⟩ := ch.complete _ _ hext
            have hfm : fP z2 = ch.Ck k * ∑ i ∈ ch.X m, r i + ch.Rk k * ∑ j ∈ ch.Y m, c j := by
              rw [hmX, hmY]
            rw [hfm] at hfz2
            have hFk := hFeq k
            have hconv : Convex ℝ (convS A r c) := convex_convexHull ℝ _
            rcases lt_trichotomy m k.castSucc with hm | hm | hm
            · -- m < k.castSucc
              have hmk : m < k.succ := lt_trans hm (hcs_lt k)
              refine tri (convS A r c) hconv h0S
                (∑ i ∈ ch.X m, r i, ∑ j ∈ ch.Y m, c j)
                (∑ i ∈ ch.X k.castSucc, r i, ∑ j ∈ ch.Y k.castSucc, c j)
                (∑ i ∈ ch.X k.succ, r i, ∑ j ∈ ch.Y k.succ, c j)
                (hptS _ _ (ch.extreme m).1) (hptS _ _ (ch.extreme _).1)
                (hRlt _ _ (hXs _ _ hm)) (hRlt _ _ (hXs _ _ (hcs_lt k))) (hR0 _) (hC0 _)
                (hClt _ _ (hYs _ _ hm)) (hClt _ _ (hYs _ _ (hcs_lt k))) (ch.Ck k) (ch.Rk k) (hCk k) (hRk k)
                (by dsimp only; linarith) (by dsimp only; linarith) (Or.inl (by dsimp only; linarith))
                (ch.extreme k.castSucc).2.2
            · rw [hm] at hfz2; linarith
            · rcases lt_or_eq_of_le (Fin.castSucc_lt_iff_succ_le.1 hm) with hm' | hm'
              · refine tri (convS A r c) hconv h0S
                  (∑ i ∈ ch.X k.castSucc, r i, ∑ j ∈ ch.Y k.castSucc, c j)
                  (∑ i ∈ ch.X k.succ, r i, ∑ j ∈ ch.Y k.succ, c j)
                  (∑ i ∈ ch.X m, r i, ∑ j ∈ ch.Y m, c j)
                  (hptS _ _ (ch.extreme _).1) (hptS _ _ (ch.extreme m).1)
                  (hRlt _ _ (hXs _ _ (hcs_lt k))) (hRlt _ _ (hXs _ _ hm')) (hR0 _) (hC0 _)
                  (hClt _ _ (hYs _ _ (hcs_lt k))) (hClt _ _ (hYs _ _ hm')) (ch.Ck k) (ch.Rk k) (hCk k) (hRk k)
                  (by dsimp only; linarith) (by dsimp only; linarith) (Or.inr (by dsimp only; linarith))
                  (ch.extreme k.succ).2.2
              · rw [← hm'] at hfz2; linarith
          -- monotonicity of the ratios
          have mono : ∀ k' k : Fin ch.θ, k' ≤ k → ch.Ck k * ch.Rk k' ≤ ch.Ck k' * ch.Rk k := by
            intro k' k hkk
            rcases eq_or_lt_of_le hkk with h | h
            · rw [h]
            have hs : k'.succ < k.succ := Fin.succ_lt_succ_iff.2 h
            have e1 := edge k' _ _ (ch.extreme k.succ).1
            have e2 := edge k _ _ (ch.extreme k'.succ).1
            have hdR := hRlt _ _ (hXs _ _ hs)
            set dR := ∑ i ∈ ch.X k'.succ, r i - ∑ i ∈ ch.X k.succ, r i with hdR'
            set dC := ∑ j ∈ ch.Y k.succ, c j - ∑ j ∈ ch.Y k'.succ, c j with hdC'
            have i1 : ch.Rk k' * dC ≤ ch.Ck k' * dR := by rw [hdR', hdC']; linarith
            have i2 : ch.Ck k * dR ≤ ch.Rk k * dC := by rw [hdR', hdC']; linarith
            have hdRpos : 0 < dR := by rw [hdR']; linarith
            have j1 := mul_le_mul_of_nonneg_left i2 (hRk k').le
            have j2 := mul_le_mul_of_nonneg_left i1 (hRk k).le
            have : (ch.Ck k * ch.Rk k' - ch.Ck k' * ch.Rk k) * dR ≤ 0 := by nlinarith
            have := nonpos_of_mul_nonpos_left this hdRpos
            linarith
          -- partitions
          have finStep : ∀ (n : ℕ) (P : Fin (n + 1) → Prop), P 0 → ¬ P (Fin.last n) →
              ∃ k : Fin n, P k.castSucc ∧ ¬ P k.succ := by
            intro n P h0 hl
            by_contra hne
            push_neg at hne
            exact hl (Fin.induction (motive := fun i => P i) h0 hne (Fin.last n))
          have rowEx : ∀ i, ∃ k, i ∈ ch.I k := by
            intro i
            obtain ⟨k, h1, h2⟩ := finStep ch.θ (fun m => i ∈ ch.X m) (by simp [hX0]) (by simp [hXl])
            exact ⟨k, (hmemI i k).2 ⟨h1, h2⟩⟩
          have colEx : ∀ j, ∃ k, j ∈ ch.J k := by
            intro j
            obtain ⟨k, h1, h2⟩ := finStep ch.θ (fun m => j ∉ ch.Y m) (by simp [hY0]) (by simp [hYl])
            exact ⟨k, (hmemJ j k).2 ⟨not_not.1 h2, h1⟩⟩
          have hsc : ∀ k k' : Fin ch.θ, k < k' → k.succ ≤ k'.castSucc := fun k k' h =>
            Fin.castSucc_lt_iff_succ_le.1 (Fin.castSucc_lt_castSucc_iff.2 h)
          have rowUniq : ∀ i k k', i ∈ ch.I k → i ∈ ch.I k' → k = k' := by
            have aux : ∀ i k k', k < k' → i ∈ ch.I k → i ∉ ch.I k' := by
              intro i k k' hlt h1 h2
              rw [hmemI] at h1 h2
              exact h1.2 (hXa _ _ (hsc _ _ hlt) h2.1)
            intro i k k' h1 h2
            rcases lt_trichotomy k k' with h | h | h
            · exact absurd h2 (aux i k k' h h1)
            · exact h
            · exact absurd h1 (aux i k' k h h2)
          have colUniq : ∀ j k k', j ∈ ch.J k → j ∈ ch.J k' → k = k' := by
            have aux : ∀ j k k', k < k' → j ∈ ch.J k → j ∉ ch.J k' := by
              intro j k k' hlt h1 h2
              rw [hmemJ] at h1 h2
              exact h2.2 (hYa _ _ (hsc _ _ hlt) h1.1)
            intro j k k' h1 h2
            rcases lt_trichotomy k k' with h | h | h
            · exact absurd h2 (aux j k k' h h1)
            · exact h
            · exact absurd h1 (aux j k' k h h2)
          have hadj : ∀ i j k' k, i ∈ ch.I k' → j ∈ ch.J k → 0 < A i j → k' ≤ k := by
            intro i j k' k hi hj hij
            by_contra hlt
            push_neg at hlt
            rw [hmemI] at hi
            rw [hmemJ] at hj
            exact (ch.extreme k.succ).1 i (hXa _ _ (hsc _ _ hlt) hi.1) j hj.1 hij
          set ρ := ch.rhoStar with hρdef
          set s : Fin ch.θ → ℝ := fun k => ch.Ck k / ch.Rk k with hsdef
          have hs_pos : ∀ k, 0 < s k := fun k => div_pos (hCk k) (hRk k)
          have hsR : ∀ k, s k * ch.Rk k = ch.Ck k := fun k => by
            simp only [hsdef]; exact div_mul_cancel₀ _ (hRk k).ne'
          have hρval : ∀ i, ρ i = ∑ k, if i ∈ ch.I k then s k * r i else 0 := fun i => rfl
          have hρI : ∀ i k, i ∈ ch.I k → ρ i = s k * r i := by
            intro i k hik
            rw [hρval, Finset.sum_eq_single k]
            · simp [hik]
            · intro b _ hb
              rw [if_neg]
              intro hb'
              exact hb (rowUniq i b k hb' hik)
            · intro h; exact absurd (mem_univ k) h
          have hρpos : ∀ i, 0 < ρ i := by
            intro i
            obtain ⟨k, hk⟩ := rowEx i
            rw [hρI i k hk]; exact mul_pos (hs_pos k) (hr i)
          have hcolsum : ∀ j, (∑ k, if j ∈ ch.J k then c j else 0) = c j := by
            intro j
            obtain ⟨k, hk⟩ := colEx j
            rw [Finset.sum_eq_single k]
            · simp [hk]
            · intro b _ hb
              rw [if_neg]
              intro hb'
              exact hb (colUniq j b k hb' hk)
            · intro h; exact absurd (mem_univ k) h
          have hρsum : ∀ X' : Finset ι, ∑ i ∈ X', ρ i = ∑ k, s k * ∑ i ∈ X' ∩ ch.I k, r i := by
            intro X'
            simp only [hρval]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_ite_mem]
          have hcsum : ∀ Y' : Finset κ, ∑ j ∈ Y', c j = ∑ k, ∑ j ∈ Y' ∩ ch.J k, c j := by
            intro Y'
            conv_lhs => rw [← Finset.sum_congr rfl (fun j _ => hcolsum j)]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_ite_mem]
          have totρ : ∑ i, ρ i = ∑ j, c j := by
            rw [hρsum, hcsum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.univ_inter, Finset.univ_inter]
            exact hsR k
          -- Hall conditions
          have blockHall : ∀ k (X'' : Finset ι), X'' ⊆ ch.I k →
              ch.Ck k * ∑ i ∈ X'', r i ≤ ch.Rk k * ∑ j ∈ ch.J k ∩ SinkhornHall.Gamma A X'', c j := by
            intro k X'' hX''
            have hGam : ∀ j, j ∈ SinkhornHall.Gamma A X'' ↔ ∃ i ∈ X'', 0 < A i j := by
              intro j; unfold SinkhornHall.Gamma; simp
            have hst : SinkhornHall.IsStable A (ch.X k.succ ∪ X'')
                (ch.Y k.succ \ SinkhornHall.Gamma A X'') := by
              intro i hi j hj
              rw [Finset.mem_sdiff] at hj
              rcases Finset.mem_union.1 hi with hi | hi
              · exact (ch.extreme k.succ).1 i hi j hj.1
              · intro hij; exact hj.2 ((hGam j).2 ⟨i, hi, hij⟩)
            have e := edge k _ _ hst
            have hdisj : Disjoint (ch.X k.succ) X'' := by
              rw [Finset.disjoint_left]
              intro i h1 h2
              exact ((hmemI i k).1 (hX'' h2)).2 h1
            rw [Finset.sum_union hdisj] at e
            have hsplit := Finset.sum_inter_add_sum_sdiff (ch.Y k.succ) (SinkhornHall.Gamma A X'') c
            have hsub : ch.Y k.succ ∩ SinkhornHall.Gamma A X'' ⊆ ch.J k ∩ SinkhornHall.Gamma A X'' := by
              intro j hj
              rw [Finset.mem_inter] at hj ⊢
              refine ⟨(hmemJ j k).2 ⟨hj.1, fun hjY => ?_⟩, hj.2⟩
              obtain ⟨i, hi, hij⟩ := (hGam j).1 hj.2
              exact (ch.extreme k.castSucc).1 i ((hmemI i k).1 (hX'' hi)).1 j hjY hij
            have := hCle _ _ hsub
            have := mul_le_mul_of_nonneg_left this (hRk k).le
            rw [← hsplit] at e
            simp only [mul_add] at e
            linarith
          have globalHall : ∀ X' : Finset ι, ∑ i ∈ X', ρ i ≤ ∑ j ∈ SinkhornHall.Gamma A X', c j := by
            intro X'
            rw [hρsum, hcsum]
            refine Finset.sum_le_sum fun k _ => ?_
            have h1 := blockHall k (X' ∩ ch.I k) Finset.inter_subset_right
            have hsub : ch.J k ∩ SinkhornHall.Gamma A (X' ∩ ch.I k) ⊆
                SinkhornHall.Gamma A X' ∩ ch.J k := by
              intro j hj
              rw [Finset.mem_inter] at hj ⊢
              refine ⟨?_, hj.1⟩
              unfold SinkhornHall.Gamma at hj ⊢
              simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_inter] at hj ⊢
              obtain ⟨i, hi, hij⟩ := hj.2
              exact ⟨i, hi.1, hij⟩
            have h2 := hCle _ _ hsub
            simp only [hsdef]
            rw [div_mul_eq_mul_div, div_le_iff₀ (hRk k)]
            nlinarith [hRk k]
          -- ρ ∈ P
          have memP : ρ ∈ marginalPolytope A c := by
            set K : Set (ι → κ → ℝ) := {N | (∀ i j, 0 ≤ N i j) ∧ (∀ i j, A i j = 0 → N i j = 0) ∧
              ∀ j, ∑ i, N i j = c j} with hKdef
            have hKsub : K ⊆ Set.Icc 0 (fun _ j => c j) := by
              intro N hN
              refine ⟨fun i j => hN.1 i j, fun i j => ?_⟩
              show N i j ≤ c j
              rw [← hN.2.2 j]
              exact Finset.single_le_sum (f := fun i => N i j) (fun i _ => hN.1 i j) (mem_univ i)
            have hKcl : IsClosed K := by
              have e : K = ((⋂ i, ⋂ j, {N : ι → κ → ℝ | 0 ≤ N i j}) ∩
                  (⋂ i, ⋂ j, {N : ι → κ → ℝ | A i j = 0 → N i j = 0})) ∩
                  ⋂ j, {N : ι → κ → ℝ | ∑ i, N i j = c j} := by
                ext N; simp [hKdef, Set.mem_iInter, and_assoc]
              rw [e]
              refine ((isClosed_iInter fun i => isClosed_iInter fun j => ?_).inter
                (isClosed_iInter fun i => isClosed_iInter fun j => ?_)).inter (isClosed_iInter fun j => ?_)
              · exact isClosed_le continuous_const (by fun_prop)
              · by_cases h : A i j = 0
                · simp only [h, true_implies]; exact isClosed_eq (by fun_prop) continuous_const
                · simp only [h, false_implies, Set.setOf_true]; exact isClosed_univ
              · exact isClosed_eq (by fun_prop) continuous_const
            have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset hKcl hKsub
            have hKne : K.Nonempty := by
              choose f hf using hcol
              refine ⟨fun i j => if i = f j then c j else 0, fun i j => ?_, fun i j h => ?_, fun j => ?_⟩
              · dsimp only; split_ifs
                · exact (hc j).le
                · exact le_refl 0
              · dsimp only; split_ifs with h'
                · subst h'; exact absurd h (hf j).ne'
                · rfl
              · simp
            set Φ : (ι → κ → ℝ) → ℝ := fun N => ∑ i, (∑ j, N i j - ρ i) ^ 2 with hΦ
            have hΦc : Continuous Φ := by fun_prop
            obtain ⟨N, hNK, hNmin⟩ := hKc.exists_isMinOn hKne hΦc.continuousOn
            set g : ι → ℝ := fun i => ∑ j, N i j - ρ i with hg
            have hpert : ∀ i i' j, 0 < N i j → 0 < A i' j → g i ≤ g i' := by
              intro i i' j hN hA'
              by_contra hlt
              push_neg at hlt
              have hii : i ≠ i' := by rintro rfl; exact lt_irrefl _ hlt
              set ε := min (N i j) ((g i - g i') / 2) with hε
              have hεpos : 0 < ε := lt_min hN (by linarith)
              have hε1 : ε ≤ N i j := min_le_left _ _
              have hε2 : ε ≤ (g i - g i') / 2 := min_le_right _ _
              set N' : ι → κ → ℝ := fun l j' => N l j' + (if j' = j ∧ l = i' then ε else 0) -
                (if j' = j ∧ l = i then ε else 0) with hN'
              have hN'K : N' ∈ K := by
                refine ⟨fun l j' => ?_, fun l j' h0 => ?_, fun j' => ?_⟩
                · simp only [hN']
                  by_cases h2 : j' = j ∧ l = i
                  · obtain ⟨rfl, rfl⟩ := h2
                    rw [if_neg (fun h => hii h.2), if_pos ⟨rfl, rfl⟩]
                    linarith
                  · rw [if_neg h2]
                    have : 0 ≤ (if j' = j ∧ l = i' then ε else 0) := by
                      split_ifs
                      · exact hεpos.le
                      · exact le_refl 0
                    linarith [hNK.1 l j']
                · simp only [hN']
                  rw [if_neg, if_neg, hNK.2.1 l j' h0]
                  · ring
                  · rintro ⟨rfl, rfl⟩
                    linarith [hNK.2.1 _ _ h0]
                  · rintro ⟨rfl, rfl⟩
                    exact absurd h0 hA'.ne'
                · simp only [hN', Finset.sum_add_distrib, Finset.sum_sub_distrib]
                  by_cases hj : j' = j
                  · simp [hj, hNK.2.2 j]
                  · simp [hj, hNK.2.2 j']
              have hrow' : ∀ l, ∑ j', N' l j' = ∑ j', N l j' + (if l = i' then ε else 0) -
                  (if l = i then ε else 0) := by
                intro l
                simp only [hN', Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_and,
                  Finset.sum_ite_eq', mem_univ, if_true]
              have hterm : ∀ l, (∑ j', N' l j' - ρ l) ^ 2 = g l ^ 2 +
                  ((if l = i' then 2 * ε * g i' + ε ^ 2 else 0) +
                    (if l = i then -2 * ε * g i + ε ^ 2 else 0)) := by
                intro l
                rw [hrow' l]
                simp only [hg]
                split_ifs with h1 h2 h2 <;> subst_vars <;> first | exact absurd rfl hii | ring
              have hΦ' : Φ N' = Φ N + (2 * ε * g i' + ε ^ 2 + (-2 * ε * g i + ε ^ 2)) := by
                simp only [hΦ]
                rw [Finset.sum_congr rfl (fun l _ => hterm l)]
                simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true, hg]
              have hmin := isMinOn_iff.1 hNmin N' hN'K
              rw [hΦ'] at hmin
              nlinarith
            have hgsum : ∑ i, g i = 0 := by
              simp only [hg, Finset.sum_sub_distrib]
              rw [Finset.sum_comm, totρ]
              simp [hNK.2.2]
            have hg0 : ∀ i, g i = 0 := by
              by_contra hne
              push_neg at hne
              have hneg : ∃ i, g i < 0 := by
                by_contra hall
                push_neg at hall
                obtain ⟨i, hi⟩ := hne
                exact hi ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hall i)).1 hgsum i (mem_univ i))
              obtain ⟨i0, -, hi0⟩ := (univ : Finset ι).exists_min_image g univ_nonempty
              obtain ⟨i1, hi1⟩ := hneg
              have hg0neg : g i0 < 0 := lt_of_le_of_lt (hi0 i1 (mem_univ _)) hi1
              set Xs := (univ : Finset ι).filter (fun i => g i = g i0) with hXsdef
              have hi0X : i0 ∈ Xs := by simp [hXsdef]
              have hcolX : ∀ j, ∑ i ∈ Xs, N i j = if j ∈ SinkhornHall.Gamma A Xs then c j else 0 := by
                intro j
                split_ifs with hj
                · unfold SinkhornHall.Gamma at hj
                  simp only [Finset.mem_filter, mem_univ, true_and] at hj
                  obtain ⟨i', hi'X, hi'A⟩ := hj
                  rw [← hNK.2.2 j]
                  refine Finset.sum_subset (subset_univ _) fun i _ hiX => ?_
                  by_contra hNij
                  have hpos : 0 < N i j := lt_of_le_of_ne (hNK.1 i j) (Ne.symm hNij)
                  have h1 := hpert i i' j hpos hi'A
                  have h2 : g i' = g i0 := (Finset.mem_filter.1 hi'X).2
                  have h3 := hi0 i (mem_univ i)
                  exact hiX (by simp [hXsdef]; linarith)
                · refine Finset.sum_eq_zero fun i hi => ?_
                  apply hNK.2.1
                  refine le_antisymm (not_lt.1 fun hlt => hj ?_) (hA i j)
                  unfold SinkhornHall.Gamma
                  simp only [Finset.mem_filter, mem_univ, true_and]
                  exact ⟨i, hi, hlt⟩
              have hL : ∑ i ∈ Xs, ∑ j, N i j = ∑ j ∈ SinkhornHall.Gamma A Xs, c j := by
                rw [Finset.sum_comm, Finset.sum_congr rfl (fun j _ => hcolX j), Finset.sum_ite_mem,
                  Finset.univ_inter]
              have hL2 : ∑ i ∈ Xs, ∑ j, N i j < ∑ i ∈ Xs, ρ i := by
                refine Finset.sum_lt_sum_of_nonempty ⟨i0, hi0X⟩ fun i hi => ?_
                have : g i = g i0 := (Finset.mem_filter.1 hi).2
                have : ∑ j, N i j - ρ i = g i := rfl
                linarith
              have := globalHall Xs
              linarith
            refine ⟨N, ⟨⟨hNK.2.1, fun i j _ => hNK.1 i j⟩, hNK.2.2⟩, fun i => ?_⟩
            have := hg0 i
            simp only [hg] at this
            linarith
          -- KL part
          have hkl : ∀ q : ι → ℝ, SinkhornHall.klDiv q r =
              ((∑ i, q i * Real.log (q i / r i) : ℝ) : EReal) := by
            intro q
            unfold SinkhornHall.klDiv
            rw [if_neg]
            push_neg
            intro i hi
            exact absurd hi (hr i).ne'
          set w : ι → ℝ := fun i => Real.log (ρ i / r i) with hw
          have hwI : ∀ i k, i ∈ ch.I k → w i = Real.log (s k) := by
            intro i k hik
            simp only [hw]
            rw [hρI i k hik, mul_div_assoc, div_self (hr i).ne', mul_one]
          set W : κ → ℝ := fun j => ∑ k, if j ∈ ch.J k then Real.log (s k) else 0 with hW
          have hWJ : ∀ j k, j ∈ ch.J k → W j = Real.log (s k) := by
            intro j k hjk
            simp only [hW]
            rw [Finset.sum_eq_single k]
            · simp [hjk]
            · intro b _ hb
              rw [if_neg]
              intro hb'
              exact hb (colUniq j b k hb' hjk)
            · intro h; exact absurd (mem_univ k) h
          have hρw : ∑ i, ρ i * w i = ∑ j, c j * W j := by
            have h1 : ∀ i, ρ i * w i = ∑ k, if i ∈ ch.I k then (s k * Real.log (s k)) * r i else 0 := by
              intro i
              obtain ⟨k, hk⟩ := rowEx i
              rw [Finset.sum_eq_single k, if_pos hk, hρI i k hk, hwI i k hk]
              · ring
              · intro b _ hb
                rw [if_neg]
                intro hb'
                exact hb (rowUniq i b k hb' hk)
              · intro h; exact absurd (mem_univ k) h
            have h2 : ∀ j, c j * W j = ∑ k, if j ∈ ch.J k then Real.log (s k) * c j else 0 := by
              intro j
              simp only [hW, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              split_ifs <;> ring
            calc ∑ i, ρ i * w i
                = ∑ i, ∑ k, (if i ∈ ch.I k then (s k * Real.log (s k)) * r i else 0) :=
                  Finset.sum_congr rfl fun i _ => h1 i
              _ = ∑ k, ∑ i, (if i ∈ ch.I k then (s k * Real.log (s k)) * r i else 0) := Finset.sum_comm
              _ = ∑ k, (s k * Real.log (s k)) * ch.Rk k := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
                  rfl
              _ = ∑ k, Real.log (s k) * ch.Ck k := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [← hsR k]; ring
              _ = ∑ k, ∑ j, (if j ∈ ch.J k then Real.log (s k) * c j else 0) := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
                  rfl
              _ = ∑ j, ∑ k, (if j ∈ ch.J k then Real.log (s k) * c j else 0) := Finset.sum_comm
              _ = ∑ j, c j * W j := Finset.sum_congr rfl fun j _ => (h2 j).symm
          have hGibbs : ∀ x y : ℝ, 0 ≤ x → 0 < y →
              0 ≤ x * Real.log (x / y) - x + y ∧ (x * Real.log (x / y) - x + y = 0 → x = y) := by
            intro x y hx hy
            rcases hx.eq_or_lt with h | h
            · subst h
              simp only [zero_div, Real.log_zero, mul_zero, sub_zero, zero_add]
              exact ⟨hy.le, fun h => (hy.ne' h).elim⟩
            · have hlog : Real.log (x / y) = - Real.log (y / x) := by rw [← Real.log_inv, inv_div]
              have e : x * (y / x) = y := by field_simp
              have h1 := Real.log_le_sub_one_of_pos (div_pos hy h)
              have key : x * Real.log (y / x) ≤ y - x := by
                have := mul_le_mul_of_nonneg_left h1 h.le
                rw [mul_sub, mul_one, e] at this
                exact this
              refine ⟨by rw [hlog]; linarith, fun heq => ?_⟩
              by_contra hne
              have hne' : y / x ≠ 1 := by
                intro h'
                rw [div_eq_one_iff_eq h.ne'] at h'
                exact hne h'.symm
              have h2 := Real.log_lt_sub_one_of_pos (div_pos hy h) hne'
              have := mul_lt_mul_of_pos_left h2 h
              rw [mul_sub, mul_one, e] at this
              rw [hlog] at heq
              linarith
          have key : ∀ p ∈ marginalPolytope A c, ∃ T : ℝ, 0 ≤ T ∧ (T = 0 → p = ρ) ∧ ∃ Δ : ℝ, 0 ≤ Δ ∧
              ∑ i, p i * Real.log (p i / r i) = ∑ i, ρ i * w i + T + Δ := by
            intro p hpP
            obtain ⟨Np, ⟨⟨hsupp, hnn⟩, hcs⟩, hp⟩ := hpP
            have hNnn : ∀ i j, 0 ≤ Np i j := by
              intro i j
              rcases (hA i j).eq_or_lt with h | h
              · rw [hsupp i j h.symm]
              · exact hnn i j h
            have hp0 : ∀ i, 0 ≤ p i := fun i => (hp i) ▸ Finset.sum_nonneg (fun j _ => hNnn i j)
            have hpsum : ∑ i, p i = ∑ j, c j := by
              rw [Finset.sum_congr rfl (fun i _ => hp i)]
              exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => hcs j)
            have hpw : ∑ j, c j * W j ≤ ∑ i, p i * w i := by
              calc ∑ j, c j * W j = ∑ j, ∑ i, Np i j * W j := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [← hcs j, Finset.sum_mul]
                _ ≤ ∑ j, ∑ i, Np i j * w i := by
                    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
                    rcases (hA i j).eq_or_lt with h | h
                    · rw [hsupp i j h.symm]; simp
                    · obtain ⟨k', hk'⟩ := rowEx i
                      obtain ⟨k, hk⟩ := colEx j
                      rw [hwI i k' hk', hWJ j k hk]
                      refine mul_le_mul_of_nonneg_left ?_ (hNnn i j)
                      refine Real.log_le_log (hs_pos k) ?_
                      simp only [hsdef]
                      rw [div_le_div_iff₀ (hRk k) (hRk k')]
                      exact mono k' k (hadj i j k' k hk' hk h)
                _ = ∑ i, ∑ j, Np i j * w i := Finset.sum_comm
                _ = ∑ i, p i * w i := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [hp i, Finset.sum_mul]
            have hdec : ∀ i, p i * Real.log (p i / r i) = p i * Real.log (p i / ρ i) + p i * w i := by
              intro i
              rcases (hp0 i).eq_or_lt with h | h
              · rw [← h]; simp
              · simp only [hw]
                rw [← mul_add, ← Real.log_mul (div_pos h (hρpos i)).ne' (div_pos (hρpos i) (hr i)).ne']
                congr 2
                field_simp [(hρpos i).ne', (hr i).ne']
            refine ⟨∑ i, (p i * Real.log (p i / ρ i) - p i + ρ i), ?_, ?_,
              ∑ i, p i * w i - ∑ j, c j * W j, by linarith, ?_⟩
            · exact Finset.sum_nonneg fun i _ => (hGibbs _ _ (hp0 i) (hρpos i)).1
            · intro hT
              have := (Finset.sum_eq_zero_iff_of_nonneg
                (fun i _ => (hGibbs _ _ (hp0 i) (hρpos i)).1)).1 hT
              funext i
              exact (hGibbs _ _ (hp0 i) (hρpos i)).2 (this i (mem_univ i))
            · rw [Finset.sum_congr rfl fun i _ => hdec i, Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_sub_distrib, hpsum, ← totρ, hρw]
              ring
          refine ⟨memP, fun p hpP => ?_, fun p hpP hle => ?_⟩
          · obtain ⟨T, hT, -, Δ, hΔ, he⟩ := key p hpP
            rw [hkl, hkl, EReal.coe_le_coe_iff, he]
            have : ∑ i, ρ i * Real.log (ρ i / r i) = ∑ i, ρ i * w i := rfl
            linarith
          · obtain ⟨T, hT, hT0, Δ, hΔ, he⟩ := key p hpP
            rw [hkl, hkl, EReal.coe_le_coe_iff, he] at hle
            have : ∑ i, ρ i * Real.log (ρ i / r i) = ∑ i, ρ i * w i := rfl
            exact hT0 (by linarith)
