-- Prove2me | solution 1 for RankCutFacility.Shifted.anchor_high_envelope
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T16:30:29.051802+00:00
-- url     : https://prove2.me/submissions/ed4664b9-d69a-4d80-8146-b761243f1c5a

import Definitions.hex_73.hex_32.Def_RankCutFacility_Shifted_Analysis

noncomputable section
open scoped BigOperators

open Finset
open RankCutFacility.Shifted
namespace UpperHull

abbrev Pt := ℝ × ℝ
def L (v : Pt) (t : ℝ) := t*v.1-v.2

def allocation {m : ℕ} (w x : Fin m → ℝ) (v : Pt) (t : ℝ) :=
  ∃ s : Fin m → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i ∧ (t < x i → s i = 0)) ∧
    (∑ i, s i) = v.1 ∧ (∑ i, s i*x i) = v.2

def add {m : ℕ} (w : Fin m → ℝ) (a : ℝ) : Fin (m+1) → ℝ :=
  Fin.cons (a - ∑ i, w i) w

def clip {m : ℕ} (x : Fin m → ℝ) (c : ℝ) : Fin (m+1) → ℝ :=
  Fin.cons c (fun i => min (x i) c)

lemma preserve {m : ℕ} {w x : Fin m → ℝ} {a c t : ℝ} {v : Pt}
    (ha : (∑ i, w i) < a) (ht : t ≤ c) (h : allocation w x v t) :
    allocation (add w a) (clip x c) v t := by
  obtain ⟨s, hs, h1, h2⟩ := h
  refine ⟨Fin.cons 0 s, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp [add, sub_nonneg.mpr ha.le]
    | succ i =>
      simp only [Fin.cons_succ, add, clip]
      exact ⟨(hs i).1, (hs i).2.1, fun hlt => (hs i).2.2 (lt_min_iff.mp hlt).1⟩
  · simpa [Fin.sum_univ_succ] using h1
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, clip]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h2
    rcases le_or_gt (x i) c with h|h
    · rw [min_eq_left h]
    · rw [(hs i).2.2 (ht.trans_lt h), zero_mul, zero_mul]

lemma lower {P : Finset Pt} {v : Pt} (hv : v ∈ P) (t : ℝ) :
    L v t ≤ increasingEnvelope P t := by
  let f := fun z : Pt => L z t
  exact le_trans (le_csSup ((P.finite_toSet.image f).bddAbove) ⟨v,hv,rfl⟩) (le_max_right _ _)

lemma pos (P : Finset Pt) (t : ℝ) : 0 ≤ increasingEnvelope P t := le_max_left _ _

lemma upper {P : Finset Pt} {t z : ℝ} (hz : 0 ≤ z) (h : ∀ v ∈ P, L v t ≤ z) :
    increasingEnvelope P t ≤ z := by
  unfold increasingEnvelope
  apply max_le hz
  rcases P.eq_empty_or_nonempty with he|hne
  · simpa [he, Real.sSup_empty] using hz
  · refine csSup_le (hne.to_set.image _) ?_
    rintro _ ⟨v,hv,rfl⟩
    exact h v hv

lemma mono {P Q : Finset Pt} (h : Q ⊆ P) (t : ℝ) :
    increasingEnvelope Q t ≤ increasingEnvelope P t :=
  upper (pos P t) (fun _ hv => lower (h hv) t)

lemma sum_add {m : ℕ} (w : Fin m → ℝ) (a : ℝ) : ∑ i, add w a i = a := by
  simp [add, Fin.sum_univ_succ]

lemma early {m : ℕ} (w x : Fin m → ℝ) (a : ℝ) {c t : ℝ} (ht : t ≤ c) :
    ∑ i, add w a i * positivePart (t - clip x c i) =
      ∑ i, w i * positivePart (t - x i) := by
  rw [Fin.sum_univ_succ]
  simp only [clip, add, Fin.cons_zero, Fin.cons_succ, positivePart,
    max_eq_right (sub_nonpos.mpr ht), mul_zero, zero_add]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (x i) c with hi|hi
  · rw [min_eq_left hi]
  · rw [min_eq_right hi, max_eq_right (sub_nonpos.mpr ht),
      max_eq_right (sub_nonpos.mpr (ht.trans hi))]

lemma late {m : ℕ} (w x : Fin m → ℝ) (a : ℝ) {c t : ℝ} (ht : c ≤ t) :
    ∑ i, add w a i * positivePart (t - clip x c i) =
      t*a - ∑ i, add w a i * clip x c i := by
  have he : ∀ i, clip x c i ≤ c := by
    intro i
    cases i using Fin.cases with
    | zero => simp [clip]
    | succ i => simpa only [clip, Fin.cons_succ] using min_le_right (x i) c
  conv_rhs => lhs; rhs; rw [← sum_add w a]
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [positivePart, max_eq_left (sub_nonneg.mpr ((he i).trans ht))]
  ring

lemma crossing (Q : Finset Pt) (v : Pt) (ha : 0 < v.1) (hb : 0 ≤ v.2)
    (hq : ∀ z ∈ Q, z.1 < v.1) :
    ∃ c : ℝ, 0 ≤ c ∧ increasingEnvelope Q c = L v c ∧
      (∀ t, t < c → L v t < increasingEnvelope Q t) ∧
      (∀ t, c < t → ∀ z ∈ Q, L z t < L v t) := by
  classical
  let S := insert ((0,0) : Pt) Q
  let r := fun z : Pt => (v.2-z.2)/(v.1-z.1)
  have mem : ((0,0) : Pt) ∈ S := mem_insert_self _ _
  obtain ⟨z,hz,hm⟩ := exists_max_image S r ⟨_,mem⟩
  have hs (u : Pt) (hu : u ∈ S) : 0 < v.1-u.1 := by
    rcases mem_insert.mp hu with rfl|hu
    · simpa using ha
    · exact sub_pos.mpr (hq u hu)
  have bound (u : Pt) (hu : u ∈ S) : L u (r z) ≤ L v (r z) := by
    have e := (div_le_iff₀ (hs u hu)).mp (hm u hu)
    unfold L
    nlinarith
  have htie : L z (r z) = L v (r z) := by
    have e : r z * (v.1-z.1) = v.2-z.2 := div_mul_cancel₀ _ (hs z hz).ne'
    unfold L
    nlinarith
  have low (t : ℝ) : L z t ≤ increasingEnvelope Q t := by
    rcases mem_insert.mp hz with h|h
    · simpa [h, L] using pos Q t
    · exact lower h t
  refine ⟨r z, le_trans ?_ (hm _ mem), le_antisymm ?_ (htie.symm.trans_le (low (r z))), ?_, ?_⟩
  · simpa [r] using div_nonneg hb ha.le
  · apply upper
    · simpa [L] using bound _ mem
    · exact fun u hu => bound u (mem_insert_of_mem hu)
  · intro t ht
    apply lt_of_lt_of_le _ (low t)
    unfold L at htie ⊢
    nlinarith [mul_pos (sub_pos.mpr ht) (hs z hz)]
  · intro t ht u hu
    have h := bound u (mem_insert_of_mem hu)
    unfold L at h ⊢
    nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr (hq u hu))]

def Rep (P : Finset Pt) : Prop :=
  ∃ m : ℕ, ∃ w x : Fin m → ℝ,
    (∀ i, 0 < w i ∧ 0 ≤ x i) ∧
    (∀ t : ℝ, 0 ≤ t → increasingEnvelope P t = ∑ i, w i * positivePart (t-x i)) ∧
    ((∑ i, w i) = 0 ∨ ∃ u ∈ P, (∑ i, w i) = u.1) ∧
    ∀ u ∈ P, ∀ t : ℝ, 0 < t → L u t = increasingEnvelope P t → allocation w x u t

lemma extendHull (P Q : Finset Pt) (v : Pt) (hv : v ∈ P)
    (ha : 0 < v.1) (hb : 0 ≤ v.2) (hsub : Q ⊆ P)
    (hq : ∀ z ∈ Q, z.1 < v.1)
    (hrest : ∀ z ∈ P, z ∉ Q → z.1 = v.1 ∧ v.2 ≤ z.2)
    (old : Rep Q) : Rep P := by
  obtain ⟨m,w,x,hw,he,hs,ho⟩ := old
  obtain ⟨c,hc,hcross,hbefore,hafter⟩ := crossing Q v ha hb hq
  have ha' : (∑ i, w i) < v.1 := by
    rcases hs with h|⟨u,hu,h⟩
    · rw [h]; exact ha
    · rw [h]; exact hq u hu
  have best (z : Pt) (hz : z ∈ P) (hn : z ∉ Q) (t : ℝ) : L z t ≤ L v t := by
    obtain ⟨h1,h2⟩ := hrest z hz hn
    unfold L
    rw [h1]
    linarith
  have before (t : ℝ) (ht : t ≤ c) : increasingEnvelope P t = increasingEnvelope Q t := by
    apply le_antisymm _ (mono hsub t)
    refine upper (pos Q t) fun z hz => ?_
    by_cases h : z ∈ Q
    · exact lower h t
    apply (best z hz h t).trans
    rcases ht.eq_or_lt with rfl|hlt
    · exact hcross.ge
    · exact (hbefore t hlt).le
  have after (t : ℝ) (ht : c ≤ t) : increasingEnvelope P t = L v t := by
    rcases ht.eq_or_lt with rfl|hlt
    · exact (before _ le_rfl).trans hcross
    apply le_antisymm _ (lower hv t)
    apply upper
    · have e := (pos Q c).trans_eq hcross
      unfold L at e ⊢
      nlinarith
    · intro z hz
      by_cases h : z ∈ Q
      · exact (hafter t hlt z h).le
      · exact best z hz h t
  have cost : ∑ i, add w v.1 i * clip x c i = v.2 := by
    have e := late w x v.1 (le_refl c)
    rw [early w x v.1 (le_refl c), ← he c hc, hcross, L] at e
    linarith
  have good (i : Fin (m+1)) : 0 < add w v.1 i ∧ 0 ≤ clip x c i := by
    cases i using Fin.cases with
    | zero => simpa [add, clip] using And.intro (sub_pos.mpr ha') hc
    | succ i => simpa [add, clip] using And.intro (hw i).1 (le_min (hw i).2 hc)
  refine ⟨m+1, add w v.1, clip x c, good, ?_, Or.inr ⟨v,hv,sum_add w v.1⟩, ?_⟩
  · intro t ht
    rcases le_total t c with h|h
    · rw [before t h, he t ht, early w x v.1 h]
    · rw [after t h, late w x v.1 h, cost, L]
  · intro z hz t ht hzmax
    by_cases h : z ∈ Q
    · have tc : t ≤ c := le_of_not_gt fun hlt =>
        (hafter t hlt z h).not_ge ((lower hv t).trans_eq hzmax.symm)
      rw [before t tc] at hzmax
      exact preserve ha' tc (ho z h t ht hzmax)
    · have ct : c ≤ t := le_of_not_gt fun hlt =>
        (hbefore t hlt).not_ge ((mono hsub t).trans (hzmax.ge.trans (best z hz h t)))
      obtain ⟨h1,h2⟩ := hrest z hz h
      rw [after t ct, L, L, h1] at hzmax
      have h2' : z.2 = v.2 := by linarith
      refine ⟨add w v.1, ?_, (sum_add w v.1).trans h1.symm, cost.trans h2'.symm⟩
      intro i
      refine ⟨(good i).1.le, le_rfl, fun hi => False.elim (hi.not_ge ?_)⟩
      apply le_trans _ ct
      cases i using Fin.cases with
      | zero => simp [clip]
      | succ j => simp [clip]

lemma build (P : Finset Pt) (hP : ∀ z ∈ P, 0 ≤ z.1 ∧ 0 ≤ z.2) : Rep P := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hp : ∃ z ∈ P, 0 < z.1
    · obtain ⟨u,hu,hpos⟩ := hp
      obtain ⟨y,hy,hmax⟩ := exists_max_image P Prod.fst ⟨u,hu⟩
      let S := P.filter (fun z => z.1 = y.1)
      obtain ⟨v,hv,hm⟩ := exists_min_image S Prod.snd ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
      obtain ⟨hvP,hvy⟩ := mem_filter.mp hv
      let Q := P.filter (fun z => z.1 < v.1)
      have sub : Q ⊂ P := filter_ssubset.mpr ⟨v,hvP,lt_irrefl _⟩
      have ha : 0 < v.1 := by rw [hvy]; exact hpos.trans_le (hmax u hu)
      apply extendHull P Q v hvP ha (hP v hvP).2 sub.1 (fun z hz => (mem_filter.mp hz).2)
      · intro z hz hn
        have e : z.1 = v.1 := le_antisymm ((hmax z hz).trans_eq hvy.symm)
          (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hz,h⟩))
        exact ⟨e,hm z (mem_filter.mpr ⟨hz,e.trans hvy⟩)⟩
      · exact ih Q sub (fun z hz => hP z (sub.1 hz))
    · have zero (z : Pt) (hz : z ∈ P) : z.1 = 0 :=
        le_antisymm (le_of_not_gt fun h => hp ⟨z,hz,h⟩) (hP z hz).1
      have env (t : ℝ) : increasingEnvelope P t = 0 := by
        refine le_antisymm (upper le_rfl ?_) (pos P t)
        intro z hz
        simpa [L, zero z hz] using (hP z hz).2
      refine ⟨0,fun _ => 0,fun _ => 0,fun i => Fin.elim0 i,?_,Or.inl (by simp),?_⟩
      · intro t _
        simp [env]
      · intro z hz t _ e
        rw [env, L, zero z hz, mul_zero] at e
        refine ⟨fun _ => 0, fun i => Fin.elim0 i, ?_, ?_⟩
        · simp [zero z hz]
        · simp only [mul_zero, sum_const_zero]
          linarith

lemma scan {ι : Type} (f : ι → ℝ) (l : List ι) (z : ι) :
    let y := l.foldl (fun b j => if f j < f b then j else b) z
    f y ≤ f z ∧ ∀ j ∈ l, f y ≤ f j := by
  induction l generalizing z with
  | nil => simp
  | cons i l ih =>
    dsimp only [List.foldl_cons]
    let a := if f i < f z then i else z
    have h : f a ≤ f z ∧ f a ≤ f i := by
      unfold a
      split <;> constructor <;> linarith
    refine ⟨(ih a).1.trans h.1, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact (ih a).1.trans h.2
    · exact (ih a).2 j hj

variable {M : Type*} [MetricSpace M]

lemma bestSite (G : Geometry M) (β : ℝ) (z : M) (j : Fin G.m) :
    dist z (G.site (select G β z)) + β * G.fee (select G β z) ≤
    dist z (G.site j) + β * G.fee j := by
  exact (scan (fun i => dist z (G.site i) + β * G.fee i)
    (List.finRange G.m) ⟨0,G.m_pos⟩).2 j (by simp)

def pair (G : Geometry M) (c : Fin G.m) (z : M) (y : Fin G.m) : Pt :=
  (max (dist z (G.site c) - dist z (G.site y)) 0, max (G.fee y - G.fee c) 0)

def pairs (G : Geometry M) (c : Fin G.m) (z : M) : Finset Pt := by
  classical
  exact univ.image (pair G c z)

lemma maximizer (G : Geometry M) (c : Fin G.m) (z : M) (β : ℝ) (hβ : 0 < β)
    (h : G.fee c < G.fee (select G β z)) :
    L (pair G c z (select G β z)) β⁻¹ = increasingEnvelope (pairs G c z) β⁻¹ := by
  let y := select G β z
  have e := bestSite G β z c
  change dist z (G.site y) + β * G.fee y ≤ _ at e
  change G.fee c < G.fee y at h
  have hd : dist z (G.site y) ≤ dist z (G.site c) := by
    nlinarith [mul_lt_mul_of_pos_left h hβ]
  have eq : β * L (pair G c z y) β⁻¹ =
      dist z (G.site c) - dist z (G.site y) - β * (G.fee y - G.fee c) := by
    simp only [L, pair, max_eq_left (sub_nonneg.mpr hd), max_eq_left (sub_nonneg.mpr h.le)]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  have hn : 0 ≤ L (pair G c z y) β⁻¹ := by
    apply le_of_mul_le_mul_left _ hβ
    rw [mul_zero, eq]
    linarith
  apply le_antisymm (lower (by unfold pairs; exact mem_image_of_mem _ (mem_univ _)) _)
  apply upper hn
  intro v hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  by_cases hj : dist z (G.site j) ≤ dist z (G.site c)
  · apply le_of_mul_le_mul_left _ hβ
    rw [eq]
    simp only [L, pair, max_eq_left (sub_nonneg.mpr hj)]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
    have f := bestSite G β z j
    change dist z (G.site y) + β * G.fee y ≤ _ at f
    linarith [mul_le_mul_of_nonneg_left (le_max_left (G.fee j - G.fee c) 0) hβ.le]
  · refine le_trans ?_ hn
    simp [L, pair, max_eq_right (sub_nonpos.mpr (le_of_not_ge hj))]

def premium (w x : ℝ) := if x = 0 then w else w*x

lemma premium_pos {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) : 0 < premium w x := by
  unfold premium
  split
  · exact hw
  · exact mul_pos hw (lt_of_le_of_ne hx (Ne.symm ‹x ≠ 0›))

lemma premium_cost {w x : ℝ} (hw : 0 < w) : premium w x * x⁻¹ ≤ w := by
  unfold premium
  split
  · subst x; simpa using hw.le
  · rw [mul_assoc, mul_inv_cancel₀ ‹x ≠ 0›, mul_one]

lemma premium_bound {w x s β : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hβ : 0 < β)
    (hs : 0 ≤ s ∧ s ≤ w ∧ (β⁻¹ < x → s = 0)) :
    s * x ≤ if β ≤ x⁻¹ then premium w x else 0 := by
  split
  · by_cases hz : x = 0
    · subst x; simpa [premium] using hw.le
    exact (mul_le_mul_of_nonneg_right hs.2.1 hx).trans_eq (by simp [premium,hz])
  · rename_i h
    rcases hx.eq_or_lt with he|hx
    · rw [← he, mul_zero]
    have hi := (inv_lt_inv₀ hβ (inv_pos.mpr hx)).mpr (lt_of_not_ge h)
    rw [inv_inv] at hi
    rw [hs.2.2 hi, zero_mul]

lemma high (G : Geometry M) (z : M) (c : Fin G.m) :
    ∃ m : ℕ, ∃ W X : Fin m → ℝ, (∀ i, 0 < W i ∧ 0 ≤ X i) ∧
      (∑ i, W i * X i) ≤ dist z (G.site c) ∧
      ∀ β : ℝ, 0 < β → ∀ O : Finset (Fin G.m),
        positivePart (triggeredFee G O β z - G.fee c) ≤
          ∑ i, if β ≤ X i then W i else 0 := by
  have ok (v : Pt) (hv : v ∈ pairs G c z) : 0 ≤ v.1 ∧ 0 ≤ v.2 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact ⟨le_max_right _ _,le_max_right _ _⟩
  obtain ⟨m,w,x,hw,_,hs,ho⟩ := build (pairs G c z) ok
  refine ⟨m,fun i => premium (w i) (x i),fun i => (x i)⁻¹,fun i =>
    ⟨premium_pos (hw i).1 (hw i).2, inv_nonneg.mpr (hw i).2⟩,?_,?_⟩
  · refine le_trans (sum_le_sum (fun i _ => premium_cost (x := x i) (hw i).1)) ?_
    rcases hs with h|⟨v,hv,h⟩
    · rw [h]; exact dist_nonneg
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      rw [h]
      exact max_le (sub_le_self _ dist_nonneg) dist_nonneg
  intro β hβ O
  have hn : 0 ≤ ∑ i, if β ≤ (x i)⁻¹ then premium (w i) (x i) else 0 := by
    apply sum_nonneg
    intro i _
    split
    · exact (premium_pos (hw i).1 (hw i).2).le
    · exact le_rfl
  unfold triggeredFee
  split
  · rcases le_or_gt (G.fee (select G β z)) (G.fee c) with h|h
    · rw [positivePart, max_eq_right (sub_nonpos.mpr h)]; exact hn
    obtain ⟨s,hs,_,he⟩ := ho (pair G c z (select G β z))
      (mem_image_of_mem _ (mem_univ _)) _ (inv_pos.mpr hβ) (maximizer G c z β hβ h)
    exact he.symm.trans_le (sum_le_sum (fun i _ =>
      premium_bound (hw i).1 (hw i).2 hβ (hs i)))
  · rw [positivePart, max_eq_right (sub_nonpos.mpr (G.fee_pos c).le)]
    exact hn

end UpperHull
open UpperHull

theorem solution {M : Type*} [MetricSpace M] (G : Geometry M)
    {n : ℕ} (hn : 0 < n) (u : Fin n → M)
    (Q : Comparator G n) (hQ : IsOptimal G u Q) (c : Fin G.m)
    (hC : (cluster Q c).Nonempty) (p : Fin n) (hp : p ∈ cluster Q c) :
    ∃ m : ℕ, ∃ w x : Fin m → ℝ,
      (∀ i, 0 < w i ∧ 0 ≤ x i) ∧
      (∑ i, w i*x i) ≤ dist (u p) (G.site c) ∧
      ∀ μ δ : ℝ, 0 < μ ∧ μ ≤ 1 → 0 < δ ∧ δ ≤ 1 →
        ∀ π : Arrival n, anchor (cluster Q c) π = some p →
          highOpening G u μ δ c π p ≤
            ∑ i, if penalty n (rank π p) μ δ ≤ x i then w i else 0 := by
  obtain ⟨m,w,x,hw,hc,he⟩ := high G (u p) c
  refine ⟨m,w,x,hw,hc,?_⟩
  intro μ δ hμ hδ π _
  apply he
  have hr : 1 ≤ (rank π p : ℝ) := by
    exact_mod_cast (show 1 ≤ rank π p by unfold rank; omega)
  exact lt_min zero_lt_one (div_pos (div_pos (by linarith [hδ.1]) (by positivity)) hμ.1)

end
