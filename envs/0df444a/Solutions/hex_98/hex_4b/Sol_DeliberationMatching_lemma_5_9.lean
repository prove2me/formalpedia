-- Prove2me | solution 1 for DeliberationMatching.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:17:19.687518+00:00
-- url     : https://prove2.me/submissions/59897131-cfff-448e-b442-8f697151176f

import Mathlib
import Definitions.hex_c6.hex_63.Def_DeliberationMatching_MassMatching

set_option autoImplicit false

open DeliberationMatching

open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]

private abbrev Mat (V : Type) := V → V → ℝ
private abbrev Bid (V : Type) := Mat V × Mat V
private def rows (V : Type) [Fintype V] : Set (Mat V) :=
  {m | (∀ i j, 0 ≤ m i j) ∧ (∀ i, ∑ j, m i j ≤ 1)}
private def bids (V : Type) [Fintype V] : Set (Bid V) := rows V ×ˢ rows V
private def allowed (l r : V → ℝ) (m : Mat V) :=
  (∀ i j, 0 ≤ m i j) ∧ (∀ i, ∑ j, m i j ≤ l i) ∧ (∀ j, ∑ i, m i j ≤ r j)
private def decode (l r : V → ℝ) (p : Bid V) : Mat V :=
  fun i j => min (l i * p.1 i j) (r j * p.2 j i)
private def revenue (l r : V → ℝ) (f : Mat V) (p : Bid V) := ∑ i, ∑ j, decode l r p i j * f i j
private def optimum (l r : V → ℝ) (f : Mat V) := sSup (revenue l r f '' bids V)

private lemma compact_rows (V : Type) [Fintype V] : IsCompact (rows V) := by
  have hc : IsClosed (rows V) := by
    simp only [rows, Set.ofPred_and, Set.ofPred_forall]
    exact IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (by fun_prop))
      (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := (0 : Mat V)) (b := fun _ _ => 1)).of_isClosed_subset hc
  intro p hp
  refine ⟨hp.1,fun i j => ?_⟩
  exact (Finset.single_le_sum (f := p i) (fun j _ => hp.1 i j) (Finset.mem_univ j)).trans (hp.2 i)

private lemma exists_best (l r : V → ℝ) (f : Mat V) :
    ∃ p ∈ bids V, optimum l r f = revenue l r f p ∧ ∀ q ∈ bids V, revenue l r f q ≤ revenue l r f p := by
  have hz : (0 : Mat V) ∈ rows V := by simp [rows]
  have hc : IsCompact (bids V) := (compact_rows V).prod (compact_rows V)
  exact hc.exists_sSup_image_eq_and_ge ⟨(0,0),hz,hz⟩ (by unfold revenue decode; fun_prop)

private lemma opt_cont (l r : ℝ → V → ℝ) (f : ℝ → Mat V)
    (hl : Continuous l) (hr : Continuous r) (hf : Continuous f) :
    Continuous (fun x => optimum (l x) (r x) (f x)) := by
  have hc : IsCompact (bids V) := (compact_rows V).prod (compact_rows V)
  apply hc.continuous_sSup (f := fun x p => revenue (l x) (r x) (f x) p)
  change Continuous fun y : ℝ × Bid V => revenue (l y.1) (r y.1) (f y.1) y.2
  unfold revenue decode
  fun_prop

private lemma decode_valid {l r : V → ℝ} (hl : ∀ i, 0 ≤ l i) (hr : ∀ j, 0 ≤ r j)
    {p : Bid V} (hp : p ∈ bids V) : allowed l r (decode l r p) := by
  refine ⟨fun i j => le_min (mul_nonneg (hl i) (hp.1.1 i j))
    (mul_nonneg (hr j) (hp.2.1 j i)), ?_, ?_⟩
  · intro i
    refine le_trans (Finset.sum_le_sum (fun j _ => min_le_left (l i * p.1 i j) (r j * p.2 j i))) ?_
    rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (hl i) (hp.1.2 i)
  · intro j
    refine le_trans (Finset.sum_le_sum (fun i _ => min_le_right (l i * p.1 i j) (r j * p.2 j i))) ?_
    rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (hr j) (hp.2.2 j)

private lemma normalize_rows {l : V → ℝ} {m : Mat V} (hn : ∀ i j, 0 ≤ m i j)
    (hl : ∀ i, ∑ j, m i j ≤ l i) :
    ∃ p ∈ rows V, ∀ i j, l i * p i j = m i j := by
  have ha (i) : 0 ≤ l i := (Finset.sum_nonneg fun j _ => hn i j).trans (hl i)
  refine ⟨fun i j => m i j / l i, ⟨fun i j => div_nonneg (hn i j) (ha i), ?_⟩, ?_⟩
  · intro i
    rw [← Finset.sum_div]
    rcases (ha i).eq_or_lt with h|h
    · rw [← h, div_zero]; norm_num
    exact (div_le_one h).mpr (hl i)
  · intro i j
    rcases (ha i).eq_or_lt with h|h
    · have hm := (Finset.single_le_sum (f := m i) (fun j _ => hn i j) (Finset.mem_univ j)).trans (hl i)
      rw [← h, zero_mul]; linarith [hn i j]
    exact mul_div_cancel₀ _ h.ne'

private lemma opt_bound {l r : V → ℝ} {m : Mat V} (hm : allowed l r m) (f : Mat V) :
    (∑ i, ∑ j, m i j * f i j) ≤ optimum l r f := by
  obtain ⟨p,hp,he⟩ := normalize_rows hm.1 hm.2.1
  obtain ⟨q,hq,hg⟩ := normalize_rows (m := fun j i => m i j) (fun j i => hm.1 i j) hm.2.2
  obtain ⟨z,_,hz,hh⟩ := exists_best l r f
  rw [hz]
  simpa [revenue, decode, he, hg] using hh (p,q) ⟨hp,hq⟩

private lemma extend {l r : V → ℝ} {M : Mat V} (h : allowed l r M) :
    ∃ N : V → V → ℝ, (∀ u v, M u v ≤ N u v) ∧
      (∀ u, ∑ v, N u v ≤ l u) ∧ (∀ v, ∑ u, N u v ≤ r v) ∧
      ∑ u, ∑ v, N u v = min (∑ i, l i) (∑ j, r j) := by
  let w := ∑ i, ∑ j, M i j
  let a := fun i => l i - ∑ j, M i j
  let b := fun j => r j - ∑ i, M i j
  have ha (i) : 0 ≤ a i := sub_nonneg.mpr (h.2.1 i)
  have hb (j) : 0 ≤ b j := sub_nonneg.mpr (h.2.2 j)
  let x := ∑ i, a i
  let y := ∑ j, b j
  have hx : 0 ≤ x := Finset.sum_nonneg fun i _ => ha i
  have hy : 0 ≤ y := Finset.sum_nonneg fun j _ => hb j
  have ex : x = (∑ i, l i) - w := by unfold x a; rw [Finset.sum_sub_distrib, show (∑ i, ∑ j, M i j) = w from rfl]
  have ey : y = (∑ j, r j) - w := by
    unfold y b; rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun j i => M i j), show (∑ i, ∑ j, M i j) = w from rfl]
  let d := max x y
  have hd : 0 ≤ d := hx.trans (le_max_left _ _)
  have le (a z : ℝ) (ha : 0 ≤ a) (hz : z ≤ d) : a * z / d ≤ a := by
    rcases hd.eq_or_lt with he | he
    · rw [← he, div_zero]; exact ha
    exact (div_le_iff₀ he).mpr (mul_le_mul_of_nonneg_left hz ha)
  refine ⟨fun i j => M i j + a i * b j / d, fun i j => le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (ha i) (hb j)) hd), ?_, ?_, ?_⟩
  · intro i
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hh := le (a i) y (ha i) (le_max_right x y)
    unfold a y at hh; unfold a; linarith
  · intro j
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, mul_comm]
    have hh := le (b j) x (hb j) (le_max_left x y)
    unfold b x at hh; unfold b; linarith
  · have eq : x * y / d = min x y := by
      rcases le_total x y with hxy|hyx
      · rw [min_eq_left hxy, show d = y from max_eq_right hxy]
        rcases hy.eq_or_lt with he | he
        · have : x = 0 := by linarith
          rw [this, zero_mul, zero_div]
        rw [mul_div_cancel_right₀ _ he.ne']
      · rw [min_eq_right hyx, show d = x from max_eq_left hyx, mul_comm]
        rcases hx.eq_or_lt with he | he
        · have : y = 0 := by linarith
          rw [this, zero_mul, zero_div]
        rw [mul_div_cancel_right₀ _ he.ne']
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      ← Finset.sum_mul, show (∑ i, ∑ j, M i j) = w from rfl]
    change w + x * y / d = _
    rw [eq, ex, ey, min_sub_sub_right]
    ring

private lemma realized {ρ S : V → ℝ} {t : TieRule V} {l r : V → ℝ} {f : Mat V}
    (hl : firstMass ρ S t = l) (hr : secondMass ρ S t = r) (hf : favFrac S t = f)
    (hl' : ∀ i, 0 ≤ l i) (hr' : ∀ j, 0 ≤ r j) (hf' : ∀ i j, 0 ≤ f i j) :
    ∃ M, IsOptimalMassMatching ρ S t M ∧ winMass S t M = optimum l r f := by
  have bound (N) (hn : IsMassMatching ρ S t N) : winMass S t N ≤ optimum l r f := by
    unfold IsMassMatching at hn
    rw [hl,hr] at hn
    unfold winMass; rw [hf]
    exact opt_bound ⟨hn.1,hn.2.1,hn.2.2.1⟩ f
  obtain ⟨p,hp,he,_⟩ := exists_best l r f
  have hd := decode_valid hl' hr' hp
  obtain ⟨M,hM,hrow,hcol,htot⟩ := extend hd
  have hm : IsMassMatching ρ S t M := by
    unfold IsMassMatching
    rw [hl,hr]
    exact ⟨fun i j => (hd.1 i j).trans (hM i j),hrow,hcol,htot⟩
  have eq : winMass S t M = optimum l r f := by
    refine le_antisymm (bound _ hm) ?_
    unfold winMass; rw [hf,he]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hM i j) (hf' i j)
  exact ⟨M,⟨hm,fun N hn => (bound N hn).trans_eq eq.symm⟩,eq⟩

private def ramp (ε a c z : ℝ) := c * max 0 (min 1 ((a + ε - z) / ε))

private lemma ramp_bounds {c : ℝ} (hc : 0 ≤ c) (ε a z : ℝ) :
    0 ≤ ramp ε a c z ∧ ramp ε a c z ≤ c :=
  ⟨mul_nonneg hc (le_max_left _ _), mul_le_of_le_one_right hc (max_le zero_le_one (min_le_left _ _))⟩

private lemma ramp_full {ε a z : ℝ} (hε : 0 < ε) (hz : z ≤ a) (c : ℝ) : ramp ε a c z = c := by
  have h : 1 ≤ (a+ε-z)/ε := (le_div_iff₀ hε).mpr (by linarith)
  rw [ramp,min_eq_left h,max_eq_right zero_le_one,mul_one]

private lemma ramp_zero {ε a z : ℝ} (hε : 0 < ε) (hz : a + ε ≤ z) (c : ℝ) : ramp ε a c z = 0 := by
  have h : (a+ε-z)/ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  rw [ramp,max_eq_left ((min_le_right _ _).trans h),mul_zero]

private lemma spacing (s : Finset ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ∀ y ∈ s, x < y → x + ε ≤ y := by
  let d := (s ×ˢ s).filter fun p => p.1 < p.2
  by_cases h : d.Nonempty
  · obtain ⟨p,hp,hm⟩ := d.exists_min_image (fun p => p.2-p.1) h
    refine ⟨p.2-p.1,sub_pos.mpr (Finset.mem_filter.mp hp).2,?_⟩
    intro x hx y hy hxy
    have hh : p.2-p.1 ≤ y-x := hm (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩)
    linarith
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx y hy hxy
    exact (h ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩).elim

private lemma choose_shift {s : Finset ℝ} (h0 : 0 ∈ s) {ε : ℝ}
    (hgap : ∀ x ∈ s, ∀ y ∈ s, x < y → x + ε ≤ y) {z : ℝ} (hz : 0 ≤ z) :
    ∃ x : ℝ, 0 ≤ x ∧ ∀ a ∈ s, (x < a → z < a) ∧ (a < x → a + ε ≤ z) := by
  let t := s.filter fun a => a ≤ z
  have hzero : 0 ∈ t := Finset.mem_filter.mpr ⟨h0,hz⟩
  have ht : t.Nonempty := ⟨0,hzero⟩
  obtain ⟨hm,hle⟩ := Finset.mem_filter.mp (t.max'_mem ht)
  refine ⟨t.max' ht,Finset.le_max' t _ hzero,?_⟩
  intro a ha
  exact ⟨fun h => lt_of_not_ge fun h' => h.not_ge (Finset.le_max' t a
    (Finset.mem_filter.mpr ⟨ha,h'⟩)),fun h => (hgap a ha _ hm h).trans hle⟩

private def levels (S : V → ℝ) := insert 0 (Finset.univ.image S ∪
  Finset.univ.image (fun p : V × V => (S p.1 + S p.2) / 2))
private def leftPath (ρ S : V → ℝ) (t : TieRule V) (ε z : ℝ) (i : V) :=
  ramp ε (S i) (firstMass ρ S t i) z
private def winPath (S : V → ℝ) (t : TieRule V) (ε z : ℝ) (i j : V) :=
  ramp ε ((S i + S j)/2) (favFrac S t i j) z

private lemma original_bounds {ρ S : V → ℝ} (hρ : IsMassDistribution ρ) {t : TieRule V} (ht : t.Valid ρ) :
    (∀ i, 0 ≤ firstMass ρ S t i ∧ firstMass ρ S t i ≤ ρ i) ∧
    (∀ i j, 0 ≤ favFrac S t i j ∧ favFrac S t i j ≤ 1) := by
  constructor
  · intro i
    unfold firstMass; split_ifs <;> simp [hρ.1 i,ht.1 i]
  · intro i j
    unfold favFrac; split_ifs <;> simp [ht.2 i j]

private lemma path_zero {ρ S : V → ℝ} {t : TieRule V} {ε : ℝ} (hε : 0 < ε) :
    leftPath ρ S t ε 0 = firstMass ρ S t ∧ winPath S t ε 0 = favFrac S t := by
  constructor
  · funext i
    by_cases h : 0 ≤ S i
    · exact ramp_full hε h _
    · have he : firstMass ρ S t i = 0 := by simp [firstMass, (lt_of_not_ge h).not_gt, (lt_of_not_ge h).ne]
      simp [leftPath,he,ramp]
  · funext i j
    by_cases h : 0 ≤ S i + S j
    · exact ramp_full hε (show 0 ≤ (S i + S j)/2 by linarith) _
    · have he : favFrac S t i j = 0 := by simp [favFrac,(lt_of_not_ge h).not_gt,(lt_of_not_ge h).ne]
      simp [winPath,he,ramp]

private lemma path_match {ρ S : V → ℝ} (hρ : IsMassDistribution ρ) {t : TieRule V}
    (ht : t.Valid ρ) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ x ∈ levels S, ∀ y ∈ levels S, x < y → x + ε ≤ y)
    {z : ℝ} (hz : 0 ≤ z) :
    ∃ (x : ℝ) (t' : TieRule V), 0 ≤ x ∧ t'.Valid ρ ∧
      firstMass ρ (fun i => S i - x) t' = leftPath ρ S t ε z ∧
      favFrac (fun i => S i - x) t' = winPath S t ε z := by
  obtain ⟨x,hx,hshift⟩ := choose_shift (s := levels S) (Finset.mem_insert_self _ _) hgap hz
  let t' : TieRule V := ⟨leftPath ρ S t ε z,winPath S t ε z⟩
  obtain ⟨hl,hf⟩ := original_bounds (S := S) hρ ht
  refine ⟨x,t',hx,⟨?_,?_⟩,?_,?_⟩
  · intro i
    have hh := ramp_bounds (hl i).1 ε (S i) z
    exact ⟨hh.1,hh.2.trans (hl i).2⟩
  · intro i j
    have hh := ramp_bounds (hf i j).1 ε ((S i + S j)/2) z
    exact ⟨hh.1,hh.2.trans (hf i j).2⟩
  · funext i
    have hi : S i ∈ levels S := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem S (Finset.mem_univ i)))
    change (if 0 < S i - x then ρ i else if S i - x = 0 then t'.τ i else 0) = _
    split_ifs with hp he
    · unfold leftPath
      have h := (hshift _ hi).1 (by linarith)
      rw [ramp_full hε h.le,firstMass,if_pos (by linarith : 0 < S i)]
    · rfl
    · unfold leftPath
      exact (ramp_zero hε ((hshift _ hi).2 (lt_of_not_ge fun h =>
        he (sub_eq_zero.mpr (le_antisymm (by linarith) h)))) _).symm
  · funext i j
    have hi : (S i + S j)/2 ∈ levels S := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))
    change (if 0 < S i - x + (S j - x) then 1 else
      if S i - x + (S j - x) = 0 then t'.θ i j else 0) = _
    split_ifs with hp he
    · unfold winPath
      have h := (hshift _ hi).1 (by linarith)
      rw [ramp_full hε h.le,favFrac,if_pos (by linarith : 0 < S i + S j)]
    · rfl
    · unfold winPath
      exact (ramp_zero hε ((hshift _ hi).2 (lt_of_not_ge fun h =>
        he (le_antisymm (le_of_not_gt hp) (by linarith)))) _).symm

private def gap (w q : ℝ) (l r : V → ℝ) (f : Mat V) :=
  (∑ i, l i) + w * optimum l r f - q * (1 + w * min (∑ i, l i) (∑ j, r j))

private lemma denominator {l r : V → ℝ} (hl : ∀ i, 0 ≤ l i) (hr : ∀ j, 0 ≤ r j)
    {w : ℝ} (hw : 0 ≤ w) : 0 < 1 + w * min (∑ i, l i) (∑ j, r j) := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hw (le_min
    (Finset.sum_nonneg fun i _ => hl i) (Finset.sum_nonneg fun j _ => hr j)))

private lemma initial {ρ S : V → ℝ} (hρ : IsMassDistribution ρ) {t : TieRule V} (ht : t.Valid ρ)
    {w q : ℝ} (hw : 0 ≤ w) {μ : Mat V} (hm : IsMassMatching ρ S t μ) (hq : q ≤ massWeight w ρ S t μ) :
    0 ≤ gap w q (firstMass ρ S t) (secondMass ρ S t) (favFrac S t) := by
  have h := (original_bounds (S := S) hρ ht).1
  have hd := denominator (l := firstMass ρ S t) (r := secondMass ρ S t)
    (fun i => (h i).1) (fun j => sub_nonneg.mpr (h j).2) hw
  unfold massWeight at hq
  rw [le_div_iff₀ hd] at hq
  have hh : winMass S t μ ≤ optimum (firstMass ρ S t) (secondMass ρ S t) (favFrac S t) :=
    opt_bound ⟨hm.1,hm.2.1,hm.2.2.1⟩ _
  exact sub_nonneg.mpr (hq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hw)))

private lemma tight {ρ S : V → ℝ} (hρ : IsMassDistribution ρ) {t : TieRule V} (ht : t.Valid ρ)
    {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q)
    (h : ∃ μ, IsOptimalMassMatching ρ S t μ ∧ q ≤ massWeight w ρ S t μ) :
    ∃ (x : ℝ) (t' : TieRule V), 0 ≤ x ∧ t'.Valid ρ ∧
      ∃ M, IsOptimalMassMatching ρ (fun i => S i - x) t' M ∧
        massWeight w ρ (fun i => S i - x) t' M = q := by
  obtain ⟨ε,hε,hgap⟩ := spacing (levels S)
  let l := leftPath ρ S t ε
  let r := fun z i => ρ i - l z i
  let f := winPath S t ε
  let G := fun z => gap w q (l z) (r z) (f z)
  have cl : Continuous l := by unfold l leftPath ramp; fun_prop
  have cr : Continuous r := by unfold r; fun_prop
  have cf : Continuous f := by unfold f winPath ramp; fun_prop
  have co := opt_cont l r f cl cr cf
  have cg : Continuous G := by unfold G gap; fun_prop
  have h0 : 0 ≤ G 0 := by
    obtain ⟨μ,hμ,hq'⟩ := h
    obtain ⟨hl,hf⟩ := path_zero (ρ := ρ) (S := S) (t := t) hε
    unfold G r l f
    rw [hl,hf]
    exact initial hρ ht hw hμ.1 hq'
  let K := supNormOn Finset.univ S + ε
  have hk : 0 ≤ K := by unfold K supNormOn; positivity
  have hlast : l K = 0 := by
    funext i
    have hi := Finset.le_sup (f := fun j => ‖S j‖₊) (Finset.mem_univ i)
    have hsi : |S i| ≤ supNormOn Finset.univ S := by
      simpa [Real.norm_eq_abs] using (show (‖S i‖₊ : ℝ) ≤ supNormOn Finset.univ S from hi)
    exact ramp_zero hε (show S i + ε ≤ K by unfold K; linarith [le_abs_self (S i)]) _
  have hk' : G K ≤ 0 := by
    have he : optimum (l K) (r K) (f K) = 0 := by
      obtain ⟨p,hp,hp',_⟩ := exists_best (l K) (r K) (f K)
      rw [hp']
      have hnon (i j) : 0 ≤ r K j * p.2 j i := by
        unfold r; rw [hlast]; simpa using mul_nonneg (hρ.1 j) (hp.2.1 j i)
      simp [revenue,decode,hlast,hnon]
    have hr (j : V) : 0 ≤ r K j := by simp [r,hlast,hρ.1 j]
    have hd := denominator (l := l K) (by simp [hlast]) hr hw
    have hh := mul_nonneg hq hd.le
    unfold G gap
    rw [he,hlast]
    rw [hlast] at hh
    simpa using hh
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' hk cg.continuousOn (show (0:ℝ) ∈ Set.Icc (G K) (G 0) from ⟨hk',h0⟩)
  obtain ⟨x,t',hx,ht',hl,hf⟩ := path_match hρ ht hε hgap hz.1
  have hr : secondMass ρ (fun i => S i - x) t' = r z := by funext i; unfold secondMass; rw [hl]
  have hb := original_bounds (S := fun i => S i - x) hρ ht'
  rw [hl,hf] at hb
  have hl' : ∀ i, 0 ≤ l z i := fun i => (hb.1 i).1
  have hr' : ∀ i, 0 ≤ r z i := fun i => sub_nonneg.mpr (hb.1 i).2
  obtain ⟨M,hm,he⟩ := realized hl hr hf hl' hr' (fun i j => (hb.2 i j).1)
  refine ⟨x,t',hx,ht',M,hm,?_⟩
  unfold massWeight
  rw [hl,hr,he,div_eq_iff (denominator hl' hr' hw).ne']
  exact sub_eq_zero.mp hz'

private lemma abs_le_sup {V : Type} {s : Finset V} (f : V → ℝ) {i : V} (hi : i ∈ s) :
    |f i| ≤ supNormOn s f := by
  have h := Finset.le_sup (f := fun j => ‖f j‖₊) hi
  simpa [Real.norm_eq_abs, supNormOn] using (show (‖f i‖₊ : ℝ) ≤ supNormOn s f from h)

private lemma sup_bound {V : Type} {s : Finset V} {f : V → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, |f i| ≤ b) : supNormOn s f ≤ b := by
  change (s.sup fun i => ‖f i‖₊ : NNReal) ≤ (⟨b, hb⟩ : NNReal)
  apply Finset.sup_le
  intro i hi
  change (‖f i‖₊ : ℝ) ≤ b
  simpa [Real.norm_eq_abs] using h i hi

private lemma shifted_norm {s : Finset V} {f g : V → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ i, g i = f i - a) : supNormOn s g ≤ supNormOn s f + a := by
  apply sup_bound (by unfold supNormOn; positivity)
  intro i hi
  have hb := abs_le.mp (abs_le_sup f hi)
  rw [he]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma phi_shift {ρ : V → ℝ} (hρ : IsMassDistribution ρ) (X Y : V → ℝ)
    {x y R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hR : 0 < R) :
    Phi R ρ (fun i => X i - x) (fun i => Y i - y) ≤ Phi R ρ X Y := by
  let A := fun i => X i - x
  let B := fun i => Y i - y
  have ha : supNormOn (massSupport ρ) A ≤ supNormOn (massSupport ρ) X + x := shifted_norm hx (fun _ => rfl)
  have hb : supNormOn (massSupport ρ) B ≤ supNormOn (massSupport ρ) Y + y := shifted_norm hy (fun _ => rfl)
  have hc : supNormOn (massSupport ρ) (A+B) ≤ supNormOn (massSupport ρ) (X+Y) + (x+y) :=
    shifted_norm (add_nonneg hx hy) (by intro i; simp only [Pi.add_apply,A,B]; ring)
  apply Finset.sum_le_sum
  intro i _
  have hz : zmin ρ A B i ≤ zmin ρ X Y i + y := by
    have hh := le_refl (zmin ρ X Y i)
    unfold zmin zminOn at hh ⊢
    rw [max_le_iff,max_le_iff] at hh ⊢
    unfold A B at *
    exact ⟨⟨by linarith [hh.1.1], by linarith [hh.1.2]⟩, by linarith [hh.2]⟩
  apply mul_le_mul_of_nonneg_left _ (hρ.1 i)
  change A i + (R+1) * B i + R * zmin ρ A B i ≤ _
  have := mul_le_mul_of_nonneg_left hz hR.le
  unfold A B at this ⊢
  linarith only [this,hx,hy]

end

theorem solution {V : Type} [Fintype V] (ρ : V → ℝ) (hρ : IsMassDistribution ρ)
    (lam w R : ℝ) (hlam₁ : 1 / 2 ≤ lam) (hlam₂ : lam ≤ 1) (hw : 0 ≤ w) (hR : 0 < R)
    (X Y : V → ℝ) (tX tY : TieRule V) (htX : tX.Valid ρ) (htY : tY.Valid ρ)
    (hAC : ∃ μ, IsOptimalMassMatching ρ X tX μ ∧ 1 - lam ≤ massWeight w ρ X tX μ)
    (hCB : ∃ ν, IsOptimalMassMatching ρ Y tY ν ∧ lam ≤ massWeight w ρ Y tY ν) :
    ∃ (X' Y' : V → ℝ) (tX' tY' : TieRule V), tX'.Valid ρ ∧ tY'.Valid ρ ∧
      (∃ μ, IsOptimalMassMatching ρ X' tX' μ ∧ massWeight w ρ X' tX' μ = 1 - lam) ∧
      (∃ ν, IsOptimalMassMatching ρ Y' tY' ν ∧ massWeight w ρ Y' tY' ν = lam) ∧
      Phi R ρ X' Y' ≤ Phi R ρ X Y := by
  obtain ⟨x,a,hx,ha,hm⟩ := tight hρ htX hw (sub_nonneg.mpr hlam₂) hAC
  obtain ⟨y,b,hy,hb,hn⟩ := tight hρ htY hw (show 0 ≤ lam by linarith) hCB
  exact ⟨fun i => X i - x,fun i => Y i - y,a,b,ha,hb,hm,hn,phi_shift hρ X Y hx hy hR⟩
