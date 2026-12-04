-- Prove2me | solution 1 for stoppedBivariatePositiveHeightCountsAdmitRawMeasurableTestV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:45:08.563655+00:00
-- url     : https://prove2.me/submissions/b83e5e0a-344d-46ca-ad83-99e650f12daa

import Mathlib
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Classical

/-- Count the mass at each jump through its first certificate in a countable
enumeration: different rational levels crossing the same jump do not duplicate it. -/
private theorem positiveJumpMassReindexesByFirstCountableCertificateV1
    {T : Type} (m : T → ENNReal) (r : ℕ → T) (cert : ℕ → Prop)
    (hs : ∀ n, cert n → m (r n) ≠ 0)
    (hc : ∀ t, m t ≠ 0 → ∃ n, cert n ∧ r n = t) :
    (∑' t : T, m t) =
      ∑' n : ℕ, (if cert n ∧ (∀ j < n, cert j → r j ≠ r n) then m (r n) else 0) := by
  classical
  let A : Set T := {t | m t ≠ 0}
  let N : Set ℕ := {n | cert n ∧ ∀ j < n, cert j → r j ≠ r n}
  let f (n : N) : A := ⟨r n.1,hs _ n.2.1⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hR : r i.1 = r j.1 := congrArg Subtype.val hij
    apply Subtype.ext
    apply le_antisymm
    · apply le_of_not_gt
      intro hlt
      exact i.2.2 j.1 hlt j.2.1 hR.symm
    · apply le_of_not_gt
      intro hlt
      exact j.2.2 i.1 hlt i.2.1 hR
  have hsurj : Function.Surjective f := by
    intro t
    have h := hc t.1 t.2
    let n := Nat.find h
    obtain ⟨hcn,hrn⟩ := Nat.find_spec h
    have hnN : n ∈ N := by
      refine ⟨hcn,?_⟩
      intro j hj hcj he
      exact (not_le_of_gt hj) (Nat.find_min' h (show cert j ∧ r j = t.1 from
        ⟨hcj,he.trans hrn⟩))
    exact ⟨⟨n,hnN⟩,Subtype.ext hrn⟩
  let e : N ≃ A := Equiv.ofBijective f ⟨hinj,hsurj⟩
  have hInd : A.indicator m = m := by
    funext t
    by_cases ht : t ∈ A
    · exact indicator_of_mem ht _
    · exact (indicator_of_notMem ht _).trans (not_ne_iff.mp ht).symm
  calc
    _ = ∑' t : T, A.indicator m t := by rw [hInd]
    _ = ∑' t : A, m t.1 := by rw [tsum_subtype]
    _ = ∑' n : N, m ((f n).1) := (e.tsum_eq (fun t : A => m t.1)).symm
    _ = ∑' n : ℕ, N.indicator (fun n => m (r n)) n := tsum_subtype N (fun n => m (r n))
    _ = _ := by
      apply tsum_congr
      intro n
      by_cases hn : n ∈ N
      · have h : cert n ∧ ∀ j < n, cert j → r j ≠ r n := hn
        rw [indicator_of_mem hn,if_pos h]
      · have h : ¬ (cert n ∧ ∀ j < n, cert j → r j ≠ r n) := hn
        rw [indicator_of_notMem hn,if_neg h]

/-- On a monotone path, a dense grid computes both one-sided envelopes.
This allows evaluation of a jump mark at a variable time by countably many
coordinate projections instead of a nonmeasurable raw-path decoder. -/
private theorem monotoneWithTopDenseTimeEnvelopesV1
    (d : ℕ → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ n, a < d n ∧ d n < b)
    (g : NNReal → WithTop NNReal) (hg : Monotone g) (s : NNReal) :
    ((⨆ n : ℕ, if d n < s then g (d n) else ⊥) =
      (⨆ r : NNReal, if r < s then g r else ⊥)) ∧
    ((⨅ n : ℕ, if s < d n then g (d n) else ⊤) =
      (⨅ r : NNReal, if s < r then g r else ⊤)) := by
  constructor
  · apply le_antisymm
    · exact iSup_le fun n => le_iSup
        (fun r : NNReal => if r < s then g r else ⊥) (d n)
    · apply iSup_le
      intro r
      by_cases h : r < s
      · obtain ⟨n,hr,hs⟩ := hd r s h
        rw [if_pos h]
        exact (hg hr.le).trans (le_iSup_of_le n (by rw [if_pos hs]))
      · rw [if_neg h]
        exact bot_le
  · apply le_antisymm
    · apply le_iInf
      intro r
      by_cases h : s < r
      · obtain ⟨n,hs,hr⟩ := hd s r h
        rw [if_pos h]
        exact (iInf_le_of_le n (by rw [if_pos hs])).trans (hg hr.le)
      · rw [if_neg h]
        exact le_top
    · exact le_iInf fun n => iInf_le
        (fun r : NNReal => if s < r then g r else ⊤) (d n)

/-- If a dense-grid strict entrance sees a nonzero finite jump straddling
a level, the computed entrance is exactly the jump time. -/
private theorem monotoneStrictEntranceDenseCertificateV1
    (d : ℕ → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ n, a < d n ∧ d n < b)
    (g : NNReal → WithTop NNReal) (hg : Monotone g)
    (s q : NNReal)
    (hl : (⨆ r : NNReal, if r < s then g r else ⊥) < (q : WithTop NNReal))
    (hr : (q : WithTop NNReal) < g s) :
    (⨅ n : ℕ, if (q : WithTop NNReal) < g (d n) then (d n : WithTop NNReal) else ⊤) =
      (s : WithTop NNReal) := by
  apply le_antisymm
  · by_contra! h
    by_cases H : (⨅ n : ℕ, if (q : WithTop NNReal) < g (d n) then (d n : WithTop NNReal) else ⊤) = ⊤
    · obtain ⟨n,hs,hs1⟩ := hd s (s+1) (by simp)
      have hi := iInf_le (fun n : ℕ =>
        if (q : WithTop NNReal) < g (d n) then (d n : WithTop NNReal) else ⊤) n
      rw [if_pos (hr.trans_le (hg hs.le)),H] at hi
      exact (not_le_of_gt (WithTop.coe_lt_top (d n))) hi
    · obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp H
      rw [← hb, WithTop.coe_lt_coe] at h
      obtain ⟨n,hs,ht⟩ := hd s b h
      have hi := iInf_le (fun n : ℕ =>
        if (q : WithTop NNReal) < g (d n) then (d n : WithTop NNReal) else ⊤) n
      rw [if_pos (hr.trans_le (hg hs.le)),← hb, WithTop.coe_le_coe] at hi
      exact (not_le_of_gt ht) hi
  · apply le_iInf
    intro n
    by_cases h : (q : WithTop NNReal) < g (d n)
    · rw [if_pos h,WithTop.coe_le_coe]
      by_contra! hn
      have hi := le_iSup (fun r : NNReal => if r < s then g r else ⊥) (d n)
      rw [if_pos hn] at hi
      exact (not_lt_of_ge hi) (hl.trans h)
    · rw [if_neg h]
      exact le_top

/-- Countable raw-path jump diagnostics, obtained entirely from fixed grid
samples. Cemetery follows the finite values in the order. -/
private theorem countableMonotoneStoppedPathHeightJumpTestMeasurableV1
    (d q : ℕ → NNReal) (h : NNReal)
    (At Ah : Set NNReal) (hAt : MeasurableSet At) (hAh : MeasurableSet Ah) :
    ∃ test : (NNReal → WithTop NNReal × WithTop NNReal) → ENNReal,
      Measurable test ∧
      ∀ path,
        let t (n : ℕ) := ⨅ j : ℕ, if (q n : WithTop NNReal) < (path (d j)).2
          then (d j : WithTop NNReal) else ⊤
        let Tl (n : ℕ) := ⨆ j : ℕ, if (d j : WithTop NNReal) < t n then (path (d j)).1 else ⊥
        let Hl (n : ℕ) := ⨆ j : ℕ, if (d j : WithTop NNReal) < t n then (path (d j)).2 else ⊥
        let Tr (n : ℕ) := ⨅ j : ℕ, if t n < (d j : WithTop NNReal) then (path (d j)).1 else ⊤
        let Hr (n : ℕ) := ⨅ j : ℕ, if t n < (d j : WithTop NNReal) then (path (d j)).2 else ⊤
        let good (n : ℕ) : Prop := (0 : WithTop NNReal) < t n ∧ t n ≤ (h : WithTop NNReal) ∧
          Tl n ≠ ⊤ ∧ Tr n ≠ ⊤ ∧ Hl n < (q n : WithTop NNReal) ∧
          (q n : WithTop NNReal) < Hr n ∧ Hr n ≠ ⊤ ∧
          (Tr n).untopD 0 - (Tl n).untopD 0 ∈ At ∧
          (Hr n).untopD 0 - (Hl n).untopD 0 ∈ Ah
        test path = ∑' n : ℕ, @ite ENNReal (good n ∧ (∀ j < n, good j → t j ≠ t n))
          (Classical.propDecidable _) 1 0 := by
  let Path := NNReal → WithTop NNReal × WithTop NNReal
  let t (n : ℕ) (p : Path) := ⨅ j : ℕ, if (q n : WithTop NNReal) < (p (d j)).2
    then (d j : WithTop NNReal) else ⊤
  let Tl (n : ℕ) (p : Path) := ⨆ j : ℕ, if (d j : WithTop NNReal) < t n p then (p (d j)).1 else ⊥
  let Hl (n : ℕ) (p : Path) := ⨆ j : ℕ, if (d j : WithTop NNReal) < t n p then (p (d j)).2 else ⊥
  let Tr (n : ℕ) (p : Path) := ⨅ j : ℕ, if t n p < (d j : WithTop NNReal) then (p (d j)).1 else ⊤
  let Hr (n : ℕ) (p : Path) := ⨅ j : ℕ, if t n p < (d j : WithTop NNReal) then (p (d j)).2 else ⊤
  let G (n : ℕ) : Set Path := {p |
    (0 : WithTop NNReal) < t n p ∧ t n p ≤ (h : WithTop NNReal) ∧
      Tl n p ≠ ⊤ ∧ Tr n p ≠ ⊤ ∧ Hl n p < (q n : WithTop NNReal) ∧
      (q n : WithTop NNReal) < Hr n p ∧ Hr n p ≠ ⊤ ∧
      (Tr n p).untopD 0 - (Tl n p).untopD 0 ∈ At ∧
      (Hr n p).untopD 0 - (Hl n p).untopD 0 ∈ Ah}
  have hRaw (j : ℕ) : Measurable (fun p : Path => p (d j)) := measurable_pi_apply _
  have ht (n : ℕ) : Measurable (t n) := by
    apply Measurable.iInf
    intro j
    exact measurable_const.ite (measurableSet_lt measurable_const (hRaw j).snd) measurable_const
  have hTl (n : ℕ) : Measurable (Tl n) := by
    apply Measurable.iSup
    intro j
    exact (hRaw j).fst.ite (measurableSet_lt measurable_const (ht n)) measurable_const
  have hHl (n : ℕ) : Measurable (Hl n) := by
    apply Measurable.iSup
    intro j
    exact (hRaw j).snd.ite (measurableSet_lt measurable_const (ht n)) measurable_const
  have hTr (n : ℕ) : Measurable (Tr n) := by
    apply Measurable.iInf
    intro j
    exact (hRaw j).fst.ite (measurableSet_lt (ht n) measurable_const) measurable_const
  have hHr (n : ℕ) : Measurable (Hr n) := by
    apply Measurable.iInf
    intro j
    exact (hRaw j).snd.ite (measurableSet_lt (ht n) measurable_const) measurable_const
  have htop (f : Path → WithTop NNReal) (hf : Measurable f) : MeasurableSet {p | f p ≠ ⊤} :=
    (hf (measurableSet_singleton ⊤)).compl
  have hM (n : ℕ) : MeasurableSet (G n) := by
    have hm (f : Path → WithTop NNReal) (hf : Measurable f) :
        Measurable fun p => (f p).untopD 0 := (WithTop.measurable_untopD 0).comp hf
    exact (measurableSet_lt measurable_const (ht n)).inter
      ((measurableSet_le (ht n) measurable_const).inter
      ((htop _ (hTl n)).inter ((htop _ (hTr n)).inter
      ((measurableSet_lt (hHl n) measurable_const).inter
      ((measurableSet_lt measurable_const (hHr n)).inter ((htop _ (hHr n)).inter
      (((hm _ (hTr n)).sub (hm _ (hTl n)) hAt).inter
       ((hm _ (hHr n)).sub (hm _ (hHl n)) hAh))))))))
  let C (n : ℕ) : Set Path := G n ∩ ⋂ j : ℕ, if j < n then
    (G j ∩ {p | t j p = t n p})ᶜ else univ
  have hC (n : ℕ) : MeasurableSet (C n) := by
    apply (hM n).inter (MeasurableSet.iInter _)
    intro j
    by_cases h : j<n
    · rw [if_pos h]
      exact ((hM j).inter (measurableSet_eq_fun (ht j) (ht n))).compl
    · rw [if_neg h]
      exact MeasurableSet.univ
  refine ⟨fun p => ∑' n : ℕ, (C n).indicator (fun _ => (1:ENNReal)) p,
    Measurable.ennreal_tsum (fun n => measurable_const.indicator (hC n)),?_⟩
  intro p
  dsimp only
  apply tsum_congr
  intro n
  have he : p ∈ C n ↔ p ∈ G n ∧ ∀ j < n, p ∈ G j → t j p ≠ t n p := by
    simp only [C,mem_inter_iff,mem_iInter,mem_compl_iff,mem_setOf_eq]
    constructor
    · rintro ⟨hp,hp'⟩
      refine ⟨hp,fun j h g r => ?_⟩
      have he := hp' j
      rw [if_pos h] at he
      exact he ⟨g,r⟩
    · rintro ⟨hp,hp'⟩
      refine ⟨hp,fun j => ?_⟩
      by_cases hj : j<n
      · rw [if_pos hj]
        exact fun h => hp' j hj h.1 h.2
      · simp [hj]
  by_cases hp : p ∈ C n
  · rw [indicator_of_mem hp]
    exact (if_pos (he.mp hp)).symm
  · rw [indicator_of_notMem hp]
    exact (if_neg (mt he.mpr hp)).symm

/-- The actual positive-height jump count on monotone right-continuous
stopped paths is the restriction of a measurable function on raw paths. -/
theorem solution
    (d q : ℕ → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ n, a < d n ∧ d n < b)
    (hq : ∀ a b : NNReal, a < b → ∃ n, a < q n ∧ q n < b)
    (h : NNReal) (At Ah : Set NNReal) (hAt : MeasurableSet At) (hAh : MeasurableSet Ah)
    (hpos : ∀ z ∈ Ah, 0 < z) :
    ∃ test : (NNReal → WithTop NNReal × WithTop NNReal) → ENNReal, Measurable test ∧
      ∀ (p : NNReal → WithTop NNReal × WithTop NNReal),
        Monotone (fun s => (p s).1) → Monotone (fun s => (p s).2) →
        (∀ s, (p s).1 = ⨅ r : NNReal, if s < r then (p r).1 else ⊤) →
        (∀ s, (p s).2 = ⨅ r : NNReal, if s < r then (p r).2 else ⊤) →
        let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
        let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
        test p = tsum (fun s : NNReal =>
          if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧ xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
            (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
            (p s).2.untopD 0 - (yl s).untopD 0 ∈ Ah then (1:ENNReal) else 0) := by
  classical
  obtain ⟨T,hTm,hT⟩ := countableMonotoneStoppedPathHeightJumpTestMeasurableV1 d q h At Ah hAt hAh
  refine ⟨T,hTm,?_⟩
  intro p hx hy hxr hyr
  let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
  let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
  let C (s : NNReal) : Prop :=
    0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧ xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
      (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
      (p s).2.untopD 0 - (yl s).untopD 0 ∈ Ah
  let m (s : NNReal) : ENNReal := if C s then 1 else 0
  let t (n : ℕ) := ⨅ j : ℕ, if (q n : WithTop NNReal) < (p (d j)).2
    then (d j : WithTop NNReal) else ⊤
  let r (n : ℕ) := (t n).untopD 0
  let Tl (n : ℕ) := ⨆ j : ℕ, if (d j : WithTop NNReal) < t n then (p (d j)).1 else ⊥
  let Hl (n : ℕ) := ⨆ j : ℕ, if (d j : WithTop NNReal) < t n then (p (d j)).2 else ⊥
  let Tr (n : ℕ) := ⨅ j : ℕ, if t n < (d j : WithTop NNReal) then (p (d j)).1 else ⊤
  let Hr (n : ℕ) := ⨅ j : ℕ, if t n < (d j : WithTop NNReal) then (p (d j)).2 else ⊤
  let good (n : ℕ) : Prop :=
    (0 : WithTop NNReal) < t n ∧ t n ≤ (h : WithTop NNReal) ∧
      Tl n ≠ ⊤ ∧ Tr n ≠ ⊤ ∧ Hl n < (q n : WithTop NNReal) ∧
      (q n : WithTop NNReal) < Hr n ∧ Hr n ≠ ⊤ ∧
      (Tr n).untopD 0 - (Tl n).untopD 0 ∈ At ∧
      (Hr n).untopD 0 - (Hl n).untopD 0 ∈ Ah
  have hEval (n : ℕ) (s : NNReal) (hs : t n = (s : WithTop NNReal)) :
      Tl n = xl s ∧ Hl n = yl s ∧ Tr n = (p s).1 ∧ Hr n = (p s).2 := by
    have hx' := monotoneWithTopDenseTimeEnvelopesV1 d hd (fun s => (p s).1) hx s
    have hy' := monotoneWithTopDenseTimeEnvelopesV1 d hd (fun s => (p s).2) hy s
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [Tl,hs,WithTop.coe_lt_coe,xl] using hx'.1
    · simpa only [Hl,hs,WithTop.coe_lt_coe,yl] using hy'.1
    · simpa only [Tr,hs,WithTop.coe_lt_coe,← hxr s] using hx'.2
    · simpa only [Hr,hs,WithTop.coe_lt_coe,← hyr s] using hy'.2
  have hR (n : ℕ) (hn : good n) : t n = (r n : WithTop NNReal) := by
    have hn' : t n ≠ ⊤ := ne_of_lt (hn.2.1.trans_lt (WithTop.coe_lt_top _))
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hn'
    change t n = (((t n).untopD (0 : NNReal) : NNReal) : WithTop NNReal)
    rw [← hs] <;> rfl
  have hC (n : ℕ) (hn : good n) : C (r n) := by
    obtain ⟨h1,h2,h3,h4⟩ := hEval n (r n) (hR n hn)
    have hRn := hR n hn
    obtain ⟨h_s,h_h,htl,htr,hhl,hhr,hhrT,hmAt,hmAh⟩ := hn
    rw [hRn] at h_s h_h
    have hp : 0 < r n := WithTop.coe_lt_coe.mp h_s
    have hh : r n ≤ h := WithTop.coe_le_coe.mp h_h
    simp only [h1,h2,h3,h4] at htl htr hhl hhr hhrT hmAt hmAh
    exact ⟨hp,hh,htr,hhrT,htl,ne_of_lt (hhl.trans (WithTop.coe_lt_top _)),hmAt,hmAh⟩
  have hCover (s : NNReal) (hs : C s) : ∃ n, good n ∧ r n = s := by
    obtain ⟨hs0,hsh,hxT,hyT,hxlT,hylT,hmAt,hmAh⟩ := hs
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hylT
    obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp hyT
    have hab : a < b := by
      have hh := hpos _ hmAh
      rw [← ha,← hb] at hh
      exact tsub_pos_iff_lt.mp hh
    obtain ⟨n,hqa,hqb⟩ := hq a b hab
    have hl : yl s < (q n : WithTop NNReal) := by rw [← ha,WithTop.coe_lt_coe]; exact hqa
    have hr : (q n : WithTop NNReal) < (p s).2 := by rw [← hb,WithTop.coe_lt_coe]; exact hqb
    have ht : t n = (s : WithTop NNReal) :=
      monotoneStrictEntranceDenseCertificateV1 d hd (fun s => (p s).2) hy s (q n) hl hr
    obtain ⟨h1,h2,h3,h4⟩ := hEval n s ht
    refine ⟨n,?_,?_⟩
    swap
    · change (t n).untopD 0 = s
      rw [ht]
      rfl
    exact ⟨by rw [ht]; exact WithTop.coe_lt_coe.mpr hs0,by rw [ht]; exact WithTop.coe_le_coe.mpr hsh,
      by simpa only [h1] using hxlT,by simpa only [h3] using hxT,
      by simpa only [h2] using hl,by simpa only [h4] using hr,by simpa only [h4] using hyT,
      by simpa only [h1,h3] using hmAt,by simpa only [h2,h4] using hmAh⟩
  have hRe := positiveJumpMassReindexesByFirstCountableCertificateV1 m r good
    (fun n hn => by simp [m,hC n hn])
    (fun s hs => hCover s (by simpa [m] using hs))
  change T p = tsum m
  rw [hRe]
  have h0 : T p = ∑' n : ℕ, @ite ENNReal (good n ∧ (∀ j < n, good j → t j ≠ t n))
      (Classical.propDecidable _) 1 0 := hT p
  rw [h0]
  apply tsum_congr
  intro n
  have he : (good n ∧ ∀ j < n, good j → t j ≠ t n) ↔
      (good n ∧ ∀ j < n, good j → r j ≠ r n) := by
    constructor <;> rintro ⟨hn,hAll⟩ <;> refine ⟨hn,fun j hj hg => ?_⟩
    · intro e
      apply hAll j hj hg
      rw [hR j hg,hR n hn,e]
    · intro e
      apply hAll j hj hg
      exact congrArg (fun z : WithTop NNReal => z.untopD 0) e
  by_cases hn : good n ∧ ∀ j < n, good j → r j ≠ r n
  · rw [if_pos (he.mpr hn),if_pos hn]
    simp [m,hC n hn.1]
  · rw [if_neg (mt he.mp hn),if_neg hn]
