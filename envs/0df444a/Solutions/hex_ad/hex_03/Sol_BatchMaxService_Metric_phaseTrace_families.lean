-- Prove2me | solution 1 for BatchMaxService.Metric.phaseTrace_families
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:14:25.677326+00:00
-- url     : https://prove2.me/submissions/68def0e8-3c8f-411b-809d-5f68f8d5c016

import Definitions.hex_6e.hex_fb.Def_BatchMaxService_Metric_PhaseTrace
open BatchMaxService.Metric
namespace MFam
def alt {α : Type} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: alt rest
theorem alt_cons {α : Type} (x : α) (l : List α) : alt (x :: l) = x :: alt l.tail := by
  cases l <;> simp [alt]
theorem mem_of_mem_alt {α : Type} : ∀ (l : List α) (a : α), a ∈ alt l → a ∈ l
  | [], a, h => by simp [alt] at h
  | [b], a, h => by simpa [alt] using h
  | b :: c :: rest, a, h => by
    simp only [alt, List.mem_cons] at h
    rcases h with h | h
    · simp [h]
    · simp [mem_of_mem_alt rest a h]
theorem alt_sum : ∀ (l : List ℝ), (alt l).sum + (alt l.tail).sum = l.sum
  | [] => by simp [alt]
  | x :: t => by
    rw [alt_cons, List.tail_cons, List.sum_cons, List.sum_cons]
    have := alt_sum t
    linarith
theorem alt_map {α β : Type} (g : α → β) : ∀ (l : List α), (alt l).map g = alt (l.map g)
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest => by simp [alt, alt_map g rest]
variable {n : ℕ}
noncomputable def grp (ph : PhaseRecord n) : CertificateGroup :=
  ⟨insert ph.prev (ph.reqs.image some), ph.wait, ph.start + ph.wait⟩
theorem chain_cons [MetricSpace (Fin n)] (I : RequestInput n) (s : Fin n) (p : Option ℕ)
    (c : Bool) (lo : ℝ) (ph : PhaseRecord n) (rest : List (PhaseRecord n)) :
    PhaseChain I s p c lo (ph :: rest) ↔
      (ph.anchor = s ∧ ph.prev = p ∧
      (if c then lo ≤ ph.start else lo < ph.start) ∧
      ph.reqs.Nonempty ∧ ph.reqs ⊆ I.ids ∧ ph.last ∈ ph.reqs ∧
      (∀ q ∈ ph.reqs, ph.start ≤ I.arrival q ∧ I.arrival q ≤ ph.start + ph.wait) ∧
      0 < ph.wait ∧
      ENNReal.ofReal ph.wait ≤ SteinerCost (insert ph.anchor (ph.reqs.image I.location)) ∧
      PhaseChain I (I.location ph.last) (some ph.last) false (ph.start + ph.wait) rest) := by
  rfl
theorem chain_prev [MetricSpace (Fin n)] (I : RequestInput n) :
    ∀ (l : List (PhaseRecord n)) (x : PhaseRecord n) (s : Fin n) (p : Option ℕ) (c : Bool) (lo : ℝ),
      PhaseChain I s p c lo (x :: l) → ∀ ph ∈ l, ∃ y ∈ x :: l, ph.prev = some y.last
  | [], _, _, _, _, _, _, ph, hph => by simp at hph
  | x' :: l', x, s, p, c, lo, h, ph, hph => by
    rw [chain_cons] at h
    have h2 := h.2.2.2.2.2.2.2.2.2
    rcases List.mem_cons.1 hph with rfl | hph
    · rw [chain_cons] at h2
      exact ⟨x, by simp, h2.2.1⟩
    · obtain ⟨y, hy, hy'⟩ := chain_prev I l' x' _ _ _ _ h2 ph hph
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
theorem start_nonneg_aux [MetricSpace (Fin n)] (I : RequestInput n) (s : Fin n) (p : Option ℕ)
    (c : Bool) (lo : ℝ) (ph : PhaseRecord n) (rest : List (PhaseRecord n))
    (h : PhaseChain I s p c lo (ph :: rest)) : lo ≤ ph.start := by
  rw [chain_cons] at h
  have h3 := h.2.2.1
  cases c
  · simp at h3; exact le_of_lt h3
  · simpa using h3
theorem win [MetricSpace (Fin n)] (I : RequestInput n) :
    ∀ (N : ℕ) (phs : List (PhaseRecord n)), phs.length ≤ N →
    ∀ (s : Fin n) (p : Option ℕ) (c : Bool) (lo : ℝ) (f : Bool) (L : ℝ),
      PhaseChain I s p c lo phs → groupArrival I p ≤ lo →
      (if f then L ≤ groupArrival I p else L < groupArrival I p) → L ≤ lo →
      (f = false → c = false) → (∀ r, p = some r → r ∈ I.ids) → groupLocation I p = s →
      WindowConditions I f L ((alt phs).map grp) := by
  intro N
  induction N with
  | zero =>
    intro phs hl
    have : phs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    intros; simp [alt, WindowConditions]
  | succ N ih =>
    intro phs hl s p c lo f L hc hp1 hp2 hL hfc hp4 hp5
    cases phs with
    | nil => simp [alt, WindowConditions]
    | cons x l =>
      have hc' := hc
      rw [chain_cons] at hc'
      obtain ⟨ha, hpr, hst, hne, hsub, hlast, harr, hw, hst', hrest⟩ := hc'
      have hlo : lo ≤ x.start := start_nonneg_aux I s p c lo x l hc
      have hLst : (if f then L ≤ x.start else L < x.start) := by
        cases f
        · have := hfc rfl; subst this; simp at hst ⊢; linarith
        · simp; linarith
      have hLst' : L ≤ x.start := by cases f <;> simp at hLst <;> linarith
      rw [alt_cons, List.map_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show L < x.start + x.wait; linarith
      · exact Finset.insert_nonempty _ _
      · intro q hq
        simp only [grp, Finset.mem_insert, Finset.mem_image] at hq
        rcases hq with rfl | ⟨r, hr, rfl⟩
        · rw [hpr]; cases p with
          | none => trivial
          | some r => exact hp4 r rfl
        · exact hsub hr
      · intro q hq
        simp only [grp, Finset.mem_insert, Finset.mem_image] at hq
        rcases hq with rfl | ⟨r, hr, rfl⟩
        · rw [hpr]
          refine ⟨hp2, ?_⟩
          show groupArrival I p ≤ x.start + x.wait
          linarith
        · obtain ⟨h1, h2⟩ := harr r hr
          refine ⟨?_, h2⟩
          show (if f then L ≤ I.arrival r else L < I.arrival r)
          cases f <;> simp at hLst ⊢ <;> linarith
      · show 0 ≤ x.wait; linarith
      · show x.wait ≤ x.start + x.wait - L; linarith
      · show ENNReal.ofReal x.wait ≤
          SteinerCost ((insert x.prev (x.reqs.image some)).image (groupLocation I))
        rw [Finset.image_insert, Finset.image_image, hpr, hp5, ← ha]
        exact hst'
      · cases l with
        | nil => simp [alt, WindowConditions]
        | cons y l' =>
          simp only [List.tail_cons]
          have hy := hrest
          rw [chain_cons] at hy
          obtain ⟨_, hypr, hyst, _, hysub, hylast, hyarr, hyw, _, hyrest⟩ := hy
          simp at hyst
          have := hyarr y.last hylast
          apply ih l' (by simp at hl; omega) _ _ false _ false _ hyrest
          · show I.arrival y.last ≤ y.start + y.wait; linarith
          · show x.start + x.wait < I.arrival y.last; linarith
          · show x.start + x.wait ≤ y.start + y.wait; linarith
          · intro _; rfl
          · intro r hr; cases hr; exact hysub hylast
          · rfl
theorem disj [MetricSpace (Fin n)] (I : RequestInput n) :
    ∀ (N : ℕ) (phs : List (PhaseRecord n)), phs.length ≤ N →
    ∀ (s : Fin n) (p : Option ℕ) (c : Bool) (lo : ℝ),
      PhaseChain I s p c lo phs → (phs.map PhaseRecord.reqs).Pairwise Disjoint →
      (∀ r, p = some r → ∀ ph ∈ phs, r ∉ ph.reqs) →
      GroupDisjoint ((alt phs).map grp) := by
  intro N
  induction N with
  | zero =>
    intro phs hl
    have : phs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    intros; simp [alt, GroupDisjoint]
  | succ N ih =>
    intro phs hl s p c lo hc hpw hp
    cases phs with
    | nil => simp [alt, GroupDisjoint]
    | cons x l =>
      have hc' := hc
      rw [chain_cons] at hc'
      obtain ⟨ha, hpr, hst, hne, hsub, hlast, harr, hw, hst', hrest⟩ := hc'
      rw [alt_cons, List.map_cons]
      unfold GroupDisjoint
      rw [List.pairwise_cons]
      have hpw' := List.pairwise_cons.1 (by simpa using hpw : List.Pairwise Disjoint
        (x.reqs :: l.map PhaseRecord.reqs))
      refine ⟨?_, ?_⟩
      · intro g hg
        obtain ⟨ph, hph, rfl⟩ := List.mem_map.1 hg
        have hphl : ph ∈ l.tail := mem_of_mem_alt _ _ hph
        have hphl' : ph ∈ l := List.mem_of_mem_tail hphl
        have hxph : Disjoint x.reqs ph.reqs := hpw'.1 _ (List.mem_map.2 ⟨ph, hphl', rfl⟩)
        cases l with
        | nil => simp at hphl
        | cons y l' =>
          obtain ⟨z, hz, hzp⟩ := chain_prev I l' y _ _ _ _ hrest ph hphl
          have hxz : Disjoint x.reqs z.reqs := hpw'.1 _ (List.mem_map.2 ⟨z, hz, rfl⟩)
          have hzc := (List.mem_cons.1 hz)
          have hzlast : z.last ∈ z.reqs := by
            rcases hzc with rfl | hz'
            · rw [chain_cons] at hrest; exact hrest.2.2.2.2.2.1
            · 
              have := chain_prev I l' y _ _ _ _ hrest
              clear this
              have key : ∀ (m : List (PhaseRecord n)) (s' : Fin n) (p' : Option ℕ) (c' : Bool)
                  (lo' : ℝ), PhaseChain I s' p' c' lo' m → ∀ w ∈ m, w.last ∈ w.reqs := by
                intro m
                induction m with
                | nil => intros _ _ _ _ _ w hw; simp at hw
                | cons a m ihm =>
                  intro s' p' c' lo' hm w hwm
                  rw [chain_cons] at hm
                  rcases List.mem_cons.1 hwm with rfl | hwm
                  · exact hm.2.2.2.2.2.1
                  · exact ihm _ _ _ _ hm.2.2.2.2.2.2.2.2.2 w hwm
              exact key _ _ _ _ _ hrest z (List.mem_cons_of_mem _ hz')
          simp only [grp]
          rw [Finset.disjoint_left]
          intro o ho1 ho2
          rw [Finset.mem_insert, Finset.mem_image] at ho1 ho2
          rcases ho1 with rfl | ⟨r, hr, rfl⟩
          · rw [hpr] at ho2
            cases p with
            | none =>
              rcases ho2 with h | ⟨r', _, h⟩
              · rw [hzp] at h; cases h
              · cases h
            | some r0 =>
              have hr0 := hp r0 rfl
              rcases ho2 with h | ⟨r', hr', h⟩
              · rw [hzp] at h; cases h
                exact hr0 z (List.mem_cons_of_mem _ hz) hzlast
              · cases h; exact hr0 ph (List.mem_cons_of_mem _ hphl') hr'
          · rcases ho2 with h | ⟨r', hr', h⟩
            · rw [hzp] at h; cases h
              exact Finset.disjoint_left.1 hxz hr hzlast
            · cases h; exact Finset.disjoint_left.1 hxph hr hr'
      · cases l with
        | nil => simp [alt]
        | cons y l' =>
          simp only [List.tail_cons]
          have hy := hrest
          rw [chain_cons] at hy
          have hpw2 : (l'.map PhaseRecord.reqs).Pairwise Disjoint := by
            have := hpw'.2
            simp only [List.map_cons, List.pairwise_cons] at this
            exact this.2
          have hy2 := List.pairwise_cons.1 (by simpa using hpw'.2 : List.Pairwise Disjoint
            (y.reqs :: l'.map PhaseRecord.reqs))
          apply ih l' (by simp at hl; omega) _ _ _ _ hy.2.2.2.2.2.2.2.2.2 hpw2
          intro r hr ph hph
          cases hr
          exact Finset.disjoint_left.1 (hy2.1 _ (List.mem_map.2 ⟨ph, hph, rfl⟩)) hy.2.2.2.2.2.1
end MFam
open MFam in
theorem solution {n : ℕ} [MetricSpace (Fin n)] (I : RequestInput n)
    (phs : List (PhaseRecord n)) (h : PhaseTrace I phs) :
    ∃ fam : Bool → List CertificateGroup, (∀ b, ValidFamily I (fam b)) ∧
      certificateSum (fam false) + certificateSum (fam true) = (phs.map PhaseRecord.wait).sum := by
  obtain ⟨hc, hpw⟩ := h
  refine ⟨fun b => if b then (alt phs.tail).map grp else (alt phs).map grp, ?_, ?_⟩
  · intro b
    cases b
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨disj I _ phs le_rfl _ _ _ _ hc hpw (by intro r hr; cases hr), ?_⟩
      exact win I _ phs le_rfl _ _ _ _ true 0 hc (by simp [groupArrival]) (by simp [groupArrival])
        le_rfl (by intro h; cases h) (by intro r hr; cases hr) rfl
    · simp only [if_true]
      cases phs with
      | nil => exact ⟨by simp [alt, GroupDisjoint], by simp [alt, WindowConditions]⟩
      | cons x l =>
        simp only [List.tail_cons]
        have hc' := hc
        rw [chain_cons] at hc'
        obtain ⟨_, _, hst, _, hsub, hlast, harr, hw, _, hrest⟩ := hc'
        simp at hst
        have hpw' := List.pairwise_cons.1 (by simpa using hpw : List.Pairwise Disjoint
          (x.reqs :: l.map PhaseRecord.reqs))
        have := harr x.last hlast
        refine ⟨disj I _ l le_rfl _ _ _ _ hrest hpw'.2 ?_, ?_⟩
        · intro r hr ph hph
          cases hr
          exact Finset.disjoint_left.1 (hpw'.1 _ (List.mem_map.2 ⟨ph, hph, rfl⟩)) hlast
        · apply win I _ l le_rfl _ _ _ _ true 0 hrest
          · show I.arrival x.last ≤ x.start + x.wait; linarith
          · show (0:ℝ) ≤ I.arrival x.last; linarith
          · linarith
          · intro h; cases h
          · intro r hr; cases hr; exact hsub hlast
          · rfl
  · simp only [Bool.false_eq_true, if_false, if_true]
    unfold certificateSum
    rw [List.map_map, List.map_map]
    have e1 : (CertificateGroup.value ∘ grp : PhaseRecord n → ℝ) = PhaseRecord.wait := by
      funext ph; rfl
    rw [e1, alt_map, alt_map, List.map_tail]
    exact alt_sum _
