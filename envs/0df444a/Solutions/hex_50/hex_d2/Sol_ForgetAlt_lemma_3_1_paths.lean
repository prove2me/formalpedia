-- Prove2me | solution 1 for ForgetAlt.lemma_3_1_paths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:30:46.548225+00:00
-- url     : https://prove2.me/submissions/15f5ea89-8b0e-4137-94c3-fee380e2fe0c

import Mathlib
import Definitions.hex_ed.hex_91.Def_ForgetAlt_Postdom

namespace ForgetAlt.PDCore

open ForgetAlt

variable {W : Type} (adj : W → W → Prop)

theorem chain_nodup (hac : ∀ a, ¬ Relation.TransGen adj a a) {l : List W}
    (hl : l.IsChain adj) : l.Nodup := by
  have h1 : l.IsChain (Relation.TransGen adj) := hl.imp (fun a b h => Relation.TransGen.single h)
  have h2 : l.Pairwise (Relation.TransGen adj) := List.isChain_iff_pairwise.mp h1
  exact h2.imp (fun {a b} (h : Relation.TransGen adj a b) (hab : a = b) => hac a (by subst hab; exact h))

theorem pts_of_chain (hac : ∀ a, ¬ Relation.TransGen adj a a) {x : W} {l : List W}
    (hl : l.IsChain adj) (hne : l ≠ []) (hh : l.head? = some x)
    (hs : ∃ s, l.getLast? = some s ∧ IsSink adj s) : IsPathToSink adj x l :=
  ⟨⟨hne, chain_nodup adj hac hl, hl⟩, hh, hs⟩

theorem head_mem {x : W} {l : List W} (h : IsPathToSink adj x l) : x ∈ l := by
  obtain ⟨_, hh, _⟩ := h
  exact List.mem_of_mem_head? hh

/-- the suffix of a path to a sink starting at a member is a path to a sink -/
theorem suffix_pts (hac : ∀ a, ¬ Relation.TransGen adj a a) {x b : W} {l : List W}
    (h : IsPathToSink adj x l) (hb : b ∈ l) :
    ∃ s t, l = s ++ b :: t ∧ IsPathToSink adj b (b :: t) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
  refine ⟨s, t, rfl, ?_⟩
  obtain ⟨⟨_, _, hc⟩, _, s', hs', hsink⟩ := h
  refine pts_of_chain adj hac hc.right_of_append (by simp) rfl ⟨s', ?_, hsink⟩
  rw [List.getLast?_append] at hs'
  simpa using hs'

theorem sink_pts {s : W} (hs : IsSink adj s) : IsPathToSink adj s [s] :=
  ⟨⟨by simp, by simp, List.isChain_singleton _⟩, rfl, s, rfl, hs⟩

theorem cons_pts (hac : ∀ a, ¬ Relation.TransGen adj a a) {x y : W} {l : List W}
    (hxy : adj x y) (h : IsPathToSink adj y l) : IsPathToSink adj x (x :: l) := by
  obtain ⟨⟨hne, _, hc⟩, hh, s, hs, hsink⟩ := h
  refine pts_of_chain adj hac (hc.cons (by intro z hz; rw [hh] at hz; cases hz; exact hxy))
    (by simp) rfl ⟨s, ?_, hsink⟩
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.getLast?_cons_cons]; exact hs

theorem trans_of_mem_chain {x : W} {l : List W} (hl : (x :: l).IsChain adj) {a : W} (ha : a ∈ l) :
    Relation.TransGen adj x a := by
  induction l generalizing x with
  | nil => simp at ha
  | cons b t ih =>
    rw [List.isChain_cons_cons] at hl
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Relation.TransGen.single hl.1
    · exact Relation.TransGen.head hl.1 (ih hl.2 ha)

theorem rtrans_of_pts {x a : W} {l : List W} (h : IsPathToSink adj x l) (ha : a ∈ l) :
    Relation.ReflTransGen adj x a := by
  obtain ⟨⟨hne, _, hc⟩, hh, _⟩ := h
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
  rcases List.mem_cons.mp ha with rfl | ha
  · exact Relation.ReflTransGen.refl
  · exact (trans_of_mem_chain adj hc ha).to_reflTransGen

/-- number of vertices reachable from `a` -/
noncomputable def reachN (a : W) : ℕ := Set.ncard {b | Relation.TransGen adj a b}

theorem reachN_lt [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) {a b : W}
    (h : Relation.TransGen adj a b) : reachN adj b < reachN adj a := by
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  refine ⟨fun c hc => Relation.TransGen.trans h hc, fun hsub => ?_⟩
  exact hac b (hsub h)

theorem exists_pts [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) (x : W) :
    ∃ l, IsPathToSink adj x l := by
  induction hk : reachN adj x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases hs : IsSink adj x
    · exact ⟨_, sink_pts adj hs⟩
    · simp only [IsSink, not_forall, not_not] at hs
      obtain ⟨y, hy⟩ := hs
      obtain ⟨l, hl⟩ := ih _ (hk ▸ reachN_lt adj hac (Relation.TransGen.single hy)) y rfl
      exact ⟨_, cons_pts adj hac hy hl⟩

theorem postdom_self {x : W} : Postdominates adj x x := fun _ h => head_mem adj h

theorem postdom_trans (hac : ∀ a, ¬ Relation.TransGen adj a a) {b r x : W}
    (hbr : Postdominates adj b r) (hrx : Postdominates adj r x) : Postdominates adj b x := by
  intro l hl
  obtain ⟨s, t, rfl, ht⟩ := suffix_pts adj hac hl (hrx l hl)
  exact List.mem_append_right _ (hbr _ ht)

theorem postdom_total [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) {b c x : W}
    (hb : Postdominates adj b x) (hc : Postdominates adj c x) :
    Postdominates adj b c ∨ Postdominates adj c b := by
  by_contra hcon
  simp only [not_or, Postdominates, not_forall] at hcon
  obtain ⟨⟨Q, hQ, hbQ⟩, ⟨R, hR, hcR⟩⟩ := hcon
  obtain ⟨L, hL⟩ := exists_pts adj hac x
  obtain ⟨s, t, hst, -⟩ := suffix_pts adj hac hL (hb L hL)
  have hnd : L.Nodup := hL.1.2.1
  have hcL := hc L hL
  rw [hst] at hcL hnd
  rcases List.mem_append.mp hcL with hcs | hct
  · -- c occurs before b
    obtain ⟨s1, s2, rfl⟩ := List.append_of_mem hcs
    have hbs1 : b ∉ s1 := by
      intro h
      have := List.nodup_append.mp hnd
      simp only [List.append_assoc, List.cons_append] at hnd
      rw [List.nodup_append] at hnd
      exact hnd.2.2 b h b (by simp)
        rfl
    -- path s1 ++ Q avoids b
    have hQne : Q ≠ [] := hQ.1.1
    obtain ⟨⟨_, _, hQc⟩, hQh, sQ, hsQ, hsink⟩ := hQ
    obtain ⟨q0, Q', rfl⟩ := List.exists_cons_of_ne_nil hQne
    simp only [List.head?_cons, Option.some.injEq] at hQh; subst hQh
    have hLc := hL.1.2.2
    rw [hst] at hLc
    simp only [List.append_assoc, List.cons_append] at hLc
    have hc1 : (s1 ++ q0 :: s2 ++ b :: t).IsChain adj := by simpa using hLc
    have hpre : (s1 ++ [q0]).IsChain adj := by
      have : s1 ++ q0 :: (s2 ++ b :: t) = (s1 ++ [q0]) ++ (s2 ++ b :: t) := by simp
      rw [List.append_assoc] at hc1
      exact (this ▸ hc1).left_of_append
    have hnew : (s1 ++ q0 :: Q').IsChain adj := by
      have : s1 ++ q0 :: Q' = (s1 ++ [q0]) ++ Q' := by simp
      rw [this]
      rcases Q' with _ | ⟨q1, Q''⟩
      · simpa using hpre
      · exact List.isChain_append.mpr ⟨hpre, hQc.tail, by
          intro a ha b' hb'
          simp at ha hb'; subst ha; subst hb'
          exact (List.isChain_cons_cons.mp hQc).1⟩
    have hpath : IsPathToSink adj x (s1 ++ q0 :: Q') := by
      refine pts_of_chain adj hac hnew (by simp) ?_ ⟨sQ, ?_, hsink⟩
      · have hLh := hL.2.1
        rw [hst] at hLh
        rcases s1 with _ | ⟨a, s1'⟩
        · simpa using hLh
        · simpa using hLh
      · rw [List.getLast?_append]; simp [hsQ]
    have := hb _ hpath
    rcases List.mem_append.mp this with h | h
    · exact hbs1 h
    · exact hbQ h
  · -- c occurs after b (or equal)
    rcases List.mem_cons.mp hct with rfl | hct
    · exact hbQ (head_mem adj hQ)
    · have hcs : c ∉ s := by
        intro h
        rw [List.nodup_append] at hnd
        exact hnd.2.2 c h c (List.mem_cons_of_mem _ hct) rfl
      have hRne : R ≠ [] := hR.1.1
      obtain ⟨⟨_, _, hRc⟩, hRh, sR, hsR, hsink⟩ := hR
      obtain ⟨r0, R', rfl⟩ := List.exists_cons_of_ne_nil hRne
      simp only [List.head?_cons, Option.some.injEq] at hRh; subst hRh
      have hLc := hL.1.2.2
      rw [hst] at hLc
      have hpre : (s ++ [r0]).IsChain adj := by
        have : s ++ r0 :: t = (s ++ [r0]) ++ t := by simp
        exact (this ▸ hLc).left_of_append
      have hnew : (s ++ r0 :: R').IsChain adj := by
        have : s ++ r0 :: R' = (s ++ [r0]) ++ R' := by simp
        rw [this]
        rcases R' with _ | ⟨q1, R''⟩
        · simpa using hpre
        · exact List.isChain_append.mpr ⟨hpre, hRc.tail, by
            intro a ha b' hb'
            simp at ha hb'; subst ha; subst hb'
            exact (List.isChain_cons_cons.mp hRc).1⟩
      have hpath : IsPathToSink adj x (s ++ r0 :: R') := by
        refine pts_of_chain adj hac hnew (by simp) ?_ ⟨sR, ?_, hsink⟩
        · have hLh := hL.2.1
          rw [hst] at hLh
          rcases s with _ | ⟨a, s'⟩
          · simpa using hLh
          · simpa using hLh
        · rw [List.getLast?_append]; simp [hsR]
      have := hc _ hpath
      rcases List.mem_append.mp this with h | h
      · exact hcs h
      · exact hcR h

theorem exists_last [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) (x : W) :
    ∃ r, IsLastPostdom adj x r := by
  classical
  have hne : ∃ k, ∃ r, Postdominates adj r x ∧ reachN adj r = k := ⟨_, x, postdom_self adj, rfl⟩
  obtain ⟨r, hr, hk⟩ := Nat.find_spec hne
  refine ⟨r, hr, fun b hb => ?_⟩
  by_contra hbr
  have hbx := postdom_trans adj hac hb hr
  obtain ⟨L, hL⟩ := exists_pts adj hac r
  have hbL := hb L hL
  have hrb : Relation.TransGen adj r b := by
    obtain ⟨⟨hne', _, hc⟩, hh, _⟩ := hL
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne'
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    rcases List.mem_cons.mp hbL with rfl | hbt
    · exact absurd rfl hbr
    · exact trans_of_mem_chain adj hc hbt
  have := reachN_lt adj hac hrb
  have := Nat.find_min hne (hk ▸ this)
  exact this ⟨b, hbx, rfl⟩

theorem last_unique [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) {x r r' : W}
    (h : IsLastPostdom adj x r) (h' : IsLastPostdom adj x r') : r = r' := by
  rcases postdom_total adj hac h.1 h'.1 with hh | hh
  · exact (h'.2 r hh)
  · exact (h.2 r' hh).symm

theorem cl_spec' [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) (x : W) :
    IsLastPostdom adj x (cl adj x) := by
  have h := exists_last adj hac x
  unfold cl
  rw [dif_pos h]
  exact h.choose_spec

theorem cl_eq [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) {x r : W}
    (h : IsLastPostdom adj x r) : cl adj x = r :=
  last_unique adj hac (cl_spec' adj hac x) h

theorem cl_cl' [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) (x : W) :
    cl adj (cl adj x) = cl adj x := by
  have h := cl_spec' adj hac x
  exact cl_eq adj hac ⟨postdom_self adj, h.2⟩

theorem cl_sink [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) {s : W}
    (hs : IsSink adj s) : cl adj s = s := by
  refine cl_eq adj hac ⟨postdom_self adj, fun b hb => ?_⟩
  have := hb _ (sink_pts adj hs)
  simpa using this

theorem cl_succ' [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) {x y : W} (hxy : adj x y)
    (hx : cl adj x ≠ x) : cl adj y = cl adj x := by
  have h := cl_spec' adj hac x
  refine cl_eq adj hac ⟨fun Q hQ => ?_, h.2⟩
  have := h.1 _ (cons_pts adj hac hxy hQ)
  rcases List.mem_cons.mp this with h1 | h1
  · exact absurd h1 hx
  · exact h1

theorem root_split' [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) {x : W}
    (hx : cl adj x = x) (hns : ¬ IsSink adj x) :
    ∃ y y', adj x y ∧ adj x y' ∧ cl adj y ≠ cl adj y' := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  simp only [IsSink, not_forall, not_not] at hns
  obtain ⟨y0, hy0⟩ := hns
  have hpd : Postdominates adj (cl adj y0) x := by
    intro L hL
    obtain ⟨⟨hne, _, hc⟩, hh, s, hs, hsink⟩ := hL
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    rcases t with _ | ⟨y, t'⟩
    · simp at hs; subst hs; exact absurd hy0 (hsink _)
    · rw [List.isChain_cons_cons] at hc
      have hy := hc.1
      have hPy : IsPathToSink adj y (y :: t') :=
        pts_of_chain adj hac hc.2 (by simp) rfl ⟨s, by rw [List.getLast?_cons_cons] at hs; exact hs, hsink⟩
      have := (cl_spec' adj hac y).1 _ hPy
      rw [hcon y y0 hy hy0] at this
      exact List.mem_cons_of_mem _ this
  have hlast := cl_spec' adj hac x
  rw [hx] at hlast
  have heq : cl adj y0 = x := hlast.2 _ (hpd)
  -- x postdominates y0, so y0 reaches x: cycle
  obtain ⟨L, hL⟩ := exists_pts adj hac y0
  have hxL := (cl_spec' adj hac y0).1 L hL
  rw [heq] at hxL
  have := rtrans_of_pts adj hL hxL
  exact hac x (Relation.TransGen.head' hy0 this)

end ForgetAlt.PDCore


namespace ForgetAlt.PDCore

open ForgetAlt

variable {W : Type} (adj : W → W → Prop)

/-- class-disjoint paths -/
def CD (P Q : List W) : Prop := ∀ a ∈ P, ∀ b ∈ Q, cl adj a ≠ cl adj b

theorem CD.symm {P Q : List W} (h : CD adj P Q) : CD adj Q P :=
  fun a ha b hb e => h b hb a ha e.symm

def Ext (y z : W) : Prop :=
  ∃ w, adj y w ∧ cl adj w ≠ cl adj z ∧
    (cl adj y = cl adj w ∨ (cl adj y = y ∧ ¬ Relation.ReflTransGen adj z y))

theorem ext_step [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) {y z w : W}
    (hyw : adj y w) (hc : cl adj y = cl adj w ∨ (cl adj y = y ∧ ¬ Relation.ReflTransGen adj z y))
    {P Q : List W} (hP : IsPathToSink adj w P) (hQ : IsPathToSink adj z Q) (hPQ : CD adj P Q) :
    IsPathToSink adj y (y :: P) ∧ CD adj (y :: P) Q := by
  refine ⟨cons_pts adj hac hyw hP, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp ha with rfl | ha
  · rcases hc with hc | ⟨hc, hnr⟩
    · rw [hc]; exact hPQ _ (head_mem adj hP) b hb
    · intro e
      obtain ⟨s, t, rfl, ht⟩ := suffix_pts adj hac hQ hb
      have hm := (cl_spec' adj hac b).1 _ ht
      rw [← e, hc] at hm
      exact hnr (rtrans_of_pts adj hQ (List.mem_append_right _ hm))
  · exact hPQ a ha b hb

theorem trichotomy [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) {y z : W}
    (h : cl adj y ≠ cl adj z) : Ext adj y z ∨ Ext adj z y ∨ (IsSink adj y ∧ IsSink adj z) := by
  have hyz : y ≠ z := fun e => h (e ▸ rfl)
  by_cases hy : cl adj y = y
  · by_cases hz : cl adj z = z
    · by_cases A : ¬ Relation.ReflTransGen adj z y ∧ ¬ IsSink adj y
      · left
        obtain ⟨w1, w2, h1, h2, h12⟩ := root_split' adj hac hy A.2
        by_cases hw : cl adj w1 = cl adj z
        · exact ⟨w2, h2, fun e => h12 (hw.trans e.symm), Or.inr ⟨hy, A.1⟩⟩
        · exact ⟨w1, h1, hw, Or.inr ⟨hy, A.1⟩⟩
      by_cases B : ¬ Relation.ReflTransGen adj y z ∧ ¬ IsSink adj z
      · right; left
        obtain ⟨w1, w2, h1, h2, h12⟩ := root_split' adj hac hz B.2
        by_cases hw : cl adj w1 = cl adj y
        · exact ⟨w2, h2, fun e => h12 (hw.trans e.symm), Or.inr ⟨hz, B.1⟩⟩
        · exact ⟨w1, h1, hw, Or.inr ⟨hz, B.1⟩⟩
      right; right
      simp only [not_and, not_not] at A B
      have tz : Relation.ReflTransGen adj z y → Relation.TransGen adj z y := fun r =>
        (Relation.reflTransGen_iff_eq_or_transGen.mp r).resolve_left hyz
      have ty : Relation.ReflTransGen adj y z → Relation.TransGen adj y z := fun r =>
        (Relation.reflTransGen_iff_eq_or_transGen.mp r).resolve_left (Ne.symm hyz)
      have sinkNo : ∀ {a b}, IsSink adj a → ¬ Relation.TransGen adj a b := by
        intro a b ha hab
        obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp hab
        exact ha c hc
      by_cases sy : IsSink adj y
      · by_cases sz : IsSink adj z
        · exact ⟨sy, sz⟩
        · have r : Relation.ReflTransGen adj y z := by
            by_contra hr; exact sz (B hr)
          exact absurd (ty r) (sinkNo sy)
      · have r : Relation.ReflTransGen adj z y := by
          by_contra hr; exact sy (A hr)
        have hzy := tz r
        have sz : ¬ IsSink adj z := fun s => sinkNo s hzy
        have r2 : Relation.ReflTransGen adj y z := by
          by_contra hr; exact sz (B hr)
        exact absurd (Relation.TransGen.trans hzy (ty r2)) (hac z)
    · right; left
      have hns : ¬ IsSink adj z := fun s => hz (cl_sink adj hac s)
      simp only [IsSink, not_forall, not_not] at hns
      obtain ⟨w, hw⟩ := hns
      refine ⟨w, hw, ?_, Or.inl (cl_succ' adj hac hw hz).symm⟩
      rw [cl_succ' adj hac hw hz]; exact Ne.symm h
  · left
    have hns : ¬ IsSink adj y := fun s => hy (cl_sink adj hac s)
    simp only [IsSink, not_forall, not_not] at hns
    obtain ⟨w, hw⟩ := hns
    refine ⟨w, hw, ?_, Or.inl (cl_succ' adj hac hw hy).symm⟩
    rw [cl_succ' adj hac hw hy]; exact h

theorem cd_paths [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) :
    ∀ k (y z : W), reachN adj y + reachN adj z = k → cl adj y ≠ cl adj z →
      ∃ P Q, IsPathToSink adj y P ∧ IsPathToSink adj z Q ∧ CD adj P Q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro y z hk h
    rcases trichotomy adj hac h with ⟨w, hw, hwz, hc⟩ | ⟨w, hw, hwy, hc⟩ | ⟨sy, sz⟩
    · have hlt := reachN_lt adj hac (Relation.TransGen.single hw)
      obtain ⟨P, Q, hP, hQ, hPQ⟩ := ih _ (by omega) w z rfl hwz
      obtain ⟨h1, h2⟩ := ext_step adj hac hw hc hP hQ hPQ
      exact ⟨_, Q, h1, hQ, h2⟩
    · have hlt := reachN_lt adj hac (Relation.TransGen.single hw)
      obtain ⟨Q, P, hQ, hP, hQP⟩ := ih _ (by omega) w y rfl hwy
      obtain ⟨h1, h2⟩ := ext_step adj hac hw hc hQ hP hQP
      exact ⟨P, _, hP, h1, h2.symm⟩
    · refine ⟨[y], [z], sink_pts adj sy, sink_pts adj sz, ?_⟩
      intro a ha b hb
      simp at ha hb; subst ha; subst hb; exact h

theorem paths_iff [Finite W] (hac : ∀ a, ¬ Relation.TransGen adj a a) (y z : W) :
    cl adj y ≠ cl adj z ↔
      ∃ P Q : List W, IsPathToSink adj y P ∧ IsPathToSink adj z Q ∧ List.Disjoint P Q := by
  constructor
  · intro h
    obtain ⟨P, Q, hP, hQ, hPQ⟩ := cd_paths adj hac _ y z rfl h
    refine ⟨P, Q, hP, hQ, fun a ha hb => hPQ a ha a hb rfl⟩
  · rintro ⟨P, Q, hP, hQ, hd⟩ e
    have h1 := (cl_spec' adj hac y).1 P hP
    have h2 := (cl_spec' adj hac z).1 Q hQ
    rw [e] at h1
    exact hd h1 h2

end ForgetAlt.PDCore

theorem solution (W : Type) [Finite W] (adj : W → W → Prop)
    (hac : ∀ a, ¬ Relation.TransGen adj a a) (y z : W) (hyz : y ≠ z) :
    ForgetAlt.cl adj y ≠ ForgetAlt.cl adj z ↔
      ∃ P Q : List W, ForgetAlt.IsPathToSink adj y P ∧ ForgetAlt.IsPathToSink adj z Q ∧ List.Disjoint P Q :=
  ForgetAlt.PDCore.paths_iff adj hac y z
