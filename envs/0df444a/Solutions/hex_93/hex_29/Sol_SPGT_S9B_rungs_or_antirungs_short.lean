-- Prove2me | solution 1 for SPGT.S9B.rungs_or_antirungs_short
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:10:09.044064+00:00
-- url     : https://prove2.me/submissions/7cac051a-afe9-4e35-a3c9-9fdf581c0a66

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation
import Theorems.hex_64.hex_5b.Thm_StrongPerfectGraph_DoubleSplit_knot_odd_lengths

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit
theorem S9w_excl {V : Type*} (G : SimpleGraph V) (L : Striation V) (h : IsStriation G L)
    (i : Fin L.m) (j : Fin L.n) : ¬ (L.Par G i j ∧ L.CoPar G i j) := by
  rintro ⟨hp, hc⟩
  obtain ⟨a, ha⟩ := (h.1 i).2.2.2.1
  obtain ⟨x, hx⟩ := (h.2.1 j).2.2.2.1
  exact hc.2.2.2 x hx a (Or.inl ha) (hp.1 a ha x (Or.inl hx)).symm


theorem S9Bk_ipath_rev {V : Type*} (G : SimpleGraph V) (P : List V) (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega

theorem S9Bk_rung_rev {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) : IsRung G B C A p.reverse := by
  obtain ⟨hp, a, b, ha, hb, hA, hB, hC⟩ := h
  refine ⟨S9Bk_ipath_rev G p hp, b, a, by simpa using hb, by simpa using ha, ?_, ?_, ?_⟩
  · intro v hv; exact hB v (List.mem_reverse.1 hv)
  · intro v hv; exact hA v (List.mem_reverse.1 hv)
  · intro v hv h1 h2; exact hC v (List.mem_reverse.1 hv) h2 h1

theorem S9Bk_rung_mem {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) {v : V} (hv : v ∈ p) : v ∈ A ∪ C ∪ B := by
  obtain ⟨_, a, b, _, _, hA, hB, hC⟩ := h
  by_cases hva : v = a
  · exact Or.inl (Or.inl ((hA v hv).2 hva))
  by_cases hvb : v = b
  · exact Or.inr ((hB v hv).2 hvb)
  exact Or.inl (Or.inr (hC v hv hva hvb))

theorem S9Bk_rung_len {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) (hAB : Disjoint A B) : 2 ≤ p.length := by
  obtain ⟨_, a, b, ha, hb, hA, hB, _⟩ := h
  have haA : a ∈ A := (hA a (List.mem_of_mem_head? ha)).2 rfl
  have hbB : b ∈ B := (hB b (List.mem_of_getLast? hb)).2 rfl
  have hab : a ≠ b := fun e => Set.disjoint_left.1 hAB haA (e ▸ hbB)
  match p, ha, hb with
  | [], ha, _ => simp at ha
  | [x], ha, hb => simp at ha hb; exact absurd (ha.symm.trans hb) hab
  | _ :: _ :: _, _, _ => simp

theorem S9Bk_pattern {V : Type*} {G : SimpleGraph V} {A C B X Z Y : Set V} {P Q : List V}
    (hP : IsRung G A C B P) (hQ : IsRung Gᶜ X Z Y Q) (hpar : IsParallel G A C B X Z Y) :
    KnotPattern G P Q := by
  intro a b x y ha hb hx hy
  obtain ⟨_, a', b', ha', hb', hA, hB, hC⟩ := hP
  obtain ⟨_, x', y', hx', hy', hX, hY, hZ⟩ := hQ
  rw [ha] at ha'; rw [hb] at hb'; rw [hx] at hx'; rw [hy] at hy'
  cases ha'; cases hb'; cases hx'; cases hy'
  obtain ⟨h1, h2, h3, h4⟩ := hpar
  have aA : a ∈ A := (hA a (List.mem_of_mem_head? ha)).2 rfl
  have bB : b ∈ B := (hB b (List.mem_of_getLast? hb)).2 rfl
  have xX : x ∈ X := (hX x (List.mem_of_mem_head? hx)).2 rfl
  have yY : y ∈ Y := (hY y (List.mem_of_getLast? hy)).2 rfl
  refine ⟨fun u hu => ⟨⟨fun hux => ?_, ?_⟩, ⟨fun huy => ?_, ?_⟩⟩,
    fun w hw => ⟨⟨fun hn => ?_, ?_⟩, ⟨fun hn => ?_, ?_⟩⟩⟩
  · by_contra hne
    have : u ∈ B ∪ C := by
      by_cases hub : u = b
      · exact Or.inl ((hB u hu).2 hub)
      · exact Or.inr (hC u hu hne hub)
    exact h3 x xX u this hux.symm
  · rintro rfl; exact h1 u aA x (Or.inl xX)
  · by_contra hne
    have : u ∈ A ∪ C := by
      by_cases hua : u = a
      · exact Or.inl ((hA u hu).2 hua)
      · exact Or.inr (hC u hu hua hne)
    exact h4 y yY u this huy.symm
  · rintro rfl; exact h2 u bB y (Or.inl yY)
  · by_contra hne
    apply hn
    by_cases hwx : w = x
    · exact h1 a aA w (Or.inl ((hX w hw).2 hwx))
    · exact h1 a aA w (Or.inr (hZ w hw hwx hne))
  · rintro rfl; exact fun h => h4 w yY a (Or.inl aA) h.symm
  · by_contra hne
    apply hn
    by_cases hwy : w = y
    · exact h2 b bB w (Or.inl ((hY w hw).2 hwy))
    · exact h2 b bB w (Or.inr (hZ w hw hne hwy))
  · rintro rfl; exact fun h => h3 w xX b (Or.inl bB) h.symm

/-- a knot from parallel strip/antistrip data -/
theorem S9Bk_knot {V : Type*} {G : SimpleGraph V}
    {A1 C1 B1 A2 C2 B2 X1 Z1 Y1 X2 Z2 Y2 S1 S2 T1 T2 : Set V} {P1 P2 Q1 Q2 : List V}
    (r1 : IsRung G A1 C1 B1 P1) (r2 : IsRung G A2 C2 B2 P2)
    (q1 : IsRung Gᶜ X1 Z1 Y1 Q1) (q2 : IsRung Gᶜ X2 Z2 Y2 Q2)
    (d1 : Disjoint A1 B1) (d2 : Disjoint A2 B2) (d3 : Disjoint X1 Y1) (d4 : Disjoint X2 Y2)
    (m1 : ∀ v ∈ P1, v ∈ S1) (m2 : ∀ v ∈ P2, v ∈ S2) (m3 : ∀ v ∈ Q1, v ∈ T1)
    (m4 : ∀ v ∈ Q2, v ∈ T2)
    (e12 : Disjoint S1 S2) (e13 : Disjoint S1 T1) (e14 : Disjoint S1 T2) (e23 : Disjoint S2 T1)
    (e24 : Disjoint S2 T2) (e34 : Disjoint T1 T2)
    (ac : IsAnticompleteTo G S1 S2) (cc : IsCompleteTo G T1 T2)
    (p11 : IsParallel G A1 C1 B1 X1 Z1 Y1) (p12 : IsParallel G A1 C1 B1 X2 Z2 Y2)
    (p21 : IsParallel G A2 C2 B2 X1 Z1 Y1) (p22 : IsParallel G A2 C2 B2 Y2 Z2 X2) :
    IsKnot G P1 P2 Q1 Q2 := by
  refine ⟨r1.1, r2.1, q1.1, q2.1, ?_, ?_, ?_, S9Bk_rung_len r1 d1, S9Bk_rung_len r2 d2,
    S9Bk_rung_len q1 d3, S9Bk_rung_len q2 d4, ?_, ?_, S9Bk_pattern r1 q1 p11,
    S9Bk_pattern r1 q2 p12, S9Bk_pattern r2 q1 p21, S9Bk_pattern r2 (S9Bk_rung_rev q2) p22⟩
  · intro v hv
    refine ⟨fun h => Set.disjoint_left.1 e12 (m1 v hv) (m2 v h),
      fun h => Set.disjoint_left.1 e13 (m1 v hv) (m3 v h),
      fun h => Set.disjoint_left.1 e14 (m1 v hv) (m4 v h)⟩
  · intro v hv
    exact ⟨fun h => Set.disjoint_left.1 e23 (m2 v hv) (m3 v h),
      fun h => Set.disjoint_left.1 e24 (m2 v hv) (m4 v h)⟩
  · intro v hv h; exact Set.disjoint_left.1 e34 (m3 v hv) (m4 v h)
  · intro u hu v hv; exact ac u (m1 u hu) v (m2 v hv)
  · intro u hu v hv; exact cc u (m3 u hu) v (m4 v hv)

theorem S9Bk_twist_symm {V : Type*} {G : SimpleGraph V} {L : Striation V} {i i' : Fin L.m}
    {j j' : Fin L.n} (h : L.IsTwist G i i' j j') : L.IsTwist G i' i j j' := by
  simp only [Striation.IsTwist, Striation.Agree, Striation.Disagree] at h ⊢; tauto

/-- core: an agreeing antistrip `t` and a disagreeing antistrip `t'` for strips `s, s'`. -/
theorem S9Bk_core {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (L : Striation V) (hL : IsStriation G L) (s s' : Fin L.m) (t t' : Fin L.n)
    (hss : s ≠ s') (htt : t ≠ t') (hag : L.Agree G s s' t) (hdis : L.Disagree G s s' t')
    (P P' Q Q' : List V) (hP : IsRung G (L.A s) (L.C s) (L.B s) P)
    (hP' : IsRung G (L.A s') (L.C s') (L.B s') P')
    (hQ : IsRung Gᶜ (L.X t) (L.Z t) (L.Y t) Q) (hQ' : IsRung Gᶜ (L.X t') (L.Z t') (L.Y t') Q') :
    (P.length - 1 = 1 ∧ P'.length - 1 = 1) ∨ (Q.length - 1 = 1 ∧ Q'.length - 1 = 1) := by
  obtain ⟨hS, hT, hdS, hdT, hdST, -, -, -, -, hantiS, hcompT, -, -, -⟩ := hL
  have mP := fun v hv => S9Bk_rung_mem hP (v := v) hv
  have mP' := fun v hv => S9Bk_rung_mem hP' (v := v) hv
  have mQ := fun v hv => S9Bk_rung_mem hQ (v := v) hv
  have mQ' := fun v hv => S9Bk_rung_mem hQ' (v := v) hv
  have mQr : ∀ v ∈ Q.reverse, v ∈ L.antistripVerts t := fun v hv => mQ v (List.mem_reverse.1 hv)
  have dTr : Disjoint (L.Y t) (L.X t) := (hT t).1.symm
  have e12 := hdS s s' hss
  have e21 := hdS s' s hss.symm
  have e34 := hdT t t' htt
  have ac := hantiS s s' hss
  have ac' := hantiS s' s hss.symm
  have cc := hcompT t t' htt
  have dA := (hS s).1
  have dA' := (hS s').1
  have dX := (hT t).1
  have dX' := (hT t').1
  have hQr := S9Bk_rung_rev hQ
  simp only [Striation.Agree, Striation.Disagree, Striation.Par, Striation.CoPar] at hag hdis
  rcases hag with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hdis with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · have K := S9Bk_knot hP hP' hQ hQ' dA dA' dX dX' mP mP' mQ mQ' e12 (hdST s t) (hdST s t')
      (hdST s' t) (hdST s' t') e34 ac cc a1 b1 a2 b2
    have := (knot_odd_lengths G hG _ _ _ _ K).2; tauto
  · have K := S9Bk_knot hP' hP hQ hQ' dA' dA dX dX' mP' mP mQ mQ' e21 (hdST s' t) (hdST s' t')
      (hdST s t) (hdST s t') e34 ac' cc a2 b2 a1 b1
    have := (knot_odd_lengths G hG _ _ _ _ K).2; tauto
  · have K := S9Bk_knot hP hP' hQr hQ' dA dA' dTr dX' mP mP' mQr mQ' e12 (hdST s t) (hdST s t')
      (hdST s' t) (hdST s' t') e34 ac cc a1 b1 a2 b2
    have := (knot_odd_lengths G hG _ _ _ _ K).2; simp only [List.length_reverse] at this; tauto
  · have K := S9Bk_knot hP' hP hQr hQ' dA' dA dTr dX' mP' mP mQr mQ' e21 (hdST s' t) (hdST s' t')
      (hdST s t) (hdST s t') e34 ac' cc a2 b2 a1 b1
    have := (knot_odd_lengths G hG _ _ _ _ K).2; simp only [List.length_reverse] at this; tauto

theorem S9Bk_rung_exists {V : Type*} {G : SimpleGraph V} {A C B : Set V}
    (h : IsStrip G A C B) : ∃ p, IsRung G A C B p := by
  obtain ⟨a, ha⟩ := h.2.2.2.1
  obtain ⟨p, hp, -⟩ := h.2.2.2.2.2 a (Or.inl (Or.inl ha))
  exact ⟨p, hp⟩

theorem S9Bk_main {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (L : Striation V) (hL : IsStriation G L) :
    (∀ (i : Fin L.m) (p : List V), IsRung G (L.A i) (L.C i) (L.B i) p → p.length = 2) ∨
    (∀ (j : Fin L.n) (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → q.length = 2) := by
  by_contra hcon
  simp only [not_or, not_forall] at hcon
  obtain ⟨⟨i, P, hP, hPl⟩, ⟨j, Q, hQ, hQl⟩⟩ := hcon
  have hP2 := S9Bk_rung_len hP (hL.1 i).1
  have hQ2 := S9Bk_rung_len hQ (hL.2.1 j).1
  have hm : 2 ≤ L.m := hL.2.2.2.2.2.2.2.1
  obtain ⟨i', hii'⟩ : ∃ i' : Fin L.m, i ≠ i' := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
  obtain ⟨j1, j2, hj12, htw⟩ : ∃ j1 j2 : Fin L.n, j1 ≠ j2 ∧ L.IsTwist G i i' j1 j2 := by
    rcases lt_or_gt_of_ne hii' with h | h
    · exact hL.2.2.2.2.2.2.2.2.2.2.2.2.1 i i' h
    · obtain ⟨j1, j2, h1, h2⟩ := hL.2.2.2.2.2.2.2.2.2.2.2.2.1 i' i h
      exact ⟨j1, j2, h1, S9Bk_twist_symm h2⟩
  have hex := S9w_excl G L hL
  have hpar := hL.2.2.2.2.2.2.2.2.2.2.2.1
  have tot : ∀ k, L.Agree G i i' k ∨ L.Disagree G i i' k := by
    intro k
    unfold Striation.Agree Striation.Disagree
    rcases hpar i k with h1 | h1 <;> rcases hpar i' k with h2 | h2 <;> tauto
  have nboth : ∀ k, ¬ (L.Agree G i i' k ∧ L.Disagree G i i' k) := by
    intro k
    unfold Striation.Agree Striation.Disagree
    have := hex i k; have := hex i' k; tauto
  -- find j' with Agree/Disagree pattern relative to j
  obtain ⟨P', hP'⟩ := S9Bk_rung_exists (hL.1 i')
  have hlen : ∀ (t t' : Fin L.n) (Q Q' : List V), IsRung Gᶜ (L.X t) (L.Z t) (L.Y t) Q →
      IsRung Gᶜ (L.X t') (L.Z t') (L.Y t') Q' → L.Agree G i i' t → L.Disagree G i i' t' →
      (P.length - 1 = 1 ∧ P'.length - 1 = 1) ∨ (Q.length - 1 = 1 ∧ Q'.length - 1 = 1) := by
    intro t t' Q Q' hQ hQ' ha hd
    have htt : t ≠ t' := fun e => nboth t ⟨ha, e ▸ hd⟩
    exact S9Bk_core G hG L hL i i' t t' hii' htt ha hd P P' Q Q' hP hP' hQ hQ'
  have fin : ∀ j' : Fin L.n, (L.Agree G i i' j ∧ L.Disagree G i i' j') ∨
      (L.Disagree G i i' j ∧ L.Agree G i i' j') → False := by
    intro j' h
    obtain ⟨Q', hQ'⟩ := S9Bk_rung_exists (hL.2.1 j')
    rcases h with ⟨ha, hd⟩ | ⟨hd, ha⟩
    · rcases hlen j j' Q Q' hQ hQ' ha hd with h | h <;> omega
    · rcases hlen j' j Q' Q hQ' hQ ha hd with h | h <;> omega
  unfold Striation.IsTwist at htw
  rcases tot j with ha | hd
  · rcases htw with ⟨a1, d2⟩ | ⟨d1, a2⟩
    · exact fin j2 (Or.inl ⟨ha, d2⟩)
    · exact fin j1 (Or.inl ⟨ha, d1⟩)
  · rcases htw with ⟨a1, d2⟩ | ⟨d1, a2⟩
    · exact fin j1 (Or.inr ⟨hd, a1⟩)
    · exact fin j2 (Or.inr ⟨hd, a2⟩)

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (L : Striation V) (hL : IsStriation G L) :
    (∀ (i : Fin L.m) (p : List V), IsRung G (L.A i) (L.C i) (L.B i) p → p.length = 2) ∨
    (∀ (j : Fin L.n) (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → q.length = 2) :=
  S9Bk_main G hG L hL
