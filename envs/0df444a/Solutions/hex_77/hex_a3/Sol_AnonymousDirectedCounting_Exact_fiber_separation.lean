-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.fiber_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:34:14.239767+00:00
-- url     : https://prove2.me/submissions/46f25f0f-13c8-4a20-aa2b-a17748f88878

import Mathlib
import Definitions.hex_ce.hex_19.Def_AnonymousDirectedCounting_Exact_HistoryTree
set_option autoImplicit false
namespace AnonymousDirectedCounting.Exact
namespace L56
open scoped Classical
theorem vistaLevel_self (t : ℕ) (s : History t) : vistaLevel t s t = {s} := by
  cases t with
  | zero => simp [vistaLevel]
  | succ t => simp [vistaLevel]
theorem vistaLevel_step (t : ℕ) (v : History (t + 1)) (r : ℕ) (hr : r ≠ t + 1) :
    vistaLevel (t + 1) v r = vistaLevel t (parent v) r ∪
      (redTails v).toFinset.biUnion (fun u => vistaLevel t u r) := by
  rw [vistaLevel, dif_neg hr]
theorem vistaLevel_of_lt : ∀ (t : ℕ) (s : History t) (r : ℕ), t < r → vistaLevel t s r = ∅
  | 0, s, r, h => by
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    simp [vistaLevel]
  | t + 1, v, r, h => by
    rw [vistaLevel_step _ _ _ (by omega), vistaLevel_of_lt t (parent v) r (by omega)]
    simp only [Finset.empty_union]
    ext a
    simp only [Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
    intro u _ ha
    rw [vistaLevel_of_lt t u r (by omega)] at ha
    simp at ha
theorem vistaLevel_closed : ∀ (t : ℕ) (s : History t) (r : ℕ) (w : History (r + 1)),
    w ∈ vistaLevel t s (r + 1) →
      parent w ∈ vistaLevel t s r ∧ ∀ u ∈ redTails w, u ∈ vistaLevel t s r
  | 0, s, r, w, hw => by simp [vistaLevel] at hw
  | t + 1, v, r, w, hw => by
    by_cases hrt : r = t
    · subst hrt
      have hw' : w = v := by
        rw [vistaLevel, dif_pos rfl] at hw
        simpa using hw
      subst hw'
      rw [vistaLevel_step _ _ _ (by omega)]
      refine ⟨Finset.mem_union_left _ (by rw [vistaLevel_self]; simp), ?_⟩
      intro u hu
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, by simpa using hu, ?_⟩)
      rw [vistaLevel_self]; simp
    · by_cases hrt' : t < r
      · rw [vistaLevel_of_lt _ _ _ (by omega)] at hw; simp at hw
      rw [vistaLevel_step _ _ _ (by omega)] at hw
      rw [vistaLevel_step _ _ _ (by omega)]
      rcases Finset.mem_union.1 hw with h | h
      · obtain ⟨h1, h2⟩ := vistaLevel_closed t (parent v) r w h
        exact ⟨Finset.mem_union_left _ h1, fun u hu => Finset.mem_union_left _ (h2 u hu)⟩
      · obtain ⟨u', hu', h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨h1, h2⟩ := vistaLevel_closed t u' r w h
        exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u', hu', h1⟩),
          fun u hu => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u', hu', h2 u hu⟩)⟩
variable {n : ℕ} (G : NetworkModel n)
theorem parent_history (r : ℕ) (y : Fin n) : parent (history G (r + 1) y) = history G r y := rfl
theorem redTails_history (r : ℕ) (y : Fin n) :
    redTails (history G (r + 1) y) =
      ∑ z : Fin n, Multiset.replicate (G.arcs (r + 1) z y) (history G r z) := rfl
theorem mem_redTails_history (r : ℕ) (y z : Fin n) (hz : 0 < G.arcs (r + 1) z y) :
    history G r z ∈ redTails (history G (r + 1) y) := by
  rw [redTails_history, Multiset.mem_sum]
  exact ⟨z, Finset.mem_univ _, Multiset.mem_replicate.2 ⟨by omega, rfl⟩⟩
theorem exists_of_mem_redTails_history (r : ℕ) (y : Fin n) (u : History r)
    (hu : u ∈ redTails (history G (r + 1) y)) :
    ∃ z, 0 < G.arcs (r + 1) z y ∧ history G r z = u := by
  rw [redTails_history, Multiset.mem_sum] at hu
  obtain ⟨z, _, hz⟩ := hu
  obtain ⟨h1, h2⟩ := Multiset.mem_replicate.1 hz
  exact ⟨z, by omega, h2.symm⟩
theorem history_eq_of_succ (r : ℕ) (a b : Fin n) (h : history G (r + 1) a = history G (r + 1) b) :
    history G r a = history G r b := by
  have := congrArg parent h
  simpa [parent_history] using this
theorem leader_of_history_eq : ∀ (r : ℕ) (a b : Fin n), history G r a = history G r b →
    (a ∈ G.leaders ↔ b ∈ G.leaders)
  | 0, a, b, h => by
    have h' : decide (a ∈ G.leaders) = decide (b ∈ G.leaders) := h
    simpa using h'
  | r + 1, a, b, h => leader_of_history_eq r a b (history_eq_of_succ G r a b h)
theorem exists_arc_into {S : Finset (Fin n)} (hG : Admissible G) (r : ℕ)
    (hne : S.Nonempty) (hS : S ≠ Finset.univ) :
    ∃ z, z ∉ S ∧ ∃ y ∈ S, 0 < G.arcs (r + 1) z y := by
  have hsc := hG.2.2 (r + 1) (by omega) (Finset.univ \ S)
  have hX : (Finset.univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    apply hS; rw [Finset.sdiff_eq_empty_iff_subset] at h
    exact Finset.eq_univ_of_forall (fun a => h (Finset.mem_univ a))
  have hX' : Finset.univ \ S ≠ Finset.univ := by
    intro h; obtain ⟨a, ha⟩ := hne
    have : a ∈ Finset.univ \ S := by rw [h]; exact Finset.mem_univ a
    simp [ha] at this
  have hpos := hsc hX hX'
  by_contra hcon
  push Not at hcon
  apply (lt_irrefl 0)
  calc 0 < _ := hpos
    _ = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      apply Finset.sum_eq_zero; intro b hb
      have ha' : a ∉ S := by simpa using ha
      have hb' : b ∈ S := by simpa using hb
      have := hcon a ha' b hb'; omega
theorem exists_arc_out {T : Finset (Fin n)} (hG : Admissible G) (r : ℕ)
    (hne : T.Nonempty) (hT : T ≠ Finset.univ) :
    ∃ a ∈ T, ∃ b, b ∉ T ∧ 0 < G.arcs (r + 1) a b := by
  have hpos := hG.2.2 (r + 1) (by omega) T hne hT
  by_contra hcon
  push Not at hcon
  apply (lt_irrefl 0)
  calc 0 < _ := hpos
    _ = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      apply Finset.sum_eq_zero; intro b hb
      have hb' : b ∉ T := by simpa using hb
      have := hcon a ha b hb'; omega
noncomputable def supp (t : ℕ) (x : Fin n) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun y => history G r y ∈ agentLevel G t x r)
theorem mem_supp (t : ℕ) (x : Fin n) (r : ℕ) (y : Fin n) :
    y ∈ supp G t x r ↔ history G r y ∈ vistaLevel t (history G t x) r := by
  unfold supp
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, agentLevel]
theorem supp_subset_unionFibers (t : ℕ) (x : Fin n) (r : ℕ) :
    supp G t x r ⊆ unionFibers G r (agentLevel G t x r) := by
  intro y hy
  rw [mem_supp] at hy
  unfold unionFibers
  exact Finset.mem_biUnion.2 ⟨_, hy, by simp [fiberOf]⟩
theorem supp_step (t : ℕ) (x : Fin n) (r : ℕ) (y : Fin n) (hy : y ∈ supp G t x (r + 1)) :
    y ∈ supp G t x r ∧ ∀ z, 0 < G.arcs (r + 1) z y → z ∈ supp G t x r := by
  rw [mem_supp] at hy ⊢
  simp only [mem_supp]
  obtain ⟨h1, h2⟩ := vistaLevel_closed t (history G t x) r _ hy
  refine ⟨by simpa [parent_history] using h1, fun z hz => h2 _ (mem_redTails_history G r y z hz)⟩
theorem supp_growth (hG : Admissible G) (t : ℕ) (x : Fin n) :
    ∀ d, d ≤ t → min n (d + 1) ≤ (supp G t x (t - d)).card := by
  intro d
  induction d with
  | zero =>
    intro _
    have hx : x ∈ supp G t x t := by
      rw [mem_supp, vistaLevel_self]; simp
    have := Finset.card_pos.2 ⟨x, hx⟩
    simp only [Nat.sub_zero]; omega
  | succ d ih =>
    intro hd
    have ih := ih (by omega)
    have hr : t - d = (t - (d + 1)) + 1 := by omega
    rw [hr] at ih
    set r := t - (d + 1)
    have hsub : supp G t x (r + 1) ⊆ supp G t x r := fun y hy => (supp_step G t x r y hy).1
    by_cases hfull : supp G t x (r + 1) = Finset.univ
    · have : supp G t x r = Finset.univ := Finset.eq_univ_of_forall
        (fun y => hsub (by rw [hfull]; exact Finset.mem_univ y))
      rw [this, Finset.card_univ, Fintype.card_fin]; omega
    · have hne : (supp G t x (r + 1)).Nonempty := by
        rw [← Finset.card_pos]; have := hG.1; omega
      obtain ⟨z, hz, y, hy, hzy⟩ := exists_arc_into G hG r hne hfull
      have hzr := (supp_step G t x r y hy).2 z hzy
      have hss : supp G t x (r + 1) ⊂ supp G t x r :=
        Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hz (h ▸ hzr)⟩
      have := Finset.card_lt_card hss
      omega
theorem lemma5 (hG : Admissible G) (t : ℕ) (x : Fin n) (r : ℕ) (hr : r ≤ t) :
    min n (t - r + 1) ≤ (unionFibers G r (agentLevel G t x r)).card := by
  have h := supp_growth G hG t x (t - r) (by omega)
  have he : t - (t - r) = r := by omega
  rw [he] at h
  exact h.trans (Finset.card_le_card (supp_subset_unionFibers G t x r))
noncomputable def sep (S : Finset (Fin n)) (r : ℕ) : Finset (Fin n) :=
  S.filter (fun y => y ∉ G.leaders ∧ fiberOf G r (history G r y) ⊆ S)
theorem fiber_succ_subset (r : ℕ) (y : Fin n) :
    fiberOf G (r + 1) (history G (r + 1) y) ⊆ fiberOf G r (history G r y) := by
  intro b hb
  simp only [fiberOf, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact history_eq_of_succ G r b y hb
theorem lemma6 (hG : Admissible G)
    (S : Finset (Fin n)) (hproper : S ≠ Finset.univ) (hleaders : G.leaders ⊆ S)
    (h : ℕ)
    (hclosed : ∀ i : ℕ, i < h → ∀ u ∈ historyLevel G i, fiberOf G i u ⊆ S →
      ∀ a ∈ fiberOf G i u, ∀ c : Fin n, c ∉ S → G.arcs (i + 1) a c = 0) :
    h + G.leaders.card ≤ S.card := by
  have grow : ∀ r, r ≤ h → r ≤ (sep G S r).card := by
    intro r
    induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      have ih := ih (by omega)
      have hsub : sep G S r ⊆ sep G S (r + 1) := by
        intro y hy
        simp only [sep, Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, hy.2.1, (fiber_succ_subset G r y).trans hy.2.2⟩
      let T : Finset (Fin n) := Finset.univ.filter (fun a => fiberOf G r (history G r a) ⊆ S)
      have hTS : T ⊆ S := by
        intro a ha
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ha (by simp [fiberOf])
      have hLT : G.leaders ⊆ T := by
        intro a ha
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        intro b hb
        simp only [fiberOf, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact hleaders ((leader_of_history_eq G r b a hb).2 ha)
      have hTne : T.Nonempty := by
        obtain ⟨a, ha⟩ := hG.2.1; exact ⟨a, hLT ha⟩
      have hTu : T ≠ Finset.univ := by
        intro hT; apply hproper
        exact Finset.eq_univ_of_forall (fun a => hTS (by rw [hT]; exact Finset.mem_univ a))
      obtain ⟨a, haT, b, hbT, hab⟩ := exists_arc_out G hG r hTne hTu
      have haT' : fiberOf G r (history G r a) ⊆ S := by
        simpa [T] using haT
      have hcl := hclosed r (by omega) (history G r a)
        (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩) haT'
      have ha_fib : a ∈ fiberOf G r (history G r a) := by simp [fiberOf]
      have hbS : b ∈ S := by
        by_contra hb; have := hcl a ha_fib b hb; omega
      have hbnew : b ∈ sep G S (r + 1) := by
        simp only [sep, Finset.mem_filter]
        refine ⟨hbS, fun hbl => hbT (hLT hbl), ?_⟩
        intro b' hb'
        simp only [fiberOf, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
        have hmem : history G r a ∈ redTails (history G (r + 1) b) :=
          mem_redTails_history G r b a hab
        rw [← hb'] at hmem
        obtain ⟨z, hz, hza⟩ := exists_of_mem_redTails_history G r b' _ hmem
        have hzf : z ∈ fiberOf G r (history G r a) := by simp [fiberOf, hza]
        by_contra hb'S
        have := hcl z hzf b' hb'S; omega
      have hbold : b ∉ sep G S r := by
        intro hb; simp only [sep, Finset.mem_filter] at hb
        exact hbT (by simp [T, hb.2.2])
      have hss : sep G S r ⊂ sep G S (r + 1) :=
        Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun he => hbold (he ▸ hbnew)⟩
      have := Finset.card_lt_card hss
      omega
  have hh := grow h le_rfl
  have hsep : sep G S h ⊆ S \ G.leaders := by
    intro y hy; simp only [sep, Finset.mem_filter] at hy
    exact Finset.mem_sdiff.2 ⟨hy.1, hy.2.1⟩
  have h1 := Finset.card_le_card hsep
  rw [Finset.card_sdiff_of_subset hleaders] at h1
  have h2 := Finset.card_le_card hleaders
  omega
end L56
end AnonymousDirectedCounting.Exact
open AnonymousDirectedCounting.Exact in
theorem solution {n : ℕ} (G : NetworkModel n) (hG : Admissible G)
    (S : Finset (Fin n)) (hproper : S ≠ Finset.univ) (hleaders : G.leaders ⊆ S)
    (h : ℕ)
    (hclosed : ∀ i : ℕ, i < h → ∀ u ∈ historyLevel G i, fiberOf G i u ⊆ S →
      ∀ a ∈ fiberOf G i u, ∀ c : Fin n, c ∉ S → G.arcs (i + 1) a c = 0) :
    h + G.leaders.card ≤ S.card :=
  L56.lemma6 G hG S hproper hleaders h hclosed
