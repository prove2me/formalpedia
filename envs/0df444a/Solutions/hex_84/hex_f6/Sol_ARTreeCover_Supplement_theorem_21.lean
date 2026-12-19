-- Prove2me | solution 1 for ARTreeCover.Supplement.theorem_21
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:39:10.385339+00:00
-- url     : https://prove2.me/submissions/dc7c105a-1c2b-4556-9af9-d5f90953bb26

import Definitions.hex_64.hex_16.Def_ARTreeCover_IsPairwiseCover
import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_e0.hex_2c.Def_ARTreeCover_logL
import Definitions.hex_88.hex_f2.Def_ARTreeCover_WMinor
import Definitions.hex_12.hex_d9.Def_ARTreeCover_WForest
import Definitions.hex_12.hex_ef.Def_ARTreeCover_HST
import Definitions.hex_2a.hex_31.Def_ARTreeCover_IsForestCover
import Definitions.hex_3d.hex_87.Def_ARTreeCover_IsHSTCover
import Definitions.hex_e6.hex_8b.Def_ARTreeCover_Supplement_HasPathSep

open scoped ENNReal
open ARTreeCover ARTreeCover.Supplement

section Routes
variable {V : Type} (G : WGraph V)

private def Route (U : Set V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) ∧ G.walkWeight p ≤ r

private theorem route_min [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.distIn U a b ≤ r) (hr : r ≠ ∞) : Route G U a b r := by
  classical
  let P := Finset.univ.filter fun p : G.graph.Path a b => ∀ x ∈ p.val.support, x ∈ U
  have mem : ∀ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) → p.toPath ∈ P := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => hp x (p.support_toPath_subset_support hx)⟩
  have hn : P.Nonempty := by
    by_contra he
    have htop : ∞ ≤ G.distIn U a b := le_iInf fun p => le_iInf fun hp => (he ⟨_, mem p hp⟩).elim
    exact hr (top_unique (htop.trans h))
  obtain ⟨p, hp, hmin⟩ := P.exists_min_image (fun p => G.walkWeight p.val) hn
  refine ⟨p.val, (Finset.mem_filter.mp hp).2, le_trans ?_ h⟩
  refine le_iInf fun q => le_iInf fun hq => (hmin _ (mem q hq)).trans ?_
  exact (q.edges_bypass_sublist_edges.map (fun e => ENNReal.ofReal (G.w e))).sum_le_sum
    (fun _ _ => bot_le)

private theorem route_le {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : G.distIn U a b ≤ r := by
  obtain ⟨p, hp, hw⟩ := h
  exact iInf_le_of_le p (iInf_le_of_le hp hw)

private theorem route_add {U : Set V} {a b c : V} {r s : ℝ≥0∞}
    (h : Route G U a b r) (h' : Route G U b c s) : Route G U a c (r + s) := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨q, hq, hw'⟩ := h'
  refine ⟨p.append q, fun x hx => (p.mem_support_append_iff q |>.mp hx).elim (hp x) (hq x), ?_⟩
  simpa only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]
    using add_le_add hw hw'

private theorem route_rev {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : Route G U b a r := by
  obtain ⟨p, hp, hw⟩ := h
  refine ⟨p.reverse, ?_, ?_⟩
  · simpa using hp
  · simpa [WGraph.walkWeight] using hw

private theorem graph_self (x : V) : G.dist x x = 0 := by
  exact le_antisymm (iInf_le_of_le SimpleGraph.Walk.nil (by simp [WGraph.walkWeight])) (bot_le)

private theorem route_ball [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.dist a b ≤ r) (hr : r ≠ ∞) (hu : ∀ x, G.dist a x ≤ r → x ∈ U) :
    Route G U a b r := by
  classical
  have hall : G.distIn Set.univ a b ≤ r := by simpa [WGraph.distIn, WGraph.dist] using h
  obtain ⟨p, _, hw⟩ := route_min G hall hr
  refine ⟨p, ?_, hw⟩
  intro x hx
  apply hu
  refine iInf_le_of_le (p.takeUntil x hx) (le_trans ?_ hw)
  have he := congrArg G.walkWeight (p.take_spec hx)
  simp only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at he
  exact (le_add_right le_rfl).trans_eq he

end Routes

private theorem complete_parts {V : Type} [DecidableEq V] [Fintype V] (P : Set (Finset V))
    (hne : ∀ B ∈ P, B.Nonempty)
    (huniq : ∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, x ∈ B → A = B) :
    ∃ Q : Finpartition (Finset.univ : Finset V), (∀ B ∈ P, B ∈ Q.parts) ∧
      ∀ B ∈ Q.parts, B ∈ P ∨ ∃ x, B = {x} := by
  classical
  let Q := Finset.univ.filter fun B : Finset V => B ∈ P ∨ ∃ x, B = {x} ∧ ∀ A ∈ P, x ∉ A
  have mem : ∀ B, B ∈ Q ↔ B ∈ P ∨ ∃ x, B = {x} ∧ ∀ A ∈ P, x ∉ A := by simp [Q]
  have hn : ∅ ∉ Q := by
    intro h
    rcases (mem _).mp h with he | ⟨x, he, _⟩
    · exact (hne _ he).ne_empty rfl
    · simp at he
  have hex : ∀ x ∈ (Finset.univ : Finset V), ∃! B, B ∈ Q ∧ x ∈ B := by
    intro x _
    by_cases h : ∃ A ∈ P, x ∈ A
    · obtain ⟨A, ha, hx⟩ := h
      refine ⟨A, ⟨(mem _).mpr (Or.inl ha), hx⟩, ?_⟩
      rintro B ⟨hb, hx'⟩
      rcases (mem _).mp hb with hb' | ⟨y, rfl, hy⟩
      · exact huniq B hb' A ha _ hx' hx
      obtain rfl := Finset.mem_singleton.mp hx'
      exact (hy A ha hx).elim
    · push Not at h
      refine ⟨{x}, ⟨(mem _).mpr (Or.inr ⟨x, rfl, h⟩), by simp⟩, ?_⟩
      rintro B ⟨hb, hx⟩
      rcases (mem _).mp hb with hb' | ⟨y, rfl, _⟩
      · exact (h B hb' hx).elim
      rw [Finset.mem_singleton.mp hx]
  refine ⟨Finpartition.ofExistsUnique Q (fun _ _ => Finset.subset_univ _) hex hn,
    fun B hb => (mem B).mpr (Or.inl hb), ?_⟩
  intro B hb
  exact ((mem B).mp hb).imp_right fun ⟨x, he, _⟩ => ⟨x, he⟩

private theorem singleton_radius {V : Type} (G : WGraph V) (x : V) (r : ℝ) :
    RadiusLE G true {x} r := by
  refine ⟨x, by simp, ?_⟩
  intro y hy
  obtain rfl := Finset.mem_singleton.mp hy
  exact route_le G ⟨SimpleGraph.Walk.nil, by simp, by simp [WGraph.walkWeight]⟩

section Footprints
variable {V : Type} (G : WGraph V)

private theorem route_sub {A B : Set V} (h : A ⊆ B) {x y : V} {r s : ℝ≥0∞} (hle : r ≤ s)
    (hx : Route G A x y r) : Route G B x y s := by
  obtain ⟨p, hp, hw⟩ := hx
  exact ⟨p, fun z hz => h (hp z hz), hw.trans hle⟩

private theorem footprint [Fintype V] [DecidableEq V] (x y : V) {Δ : ℝ}
    (h : G.dist x y ≤ ENNReal.ofReal Δ) :
    ∃ A : Finset V, x ∈ A ∧ y ∈ A ∧ ∀ a ∈ A, ∀ b ∈ A,
      Route G (↑A) a b (ENNReal.ofReal Δ) := by
  have hall : G.distIn Set.univ x y ≤ ENNReal.ofReal Δ := by
    simpa [WGraph.distIn, WGraph.dist] using h
  obtain ⟨p, _, hw⟩ := route_min G hall ENNReal.ofReal_ne_top
  refine ⟨p.support.toFinset, List.mem_toFinset.mpr p.start_mem_support,
    List.mem_toFinset.mpr p.end_mem_support, ?_⟩
  intro a ha b hb
  have aux : ∀ {u v : V} (w : G.graph.Walk u v), w.support ⊆ p.support →
      G.walkWeight w ≤ G.walkWeight p → ∀ z ∈ w.support,
      Route G (↑p.support.toFinset) u z (ENNReal.ofReal Δ) := by
    intro u v w hs hp z hz
    refine ⟨w.takeUntil z hz, fun t ht => List.mem_toFinset.mpr (hs (w.support_takeUntil_subset_support hz ht)), ?_⟩
    have he := congrArg G.walkWeight (w.take_spec hz)
    simp only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at he
    exact ((le_add_right le_rfl).trans_eq he).trans (hp.trans hw)
  have ha' := List.mem_toFinset.mp ha
  have hb' := List.mem_toFinset.mp hb
  have he := congrArg G.walkWeight (p.take_spec ha')
  simp only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at he
  have hm : b ∈ ((p.takeUntil a ha').append (p.dropUntil a ha')).support := by
    rw [p.take_spec ha']
    exact hb'
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hm with hl | hr
  · apply aux (p.takeUntil a ha').reverse _ _ b (by simpa using hl)
    · intro t ht
      exact p.support_takeUntil_subset_support ha' (by simpa using ht)
    · simpa [WGraph.walkWeight] using (le_add_right le_rfl).trans_eq he
  · apply aux (p.dropUntil a ha') _ _ b hr
    · exact p.support_dropUntil_subset_support ha'
    · exact (le_add_left le_rfl).trans_eq he

end Footprints

section Intrinsic
open SimpleGraph
variable {V : Type} (G : WGraph V)

private theorem weight_fin {x y : V} (p : G.graph.Walk x y) : G.walkWeight p ≠ ∞ := by
  induction p with
  | nil => simp [WGraph.walkWeight]
  | cons _ _ ih => simpa [WGraph.walkWeight, ENNReal.add_eq_top] using ih

private theorem intrinsic_tri (U : Set V) (x y z : V) :
    G.distIn U x z ≤ G.distIn U x y + G.distIn U y z := by
  unfold WGraph.distIn
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hp => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun hq => route_le G (route_add G ⟨p, hp, le_rfl⟩ ⟨q, hq, le_rfl⟩)

private theorem intrinsic_symm (U : Set V) (x y : V) : G.distIn U x y = G.distIn U y x := by
  have aux : ∀ a b, G.distIn U a b ≤ G.distIn U b a := fun a b =>
    le_iInf fun p => le_iInf fun hp => route_le G (route_rev G ⟨p, hp, le_rfl⟩)
  exact le_antisymm (aux x y) (aux y x)

private theorem intrinsic_self {U : Set V} {x : V} (hx : x ∈ U) : G.distIn U x x = 0 := by
  exact le_antisymm (route_le G ⟨Walk.nil, by simpa using hx, by simp [WGraph.walkWeight]⟩) bot_le

private theorem initial_shortest {U : Set V} {x y z : V} (p : G.graph.Walk x y)
    (q : G.graph.Walk y z) (h : ∀ a ∈ (p.append q).support, a ∈ U)
    (he : G.walkWeight (p.append q) = G.distIn U x z) :
    G.walkWeight p = G.distIn U x y ∧ G.walkWeight q = G.distIn U y z := by
  have hp : G.distIn U x y ≤ G.walkWeight p :=
    route_le G ⟨p, fun _ hx => h _ ((p.mem_support_append_iff q).mpr (.inl hx)), le_rfl⟩
  have hq : G.distIn U y z ≤ G.walkWeight q :=
    route_le G ⟨q, fun _ hx => h _ ((p.mem_support_append_iff q).mpr (.inr hx)), le_rfl⟩
  have heq : G.walkWeight p + G.walkWeight q ≤ G.distIn U x y + G.distIn U y z := by
    simpa [WGraph.walkWeight] using he.trans_le (intrinsic_tri G U x y z)
  exact ⟨le_antisymm ((ENNReal.add_le_add_iff_right (weight_fin G q)).mp
    (heq.trans (add_le_add le_rfl hq))) hp, le_antisymm
    ((ENNReal.add_le_add_iff_left (weight_fin G p)).mp (heq.trans (add_le_add hp le_rfl))) hq⟩

private theorem path_coordinates {U : Set V} {x y : V} (p : G.graph.Walk x y)
    (h : ∀ a ∈ p.support, a ∈ U) (he : G.walkWeight p = G.distIn U x y) :
    ∃ f : V → ℝ, (∀ z, f z = (G.distIn U x z).toReal) ∧ ∀ u ∈ p.support, ∀ v ∈ p.support,
      G.distIn U u v = ENNReal.ofReal |f u - f v| := by
  classical
  let f := fun a => (G.distIn U x a).toReal
  have pair : ∀ {u v} (a : G.graph.Walk x u) (b : G.graph.Walk u v) (c : G.graph.Walk v y),
      (a.append b).append c = p → G.distIn U u v = ENNReal.ofReal |f u - f v| := by
    intro u v a b c hh
    have h₁ := (initial_shortest G (a.append b) c (by rw [hh]; exact h) (by rw [hh]; exact he)).1
    have h₂ := initial_shortest G a b (fun z hz => h z (hh ▸
      ((a.append b).mem_support_append_iff c).mpr (.inl hz))) h₁
    have h₃ : G.walkWeight (a.append b) = G.walkWeight a + G.walkWeight b := by
      simp [WGraph.walkWeight]
    unfold f
    rw [← h₂.1, ← h₂.2, ← h₁, h₃, ENNReal.toReal_add (weight_fin G a) (weight_fin G b),
      sub_add_cancel_left, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (weight_fin G b)]
  refine ⟨f, fun _ => rfl, ?_⟩
  intro u hu v hv
  have hm : v ∈ ((p.takeUntil u hu).append (p.dropUntil u hu)).support := by rw [p.take_spec hu]; exact hv
  rcases (Walk.mem_support_append_iff _ _).mp hm with hl | hr
  · rw [intrinsic_symm, abs_sub_comm]
    exact pair ((p.takeUntil u hu).takeUntil v hl) ((p.takeUntil u hu).dropUntil v hl)
      (p.dropUntil u hu) (by rw [Walk.take_spec, Walk.take_spec])
  · exact pair (p.takeUntil u hu) ((p.dropUntil u hu).takeUntil v hr) ((p.dropUntil u hu).dropUntil v hr)
      (by rw [← Walk.append_assoc, Walk.take_spec, Walk.take_spec])

variable [Fintype V]

private noncomputable def disk (U : Set V) (r : ℝ) (c : V) : Finset V := by
  classical
  exact Finset.univ.filter fun z => G.distIn U c z ≤ ENNReal.ofReal r

private theorem disk_mem (U : Set V) (r : ℝ) (c z : V) :
    z ∈ disk G U r c ↔ G.distIn U c z ≤ ENNReal.ofReal r := by
  classical
  simp [disk]

private theorem disk_sub (U : Set V) (r : ℝ) (c : V) : (↑(disk G U r c) : Set V) ⊆ U := by
  intro x hx
  obtain ⟨p, hp, _⟩ := route_min G ((disk_mem G U r c x).mp hx) ENNReal.ofReal_ne_top
  exact hp x p.end_mem_support

private theorem disk_route {U : Set V} {r : ℝ} {c x : V} (hx : x ∈ disk G U r c) :
    Route G (↑(disk G U r c)) c x (ENNReal.ofReal r) := by
  classical
  obtain ⟨p, hp, hw⟩ := route_min G ((disk_mem G U r c x).mp hx) ENNReal.ofReal_ne_top
  refine ⟨p, ?_, hw⟩
  intro y hy
  apply (disk_mem G U r c y).mpr
  have h := congrArg G.walkWeight (p.take_spec hy)
  simp only [WGraph.walkWeight, Walk.edges_append, List.map_append, List.sum_append] at h
  exact route_le G ⟨p.takeUntil y hy, fun z hz => hp z (p.support_takeUntil_subset_support hy hz),
    ((le_add_right le_rfl).trans_eq h).trans hw⟩

private theorem disk_radius {U : Set V} (r : ℝ) {c : V} (hc : c ∈ U) :
    RadiusLE G true (disk G U r c) r :=
  ⟨c, (disk_mem G U r c c).mpr (by rw [intrinsic_self G hc]; exact bot_le),
    fun _ h => route_le G (disk_route G h)⟩

end Intrinsic

section Clusters
variable {V : Type} [Fintype V] (G : WGraph V)

private def Batch (U : Set V) (r : ℝ) (P : Set (Finset V)) :=
  (∀ C ∈ P, (↑C : Set V) ⊆ U ∧ RadiusLE G true C r) ∧
  ∀ B ∈ P, ∀ C ∈ P, ∀ x ∈ B, x ∈ C → B = C

private def Tight (Δ : ℝ) (A : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, Route G (↑A) x y (ENNReal.ofReal Δ)

private def Captures {I : Type} (F : I → Set (Finset V)) (A : Finset V) :=
  ∃ i, ∃ B ∈ F i, A ⊆ B

private theorem batch_empty (U : Set V) (r : ℝ) : Batch G U r ∅ := by simp [Batch]

private theorem batch_pad {I : Type} (U : Set V) (r : ℝ) (F : I → Set (Finset V))
    (hF : ∀ i, Batch G U r (F i)) {j : ℕ} (e : I ↪ Fin j) :
    ∃ H : Fin j → Set (Finset V), (∀ i, Batch G U r (H i)) ∧
      ∀ A, Captures F A → Captures H A := by
  let H := fun i => {B | ∃ a, e a = i ∧ B ∈ F a}
  refine ⟨H, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rintro B ⟨a, _, h⟩
      exact (hF a).1 B h
    rintro B ⟨a, ha, h⟩ C ⟨b, hb, h'⟩ x hx hx'
    obtain rfl := e.injective (ha.trans hb.symm)
    exact (hF a).2 B h C h' x hx hx'
  · rintro A ⟨a, B, hb, hs⟩
    exact ⟨e a, B, ⟨a, rfl, hb⟩, hs⟩

private theorem near_centers {U Q : Set V} {ρ : Option V} (h : IsShortestPathSet G U Q ρ)
    (w : ℝ) (hw : 0 < w) :
    ∃ (f : V → ℝ) (z : ℤ → V),
      (∀ x ∈ Q, ∀ y ∈ Q, G.distIn U x y = ENNReal.ofReal |f x - f y|) ∧
      (∀ a, ρ = some a → ∀ x ∈ Q, f x = (G.distIn U a x).toReal ∧ G.distIn U a x ≠ ∞) ∧
      Q ⊆ U ∧ ∀ x ∈ Q, z ⌊f x / w⌋ ∈ Q ∧
        ⌊f (z ⌊f x / w⌋) / w⌋ = ⌊f x / w⌋ ∧ G.distIn U (z ⌊f x / w⌋) x ≤ ENNReal.ofReal w := by
  classical
  obtain ⟨a,b,p,_,hs,he,rfl,hroot⟩ := h
  obtain ⟨f,hpos,hf⟩ := path_coordinates G p hs he
  let _ : Nonempty V := ⟨a⟩
  have hex : ∀ j : ℤ, (∃ x ∈ p.support, ⌊f x / w⌋ = j) → ∃ x ∈ p.support, ⌊f x / w⌋ = j := fun _ h => h
  choose! z hz heq using hex
  refine ⟨f,z,hf,?_,fun x hx => hs x hx, ?_⟩
  · intro u hu x hx
    have ha : u = a := by rw [hu] at hroot; simpa using hroot
    subst u
    exact ⟨hpos x,by rw [hf a p.start_mem_support x hx]; exact ENNReal.ofReal_ne_top⟩
  intro x hx
  let j := ⌊f x / w⌋
  have h₀ : ∃ y ∈ p.support, ⌊f y / w⌋ = j := ⟨x, hx, rfl⟩
  refine ⟨hz j h₀, heq j h₀, ?_⟩
  rw [hf _ (hz j h₀) _ hx]
  apply ENNReal.ofReal_le_ofReal
  have lo : ∀ y, ⌊f y / w⌋ = j → (j : ℝ) * w ≤ f y := by
    intro y hy
    exact (le_div_iff₀ hw).mp (by rw [← hy]; exact Int.floor_le _)
  have hi : ∀ y, ⌊f y / w⌋ = j → f y < ((j : ℝ) + 1) * w := by
    intro y hy
    exact (div_lt_iff₀ hw).mp (by rw [← hy]; exact Int.lt_floor_add_one _)
  have h₁ := lo x rfl
  have h₂ := hi x rfl
  have h₃ := lo _ (heq j h₀)
  have h₄ := hi _ (heq j h₀)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem bin_unique {a b w R : ℝ} (hw : 0 < w) {m : ℕ} (hwide : 2 * R ≤ ((m : ℝ) - 1) * w)
    (he : ⌊a / w⌋ ≡ ⌊b / w⌋ [ZMOD (m : ℤ)]) (h : |a - b| ≤ 2 * R) : ⌊a / w⌋ = ⌊b / w⌋ := by
  have aux : ∀ a b : ℝ, ⌊a / w⌋ ≡ ⌊b / w⌋ [ZMOD (m : ℤ)] → b - a ≤ 2 * R → ⌊b / w⌋ ≤ ⌊a / w⌋ := by
    intro x y he hxy
    by_contra! hlt
    have hmod := Int.le_of_dvd (sub_pos.mpr hlt) he.dvd
    have hgap : (m : ℝ) ≤ (⌊y / w⌋ : ℝ) - ⌊x / w⌋ := by exact_mod_cast hmod
    have lo := (le_div_iff₀ hw).mp (Int.floor_le (y / w))
    have hi := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (x / w))
    linarith only [hxy, lo, hi, hwide, mul_le_mul_of_nonneg_right hgap hw.le]
  exact le_antisymm (aux b a he.symm (abs_le.mp h).2) (aux a b he (by linarith [(abs_le.mp h).1]))

end Clusters

section Region
open SimpleGraph
variable {V : Type} [Fintype V] (G : WGraph V)

private def region (U : Set V) : WGraph V where
  graph := {
    Adj x y := G.graph.Adj x y ∧ x ∈ U ∧ y ∈ U
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  w := G.w
  w_pos := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      exact G.w_pos _ (G.graph.mem_edgeSet.mpr he.1)

private theorem region_sub (U : Set V) : IsSubgraph G U (region G U) :=
  ⟨fun _ _ h => h.1, fun _ _ h => h.2, fun _ _ => rfl⟩

private theorem region_edges {U : Set V} {x y : V} (p : G.graph.Walk x y)
    (h : ∀ z ∈ p.support, z ∈ U) : ∀ e ∈ p.edges, e ∈ (region G U).graph.edgeSet := by
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro he
    exact ⟨p.edges_subset_edgeSet he, h _ (p.fst_mem_support_of_mem_edges he),
      h _ (p.snd_mem_support_of_mem_edges he)⟩

private theorem region_tight {U : Set V} {A : Finset V} {Δ : ℝ}
    (hA : (↑A : Set V) ⊆ U) (ht : Tight G Δ A) : Tight (region G U) Δ A := by
  intro x hx y hy
  obtain ⟨p, hp, hw⟩ := ht _ hx _ hy
  have he := region_edges G p (fun z hz => hA (hp z hz))
  refine ⟨p.transfer _ he, by rwa [Walk.support_transfer], ?_⟩
  rw [WGraph.walkWeight, Walk.edges_transfer]
  exact hw

private theorem region_batch {U : Set V} {P : Set (Finset V)} {r : ℝ}
    (h : Batch (region G U) U r P) : Batch G U r P := by
  refine ⟨?_, h.2⟩
  intro B hb
  obtain ⟨hs,c,hc,hr⟩ := h.1 B hb
  refine ⟨hs,c,hc,?_⟩
  intro x hx
  obtain ⟨p,hp,hw⟩ := route_min _ (hr _ hx) ENNReal.ofReal_ne_top
  refine route_le G ⟨p.mapLe (region_sub G U).1, ?_, ?_⟩
  · rwa [Walk.support_mapLe_eq_support]
  · rw [WGraph.walkWeight, Walk.edges_mapLe_eq_edges]
    exact hw

private def component (U : Set V) (x : V) : Set V :=
  {y | ∃ p : G.graph.Walk x y, ∀ z ∈ p.support, z ∈ U}

private theorem comp_sub (U : Set V) (x : V) : component G U x ⊆ U := by
  rintro y ⟨p,hp⟩
  exact hp _ p.end_mem_support

private theorem comp_eq {U : Set V} {x y a : V} (hx : a ∈ component G U x) (hy : a ∈ component G U y) :
    component G U x = component G U y := by
  have aux : ∀ x y, a ∈ component G U x → a ∈ component G U y → component G U x ⊆ component G U y := by
    rintro x y ⟨p,hp⟩ ⟨q,hq⟩ z ⟨r,hr⟩
    refine ⟨q.append (p.reverse.append r), ?_⟩
    intro b hb
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hb
    exact hb.elim (hq b) (fun h => h.elim (hp b) (hr b))
  exact Set.Subset.antisymm (aux _ _ hx hy) (aux _ _ hy hx)

private theorem balanced_back {U S : Set V} (h : IsBalancedSep (region G U).graph U S) :
    IsBalancedSep G.graph U S := by
  refine ⟨h.1, ?_⟩
  intro x hx
  refine le_trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_)) (h.2 _ hx)
  rintro y ⟨p,hp⟩
  exact ⟨p.transfer _ (region_edges G p (fun z hz => (hp z hz).1)), by rwa [Walk.support_transfer]⟩

end Region

private def LocalCut {V : Type} [Fintype V] (G : WGraph V) (Δ r : ℝ) (m : ℕ) :=
  ∀ U : Set V, ∃ S, IsBalancedSep G.graph U S ∧ ∃ P : Fin m → Set (Finset V),
    (∀ i, Batch G U r (P i)) ∧
    ∀ A : Finset V, (↑A : Set V) ⊆ U → Tight G Δ A → (∃ x ∈ A, x ∈ S) → Captures P A

private theorem descend {V : Type} [Fintype V] {G : WGraph V} {Δ r : ℝ} {m : ℕ}
    (h : LocalCut G Δ r m) (j : ℕ) (U : Set V) (hu : U.ncard < 2 ^ (j + 1)) :
    ∃ P : Fin j × Fin m → Set (Finset V), (∀ i, Batch G U r (P i)) ∧
      ∀ A : Finset V, (↑A : Set V) ⊆ U → Tight G Δ A → 2 ≤ A.card → Captures P A := by
  classical
  induction j generalizing U with
  | zero =>
    refine ⟨fun _ => ∅, fun _ => batch_empty G _ _, ?_⟩
    intro A hA _ ha
    have hx := Set.ncard_le_ncard hA
    rw [Set.ncard_coe_finset] at hx
    change U.ncard < 2 at hu
    omega
  | succ j ih =>
    obtain ⟨S,hs,P,hp,hcov⟩ := h U
    let C := {B | ∃ x ∈ U \ S, B = component G (U \ S) x}
    have hC : ∀ B : ↥C, B.val ⊆ U ∧ B.val.ncard < 2 ^ (j + 1) := by
      rintro ⟨B, x, hx, rfl⟩
      refine ⟨fun _ h => (comp_sub G _ x h).1, ?_⟩
      have hsmall : 2 * (component G (U \ S) x).ncard ≤ U.ncard := hs.2 x hx
      rw [pow_succ] at hu
      change (component G (U \ S) x).ncard < _
      omega
    choose F hF hcover using fun B : ↥C => ih B.val (hC B).2
    let R := fun i => {D | ∃ B : ↥C, D ∈ F B i}
    have hR : ∀ i, Batch G U r (R i) := by
      intro i
      refine ⟨?_, ?_⟩
      · rintro D ⟨B,hb⟩
        exact ⟨((hF B i).1 _ hb).1.trans (hC B).1, ((hF B i).1 _ hb).2⟩
      rintro D ⟨B,hb⟩ E ⟨B',hb'⟩ x hx hx'
      have h₁ : x ∈ B.val := ((hF B i).1 _ hb).1 hx
      have h₂ : x ∈ B'.val := ((hF B' i).1 _ hb').1 hx'
      have he : B = B' := by
        apply Subtype.ext
        obtain ⟨a,_,ha⟩ := B.property
        obtain ⟨b,_,hb⟩ := B'.property
        rw [ha] at h₁ ⊢
        rw [hb] at h₂ ⊢
        exact comp_eq G h₁ h₂
      subst B'
      exact (hF B i).2 D hb E hb' x hx hx'
    let T : Fin (j + 1) × Fin m → Set (Finset V) := fun i =>
      Fin.cases (P i.2) (fun l => R (l,i.2)) i.1
    refine ⟨T, ?_, ?_⟩
    · rintro ⟨i,a⟩
      cases i using Fin.cases with
      | zero => exact hp a
      | succ l => exact hR (l,a)
    intro A hA ht ha
    by_cases hm : ∃ x ∈ A, x ∈ S
    · obtain ⟨i,D,hD,hsub⟩ := hcov A hA ht hm
      exact ⟨(0,i), D, hD, hsub⟩
    push Not at hm
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    let B : ↥C := ⟨component G (U \ S) x, x, ⟨hA hx, hm x hx⟩, rfl⟩
    have hxB : (↑A : Set V) ⊆ B.val := by
      intro y hy
      obtain ⟨p,hp,_⟩ := ht x hx y hy
      exact ⟨p, fun z hz => ⟨hA (hp z hz), hm _ (hp z hz)⟩⟩
    obtain ⟨⟨l,i⟩,D,hD,hsub⟩ := hcover B A hxB ht ha
    exact ⟨(l.succ,i), D, ⟨B,hD⟩, hsub⟩

private theorem cuts_to_layers {V : Type} [Fintype V] [DecidableEq V] {G : WGraph V}
    {Δ r : ℝ} {m : ℕ} (hΔ : 0 < Δ) (h : LocalCut G Δ r m) :
    ∃ s : ℕ, (s : ℝ) ≤ m * logL (Fintype.card V) ∧
      ∃ P : Fin s → Finpartition (Finset.univ : Finset V), LayeredRadiusLE G true P r ∧
        ∀ A : Finset V, A.Nonempty → Tight G Δ A → ∃ i, ∃ B ∈ (P i).parts, A ⊆ B := by
  classical
  let j := max 1 (Nat.log 2 (Fintype.card V))
  have hj : (j : ℝ) ≤ logL (Fintype.card V) := by
    unfold j logL
    push_cast
    exact max_le_max le_rfl (by simpa using Real.natLog_le_logb (Fintype.card V) 2)
  have hsize : (Set.univ : Set V).ncard < 2 ^ (j + 1) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (le_max_right _ _)))
  obtain ⟨F,hF,hcov⟩ := descend h j Set.univ hsize
  have hne : ∀ i, ∀ B ∈ F i, B.Nonempty := by
    intro i B hb
    obtain ⟨c,hc,_⟩ := ((hF i).1 B hb).2
    exact ⟨c,hc⟩
  choose Q hQ hparts using fun i => complete_parts (F i) (hne i) (hF i).2
  let e := Fintype.equivFin (Fin j × Fin m)
  refine ⟨_, ?_, fun i => Q (e.symm i), ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hj (by positivity)
  · intro i C hc
    rcases hparts _ C hc with hC | ⟨x,rfl⟩
    · exact ((hF _).1 C hC).2
    exact singleton_radius _ _ _
  · intro A hA ht
    by_cases ha : 2 ≤ A.card
    · obtain ⟨i,B,hb,hs⟩ := hcov _ (Set.subset_univ _) ht ha
      exact ⟨e i,B,by simpa using hQ i B hb,hs⟩
    obtain ⟨x,hx⟩ := hA
    obtain ⟨S,hs,P,_,hp⟩ := h {x}
    have hxS : x ∈ S := by
      by_contra hn
      have hx' : x ∈ ({x} : Set V) \ S := ⟨rfl,hn⟩
      have hsmall := hs.2 x hx'
      have hpos : 0 < (component G ({x} \ S) x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr
        ⟨x,SimpleGraph.Walk.nil,by simpa using hx'⟩
      change 2 * (component G ({x} \ S) x).ncard ≤ _ at hsmall
      rw [Set.ncard_singleton] at hsmall
      omega
    have hsing : A = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx,
      fun y hy => Finset.card_le_one.mp (show A.card ≤ 1 by omega) y hy x hx⟩
    obtain ⟨i,_⟩ := hp A (by simp [hsing]) ht ⟨x,hx,hxS⟩
    let l : Fin j := ⟨0, by unfold j; omega⟩
    obtain ⟨C,hc,hm⟩ := (Q (l,i)).exists_mem (Finset.mem_univ x)
    exact ⟨e (l,i), C, by simpa using hc, by simpa [hsing] using hm⟩

private theorem from_tight {V : Type} [Fintype V] [DecidableEq V] {G : WGraph V} {Δ α : ℝ}
    (hΔ : 0 < Δ) {s : ℕ} {P : Fin s → Finpartition (Finset.univ : Finset V)}
    (hr : LayeredRadiusLE G true P (α * Δ))
    (ht : ∀ A : Finset V, A.Nonempty → Tight G Δ A → ∃ i, ∃ B ∈ (P i).parts, A ⊆ B) :
    IsPairwiseCover G true Δ α P ∧ IsNeighborhoodCover G true (Δ / 2) (2 * α) P := by
  classical
  refine ⟨⟨hr, ?_⟩, ⟨by rw [show 2 * α * (Δ / 2) = α * Δ by ring]; exact hr, ?_⟩⟩
  · intro x y hxy
    obtain ⟨A,hx,hy,ha⟩ := footprint G x y hxy
    obtain ⟨i,B,hb,hh⟩ := ht A ⟨x,hx⟩ ha
    exact ⟨i,B,hb,hh hx,hh hy⟩
  · intro x
    let A := Finset.univ.filter fun y => G.dist x y ≤ ENNReal.ofReal (Δ / 2)
    have hm : ∀ y, y ∈ A ↔ G.dist x y ≤ ENNReal.ofReal (Δ / 2) := by simp [A]
    have hy : ∀ y ∈ A, Route G (↑A) x y (ENNReal.ofReal (Δ / 2)) := fun y hy =>
      route_ball G ((hm y).mp hy) ENNReal.ofReal_ne_top (fun z hz => (hm z).mpr hz)
    have ha : Tight G Δ A := by
      intro a ha b hb
      have h := route_add G (route_rev G (hy _ ha)) (hy _ hb)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h
      exact h
    obtain ⟨i,B,hb,hh⟩ := ht A ⟨x,(hm x).mpr (by simp [graph_self])⟩ ha
    exact ⟨i,B,hb,fun y h => hh ((hm y).mpr h)⟩

private theorem exp_bound {n s : ℕ} {p : ℝ} (hp : 0 < p) (hs : 3 * logL n / p ≤ s) :
    (n : ℝ) ^ 2 * Real.exp (-p * s) < 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · norm_num
  have hn : 0 < (n : ℝ) := by positivity
  have hl : 1 ≤ logL n := le_max_left _ _
  have hlog : Real.log n ≤ logL n := by
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hb : Real.log n / Real.log 2 ≤ logL n := le_max_right _ _
    have hm : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    exact ((div_le_iff₀ h₂).mp hb).trans (mul_le_of_le_one_right (by linarith) hm)
  rw [← Real.exp_log (pow_pos hn 2), ← Real.exp_add, Real.exp_lt_one_iff, Real.log_pow]
  push_cast
  linarith [(div_le_iff₀ hp).mp hs]

section Layers
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

private inductive Hops (B : Finset V) (c : V) : V → ℕ → Prop where
  | root (hc : c ∈ B) : Hops B c c 0
  | step {x y : V} {i : ℕ} (h : Hops B c x i) (hy : y ∈ B) (e : R x y) : Hops B c y (i + 1)

omit [DecidableEq V] in
private theorem enlarge {B C : Finset V} (hs : B ⊆ C) {c y : V} {i : ℕ}
    (h : Hops R B c y i) : Hops R C c y i := by
  induction h with
  | root hc => exact .root (hs hc)
  | step _ hy e ih => exact .step ih (hs hy) e

private def Layer (k : ℕ) (S : Finset V) : Prop :=
  ∃ P : Set (Finset V),
    (∀ x ∈ S, ∃ B ∈ P, x ∈ B) ∧
    (∀ B ∈ P, B ⊆ S ∧ ∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops R B c x i) ∧
    (∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, ∀ y ∈ B, R x y → A = B)

omit [DecidableEq V] in
private theorem grow (hr : ∀ x, R x x) (U : Finset V) (hU : U.Nonempty)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q) (hsize : (U.card : ℝ) ≤ q ^ k) :
    ∃ B D : Finset V, B.Nonempty ∧ B ⊆ D ∧ D ⊆ U ∧
      (D.card : ℝ) ≤ q * B.card ∧
      (∀ x ∈ B, ∀ y ∈ U, R x y → y ∈ D) ∧
      (∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops R B c x i) := by
  classical
  obtain ⟨c, hc⟩ := hU
  by_contra hn
  have aux : ∀ j : ℕ, j ≤ k → ∃ B : Finset V, c ∈ B ∧ B ⊆ U ∧
      (∀ x ∈ B, Hops R B c x j) ∧ q ^ j ≤ B.card ∧ (0 < j → q ^ j < B.card) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨{c}, by simp, Finset.singleton_subset_iff.mpr hc, ?_, by simp, by simp⟩
      intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact .root (by simp)
    | succ j ih =>
      obtain ⟨B, hB, hBU, hb, hqB, _⟩ := ih (by omega)
      let D := U.filter fun y => ∃ x ∈ B, R x y
      have hD : D ⊆ U := Finset.filter_subset _ _
      have hBD : B ⊆ D := fun x hx => Finset.mem_filter.mpr ⟨hBU hx, x, hx, hr x⟩
      have hbig : q * B.card < D.card := by
        by_contra! hsmall
        exact hn ⟨B, D, ⟨c, hB⟩, hBD, hD, hsmall,
          fun x hx y hy e => Finset.mem_filter.mpr ⟨hy, x, hx, e⟩,
          c, hB, fun x hx => ⟨j, by omega, hb x hx⟩⟩
      have hlt : q ^ (j + 1) < D.card := by
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left hqB hq.le).trans_lt hbig
      refine ⟨D, hBD hB, hD, ?_, hlt.le, fun _ => hlt⟩
      intro y hy
      obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp hy).2
      exact .step (enlarge R hBD (hb x hx)) hy he
  obtain ⟨B, _, hBU, _, _, hb⟩ := aux k le_rfl
  exact (hb hk).not_ge ((Nat.cast_le.mpr (Finset.card_le_card hBU)).trans hsize)

private theorem phase (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q)
    (U : Finset V) (hsize : (U.card : ℝ) ≤ q ^ k) :
    ∃ S ⊆ U, (U.card : ℝ) ≤ q * S.card ∧ Layer R k S := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨∅, by simp, by simp, ∅, by simp⟩
    obtain ⟨B, D, hB, hBD, hDU, hsmall, hboundary, hrad⟩ := grow R hr U hU k hk q hq hsize
    have hlt : U \ D ⊂ U := Finset.sdiff_ssubset hDU (hB.mono hBD)
    obtain ⟨S, hS, hcard, P, hcov, hgood, hsep⟩ := ih (U \ D) hlt
      ((Nat.cast_le.mpr (Finset.card_le_card hlt.1)).trans hsize)
    have dis : Disjoint B S := Finset.disjoint_left.mpr fun _ hb hh =>
      (Finset.mem_sdiff.mp (hS hh)).2 (hBD hb)
    have far : ∀ a ∈ B, ∀ b ∈ S, ¬ R a b := by
      intro a ha b hb he
      obtain ⟨hu, hd⟩ := Finset.mem_sdiff.mp (hS hb)
      exact hd (hboundary a ha b hu he)
    refine ⟨B ∪ S, Finset.union_subset (hBD.trans hDU) (hS.trans hlt.1), ?_, insert B P, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint dis, Nat.cast_add, mul_add]
      have heq := congrArg (fun t : ℕ => (t : ℝ)) (Finset.card_sdiff_add_card_eq_card hDU)
      push_cast at heq
      linarith
    · intro x hx
      rcases Finset.mem_union.mp hx with hb | ht
      · exact ⟨B, Set.mem_insert _ _, hb⟩
      obtain ⟨C, hc, hm⟩ := hcov x ht
      exact ⟨C, Set.mem_insert_of_mem _ hc, hm⟩
    · intro C hc
      rcases Set.mem_insert_iff.mp hc with rfl | hc
      · exact ⟨Finset.subset_union_left, hrad⟩
      exact ⟨(hgood C hc).1.trans Finset.subset_union_right, (hgood C hc).2⟩
    · intro A ha C hc x hx y hy e
      rcases Set.mem_insert_iff.mp ha with ha' | ha' <;>
        rcases Set.mem_insert_iff.mp hc with hc' | hc'
      · exact ha'.trans hc'.symm
      · exact (far x (ha' ▸ hx) y ((hgood _ hc').1 hy) e).elim
      · exact (far y (hc' ▸ hy) x ((hgood _ ha').1 hx) (hs x y e)).elim
      · exact hsep _ ha' _ hc' _ hx _ hy e

private theorem pow_gap (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    a * (a ^ k - b ^ k) ≤ k * a ^ k * (a - b) := by
  have ha := hb.trans hab
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hab k)
      (show 0 ≤ a * (a - b) from mul_nonneg ha (sub_nonneg.mpr hab))
    rw [Nat.cast_succ, pow_succ, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ih ha, h]

private theorem decrease (k n m : ℕ) (hk : 0 < k) (hn : 0 < n) (hm : m ≤ n)
    (h : (n : ℝ) ≤ ((n : ℝ) ^ ((1 : ℝ) / k)) * ((n : ℝ) - m)) :
    (k : ℝ) * (m : ℝ) ^ ((1 : ℝ) / k) + 1 ≤ (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / k) := by
  let a := (n : ℝ) ^ ((1 : ℝ) / k)
  let b := (m : ℝ) ^ ((1 : ℝ) / k)
  have ha : a ^ k = n := by
    unfold a
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
  have hb : b ^ k = m := by
    unfold b
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
  have hab : b ≤ a := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) (by positivity)
  have gap := pow_gap a b (by unfold b; positivity) hab k
  rw [ha, hb] at gap
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  change (n : ℝ) * (k * b + 1) ≤ (n : ℝ) * (k * a)
  change (n : ℝ) ≤ a * (n - (m : ℝ)) at h
  linarith

private theorem layers (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (U : Finset V) :
    ∃ Z : ℕ, (Z : ℝ) ≤ k * (U.card : ℝ) ^ ((1 : ℝ) / k) ∧
      ∃ f : V → ℕ, (∀ x ∈ U, f x < Z) ∧ ∀ i < Z, Layer R k (U.filter fun x => f x = i) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨0, by rw [Nat.cast_zero]; positivity, fun _ => 0, by simp⟩
    have hn := Finset.card_pos.mpr hU
    let q := (U.card : ℝ) ^ ((1 : ℝ) / k)
    have hq : 0 < q := by unfold q; positivity
    have hsize : q ^ k = U.card := by
      unfold q
      rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
    obtain ⟨S, hS, hbig, hh⟩ := phase R hr hs k hk q hq U hsize.ge
    have hne : S.Nonempty := by
      by_contra! he
      rw [he, Finset.card_empty, Nat.cast_zero, mul_zero] at hbig
      exact (show (0 : ℝ) < U.card by positivity).not_ge hbig
    have hlt := Finset.sdiff_ssubset hS hne
    obtain ⟨Z, hZ, f, hf, hL⟩ := ih (U \ S) hlt
    refine ⟨Z + 1, ?_, fun x => if x ∈ S then 0 else f x + 1, ?_, ?_⟩
    · have hdiff : (U.card : ℝ) - (U \ S).card = S.card := by
        have heq := congrArg (fun t : ℕ => (t : ℝ)) (Finset.card_sdiff_add_card_eq_card hS)
        push_cast at heq
        linarith
      have hdec := decrease k U.card (U \ S).card hk hn (Finset.card_le_card hlt.1)
        (by rw [hdiff]; exact hbig)
      rw [Nat.cast_succ]
      exact (add_le_add hZ (le_refl 1)).trans hdec
    · intro x hx
      dsimp
      split
      · omega
      next hn => exact Nat.succ_lt_succ (hf x (Finset.mem_sdiff.mpr ⟨hx, hn⟩))
    · intro i hi
      cases i with
      | zero =>
        have he : U.filter (fun x => (if x ∈ S then 0 else f x + 1) = 0) = S := by
          ext x
          by_cases hx : x ∈ S
          · simp [hx, hS hx]
          · simp [hx]
        rw [he]
        exact hh
      | succ i =>
        have he : U.filter (fun x => (if x ∈ S then 0 else f x + 1) = i + 1) =
            (U \ S).filter (fun x => f x = i) := by
          ext x
          by_cases hx : x ∈ S <;> simp [hx]
        rw [he]
        exact hL i (by omega)

end Layers

section Layers
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

omit [DecidableEq V] in
private theorem weightedGrow (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hr : ∀ x, R x x) (U : Finset V) (hU : U.Nonempty)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q) (hsize : ∀ B ⊆ U, ∀ c ∈ B, (∀ x ∈ B, Hops R B c x k) → (B.card : ℝ) ≤ q ^ k) :
    ∃ B D : Finset V, B.Nonempty ∧ B ⊆ D ∧ D ⊆ U ∧
      (∑ x ∈ D, w x) ≤ q * ∑ x ∈ B, w x ∧
      (∀ x ∈ B, ∀ y ∈ U, R x y → y ∈ D) ∧
      (∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops R B c x i) := by
  classical
  obtain ⟨c, hc, hmax⟩ := U.exists_max_image w hU
  by_contra hn
  have aux : ∀ j : ℕ, j ≤ k → ∃ B : Finset V, c ∈ B ∧ B ⊆ U ∧
      (∀ x ∈ B, Hops R B c x j) ∧ q ^ j * w c ≤ (∑ x ∈ B, w x) ∧ (0 < j → q ^ j * w c < ∑ x ∈ B, w x) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨{c}, by simp, Finset.singleton_subset_iff.mpr hc, ?_, by simp, by simp⟩
      intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact .root (by simp)
    | succ j ih =>
      obtain ⟨B, hB, hBU, hb, hqB, _⟩ := ih (by omega)
      let D := U.filter fun y => ∃ x ∈ B, R x y
      have hD : D ⊆ U := Finset.filter_subset _ _
      have hBD : B ⊆ D := fun x hx => Finset.mem_filter.mpr ⟨hBU hx, x, hx, hr x⟩
      have hbig : q * (∑ x ∈ B, w x) < ∑ x ∈ D, w x := by
        by_contra! hsmall
        exact hn ⟨B, D, ⟨c, hB⟩, hBD, hD, hsmall,
          fun x hx y hy e => Finset.mem_filter.mpr ⟨hy, x, hx, e⟩,
          c, hB, fun x hx => ⟨j, by omega, hb x hx⟩⟩
      have hlt : q ^ (j + 1) * w c < ∑ x ∈ D, w x := by
        rw [pow_succ',mul_assoc]
        exact (mul_le_mul_of_nonneg_left hqB hq.le).trans_lt hbig
      refine ⟨D, hBD hB, hD, ?_, hlt.le, fun _ => hlt⟩
      intro y hy
      obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp hy).2
      exact .step (enlarge R hBD (hb x hx)) hy he
  obtain ⟨B, hcB, hBU, hB, _, hb⟩ := aux k le_rfl
  apply (hb hk).not_ge
  have h := Finset.sum_le_sum (s := B) (fun i hi => hmax i (hBU hi))
  rw [Finset.sum_const, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hsize _ hBU c hcB hB) (hw c))

private theorem weightedPhase (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q)
    (U : Finset V) (hsize : ∀ B ⊆ U, ∀ c ∈ B, (∀ x ∈ B, Hops R B c x k) → (B.card : ℝ) ≤ q ^ k) :
    ∃ S ⊆ U, (∑ x ∈ U, w x) ≤ q * (∑ x ∈ S, w x) ∧ Layer R k S := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨∅, by simp, by simp, ∅, by simp⟩
    obtain ⟨B, D, hB, hBD, hDU, hsmall, hboundary, hrad⟩ := weightedGrow R w hw hr U hU k hk q hq hsize
    have hlt : U \ D ⊂ U := Finset.sdiff_ssubset hDU (hB.mono hBD)
    obtain ⟨S, hS, hcard, P, hcov, hgood, hsep⟩ := ih (U \ D) hlt
      (fun T hT => hsize T (hT.trans hlt.1))
    have dis : Disjoint B S := Finset.disjoint_left.mpr fun _ hb hh =>
      (Finset.mem_sdiff.mp (hS hh)).2 (hBD hb)
    have far : ∀ a ∈ B, ∀ b ∈ S, ¬ R a b := by
      intro a ha b hb he
      obtain ⟨hu, hd⟩ := Finset.mem_sdiff.mp (hS hb)
      exact hd (hboundary a ha b hu he)
    refine ⟨B ∪ S, Finset.union_subset (hBD.trans hDU) (hS.trans hlt.1), ?_, insert B P, ?_, ?_, ?_⟩
    · rw [Finset.sum_union dis, mul_add]
      linarith only [hsmall,hcard,Finset.sum_sdiff (f := w) hDU]
    · intro x hx
      rcases Finset.mem_union.mp hx with hb | ht
      · exact ⟨B, Set.mem_insert _ _, hb⟩
      obtain ⟨C, hc, hm⟩ := hcov x ht
      exact ⟨C, Set.mem_insert_of_mem _ hc, hm⟩
    · intro C hc
      rcases Set.mem_insert_iff.mp hc with rfl | hc
      · exact ⟨Finset.subset_union_left, hrad⟩
      exact ⟨(hgood C hc).1.trans Finset.subset_union_right, (hgood C hc).2⟩
    · intro A ha C hc x hx y hy e
      rcases Set.mem_insert_iff.mp ha with ha' | ha' <;>
        rcases Set.mem_insert_iff.mp hc with hc' | hc'
      · exact ha'.trans hc'.symm
      · exact (far x (ha' ▸ hx) y ((hgood _ hc').1 hy) e).elim
      · exact (far y (hc' ▸ hy) x ((hgood _ ha').1 hx) (hs x y e)).elim
      · exact hsep _ ha' _ hc' _ hx _ hy e

private theorem local_layers (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q) (s : ℕ)
    (U : Finset V) (hsize : ∀ B ⊆ U, ∀ c ∈ B, (∀ x ∈ B, Hops R B c x k) → (B.card : ℝ) ≤ q ^ k)
    (hsmall : (U.card : ℝ) * Real.exp (-q⁻¹ * s) < 1) :
    ∃ P : Fin s → Finset V, (∀ i, P i ⊆ U ∧ Layer R k (P i)) ∧ ∀ x ∈ U, ∃ i, x ∈ P i := by
  induction s generalizing U with
  | zero =>
    have hz : U.card < 1 := by simpa using hsmall
    have h := Finset.card_eq_zero.mp (show U.card = 0 by omega)
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [h]⟩
  | succ s ih =>
    obtain ⟨B,hB,hbig,hL⟩ := weightedPhase R (fun _ => 1) (fun _ => zero_le_one) hr hs k hk q hq U hsize
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hbig
    have hcard : ((U \ B).card : ℝ) ≤ U.card * Real.exp (-q⁻¹) := by
      have he := congrArg (fun z : ℕ => (z : ℝ)) (Finset.card_sdiff_add_card_eq_card hB)
      push_cast at he
      have hbound : (U.card : ℝ) * q⁻¹ ≤ B.card := by
        rw [← div_eq_mul_inv]
        exact (div_le_iff₀ hq).mpr (by rw [mul_comm]; exact hbig)
      linarith only [he,hbound,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-q⁻¹)) (Nat.cast_nonneg U.card)]
    have hh : ((U \ B).card : ℝ) * Real.exp (-q⁻¹ * s) < 1 := by
      rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add] at hsmall
      exact (mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-q⁻¹ * s)).le).trans_lt (by linarith only [hsmall])
    obtain ⟨P,hP,hcov⟩ := ih (U \ B) (fun T hT => hsize T (hT.trans Finset.sdiff_subset)) hh
    refine ⟨Fin.cons B P, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hB,hL⟩
      | succ i => exact ⟨(hP i).1.trans Finset.sdiff_subset,(hP i).2⟩
    intro x hx
    by_cases hb : x ∈ B
    · exact ⟨0,hb⟩
    obtain ⟨i,hi⟩ := hcov x (Finset.mem_sdiff.mpr ⟨hx,hb⟩)
    exact ⟨i.succ,hi⟩

private theorem bounded_layers (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (s : ℕ) (X : Finset V)
    (hsize : k * (X.card : ℝ) ^ ((1 : ℝ) / k) ≤ (s : ℝ)) :
    ∃ P : Fin s → Finset V, (∀ i, P i ⊆ X ∧ Layer R k (P i)) ∧ ∀ x ∈ X, ∃ i, x ∈ P i := by
  classical
  obtain ⟨Z, hz, f, hf, hL⟩ := layers R hr hs k hk X
  have hle : Z ≤ s := by exact_mod_cast hz.trans hsize
  refine ⟨fun i => X.filter fun x => f x = i.val, ?_, ?_⟩
  · intro i
    refine ⟨Finset.filter_subset _ _, ?_⟩
    by_cases h : i.val < Z
    · exact hL _ h
    have he : (X.filter fun x => f x = i.val) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      exact h (he ▸ hf x hx)
    simp only [he]
    exact ⟨∅,by simp⟩
  · intro x hx
    exact ⟨⟨f x,(hf x hx).trans_le hle⟩,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩

end Layers

section DiskLayers
variable {V : Type} [DecidableEq V] [Fintype V] (G : WGraph V) (U : Set V) (r : ℝ)

private def Interacts (x y : V) := x = y ∨ ∃ z, z ∈ disk G U r x ∧ z ∈ disk G U r y

private theorem interacts_symm (x y : V) (h : Interacts G U r x y) : Interacts G U r y x := by
  rcases h with h | ⟨z,hx,hy⟩
  · exact Or.inl h.symm
  exact Or.inr ⟨z,hy,hx⟩

private theorem interact_dist (hr : 0 < r) {x y : V} (hx : x ∈ U) (h : Interacts G U r x y) :
    G.distIn U x y ≤ ENNReal.ofReal (2 * r) := by
  rcases h with rfl | ⟨z,hx,hy⟩
  · rw [intrinsic_self G hx]; exact bot_le
  rw [two_mul,ENNReal.ofReal_add hr.le hr.le]
  refine (intrinsic_tri G U x z y).trans (add_le_add ((disk_mem G U r _ _).mp hx) ?_)
  rw [intrinsic_symm]
  exact (disk_mem G U r _ _).mp hy

private noncomputable def spread (B : Finset V) := B.biUnion (disk G U r)

private theorem disk_in_spread {B : Finset V} {x : V} (hx : x ∈ B) :
    disk G U r x ⊆ spread G U r B := fun _ hz => Finset.mem_biUnion.mpr ⟨x,hx,hz⟩

private theorem spread_sub (B : Finset V) : (↑(spread G U r B) : Set V) ⊆ U := by
  intro z hz
  obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hz
  exact disk_sub G U r x hx

private theorem hop_route (hr : 0 < r) {B : Finset V} (hB : (↑B : Set V) ⊆ U)
    {c x : V} {i : ℕ} (h : Hops (Interacts G U r) B c x i) :
    x ∈ B ∧ Route G (↑(spread G U r B)) c x (ENNReal.ofReal (2 * i * r)) := by
  have aux : ∀ y ∈ B, ∀ z ∈ disk G U r y, Route G (↑(spread G U r B)) y z (ENNReal.ofReal r) :=
    fun _ hy _ hz => route_sub G (Finset.coe_subset.mpr (disk_in_spread G U r hy)) le_rfl (disk_route G hz)
  induction h with
  | root hc =>
    refine ⟨hc,.nil,?_,by simp [WGraph.walkWeight]⟩
    have hm : c ∈ disk G U r c := (disk_mem G _ _ _ _).mpr (by rw [intrinsic_self G (hB hc)]; exact bot_le)
    simpa using disk_in_spread G U r hc hm
  | @step a b i _ hb e ih =>
    refine ⟨hb,?_⟩
    rcases e with rfl | ⟨z,ha,hz⟩
    · exact route_sub G (Set.Subset.refl _) (ENNReal.ofReal_le_ofReal (by push_cast; nlinarith)) ih.2
    have hroute := route_add G (aux _ ih.1 z ha) (route_rev G (aux _ hb z hz))
    rw [Nat.cast_succ,show 2 * ((i : ℝ) + 1) * r = 2 * i * r + (r + r) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hr.le hr.le]
    exact route_add G ih.2 hroute

private theorem local_diameter (hr : 0 < r) {B : Finset V} (hB : (↑B : Set V) ⊆ U)
    {k : ℕ} {c : V} (h : ∀ x ∈ B, Hops (Interacts G U r) B c x k) :
    ∀ x ∈ B, ∀ y ∈ B, G.distIn U x y ≤ ENNReal.ofReal (4 * k * r) := by
  intro x hx y hy
  have h₁ := (hop_route G U r hr hB (h x hx)).2
  have h₂ := (hop_route G U r hr hB (h y hy)).2
  have hh := route_add G (route_rev G h₁) h₂
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show 2 * (k : ℝ) * r + 2 * k * r = 4 * k * r by ring] at hh
  exact route_le G (route_sub G (spread_sub G U r B) le_rfl hh)

private theorem make_batch (hr : 0 < r) {k : ℕ} {X : Finset V} (hX : (↑X : Set V) ⊆ U)
    (h : Layer (Interacts G U r) k X) :
    ∃ P, Batch G U ((2 * k - 1) * r) P ∧
      (∀ x ∈ X, ∃ B ∈ P, disk G U r x ⊆ B) ∧
      (∀ B ∈ P, ∀ z ∈ B, ∃ x ∈ X, z ∈ disk G U r x) := by
  obtain ⟨Q,hcov,hgood,hsep⟩ := h
  refine ⟨spread G U r '' Q, ⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨B,hb,rfl⟩
    obtain ⟨hs,c,hc,hpath⟩ := hgood _ hb
    have hu := (Finset.coe_subset.mpr hs).trans hX
    refine ⟨spread_sub G U r B,c,disk_in_spread G U r hc ?_,?_⟩
    · exact (disk_mem G _ _ _ _).mpr (by rw [intrinsic_self G (hu hc)]; exact bot_le)
    intro z hz
    obtain ⟨x,hx,hm⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨i,hi,hops⟩ := hpath x hx
    have ha := (hop_route G U r hr hu hops).2
    have hh := route_sub G (Finset.coe_subset.mpr (disk_in_spread G U r hx)) le_rfl (disk_route G hm)
    refine (route_le G (route_add G ha hh)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hr.le]
    have hle : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · rintro _ ⟨A,ha,rfl⟩ _ ⟨B,hb,rfl⟩ z hz hz'
    obtain ⟨x,hx,h₁⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨y,hy,h₂⟩ := Finset.mem_biUnion.mp hz'
    rw [hsep A ha B hb x hx y hy (Or.inr ⟨z,h₁,h₂⟩)]
  · intro x hx
    obtain ⟨B,hb,hx⟩ := hcov x hx
    exact ⟨_,⟨B,hb,rfl⟩,disk_in_spread G U r hx⟩
  · rintro _ ⟨B,hb,rfl⟩ z hz
    obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp hz
    exact ⟨x,(hgood _ hb).1 hx,hz⟩

private def DiskCover (k s : ℕ) (X : Finset V) :=
  ∃ F : Fin s → Set (Finset V), (∀ i, Batch G U ((2 * k - 1) * r) (F i)) ∧
    ∀ x ∈ X, ∃ i, ∃ B ∈ F i, disk G U r x ⊆ B

private theorem cover_bounded (hr : 0 < r) {k s : ℕ} (hk : 0 < k) {X : Finset V}
    (hX : (↑X : Set V) ⊆ U) (hsize : k * (X.card : ℝ) ^ ((1 : ℝ) / k) ≤ (s : ℝ)) :
    ∃ F : Fin s → Set (Finset V), (∀ i, Batch G U ((2 * k - 1) * r) (F i)) ∧
      (∀ x ∈ X, ∃ i, ∃ B ∈ F i, disk G U r x ⊆ B) ∧
      (∀ i, ∀ B ∈ F i, ∀ z ∈ B, ∃ x ∈ X, z ∈ disk G U r x) := by
  obtain ⟨S,hS,hcov⟩ := bounded_layers (Interacts G U r) (fun _ => Or.inl rfl) (interacts_symm G U r) k hk s X hsize
  choose F hF hgood hsub using fun i => make_batch G U r hr
    ((Finset.coe_subset.mpr (hS i).1).trans hX) (hS i).2
  refine ⟨F,hF,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hcov x hx
    exact ⟨i,hgood i _ hi⟩
  · intro i B hb z hz
    obtain ⟨x,hx,hm⟩ := hsub i B hb z hz
    exact ⟨x,(hS i).1 hx,hm⟩

private theorem cover_local (hr : 0 < r) {k s : ℕ} (hk : 0 < k) {X : Finset V}
    (hX : (↑X : Set V) ⊆ U) {q : ℝ} (hq : 0 < q)
    (hsize : ∀ B ⊆ X, (∀ x ∈ B, ∀ y ∈ B, G.distIn U x y ≤ ENNReal.ofReal (4 * k * r)) →
      (B.card : ℝ) ≤ q ^ k) (hcount : 3 * q * logL (Fintype.card V) ≤ s) : DiskCover G U r k s X := by
  classical
  have hs : (X.card : ℝ) * Real.exp (-q⁻¹ * s) < 1 := by
    rcases X.eq_empty_or_nonempty with he | hx
    · simp [he]
    have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hx).trans_le (Finset.card_le_univ _)
    have hh := exp_bound (n := Fintype.card V) (s := s) (inv_pos.mpr hq) (by
      rw [div_inv_eq_mul]; linarith only [hcount])
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hh
    have h₁ : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hx).trans_le (Finset.card_le_univ _)
    exact (Nat.cast_le.mpr (Finset.card_le_univ X)).trans (by nlinarith)
  obtain ⟨S,hS,hcov⟩ := local_layers (Interacts G U r) (fun _ => Or.inl rfl) (interacts_symm G U r) k hk q hq s X
    (fun B hB _ _ h => hsize B hB (local_diameter G U r hr ((Finset.coe_subset.mpr hB).trans hX) h)) hs
  choose F hF hgood _ using fun i => make_batch G U r hr
    ((Finset.coe_subset.mpr (hS i).1).trans hX) (hS i).2
  refine ⟨F,hF,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := hcov x hx
  exact ⟨i,hgood i _ hi⟩

private theorem cover_bands (hr : 0 < r) {k s : ℕ} (hk : 0 < k) {X : Finset V}
    (hX : (↑X : Set V) ⊆ U) (d : V → ℝ)
    (hd : ∀ x ∈ X, ∀ y ∈ X, Interacts G U r x y → |d x - d y| ≤ 2 * r)
    (hsize : ∀ B ⊆ X, (∀ x ∈ B, ∀ y ∈ B, |d x - d y| ≤ 2 * r) →
      (k : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / k) ≤ s) : DiskCover G U r k (3 * s) X := by
  classical
  let idx := fun x => ⌊d x / (2 * r)⌋
  let Y := fun j : ℤ => X.filter fun x => idx x = j
  have hY : ∀ j, Y j ⊆ X := fun j => Finset.filter_subset _ _
  have hsz : ∀ j, (k : ℝ) * ((Y j).card : ℝ) ^ ((1 : ℝ) / k) ≤ s := by
    intro j
    refine hsize _ (hY j) ?_
    have hi : ∀ x ∈ Y j, (j : ℝ) * (2 * r) ≤ d x ∧ d x < (j + 1 : ℝ) * (2 * r) := by
      intro x hx
      have he := (Finset.mem_filter.mp hx).2
      rw [← he]
      exact ⟨(le_div_iff₀ (by positivity)).mp (Int.floor_le _),
        (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one _)⟩
    intro x hx y hy
    exact abs_le.mpr ⟨by linarith [hi x hx, hi y hy],by linarith [hi x hx,hi y hy]⟩
  choose F hF hcov hsub using fun j => cover_bounded G U r hr hk
    ((Finset.coe_subset.mpr (hY j)).trans hX) (hsz j)
  let I := Fin 3 × Fin s
  let e : I ≃ Fin (3 * s) := Fintype.equivFinOfCardEq (by simp [I])
  let P := fun i : I => {B | ∃ j : ℤ, j % 3 = i.1.val ∧ B ∈ F j i.2}
  refine ⟨fun i => P (e.symm i), ?_, ?_⟩
  · intro i
    refine ⟨?_,?_⟩
    · rintro B ⟨j,_,hb⟩
      exact (hF j _).1 _ hb
    rintro B ⟨j,hj,hb⟩ C ⟨l,hl,hc⟩ z hz hz'
    obtain ⟨x,hx,ha⟩ := hsub j _ B hb z hz
    obtain ⟨y,hy,hb'⟩ := hsub l _ C hc z hz'
    have h₁ := hd x (hY j hx) y (hY l hy) (Or.inr ⟨z,ha,hb'⟩)
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hmod : idx x ≡ idx y [ZMOD ((3 : ℕ) : ℤ)] := by
      rw [hx',hy']; exact hj.trans hl.symm
    have hbin := bin_unique (by positivity : 0 < 2 * r) (m := 3) (R := r)
      (by push_cast; linarith) hmod h₁
    have he : j = l := hx'.symm.trans (hbin.trans hy')
    rw [← he] at hc
    exact (hF j _).2 B hb C hc z hz hz'
  · intro x hx
    obtain ⟨i,B,hb,hs⟩ := hcov (idx x) x (Finset.mem_filter.mpr ⟨hx,rfl⟩)
    let a : Fin 3 := ⟨(idx x % 3).toNat, by omega⟩
    refine ⟨e (a,i),B,?_,hs⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨idx x,by change idx x % 3 = ((idx x % 3).toNat : ℤ); omega,hb⟩

end DiskLayers

private theorem root_bound {k : ℕ} (hk : 0 < k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ 10 * k * y) : x ≤ (32 * y ^ ((1 : ℝ) / k)) ^ k := by
  have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have h2 : (10 : ℝ) ≤ 16 ^ k := by
    have h' := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) hk
    norm_num at h'
    linarith
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hy hk.ne', show (32 : ℝ) = 16 * 2 by norm_num,mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity)) hy)

private theorem bin_bound {V : Type} [Fintype V] [DecidableEq V]
    (c : ℕ) (f : Fin c → V → ℝ) (X : Fin c → Finset V) (w R : ℝ) (hw : 0 < w) (b : ℕ)
    (hb : 0 < b) (hwide : 2 * R ≤ ((b : ℝ) - 1) * w)
    (hu : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, ⌊f i x / w⌋ = ⌊f i y / w⌋ → x = y)
    (B : Finset V) (hB : B ⊆ Finset.univ.biUnion X)
    (hdiam : ∀ i, ∀ x ∈ B, x ∈ X i → ∀ y ∈ B, y ∈ X i → |f i x - f i y| ≤ 2 * R) :
    B.card ≤ c * b := by
  classical
  let Y := fun i => B ∩ X i
  have hs : B ⊆ Finset.univ.biUnion Y := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := Finset.mem_biUnion.mp (hB hx)
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_inter.mpr ⟨hx,hx'⟩⟩
  have h₀ : (0 : ℤ) < b := by exact_mod_cast hb
  have hl : ∀ i, (Y i).card ≤ b := by
    intro i
    let g := fun x : V => (⌊f i x / w⌋ % b).toNat
    have hinj : Set.InjOn g (Y i) := by
      intro x hx y hy he
      obtain ⟨hx,hxi⟩ := Finset.mem_inter.mp hx
      obtain ⟨hy,hyi⟩ := Finset.mem_inter.mp hy
      have hmod : ⌊f i x / w⌋ ≡ ⌊f i y / w⌋ [ZMOD (b : ℤ)] := by
        unfold g at he
        unfold Int.ModEq
        have := Int.emod_nonneg ⌊f i x / w⌋ h₀.ne'
        have := Int.emod_nonneg ⌊f i y / w⌋ h₀.ne'
        omega
      exact hu i x hxi y hyi (bin_unique hw hwide hmod (hdiam i x hx hxi y hy hyi))
    refine (Finset.card_le_card_of_injOn (s := Y i) (t := Finset.range b) g ?_ hinj).trans_eq (Finset.card_range _)
    intro x _
    apply Finset.mem_range.mpr
    unfold g
    have := Int.emod_lt_of_pos ⌊f i x / w⌋ h₀
    omega
  refine ((Finset.card_le_card hs).trans Finset.card_biUnion_le).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)

private theorem bin_size (k c π : ℕ) (hk : 0 < k) (hc : c ≤ π) {Δ ε : ℝ}
    (hΔ : 0 < Δ) (he : 0 < ε) :
    ∃ b : ℕ, 0 < b ∧ 4 * k * ((1 + ε) * Δ) ≤ ((b : ℝ) - 1) * (ε * Δ) ∧
      (c : ℝ) * b ≤ 10 * k * ((π : ℝ) / min ε 1) := by
  let a := min ε 1
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a ≤ ε := min_le_left _ _
  have h₂ : a ≤ 1 := min_le_right _ _
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let b := ⌈8 * (k : ℝ) / a⌉₊
  have hlo : 8 * (k : ℝ) ≤ b * a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hhi : (b : ℝ) < 8 * k / a + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨b+1,by omega,?_,?_⟩
  · push_cast
    have hpos : 0 ≤ (b : ℝ) * (ε - a) := by exact mul_nonneg (by positivity) (by linarith)
    have hh : 4 * (k : ℝ) * (1 + ε) ≤ b * ε := by
      have haux : 4 * (k : ℝ) * ((1 + ε) * a) ≤ 8 * k * ε := by
        have hsmall : (1 + ε) * a ≤ 2 * ε := by nlinarith
        linarith only [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 4 * (k : ℝ) by positivity)]
      apply le_of_mul_le_mul_right _ ha
      linarith only [haux, mul_le_mul_of_nonneg_right hlo he.le]
    linarith only [mul_le_mul_of_nonneg_right hh hΔ.le]
  · push_cast
    have hle : (b : ℝ) + 1 ≤ 10 * k / a := by
      apply (le_div_iff₀ ha).mpr
      field_simp at hhi
      linarith
    exact (mul_le_mul (Nat.cast_le.mpr hc) hle (by positivity) (by positivity)).trans_eq (by
      unfold a
      ring)

private theorem stage_net {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (U : Set V)
    (Δ ε : ℝ) (hΔ : 0 < Δ) (he : 0 < ε) (k π c : ℕ) (hk : 0 < k) (hc : c ≤ π)
    (Q : Fin c → Set V) (tree : Bool) {ρ : Option V}
    (hh : ∀ j, IsShortestPathSet G U (Q j) ρ ∧ (tree = true → ρ ≠ none)) :
    let r := (1 + ε) * Δ
    let q := 32 * ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k)
    ∃ X : Finset V, (↑X : Set V) ⊆ U ∧
      (∀ A : Finset V, (↑A : Set V) ⊆ U → Tight G Δ A → (∃ j, ∃ x ∈ A, x ∈ Q j) →
        ∃ z ∈ X, A ⊆ disk G U r z) ∧
      (∀ B ⊆ X, (∀ x ∈ B, ∀ y ∈ B, G.distIn U x y ≤ ENNReal.ofReal (4 * k * r)) → (B.card : ℝ) ≤ q ^ k) ∧
      (tree = true → ∃ d : V → ℝ,
        (∀ x ∈ X, ∀ y ∈ X, Interacts G U r x y → |d x - d y| ≤ 2 * r) ∧
        ∀ B ⊆ X, (∀ x ∈ B, ∀ y ∈ B, |d x - d y| ≤ 2 * r) → (B.card : ℝ) ≤ q ^ k) := by
  classical
  intro r q
  let w := ε * Δ
  have hw : 0 < w := by unfold w; positivity
  have hr : 0 < r := by unfold r; positivity
  choose f z hcoord hroot hsub hz using fun i => near_centers G (hh i).1 w hw
  let N := fun i => Finset.univ.filter fun x => x ∈ Q i ∧ z i ⌊f i x / w⌋ = x
  let X := Finset.univ.biUnion N
  have hs : (↑X : Set V) ⊆ U := by
    intro x hx
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hx
    exact hsub i (Finset.mem_filter.mp h).2.1
  have hn : ∀ i, ∀ x ∈ N i, x ∈ Q i := fun _ _ hx => (Finset.mem_filter.mp hx).2.1
  have hu : ∀ i, ∀ x ∈ N i, ∀ y ∈ N i, ⌊f i x / w⌋ = ⌊f i y / w⌋ → x = y := by
    intro i x hx y hy h
    exact (Finset.mem_filter.mp hx).2.2.symm.trans ((congrArg (z i) h).trans (Finset.mem_filter.mp hy).2.2)
  obtain ⟨b,hb,hwide,hsize⟩ := bin_size k c π hk hc hΔ he
  have hbound : ∀ B ⊆ X, (∀ i, ∀ x ∈ B, x ∈ N i → ∀ y ∈ B, y ∈ N i → |f i x - f i y| ≤ 4 * k * r) →
      (B.card : ℝ) ≤ q ^ k := by
    intro B hB hdiam
    have h' : 2 * (2 * k * r) = 4 * k * r := by ring
    have h := bin_bound c f N w (2 * k * r) hw b hb (by rw [h']; exact hwide) hu B hB (by rw [h']; exact hdiam)
    apply root_bound hk (by positivity) (by positivity)
    refine le_trans ?_ hsize
    exact_mod_cast h
  refine ⟨X,hs,?_,?_,?_⟩
  · rintro A hA ht ⟨j,x,hx,hx'⟩
    obtain ⟨h₁,h₂,h₃⟩ := hz j x hx'
    let y := z j ⌊f j x / w⌋
    have hy : y ∈ N j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, congrArg (z j) h₂⟩
    refine ⟨y,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hy⟩,?_⟩
    intro v hv
    apply (disk_mem G U r y v).mpr
    rw [show r = w + Δ by unfold r w; ring, ENNReal.ofReal_add hw.le hΔ.le]
    exact (intrinsic_tri G U y x v).trans (add_le_add h₃ (route_le G (route_sub G hA le_rfl (ht x hx v hv))))
  · intro B hB hdiam
    apply hbound B hB
    intro i x hx hxi y hy hyi
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((hcoord i x (hn i x hxi) y (hn i y hyi)).symm.trans_le (hdiam x hx y hy))
  · intro htree
    cases ρ with
    | none =>
      have hem : ∀ x, x ∉ X := by
        intro x hx
        obtain ⟨i,_⟩ := Finset.mem_biUnion.mp hx
        exact (hh i).2 htree rfl
      refine ⟨fun _ => 0,fun x hx => (hem x hx).elim,?_⟩
      intro B hB _
      exact hbound _ hB (fun _ x hx => (hem x (hB hx)).elim)
    | some a =>
      let d := fun x => (G.distIn U a x).toReal
      have hf : ∀ x ∈ X, G.distIn U a x ≠ ∞ := by
        intro x hx
        obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
        exact (hroot i a rfl x (hn _ _ hi)).2
      have hle : ∀ x ∈ X, ∀ y ∈ X, Interacts G U r x y → d y ≤ d x + 2 * r := by
        intro x hx y hy hxy
        have hc := interact_dist G U r hr (hs hx) hxy
        have h := (intrinsic_tri G U a x y).trans (add_le_add le_rfl hc)
        have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf _ hx,ENNReal.ofReal_ne_top⟩) h
        rw [ENNReal.toReal_add (hf _ hx) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at ht
        exact ht
      refine ⟨d,?_,?_⟩
      · intro x hx y hy hxy
        have h₁ := hle x hx y hy hxy
        have h₂ := hle y hy x hx (interacts_symm _ _ _ _ _ hxy)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      intro B hB hdiam
      apply hbound B hB
      intro i x hx hxi y hy hyi
      rw [(hroot i a rfl x (hn _ _ hxi)).1, (hroot i a rfl y (hn _ _ hyi)).1]
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact (hdiam x hx y hy).trans (by nlinarith)

private noncomputable def stage_count (n k π : ℕ) (ε : ℝ) (tree : Bool) : ℕ :=
  let q := 32 * ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k)
  if tree then 3 * ⌈k * q⌉₊ else ⌈3 * q * logL n⌉₊

private theorem stage_count_le (n k π : ℕ) (ε : ℝ) (tree : Bool) (hk : 0 < k) (he : 0 < ε) :
    (stage_count n k π ε tree : ℝ) ≤
      192 * (if tree then (k : ℝ) else logL n) * ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k) := by
  rcases Nat.eq_zero_or_pos π with rfl | hp
  · cases tree <;> simp [stage_count,Real.zero_rpow (show (k : ℝ)⁻¹ ≠ 0 by positivity)]
  let a := ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k)
  have ha : 1 ≤ a := Real.one_le_rpow ((le_div_iff₀ (by positivity)).mpr
    (by rw [one_mul]; exact (min_le_right _ _).trans (by exact_mod_cast hp))) (by positivity)
  have hlog : 1 ≤ logL n := le_max_left _ _
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  cases tree with
  | false =>
    change (⌈3 * (32 * a) * logL n⌉₊ : ℝ) ≤ 192 * logL n * a
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * (32 * a) * logL n)).le.trans
      (by linarith [one_le_mul_of_one_le_of_one_le hlog ha])
  | true =>
    change ((3 * ⌈k * (32 * a)⌉₊ : ℕ) : ℝ) ≤ 192 * k * a
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) * (32 * a)),
      one_le_mul_of_one_le_of_one_le hk' ha]

private theorem stage_batches {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (U : Set V)
    (Δ ε : ℝ) (hΔ : 0 < Δ) (he : 0 < ε) (k π c : ℕ) (hk : 0 < k) (hc : c ≤ π)
    (Q : Fin c → Set V) (tree : Bool) {ρ : Option V}
    (hh : ∀ j, IsShortestPathSet G U (Q j) ρ ∧ (tree = true → ρ ≠ none)) :
    ∃ F : Fin (stage_count (Fintype.card V) k π ε tree) → Set (Finset V),
      (∀ i, Batch G U ((2 * k - 1) * ((1 + ε) * Δ)) (F i)) ∧
      ∀ A : Finset V, (↑A : Set V) ⊆ U → Tight G Δ A → (∃ j, ∃ x ∈ A, x ∈ Q j) → Captures F A := by
  classical
  by_cases hp : π = 0
  · have hc' : c = 0 := by omega
    subst c
    exact ⟨fun _ => ∅, fun _ => batch_empty _ _ _, fun _ _ _ ⟨i,_⟩ => i.elim0⟩
  let q := 32 * ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k)
  have hq : 0 < q := by unfold q; positivity
  let r := (1 + ε) * Δ
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨X,hX,hnet,hsize,hroot⟩ := stage_net G U Δ ε hΔ he k π c hk hc Q tree hh
  have hd : DiskCover G U r k (stage_count (Fintype.card V) k π ε tree) X := by
    cases tree with
    | false => exact cover_local G U r hr hk hX hq hsize (Nat.le_ceil _)
    | true =>
      obtain ⟨d,hd,hb⟩ := hroot rfl
      refine cover_bands G U r hr hk hX d hd ?_
      intro B hB hdiam
      have hh := Real.rpow_le_rpow (Nat.cast_nonneg _) (hb B hB hdiam) (by positivity : 0 ≤ (1 : ℝ) / k)
      change (B.card : ℝ) ^ ((1 : ℝ) / k) ≤ (q ^ k) ^ ((1 : ℝ) / k) at hh
      rw [one_div,Real.pow_rpow_inv_natCast hq.le hk.ne'] at hh
      change (k : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / k) ≤ (⌈k * q⌉₊ : ℝ)
      rw [one_div]
      exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans (Nat.le_ceil _)
  obtain ⟨F,hF,hgood⟩ := hd
  refine ⟨F,hF,?_⟩
  intro A hA ht hm
  obtain ⟨z,hz,hs⟩ := hnet A hA ht hm
  obtain ⟨i,B,hb,hle⟩ := hgood z hz
  exact ⟨i,B,hb,hs.trans hle⟩

private theorem path_cut {V : Type} [Fintype V] [DecidableEq V] {G : WGraph V}
    {ℓ π : ℕ} {tree : Bool} (hg : IsLPiPathSeparable G ℓ π tree)
    (Δ ε : ℝ) (hΔ : 0 < Δ) (he : 0 < ε) (k : ℕ) (hk : 0 < k) :
    LocalCut G Δ (((2 * k - 1) * (1 + ε)) * Δ)
      (ℓ * stage_count (Fintype.card V) k π ε tree) := by
  classical
  intro U
  let H := region G U
  obtain ⟨c,hc,Q,hq,hs⟩ := hg U H (region_sub G U)
  let W := fun i : Fin ℓ => U \ ⋃ (i' : Fin ℓ) (_ : i' < i), ⋃ j, Q i' j
  let s := stage_count (Fintype.card V) k π ε tree
  choose ρ hpaths using hq
  choose F hF hcov using fun i => stage_batches H (W i) Δ ε hΔ he k π (c i) hk (hc i) (Q i) tree (hpaths i)
  let e : Fin ℓ × Fin s ≃ Fin (ℓ * s) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨_,balanced_back G hs, fun j => F (e.symm j).1 (e.symm j).2, ?_,?_⟩
  · intro j
    rw [mul_assoc]
    refine region_batch G ⟨?_,(hF _ _).2⟩
    intro B hb
    have h := (hF _ _).1 B hb
    exact ⟨fun _ hx => (h.1 hx).1, h.2⟩
  rintro A hA ht ⟨x,hx,hx'⟩
  simp only [Set.mem_iUnion] at hx'
  obtain ⟨i,j,hij⟩ := hx'
  let J := Finset.univ.filter fun k : Fin ℓ => ∃ l, ∃ y ∈ A, y ∈ Q k l
  have hn : J.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,x,hx,hij⟩⟩
  let k' := J.min' hn
  have hmeet := (Finset.mem_filter.mp (J.min'_mem hn)).2
  have hw : (↑A : Set V) ⊆ W k' := by
    intro y hy
    refine ⟨hA hy,?_⟩
    simp only [Set.mem_iUnion]
    rintro ⟨i,hi,j,hj⟩
    exact hi.not_ge (J.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,y,hy,hj⟩))
  obtain ⟨a,B,hb,hsub⟩ := hcov k' A hw (region_tight G hA ht) hmeet
  exact ⟨e (k',a),B,by simpa using hb,hsub⟩

private theorem cut_result {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V)
    (Δ α size : ℝ) (hΔ : 0 < Δ) (m : ℕ) (hm : (m : ℝ) * logL (Fintype.card V) ≤ size)
    (hcut : ∀ d : ℝ, 0 < d → LocalCut G d (α * d) m) :
    (∃ s : ℕ, (s : ℝ) ≤ size ∧ ∃ P : Fin s → Finpartition (Finset.univ : Finset V),
      IsPairwiseCover G true Δ α P) ∧
    (∃ s : ℕ, (s : ℝ) ≤ size ∧ ∃ P : Fin s → Finpartition (Finset.univ : Finset V),
      IsNeighborhoodCover G true Δ (2 * α) P) := by
  constructor
  · obtain ⟨s,hs,P,hr,ht⟩ := cuts_to_layers hΔ (hcut Δ hΔ)
    exact ⟨s,hs.trans hm,P,(from_tight hΔ hr ht).1⟩
  · have h : 0 < 2 * Δ := by positivity
    obtain ⟨s,hs,P,hr,ht⟩ := cuts_to_layers h (hcut _ h)
    exact ⟨s,hs.trans hm,P,by simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using (from_tight h hr ht).2⟩

section MetricFacts
variable {V : Type} (G : WGraph V)

private theorem graph_symm (x y : V) : G.dist x y = G.dist y x := by
  have aux : ∀ a b, G.dist a b ≤ G.dist b a := by
    intro a b
    refine le_iInf fun p => iInf_le_of_le p.reverse ?_
    simp [WGraph.walkWeight]
  exact le_antisymm (aux x y) (aux y x)

private theorem graph_triangle (x y z : V) : G.dist x z ≤ G.dist x y + G.dist y z := by
  unfold WGraph.dist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => iInf_le_of_le (p.append q) ?_
  simp [WGraph.walkWeight]

private theorem self_minor : WMinor G G := by
  refine ⟨fun x => {x}, ?_, ?_, ?_⟩
  · intro a
    exact ⟨Set.singleton_nonempty a, SimpleGraph.Connected.of_subsingleton⟩
  · intro a b h
    simpa using h
  · intro a b h
    exact ⟨a, rfl, b, rfl, h, rfl⟩

end MetricFacts

section Light
open SimpleGraph
variable {V : Type} (G : WGraph V)

private def light (d : ℝ) : SimpleGraph V where
  Adj x y := G.graph.Adj x y ∧ G.w s(x, y) ≤ d
  symm := ⟨fun _ _ e => ⟨e.1.symm, by rw [Sym2.eq_swap]; exact e.2⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

private theorem graph_min [Fintype V] {x y : V} {d : ℝ≥0∞}
    (h : G.dist x y ≤ d) (hd : d ≠ ∞) : ∃ p : G.graph.Walk x y, G.walkWeight p ≤ d := by
  have hall : G.distIn Set.univ x y ≤ d := by simpa [WGraph.distIn, WGraph.dist] using h
  obtain ⟨p, _, hp⟩ := route_min G hall hd
  exact ⟨p, hp⟩

private theorem graph_sep [Fintype V] (x y : V) (h : G.dist x y = 0) : x = y := by
  obtain ⟨p, hp⟩ := graph_min G h.le ENNReal.zero_ne_top
  cases p with
  | nil => rfl
  | cons e p =>
    have hpos := ENNReal.ofReal_pos.mpr (G.w_pos _ (G.graph.mem_edgeSet.mpr e))
    simp only [WGraph.walkWeight, Walk.edges_cons, List.map_cons, List.sum_cons] at hp
    exact (hpos.not_ge ((le_add_right le_rfl).trans hp)).elim

private theorem light_path [Fintype V] {d : ℝ} (hd : 0 ≤ d) {x y : V}
    (h : G.dist x y ≤ ENNReal.ofReal d) :
    ∃ p : (light G d).Walk x y, (p.edges.map fun e => ENNReal.ofReal (G.w e)).sum ≤ ENNReal.ofReal d := by
  obtain ⟨p, hp⟩ := graph_min G h ENNReal.ofReal_ne_top
  have hm : ∀ e ∈ p.edges, e ∈ (light G d).edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      exact ⟨p.edges_subset_edgeSet he, (ENNReal.ofReal_le_ofReal_iff hd).mp
        ((List.le_sum_of_mem (List.mem_map_of_mem he)).trans hp)⟩
  exact ⟨p.transfer _ hm, by rw [Walk.edges_transfer]; exact hp⟩

private theorem small_component [Fintype V] {d : ℝ} (hd : 0 ≤ d) {x y : V}
    (h : (light G d).Reachable x y) : G.dist x y ≤ ENNReal.ofReal (Fintype.card V * d) := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  have hle : light G d ≤ G.graph := fun _ _ h => h.1
  refine iInf_le_of_le (p.mapLe hle) ?_
  rw [WGraph.walkWeight, Walk.edges_mapLe_eq_edges]
  have hwt : ∀ e ∈ p.edges, ENNReal.ofReal (G.w e) ≤ ENNReal.ofReal d := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      have h : (light G d).Adj a b := p.edges_subset_edgeSet he
      exact ENNReal.ofReal_le_ofReal h.2
  refine (List.sum_le_sum (g := fun _ => ENNReal.ofReal d) hwt).trans ?_
  rw [List.map_const', List.sum_replicate, Walk.length_edges, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact mul_le_mul' (Nat.cast_le.mpr hp.length_lt.le) le_rfl

end Light

private theorem pad {m M : ℕ} (hm : 0 < m) (h : m ≤ M) :
    ∃ f : Fin M → Fin m, Function.Surjective f := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact ⟨Function.invFun (Fin.castLE h), (Function.leftInverse_invFun (Fin.castLE_injective h)).surjective⟩

private def Gap (n ε t d : ℝ) : Prop := 128 * n ^ 5 * t ≤ ε * d

private theorem periods (n ε : ℝ) (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ 90 * ε⁻¹ * logL n ∧
      (n ^ 2 ≤ K ∨ 128 * n ^ 5 ≤ ε * (1 + ε / 4) ^ K) := by
  let a := ⌈4 / ε⌉₊
  let b := ⌈10 + 7 * logL n⌉₊
  have hl : 1 ≤ logL n := le_max_left _ _
  have ha : 4 / ε ≤ a := Nat.le_ceil _
  have hb : 10 + 7 * logL n ≤ b := Nat.le_ceil _
  have ha' : 0 < (a : ℝ) := lt_of_lt_of_le (by positivity) ha
  have hb' : 1 ≤ (b : ℝ) := by linarith
  have ha₁ : (a : ℝ) ≤ 5 * ε⁻¹ := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 4 / ε by positivity)
    unfold a
    rw [← div_eq_mul_inv]
    field_simp at h ⊢
    linarith
  have hb₁ : (b : ℝ) ≤ 18 * logL n := by
    have h : (b : ℝ) < 10 + 7 * logL n + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  refine ⟨a * b, Nat.mul_pos (by exact_mod_cast ha') (by exact_mod_cast hb'), ?_, ?_⟩
  · rw [Nat.cast_mul]
    refine (mul_le_mul ha₁ hb₁ (by positivity) (by positivity)).trans_eq ?_
    ring
  by_cases h : n ^ 2 ≤ ((a * b : ℕ) : ℝ)
  · exact Or.inl h
  right
  rw [Nat.cast_mul] at h
  have hnε : 1 ≤ ε * n ^ 2 := by
    have h₁ := (div_le_iff₀ he).mp ha
    have h₂ : (a : ℝ) ≤ n ^ 2 := (le_mul_of_one_le_right ha'.le hb').trans (le_of_not_ge h)
    nlinarith
  have htwo : (2 : ℝ) ≤ (1 + ε / 4) ^ a := by
    have h₁ := (div_le_iff₀ he).mp ha
    exact le_trans (by linarith) (one_add_mul_le_pow (by linarith) _)
  have hlarge : 128 * n ^ 7 ≤ (2 : ℝ) ^ b := by
    have hn₀ : 0 < n := by linarith
    have h₀ : n ≤ (2 : ℝ) ^ (logL n) :=
      (Real.logb_le_iff_le_rpow (by norm_num) hn₀).mp (le_max_right _ _)
    calc
      128 * n ^ 7 ≤ (2 : ℝ) ^ 10 * ((2 : ℝ) ^ (logL n)) ^ 7 := by gcongr <;> norm_num
      _ = (2 : ℝ) ^ (10 + 7 * logL n) := by
        rw [Real.rpow_add (by norm_num), mul_comm (7 : ℝ)]
        norm_cast
        rw [← Real.rpow_mul_natCast (by norm_num)]
        norm_num
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
  calc
    128 * n ^ 5 ≤ 128 * n ^ 5 * (ε * n ^ 2) := le_mul_of_one_le_right (by positivity) hnε
    _ = ε * (128 * n ^ 7) := by ring
    _ ≤ ε * (1 + ε / 4) ^ (a * b) := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (hlarge.trans (pow_le_pow_left₀ (by norm_num) htwo _)) he.le

private theorem split_scales (n ε : ℝ) (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1)
    (D : Finset ℝ) (hD : ∀ d ∈ D, 0 < d) (hcard : (D.card : ℝ) ≤ n ^ 2) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ 90 * ε⁻¹ * logL n ∧ ∃ S : Fin K → Finset ℝ,
      (∀ i, ∀ d ∈ S i, 0 < d ∧ ∀ t ∈ S i, t < d → Gap n ε t d) ∧
      ∀ d ∈ D, ∃ i, ∃ a ∈ S i, d ≤ a ∧ a ≤ (1 + ε / 4) * d := by
  classical
  obtain ⟨K, hk, hk', hsep⟩ := periods n ε hn he he'
  let b := 1 + ε / 4
  have hb : 1 < b := by unfold b; linarith
  have hb' := one_pos.trans hb
  let j := fun x : ↥D => ⌈Real.logb b x.val⌉
  let r := fun x : ↥D => b ^ (j x : ℝ)
  have colors : ∃ c : ↥D → Fin K, ∀ x y, c x = c y → r x < r y → Gap n ε (r x) (r y) := by
    rcases hsep with h | h
    · have hle : Fintype.card ↥D ≤ K := by
        rw [Fintype.card_coe]
        exact_mod_cast hcard.trans h
      refine ⟨fun x => Fin.castLE hle (Fintype.equivFin _ x), ?_⟩
      intro x y hxy hlt
      have heq := (Fintype.equivFin _).injective (Fin.castLE_injective hle hxy)
      exact (hlt.ne (congrArg r heq)).elim
    have hk₀ : (0 : ℤ) < K := by exact_mod_cast hk
    let c : ↥D → Fin K := fun x => ⟨(j x % K).toNat, by
      have := Int.emod_lt_of_pos (j x) hk₀
      omega⟩
    refine ⟨c, ?_⟩
    intro x y hxy hlt
    have hj : j x < j y := by
      by_contra! hz
      exact hlt.not_ge (Real.rpow_le_rpow_of_exponent_le hb.le (by exact_mod_cast hz))
    have heq : j x ≡ j y [ZMOD (K : ℤ)] := by
      have hval : (j x % K).toNat = (j y % K).toNat := congrArg Fin.val hxy
      have hx := Int.emod_nonneg (j x) hk₀.ne'
      have hy := Int.emod_nonneg (j y) hk₀.ne'
      unfold Int.ModEq
      omega
    have hkxy := Int.le_of_dvd (sub_pos.mpr hj) heq.dvd
    have hrd : b ^ K * r x ≤ r y := by
      unfold r
      rw [← Real.rpow_natCast, ← Real.rpow_add hb']
      apply Real.rpow_le_rpow_of_exponent_le hb.le
      exact_mod_cast (show (K : ℤ) + j x ≤ j y by omega)
    unfold Gap
    refine (mul_le_mul_of_nonneg_right h (show 0 ≤ r x from Real.rpow_nonneg hb'.le _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hrd he.le
  obtain ⟨c, hc⟩ := colors
  let S := fun i => (Finset.univ.filter fun x => c x = i).image r
  refine ⟨K, hk, hk', S, ?_, ?_⟩
  · intro i d hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    refine ⟨Real.rpow_pos_of_pos hb' _, ?_⟩
    intro t ht hlt
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact hc x y ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hlt
  · intro d hd
    let x : ↥D := ⟨d, hd⟩
    have hpos := hD d hd
    refine ⟨c x, r x, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩,
      (Real.logb_le_iff_le_rpow hb hpos).mp (Int.le_ceil _), ?_⟩
    have h := Real.rpow_le_rpow_of_exponent_le hb.le (Int.ceil_lt_add_one (Real.logb b d)).le
    rw [Real.rpow_add hb', Real.rpow_logb hb' hb.ne' hpos, Real.rpow_one, mul_comm d] at h
    exact h

private theorem Gap.small {n ε t d : ℝ} (h : Gap n ε t d) (hn : 1 ≤ n) (ht : 0 ≤ t) :
    n * t ≤ n ^ 5 * t ∧ 128 * (n * t) ≤ ε * d := by
  have hpow : n ≤ n ^ 5 := by simpa using pow_le_pow_right₀ hn (by decide : 1 ≤ 5)
  have hle := mul_le_mul_of_nonneg_right hpow ht
  exact ⟨hle, le_trans (by linarith only [hle]) h⟩

private theorem Gap.le {n ε t d : ℝ} (h : Gap n ε t d) (hn : 1 ≤ n) (ht : 0 ≤ t)
    (hd : 0 < d) (he : ε ≤ 1) : t ≤ d := by
  have h₁ := (h.small hn ht).2
  have h₂ := le_mul_of_one_le_left ht hn
  nlinarith

section ScaleAssembly
variable {V X : Type} [Fintype V] (G : WGraph V) (cost : X → V → V → ℝ≥0∞)
    (ramsey : Bool) (α ε : ℝ) (M : ℕ)

private def Service (F : Fin M → X) (d : ℝ) : Prop :=
  (∀ x y, G.dist x y ≤ ENNReal.ofReal d →
    ∃ i, cost (F i) x y ≤ ENNReal.ofReal ((1 + ε / 4) * α * d)) ∧
  (ramsey = true → ∀ x, ∃ i, ∀ y, G.dist x y ≤ ENNReal.ofReal d →
    cost (F i) x y ≤ ENNReal.ofReal ((1 + ε / 4) * α * d))

private def Upgrade (ok : ℝ → X → Prop) : Prop :=
  ∀ t d : ℝ, 0 ≤ t → 0 < d → Gap (Fintype.card V) ε t d →
    ∀ F : Fin M → X, (∀ i, ok t (F i)) → ∃ T : Fin M → X,
      (∀ i, ok d (T i)) ∧ Service G cost ramsey α ε M T d ∧
      ∀ i u v, G.dist u v ≤ ENNReal.ofReal t → cost (T i) u v ≤ cost (F i) u v

private theorem one_chain (ok : ℝ → X → Prop) (base : X) (hbase : ok 0 base)
    (step : Upgrade G cost ramsey α ε M ok) (S : Finset ℝ)
    (hs : ∀ d ∈ S, 0 < d ∧ ∀ t ∈ S, t < d → Gap (Fintype.card V) ε t d) (he : 0 < ε) :
    ∃ (t : ℝ) (F : Fin M → X), (t = 0 ∨ t ∈ S) ∧ 0 ≤ t ∧
      (∀ i, ok t (F i)) ∧ ∀ d ∈ S, d ≤ t ∧ Service G cost ramsey α ε M F d := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨0, fun _ => base, Or.inl rfl, le_rfl, fun _ => hbase, by simp⟩
  | insert d S hd ih =>
    obtain ⟨t, F, ht, ht₀, hF, hservice⟩ := ih (fun x hx =>
      ⟨(hs x (Finset.mem_insert_of_mem hx)).1,
        fun y hy => (hs _ (Finset.mem_insert_of_mem hx)).2 y (Finset.mem_insert_of_mem hy)⟩)
    obtain ⟨hd₀, hgap⟩ := hs d (Finset.mem_insert_self _ _)
    have hsep : Gap (Fintype.card V) ε t d := by
      rcases ht with rfl | ht
      · unfold Gap
        rw [mul_zero]
        positivity
      exact hgap _ (Finset.mem_insert_of_mem ht) (hd _ ht)
    obtain ⟨T, hT, hg, hle⟩ := step t d ht₀ hd₀ hsep F hF
    refine ⟨d, T, Or.inr (Finset.mem_insert_self _ _), hd₀.le, hT, ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨le_rfl, hg⟩
    obtain ⟨hrt, hp, hn⟩ := hservice r hr
    refine ⟨(hd _ hr).le, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨i, hi⟩ := hp _ _ hxy
      exact ⟨i, (hle i x y (hxy.trans (ENNReal.ofReal_le_ofReal hrt))).trans hi⟩
    · intro h x
      obtain ⟨i, hi⟩ := hn h x
      exact ⟨i, fun y hxy => (hle i x y (hxy.trans (ENNReal.ofReal_le_ofReal hrt))).trans (hi y hxy)⟩

private theorem assemble (ok : ℝ → X → Prop) (good : X → Prop) (base : X) (hbase : ok 0 base)
    (step : Nonempty V → Upgrade G cost ramsey α ε M ok)
    (hout : ∀ t A, ok t A → good A ∧ ∀ x, cost A x x = 0)
    (hM : Nonempty V → 0 < M) (he : 0 < ε) (he' : ε ≤ 1) (ha : 1 ≤ α)
    (hzero : ∀ x y, G.dist x y = 0 → x = y) :
    ∃ m : ℕ, (m : ℝ) ≤ 90 * M * ε⁻¹ * logL (Fintype.card V) ∧ ∃ F : Fin m → X,
      (∀ i, good (F i)) ∧
      (∀ x y, ∃ i, cost (F i) x y ≤ ENNReal.ofReal ((1 + ε) * α) * G.dist x y) ∧
      (ramsey = true → ∀ x, ∀ Δ : ℝ, 0 < Δ → ∃ i, ∀ y, G.dist x y ≤ ENNReal.ofReal Δ →
        cost (F i) x y ≤ ENNReal.ofReal ((1 + ε) * α * Δ)) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    refine ⟨0, ?_, Fin.elim0, fun i => i.elim0, fun x => isEmptyElim x, fun _ x => isEmptyElim x⟩
    rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))
  | inr h =>
    have hm := hM h
    have hn : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    let D := (Finset.univ.image fun e : V × V => (G.dist e.1 e.2).toReal).filter (0 < ·)
    have hmem : ∀ x y, x ≠ y → G.dist x y ≠ ∞ → (G.dist x y).toReal ∈ D := by
      intro x y hne hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x,y), Finset.mem_univ _, rfl⟩,
        ENNReal.toReal_pos (mt (hzero x y) hne) hf⟩
    have hcard : (D.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      have hl : D.card ≤ (Finset.univ : Finset (V × V)).card :=
        (Finset.card_filter_le _ _).trans Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_prod] at hl
      rw [sq]
      exact_mod_cast hl
    obtain ⟨K, hk, hsize, S, hs, hcov⟩ := split_scales _ ε hn he he' D
      (fun _ hx => (Finset.mem_filter.mp hx).2) hcard
    choose t F _ _ hF hserv using fun i => one_chain G cost ramsey α ε M ok base hbase (step h) (S i) (hs i) he
    let e : Fin K × Fin M ≃ Fin (K * M) := Fintype.equivFinOfCardEq (by simp)
    let T := fun j => F (e.symm j).1 (e.symm j).2
    let j₀ := e (⟨0, hk⟩, ⟨0, hm⟩)
    have hcost : ∀ j, good (T j) ∧ ∀ x, cost (T j) x x = 0 := fun j => hout _ _ (hF _ _)
    have hround : ∀ d ≥ (0 : ℝ), ∀ a ≤ (1 + ε / 4) * d,
        ENNReal.ofReal ((1 + ε / 4) * α * a) ≤ ENNReal.ofReal ((1 + ε) * α * d) := by
      intro d hd a h
      apply ENNReal.ofReal_le_ofReal
      have hab : (1 + ε / 4) ^ 2 ≤ 1 + ε := by nlinarith
      calc
        _ ≤ (1 + ε / 4) * α * ((1 + ε / 4) * d) := by gcongr
        _ = (1 + ε / 4) ^ 2 * α * d := by ring
        _ ≤ _ := by gcongr
    refine ⟨K * M, ?_, T, fun i => (hcost i).1, ?_, ?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg _)).trans_eq (by ring)
    · intro x y
      by_cases hxy : x = y
      · exact ⟨j₀, by rw [hxy, (hcost j₀).2]; exact bot_le⟩
      by_cases hf : G.dist x y = ∞
      · exact ⟨j₀, by rw [hf, ENNReal.mul_top (by positivity)]; exact le_top⟩
      obtain ⟨i, a, hi, h₁, h₂⟩ := hcov _ (hmem x y hxy hf)
      obtain ⟨j, hj⟩ := (hserv _ a hi).2.1 x y ((ENNReal.le_ofReal_iff_toReal_le hf (hs i a hi).1.le).mpr h₁)
      refine ⟨e (i,j), ?_⟩
      simp only [T, Equiv.symm_apply_apply]
      refine (hj.trans (hround _ ENNReal.toReal_nonneg _ h₂)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hf]
    · intro hr x Δ hΔ
      let E := D.filter (· ≤ Δ)
      by_cases hem : E.Nonempty
      · obtain ⟨d, hd, hmax⟩ := E.exists_max_image id hem
        obtain ⟨hdD, hdΔ⟩ := Finset.mem_filter.mp hd
        obtain ⟨i, a, hi, h₁, h₂⟩ := hcov d hdD
        obtain ⟨j, hj⟩ := (hserv i a hi).2.2 hr x
        refine ⟨e (i,j), ?_⟩
        intro y hy
        by_cases heq : x = y
        · rw [heq, (hcost _).2]; exact bot_le
        have hf := (hy.trans_lt ENNReal.ofReal_lt_top).ne
        have hm : (G.dist x y).toReal ≤ d := hmax _ (Finset.mem_filter.mpr
          ⟨hmem x y heq hf, (ENNReal.le_ofReal_iff_toReal_le hf hΔ.le).mp hy⟩)
        simp only [T, Equiv.symm_apply_apply]
        exact (hj _ ((ENNReal.le_ofReal_iff_toReal_le hf (hs i a hi).1.le).mpr (hm.trans h₁))).trans
          (hround Δ hΔ.le a (h₂.trans (mul_le_mul_of_nonneg_left hdΔ (by positivity))))
      · refine ⟨j₀, ?_⟩
        intro y hy
        by_cases heq : x = y
        · rw [heq, (hcost _).2]; exact bot_le
        have hf := (hy.trans_lt ENNReal.ofReal_lt_top).ne
        exact (hem ⟨_, Finset.mem_filter.mpr ⟨hmem x y heq hf,
          (ENNReal.le_ofReal_iff_toReal_le hf hΔ.le).mp hy⟩⟩).elim

end ScaleAssembly

section Projection
open SimpleGraph
variable {V W : Type}

private theorem lift_cost [Fintype W] (B : SimpleGraph W) (w : Sym2 W → ℝ≥0∞)
    (D : V → V → ℝ≥0∞) (q : V → W) (r e : ℝ≥0∞)
    (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hr : ∀ x y, q x = q y → D x y ≤ r)
    (he : ∀ x b, B.Adj (q x) b → w s(q x,b) ≠ ∞ → ∃ y, q y = b ∧ D x y ≤ w s(q x,b) + e)
    (x y : V) : D x y ≤ (⨅ p : B.Walk (q x) (q y), (p.edges.map w).sum) +
      (Fintype.card W * e + r) := by
  classical
  have aux : ∀ {a b} (p : B.Walk a b) (u v : V), q u = a → q v = b →
      D u v ≤ (p.edges.map w).sum + (p.length * e + r) := by
    intro a b p
    induction p with
    | nil =>
      intro u v hu hv
      simpa using hr u v (hu.trans hv.symm)
    | @cons a b c h p ih =>
      intro u v hu hv
      subst a
      rw [Walk.edges_cons, List.map_cons, List.sum_cons, Walk.length_cons, Nat.cast_succ, add_mul, one_mul]
      by_cases htop : w s(q u,b) = ∞
      · simp [htop]
      obtain ⟨z, hz, hcost⟩ := he u b h htop
      exact (htri u z v).trans ((add_le_add hcost (ih z v hz hv)).trans_eq (by ac_rfl))
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => (aux p.toPath.val x y rfl rfl).trans ?_
  have hlen := p.toPath.property.length_lt
  exact add_le_add ((p.edges_bypass_sublist_edges.map w).sum_le_sum (fun _ _ => bot_le))
    (add_le_add (mul_le_mul' (Nat.cast_le.mpr hlen.le) le_rfl) le_rfl)

private theorem path_project (B : SimpleGraph V) (H : SimpleGraph W) (q : V → W)
    (h : ∀ x y, B.Adj x y → q x = q y ∨ H.Adj (q x) (q y)) {x y : V}
    (hp : B.Reachable x y) : H.Reachable (q x) (q y) := by
  obtain ⟨p⟩ := hp
  induction p with
  | nil => exact .rfl
  | cons e _ ih =>
    rcases h _ _ e with he | he
    · rw [he]; exact ih
    exact he.reachable.trans ih

private theorem bridge_lift (T : SimpleGraph V) (B : SimpleGraph W) (q : V → W)
    (h : ∀ x y, T.Adj x y → q x = q y ∨ B.Adj (q x) (q y)) (hb : B.IsAcyclic)
    {a b : W} (he : B.Adj a b) {x y : V} (hx : q x = a) (hy : q y = b) (ht : T.Reachable x y) :
    ∃ u v, q u = a ∧ q v = b ∧ T.Adj u v := by
  by_contra hn
  have hh : ∀ u v, T.Adj u v → q u = q v ∨ (B.deleteEdges {s(a,b)}).Adj (q u) (q v) := by
    intro u v huv
    refine (h u v huv).imp_right fun hadj => deleteEdges_adj.mpr ⟨hadj, ?_⟩
    intro hmem
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact hn ⟨u,v,h₁,h₂,huv⟩
    · exact hn ⟨v,u,h₂,h₁,huv.symm⟩
  have hr := path_project _ _ _ hh ht
  rw [hx, hy] at hr
  exact (isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hb (B.mem_edgeSet.mpr he))) hr

private theorem contract [Fintype V] (G : WGraph V) (d : ℝ) (q : V → W) :
    ∃ H : WGraph W,
      (∀ a b, H.graph.Adj a b → ∃ x y, q x = a ∧ q y = b ∧
        (light G d).Adj x y ∧ G.w s(x,y) = H.w s(a,b)) ∧
      (∀ x y, (light G d).Adj x y → q x ≠ q y →
        H.graph.Adj (q x) (q y) ∧ H.w s(q x,q y) ≤ G.w s(x,y)) := by
  classical
  let L := light G d
  let J := L.map q
  let candidates := fun e : Sym2 W =>
    Finset.univ.filter fun f : Sym2 V => f ∈ L.edgeSet ∧ Sym2.map q f = e
  have hc : ∀ e ∈ J.edgeSet, (candidates e).Nonempty := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      obtain ⟨_, x, y, hx, rfl, rfl⟩ := (map_adj' q L a b).mp he
      exact ⟨s(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, rfl⟩⟩
  choose f hf hmin using fun e he => (candidates e).exists_min_image G.w (hc e he)
  let wt := fun e => if he : e ∈ J.edgeSet then G.w (f e he) else 0
  have pos : ∀ e ∈ J.edgeSet, 0 < wt e := by
    intro e he
    rw [show wt e = G.w (f e he) from dif_pos he]
    have hle : L ≤ G.graph := fun _ _ h => h.1
    exact G.w_pos _ (edgeSet_mono hle (Finset.mem_filter.mp (hf e he)).2.1)
  let H : WGraph W := ⟨J, wt, pos⟩
  refine ⟨H, ?_, ?_⟩
  · intro a b he
    have hm : s(a,b) ∈ J.edgeSet := he
    have hh := (Finset.mem_filter.mp (hf _ hm)).2
    suffices h : ∀ z : Sym2 V, z ∈ L.edgeSet → Sym2.map q z = s(a,b) → G.w z = H.w s(a,b) →
        ∃ x y, q x = a ∧ q y = b ∧ L.Adj x y ∧ G.w s(x,y) = H.w s(a,b) from
      h _ hh.1 hh.2 (show H.w s(a,b) = G.w (f _ hm) from dif_pos hm).symm
    intro z
    induction z using Sym2.inductionOn with
    | _ x y =>
      intro hxy hq hw
      rw [Sym2.map_mk, Sym2.eq_iff] at hq
      rcases hq with h | h
      · exact ⟨x, y, h.1, h.2, hxy, hw⟩
      · exact ⟨y, x, h.2, h.1, (L.mem_edgeSet.mp hxy).symm, by rw [Sym2.eq_swap]; exact hw⟩
  · intro x y hx hne
    have he : s(q x,q y) ∈ J.edgeSet := map_adj_apply' hx hne
    exact ⟨he, (show H.w s(q x,q y) = G.w (f _ he) from dif_pos he).trans_le
      (hmin _ he s(x,y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, rfl⟩))⟩

private theorem projected_distance [Fintype V] (G : WGraph V) (H : WGraph W) (q : V → W)
    (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ x y, (light G d).Adj x y → q x ≠ q y →
        H.graph.Adj (q x) (q y) ∧ H.w s(q x,q y) ≤ G.w s(x,y))
    (x y : V) (hxy : G.dist x y ≤ ENNReal.ofReal d) : H.dist (q x) (q y) ≤ ENNReal.ofReal d := by
  obtain ⟨p, hp⟩ := light_path G hd hxy
  refine le_trans ?_ hp
  clear hp hxy
  induction p with
  | nil => simp [graph_self]
  | @cons x y z e p ih =>
    rw [Walk.edges_cons, List.map_cons, List.sum_cons]
    by_cases he : q x = q y
    · rw [he]
      exact le_add_left ih
    obtain ⟨he, hw⟩ := h x y e he
    have hed : H.dist (q x) (q y) ≤ ENNReal.ofReal (G.w s(x,y)) :=
      iInf_le_of_le (Walk.cons he Walk.nil) (by simpa [WGraph.walkWeight] using ENNReal.ofReal_le_ofReal hw)
    exact (graph_triangle H _ _ _).trans (add_le_add hed ih)

private theorem connected_fibers (G : WGraph V) (H : WGraph W) (q : V → W) (d : ℝ)
    (hclose : ∀ u v, q u = q v → (light G d).Reachable u v)
    (hlift : ∀ a b, H.graph.Adj a b → ∃ x y, q x = a ∧ q y = b ∧
        (light G d).Adj x y ∧ G.w s(x,y) = H.w s(a,b))
    {u v : V} (h : H.dist (q u) (q v) ≠ ∞) : (light G d).Reachable u v := by
  have hex : H.graph.Reachable (q u) (q v) := by
    by_contra he
    exact h (top_unique (le_iInf fun p => (he p.reachable).elim))
  have aux : ∀ {a b} (p : H.graph.Walk a b) (x y : V), q x = a → q y = b →
      (light G d).Reachable x y := by
    intro a b p
    induction p with
    | nil => intro x y hx hy; exact hclose _ _ (hx.trans hy.symm)
    | cons e p ih =>
      intro x y hx hy
      obtain ⟨z, w, hz, hw, he, _⟩ := hlift _ _ e
      exact (hclose x z (hx.trans hz.symm)).trans (he.reachable.trans (ih w y hw hy))
  obtain ⟨p⟩ := hex
  exact aux p u v rfl rfl

private theorem original_lift [Fintype V] [Fintype W]
    (G : WGraph V) (H : WGraph W) (q : V → W) (t d : ℝ) (ht : 0 ≤ t)
    (heq : ∀ x y, q x = q y ↔ (light G t).Reachable x y)
    (hlift : ∀ a b, H.graph.Adj a b → ∃ x y, q x = a ∧ q y = b ∧
        (light G d).Adj x y ∧ G.w s(x,y) = H.w s(a,b))
    (x y : V) :
    G.dist x y ≤ H.dist (q x) (q y) +
      (Fintype.card W * ENNReal.ofReal (Fintype.card V * t) + ENNReal.ofReal (Fintype.card V * t)) := by
  apply lift_cost H.graph (fun e => ENNReal.ofReal (H.w e)) G.dist q _ _ (graph_triangle G)
  · exact fun a b h => small_component G ht ((heq _ _).mp h)
  intro u b e _
  obtain ⟨z, w, hz, hw, he, hwt⟩ := hlift _ _ e
  have hedge : G.dist z w ≤ ENNReal.ofReal (H.w s(q u,b)) := by
    refine iInf_le_of_le (Walk.cons he.1 Walk.nil) ?_
    simp [WGraph.walkWeight, hwt]
  refine ⟨w, hw, (graph_triangle G u z w).trans ?_⟩
  rw [add_comm (ENNReal.ofReal (H.w _))]
  exact add_le_add (small_component G ht ((heq _ _).mp hz.symm)) hedge

end Projection

section ForestLift
open SimpleGraph
variable {V W : Type}

private noncomputable def fixedCost (G : WGraph V) (s : Bool) : Sym2 V → ℝ≥0∞ :=
  if s then (fun e => ENNReal.ofReal (G.w e)) else Sym2.lift ⟨G.dist, graph_symm G⟩

private def Allowed (G : WGraph V) (s : Bool) (d : ℝ) (A : SimpleGraph V) : Prop :=
  ∀ x y, A.Adj x y → (light G d).Reachable x y ∧ (s = true → (light G d).Adj x y)

private def FOk (G : WGraph V) (s : Bool) (d : ℝ) (A : WForest V) : Prop :=
  Allowed G s d A.graph ∧ A.w = fixedCost G s

private theorem canonical [Fintype V] (G : WGraph V) (s : Bool) (d : ℝ) (A : SimpleGraph V)
    (ht : A.IsAcyclic) (h : Allowed G s d A) : ∃ F : WForest V, F.graph = A ∧ FOk G s d F := by
  have hpos : ∀ e ∈ A.edgeSet, 0 < fixedCost G s e := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have hadj := A.mem_edgeSet.mp he
      cases s with
      | false => exact pos_iff_ne_zero.mpr (mt (graph_sep G x y) hadj.ne)
      | true => exact ENNReal.ofReal_pos.mpr (G.w_pos _ (G.graph.mem_edgeSet.mpr ((h x y hadj).2 rfl).1))
  exact ⟨⟨A, ht, fixedCost G s, hpos⟩, rfl, h, rfl⟩

private theorem forest_triangle (A : WForest V) (x y z : V) :
    A.dist x z ≤ A.dist x y + A.dist y z := by
  unfold WForest.dist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => iInf_le_of_le (p.append q) ?_
  simp

private theorem forest_edge (A : WForest V) {x y : V} (he : A.graph.Adj x y) :
    A.dist x y ≤ A.w s(x,y) := iInf_le_of_le (Walk.cons he Walk.nil) (by simp)

private theorem forest_out (G : WGraph V) (s : Bool) (t : ℝ) (A : WForest V) (h : FOk G s t A) :
    ((∀ x y, G.dist x y ≤ A.dist x y) ∧ (s = true → A.IsSpanning G)) ∧ ∀ x, A.dist x x = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y
    refine le_iInf fun p => ?_
    induction p with
    | nil => simp [graph_self]
    | @cons x y z e p ih =>
      rw [Walk.edges_cons, List.map_cons, List.sum_cons]
      refine (graph_triangle G x y z).trans (add_le_add ?_ ih)
      rw [h.2]
      cases s with
      | false => exact le_rfl
      | true =>
        exact iInf_le_of_le (Walk.cons ((h.1 x y e).2 rfl).1 Walk.nil) (by simp [WGraph.walkWeight, fixedCost])
  · intro hs
    subst s
    exact ⟨fun x y e => ((h.1 x y e).2 rfl).1, fun e _ => congrFun h.2 e⟩
  · intro x
    exact le_antisymm (iInf_le_of_le Walk.nil (by simp)) bot_le

private theorem internal_cost [Fintype V] [Nonempty V] (G : WGraph V) (s : Bool) (t : ℝ)
    (ht : 0 ≤ t) (B : SimpleGraph V) (hb : Allowed G s t B)
    (T : WForest V) (htw : T.w = fixedCost G s) (hle : B ≤ T.graph) {x y : V} (hr : B.Reachable x y) :
    T.dist x y ≤ ENNReal.ofReal ((Fintype.card V : ℝ) ^ 2 * t) := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  refine iInf_le_of_le (p.mapLe hle) ?_
  rw [Walk.edges_mapLe_eq_edges, htw]
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hw : ∀ e ∈ p.edges, fixedCost G s e ≤ ENNReal.ofReal (Fintype.card V * t) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      have h := hb u v (p.edges_subset_edgeSet he)
      cases s with
      | false => exact small_component G ht h.1
      | true => exact ENNReal.ofReal_le_ofReal (((h.2 rfl).2).trans (le_mul_of_one_le_left ht hn))
  refine (List.sum_le_sum (g := fun _ => ENNReal.ofReal (Fintype.card V * t)) hw).trans ?_
  rw [List.map_const', List.sum_replicate, Walk.length_edges, nsmul_eq_mul, sq, mul_assoc,
    ENNReal.ofReal_mul (q := Fintype.card V * t) (by positivity), ENNReal.ofReal_natCast]
  exact mul_le_mul' (Nat.cast_le.mpr hp.length_lt.le) le_rfl

private def crossGraph (G : WGraph V) (H : WGraph W) (q : V → W) (s : Bool) (d : ℝ)
    (B : WForest W) : SimpleGraph V where
  Adj x y := B.graph.Adj (q x) (q y) ∧ (light G d).Reachable x y ∧
    (s = true → (light G d).Adj x y ∧ G.w s(x,y) = H.w s(q x,q y))
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.1.symm, fun hs =>
    ⟨(h.2.2 hs).1.symm, by rw [Sym2.eq_swap, show s(q y,q x) = s(q x,q y) from Sym2.eq_swap]; exact (h.2.2 hs).2⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem can_cross (G : WGraph V) (H : WGraph W) (q : V → W) (s : Bool) (d : ℝ)
    (B : WForest W) (hdom : ∀ a b, H.dist a b ≤ B.dist a b)
    (hspan : s = true → B.IsSpanning H)
    (hsurj : Function.Surjective q)
    (hclose : ∀ x y, q x = q y → (light G d).Reachable x y)
    (hlift : ∀ a b, H.graph.Adj a b → ∃ x y, q x = a ∧ q y = b ∧
        (light G d).Adj x y ∧ G.w s(x,y) = H.w s(a,b))
    (a b : W) (he : B.graph.Adj a b) (hf : B.w s(a,b) ≠ ∞) :
    ∃ x y, q x = a ∧ q y = b ∧ (crossGraph G H q s d B).Adj x y := by
  by_cases hs : s = true
  · obtain ⟨x, y, hx, hy, hxy, hw⟩ := hlift a b ((hspan hs).1 he)
    subst a b
    exact ⟨x, y, rfl, rfl, he, hxy.reachable, fun _ => ⟨hxy, hw⟩⟩
  obtain ⟨x, rfl⟩ := hsurj a
  obtain ⟨y, rfl⟩ := hsurj b
  have hr := connected_fibers G H q d hclose hlift (u := x) (v := y)
    (((hdom _ _).trans (forest_edge B he)).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  exact ⟨x, y, rfl, rfl, he, hr, fun h => (hs h).elim⟩

private theorem forest_step [Fintype V] [Nonempty V] [Fintype W]
    (G : WGraph V) (H : WGraph W) (q : V → W) (s : Bool) (t d : ℝ)
    (ht : 0 ≤ t) (htd : t ≤ d) (A : WForest V) (ha : FOk G s t A)
    (B : WForest W) (hdom : ∀ a b, H.dist a b ≤ B.dist a b)
    (hspan : s = true → B.IsSpanning H)
    (hsurj : Function.Surjective q)
    (heq : ∀ x y, q x = q y ↔ (light G t).Reachable x y)
    (hlift : ∀ a b, H.graph.Adj a b → ∃ x y, q x = a ∧ q y = b ∧
        (light G d).Adj x y ∧ G.w s(x,y) = H.w s(a,b)) :
    let n : ℝ := Fintype.card V
    let e₁ := ENNReal.ofReal (n * t)
    let e₂ := ENNReal.ofReal (n ^ 2 * t)
    ∃ T : WForest V, FOk G s d T ∧ (∀ x y, T.dist x y ≤ A.dist x y) ∧
      ∀ x y, T.dist x y ≤ B.dist (q x) (q y) +
        (Fintype.card W * (e₂ + (Fintype.card W * e₁ + e₁)) + e₂) := by
  classical
  intro n e₁ e₂
  let L := light G t
  let C := crossGraph G H q s d B
  have hle : L ≤ light G d := fun _ _ e => ⟨e.1, e.2.trans htd⟩
  have hclose := fun x y h => ((heq x y).mp h).mono hle
  obtain ⟨P, hAP, hPL, hp, hpR⟩ :=
    (A.graph ⊔ L).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic le_sup_left A.acyclic
  have ph : Allowed G s t P := by
    intro x y h
    rcases hPL h with e | e
    · exact ha.1 x y e
    exact ⟨e.reachable, fun _ => e⟩
  obtain ⟨J, hPJ, hJC, hJ, hreach⟩ :=
    (P ⊔ C).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic le_sup_left hp
  have hallow : Allowed G s d J := by
    intro x y h
    rcases hJC h with e | e
    · exact ⟨(ph _ _ e).1.mono hle, fun hs => hle ((ph _ _ e).2 hs)⟩
    exact ⟨e.2.1, fun hs => (e.2.2 hs).1⟩
  obtain ⟨T, hT, hgood⟩ := canonical G s d J hJ hallow
  have hPT : P ≤ T.graph := hT.symm ▸ hPJ
  have hcheap : ∀ x y, q x = q y → T.dist x y ≤ e₂ := by
    intro x y hxy
    refine internal_cost G s t ht P ph T hgood.2 hPT ?_
    rw [hpR]
    exact ((heq _ _).mp hxy).mono le_sup_right
  have hproject : ∀ x y, J.Adj x y → q x = q y ∨ C.Adj x y := by
    intro x y h
    exact (hJC h).imp_left fun e => (heq _ _).mpr (ph _ _ e).1
  refine ⟨T, hgood, ?_, ?_⟩
  · intro x y
    refine le_iInf fun p => iInf_le_of_le (p.mapLe (hAP.trans hPT)) ?_
    rw [Walk.edges_mapLe_eq_edges, hgood.2, ha.2]
  intro x y
  apply lift_cost B.graph B.w T.dist q _ _ (forest_triangle T) hcheap
  intro u b e hf
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := can_cross G H q s d B hdom hspan hsurj hclose hlift _ _ e hf
  have hr : J.Reachable x₀ y₀ := by
    rw [hreach]
    exact (show (P ⊔ C).Adj x₀ y₀ from Or.inr hxy₀).reachable
  obtain ⟨z, w, hz, hw, hzw⟩ := bridge_lift J B.graph q
    (fun x y h => (hproject x y h).imp_right (fun e => e.1)) B.acyclic e hx₀ hy₀ hr
  have he : C.Adj z w := (hproject z w hzw).resolve_left (fun he => e.ne (hz.symm.trans (he.trans hw)))
  have hwgt : T.w s(z,w) ≤ B.w s(q z,q w) + (Fintype.card W * e₁ + e₁) := by
    rw [hgood.2]
    cases s with
    | true =>
      have hcost := (hspan rfl).2 _ (B.graph.mem_edgeSet.mpr he.1)
      simp only [fixedCost, if_true, (he.2.2 rfl).2, hcost]
      exact le_add_right le_rfl
    | false =>
      exact (original_lift G H q t d ht heq hlift z w).trans
        (add_le_add ((hdom _ _).trans (forest_edge B he.1)) le_rfl)
  rw [hz, hw] at hwgt
  have hcross := (forest_edge T (show T.graph.Adj z w by rw [hT]; exact hzw)).trans hwgt
  exact ⟨w, hw, (forest_triangle T u z w).trans
    ((add_le_add (hcheap _ _ hz.symm) hcross).trans_eq (by ac_rfl))⟩

end ForestLift

private theorem extra_cost {m n : ℕ} {t d α ε : ℝ}
    (hm : m ≤ n) (hn : (1 : ℝ) ≤ n) (ht : 0 ≤ t) (hd : 0 < d)
    (ha : 1 ≤ α) (he : 0 < ε) (hg : Gap n ε t d) :
    let e₁ := ENNReal.ofReal (n * t)
    let e₂ := ENNReal.ofReal ((n : ℝ) ^ 2 * t)
    ENNReal.ofReal (α * d) + (m * (e₂ + (m * e₁ + e₁)) + e₂) ≤
      ENNReal.ofReal ((1 + ε / 4) * α * d) := by
  intro e₁ e₂
  unfold e₁ e₂
  rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hp : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ hn (by decide)
  have hp' : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ hn (by decide)
  unfold Gap at hg
  calc
    _ ≤ α * d + (n * ((n : ℝ) ^ 2 * t + (n * (n * t) + n * t)) + (n : ℝ) ^ 2 * t) := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hp ht, mul_le_mul_of_nonneg_right hp' ht,
        hg, le_mul_of_one_le_left (mul_nonneg he.le hd.le) ha, mul_nonneg (pow_nonneg (zero_le_one.trans hn) 5) ht]

private theorem fupgrade {V : Type} [Fintype V] [Nonempty V] (G : WGraph V)
    (α ε : ℝ) (M : ℕ) (ramsey spanning : Bool) (ha : 1 ≤ α) (he : 0 < ε) (he' : ε ≤ 1)
    (scale : ∀ Δ : ℝ, 0 < Δ → ∀ (W : Type) [Fintype W] (H : WGraph W), WMinor H G →
          ∃ m ≤ M, ∃ F : Fin m → WForest W,
            IsForestCover H F ∧ ForestScaleLE H F Δ α ∧
            (ramsey = true → ForestRamseyScale H F Δ α) ∧
            (spanning = true → ∀ i, (F i).IsSpanning H)) :
    Upgrade G WForest.dist ramsey α ε M (FOk G spanning) := by
  classical
  intro t d ht hd hg A hA
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  let L := light G t
  let W := L.ConnectedComponent
  let q : V → W := L.connectedComponentMk
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨x, hx⟩ := a.nonempty_supp
    exact ⟨x, hx⟩
  let _ : Finite W := Finite.of_surjective q hq
  let _ := Fintype.ofFinite W
  have heq : ∀ x y, q x = q y ↔ L.Reachable x y := fun _ _ => SimpleGraph.ConnectedComponent.eq
  obtain ⟨H, hlift, hproj⟩ := contract G d q
  have hminor : WMinor H G := by
    refine ⟨fun a => a.supp, fun a => ⟨a.nonempty_supp, ?_⟩,
      L.pairwise_disjoint_supp_connectedComponent, ?_⟩
    · have hle : L.induce a.supp ≤ G.graph.induce a.supp := fun _ _ e => e.1
      exact a.maximal_connected_induce_supp.1.mono hle
    · intro a b h
      obtain ⟨x, y, hx, hy, he, hw⟩ := hlift a b h
      exact ⟨x, hx, y, hy, he.1, hw.symm⟩
  obtain ⟨m, hm, B, hdom, hp, hr, hs⟩ := scale d hd W H hminor
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨j, _⟩ := hp (q x) (q x) (by simp [graph_self])
  obtain ⟨f, hf⟩ := pad (Nat.zero_lt_of_lt j.isLt) hm
  choose T hgood hle hcost using fun i => forest_step G H q spanning t d ht (hg.le hn ht hd he')
    (A i) (hA i) (B (f i)) (hdom _) (fun h => hs h _) hq heq hlift
  have harg := projected_distance G H q d hd.le hproj
  have huse : ∀ i u v, (B (f i)).dist (q u) (q v) ≤ ENNReal.ofReal (α * d) →
      (T i).dist u v ≤ ENNReal.ofReal ((1 + ε / 4) * α * d) := by
    intro i u v h
    exact (hcost i u v).trans ((add_le_add h le_rfl).trans
      (extra_cost (Fintype.card_le_of_surjective q hq) hn ht hd ha he hg))
  refine ⟨T, hgood, ⟨?_, ?_⟩, fun i u v _ => hle i u v⟩
  · intro u v huv
    obtain ⟨j, hj⟩ := hp _ _ (harg u v huv)
    obtain ⟨i, rfl⟩ := hf j
    exact ⟨i, huse i u v hj⟩
  · intro h u
    obtain ⟨j, hj⟩ := hr h (q u)
    obtain ⟨i, rfl⟩ := hf j
    exact ⟨i, fun v hv => huse i u v (hj _ (harg u v hv))⟩

private theorem global_forest {V : Type} [Fintype V] (G : WGraph V)
    (α ε : ℝ) (M : ℕ) (ramsey spanning : Bool) (ha : 1 ≤ α) (he : 0 < ε) (he' : ε ≤ 1)
    (scale : ∀ Δ : ℝ, 0 < Δ → ∀ (W : Type) [Fintype W] (H : WGraph W), WMinor H G →
          ∃ m ≤ M, ∃ F : Fin m → WForest W,
            IsForestCover H F ∧ ForestScaleLE H F Δ α ∧
            (ramsey = true → ForestRamseyScale H F Δ α) ∧
            (spanning = true → ∀ i, (F i).IsSpanning H)) :
    ∃ m : ℕ, (m : ℝ) ≤ 90 * M * ε⁻¹ * logL (Fintype.card V) ∧
      ∃ F : Fin m → WForest V,
        IsForestCover G F ∧ ForestStretchLE G F ((1 + ε) * α) ∧
        (ramsey = true → ForestAlmostRamsey G F ((1 + ε) * α)) ∧
        (spanning = true → ∀ i, (F i).IsSpanning G) := by
  have hM : Nonempty V → 0 < M := by
    rintro ⟨x⟩
    obtain ⟨m, hm, B, _, hp, _⟩ := scale 1 one_pos V G (self_minor G)
    obtain ⟨i, _⟩ := hp x x (by simp [graph_self])
    exact (Nat.zero_lt_of_lt i.isLt).trans_le hm
  obtain ⟨base, _, hbase⟩ := canonical G spanning 0 ⊥ SimpleGraph.isAcyclic_bot (by
    intro x y h; exact (SimpleGraph.bot_adj x y |>.mp h).elim)
  obtain ⟨m, hm, F, hgood, hstr, hr⟩ := assemble G WForest.dist ramsey α ε M
    (FOk G spanning) (fun A => (∀ x y, G.dist x y ≤ A.dist x y) ∧ (spanning = true → A.IsSpanning G))
    base hbase (fun _ => fupgrade G α ε M ramsey spanning ha he he' scale)
    (forest_out G spanning) hM he he' ha (graph_sep G)
  exact ⟨m, hm, F, fun i => (hgood i).1, hstr, hr, fun h i => (hgood i).2 h⟩

section MergeHST
variable {V : Type}

private theorem all_ultra (H : HST V) (x y z : V) : H.ρ x z ≤ max (H.ρ x y) (H.ρ y z) := by
  by_cases hx : x ∈ H.leaves
  · by_cases hy : y ∈ H.leaves
    · by_cases hz : z ∈ H.leaves
      · exact H.ultra x hx y hy z hz
      rw [H.off y z (Or.inr hz), max_eq_right le_top]
      exact le_top
    rw [H.off x y (Or.inr hy), max_eq_left le_top]
    exact le_top
  rw [H.off x y (Or.inl hx), max_eq_left le_top]
  exact le_top

private noncomputable def mergeH (A B : HST V) (q : V → V) (r : ℝ≥0∞)
    (ha : A.leaves = Set.univ) : HST V := by
  classical
  let f := fun x y => if q x = q y then min (A.ρ x y) r else B.ρ (q x) (q y) + (r + r)
  refine ⟨Set.univ, f, ?_, ?_, ?_, by simp⟩
  · intro x _
    simp [f, A.self x (by rw [ha]; trivial)]
  · intro x y
    simp only [f, eq_comm (a := q y) (b := q x), A.symm x y, B.symm (q x) (q y)]
  · intro x _ y _ z _
    unfold f
    by_cases hxy : q x = q y
    · rw [if_pos hxy, hxy]
      split
      next he =>
        have h := all_ultra A x y z
        exact (min_le_min_right r h).trans_eq (min_max_distrib_right _ _ _)
      exact le_max_right _ _
    rw [if_neg hxy]
    by_cases hyz : q y = q z
    · rw [if_pos hyz, ← hyz, if_neg hxy]
      exact le_max_left _ _
    rw [if_neg hyz]
    split
    · exact (min_le_right _ _).trans ((le_add_left (le_add_right le_rfl)).trans (le_max_left _ _))
    · rw [max_add_add_right]
      exact add_le_add (all_ultra B _ _ _) le_rfl

private def HOk (G : WGraph V) (_ : ℝ) (A : HST V) : Prop :=
  A.leaves = Set.univ ∧ ∀ x y, G.dist x y ≤ A.ρ x y

private noncomputable def discreteH (V : Type) : HST V := by
  classical
  refine ⟨Set.univ, fun x y => if x = y then 0 else ∞, by simp, ?_, ?_, by simp⟩
  · intro x y; simp [eq_comm]
  · intro x _ y _ z _; split_ifs <;> simp_all

private theorem hupgrade [Fintype V] [Nonempty V] (G : WGraph V) (α ε : ℝ) (M : ℕ) (ramsey : Bool)
    (ha : 1 ≤ α) (he : 0 < ε)
    (scale : ∀ Δ : ℝ, 0 < Δ → ∃ m ≤ M, ∃ B : Fin m → HST V,
      IsHSTCover G B ∧ HSTScaleLE G B Δ α ∧ (ramsey = true → HSTRamseyScale G B Δ α)) :
    Upgrade G HST.ρ ramsey α ε M (HOk G) := by
  classical
  intro t d ht hd hgap F hF
  let n := (Fintype.card V : ℝ)
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Fintype.card_pos (α := V)
  let r := n * t
  have hr : 0 ≤ r := mul_nonneg (zero_le_one.trans hn) ht
  let R := ENNReal.ofReal r
  let L := light G t
  choose rep hrep using fun C : L.ConnectedComponent => C.nonempty_supp
  let q := fun x => rep (L.connectedComponentMk x)
  have hq : ∀ x, L.connectedComponentMk (q x) = L.connectedComponentMk x :=
    fun x => hrep (L.connectedComponentMk x)
  have hclose : ∀ x, G.dist (q x) x ≤ R :=
    fun x => small_component G ht (SimpleGraph.ConnectedComponent.exact (hq x))
  have hsame : ∀ x y, q x = q y → G.dist x y ≤ R := fun x y h =>
    small_component G ht (SimpleGraph.ConnectedComponent.exact
      ((hq x).symm.trans ((congrArg L.connectedComponentMk h).trans (hq y))))
  have hb : ∀ x y z w, G.dist x z ≤ R → G.dist w y ≤ R → G.dist x y ≤ G.dist z w + (R + R) := by
    intro x y z w hx hy
    exact (graph_triangle G x z y).trans ((add_le_add hx ((graph_triangle G z w y).trans
      (add_le_add le_rfl hy))).trans_eq (by ac_rfl))
  let Δ := d + (r + r)
  have hΔ : 0 < Δ := by unfold Δ; positivity
  obtain ⟨m, hm, B, hdom, hpair, hram⟩ := scale Δ hΔ
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨j, _⟩ := hpair x x (by simp [graph_self])
  obtain ⟨f, hf⟩ := pad (Nat.zero_lt_of_lt j.isLt) hm
  let T := fun i => mergeH (F i) (B (f i)) q R (hF i).1
  have harg : ∀ x y, G.dist x y ≤ ENNReal.ofReal d → G.dist (q x) (q y) ≤ ENNReal.ofReal Δ := by
    intro x y h
    unfold Δ
    rw [ENNReal.ofReal_add hd.le (by positivity), ENNReal.ofReal_add hr hr]
    exact (hb _ _ _ _ (hclose x) (by rw [graph_symm]; exact hclose y)).trans (add_le_add h le_rfl)
  have hc : ENNReal.ofReal (α * Δ) + (R + R) ≤ ENNReal.ofReal ((1 + ε / 4) * α * d) := by
    unfold R
    rw [← ENNReal.ofReal_add hr hr, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h₁ : 128 * r ≤ ε * d := (hgap.small hn ht).2
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ α by linarith)
    unfold Δ
    nlinarith
  have huse : ∀ i x y, (B (f i)).ρ (q x) (q y) ≤ ENNReal.ofReal (α * Δ) →
      (T i).ρ x y ≤ ENNReal.ofReal ((1 + ε / 4) * α * d) := by
    intro i x y h
    simp only [T, mergeH]
    split
    · exact (min_le_right _ _).trans ((le_add_left (le_add_right le_rfl)).trans hc)
    exact (add_le_add h le_rfl).trans hc
  refine ⟨T, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i
    refine ⟨rfl, ?_⟩
    intro u v
    simp only [T, mergeH]
    split
    next h => exact le_min ((hF i).2 u v) (hsame u v h)
    exact (hb u v (q u) (q v) (by rw [graph_symm]; exact hclose u) (hclose v)).trans
      (add_le_add (hdom _ _ _) le_rfl)
  · intro u v huv
    obtain ⟨j, hj⟩ := hpair _ _ (harg u v huv)
    obtain ⟨i, rfl⟩ := hf j
    exact ⟨i, huse i u v hj⟩
  · intro hr u
    obtain ⟨j, hj⟩ := hram hr (q u)
    obtain ⟨i, rfl⟩ := hf j
    exact ⟨i, fun v hv => huse i u v (hj _ (harg u v hv))⟩
  · intro i u v huv
    obtain ⟨p, _⟩ := light_path G ht huv
    have heq : q u = q v := congrArg rep (SimpleGraph.ConnectedComponent.sound p.reachable)
    simp only [T, mergeH, if_pos heq]
    exact min_le_left _ _

end MergeHST

private theorem global_hst {V : Type} [Fintype V] (G : WGraph V) (α ε : ℝ) (M : ℕ) (ramsey : Bool)
    (ha : 1 ≤ α) (he : 0 < ε) (he' : ε ≤ 1)
    (scale : ∀ Δ : ℝ, 0 < Δ → ∃ m ≤ M, ∃ B : Fin m → HST V,
      IsHSTCover G B ∧ HSTScaleLE G B Δ α ∧ (ramsey = true → HSTRamseyScale G B Δ α)) :
    ∃ m : ℕ, (m : ℝ) ≤ 90 * M * ε⁻¹ * logL (Fintype.card V) ∧ ∃ H : Fin m → HST V,
      IsHSTCover G H ∧ HSTStretchLE G H ((1 + ε) * α) ∧
        (ramsey = true → HSTAlmostRamsey G H ((1 + ε) * α)) := by
  classical
  have hM : Nonempty V → 0 < M := by
    rintro ⟨x⟩
    obtain ⟨m, hm, B, _, hp, _⟩ := scale 1 one_pos
    obtain ⟨i, _⟩ := hp x x (by simp [graph_self])
    exact (Nat.zero_lt_of_lt i.isLt).trans_le hm
  exact assemble G HST.ρ ramsey α ε M (HOk G) (fun A => ∀ x y, G.dist x y ≤ A.ρ x y)
    (discreteH V) ⟨rfl, by intro x y; simp only [discreteH]; split; next h => simp [h, graph_self]
                           exact le_top⟩
    (fun _ => hupgrade G α ε M ramsey ha he scale)
    (fun _ A h => ⟨h.2, fun x => A.self x (by rw [h.1]; trivial)⟩) hM he he' ha (graph_sep G)

section Forests
open SimpleGraph
variable {V : Type}

private def arrows {β : Type} [LinearOrder β] (p : V → V) (r : V → β) : SimpleGraph V where
  Adj x y := (p x = y ∧ r y < r x) ∨ (p y = x ∧ r x < r y)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by simp at h⟩

private theorem arrows_acyclic {β : Type} [LinearOrder β] (p : V → V) (r : V → β) :
    (arrows p r).IsAcyclic := by
  classical
  intro a w hw
  obtain ⟨x, hx, hm⟩ := w.support.toFinset.exists_max_image r
    ⟨a, List.mem_toFinset.mpr w.start_mem_support⟩
  have hs := List.mem_toFinset.mp hx
  let t := w.rotate x hs
  have ht : t.IsCycle := hw.rotate hs
  have unique : ∀ y ∈ t.support, (arrows p r).Adj x y → p x = y := by
    intro y hy he
    have hle := hm y (List.mem_toFinset.mpr ((w.mem_support_rotate_iff x hs).mp hy))
    exact (he.resolve_right (fun h => hle.not_gt h.2)).1
  apply ht.snd_ne_penultimate
  exact (unique _ (t.getVert_mem_support _) (Walk.adj_snd ht.not_nil)).symm.trans
    (unique _ (t.getVert_mem_support _) (Walk.adj_penultimate ht.not_nil).symm)

private def Close (A : WForest V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ w : A.graph.Walk a b, (w.edges.map A.w).sum ≤ r

private theorem through_root (A : WForest V) {a b c : V} {r : ℝ≥0∞}
    (ha : Close A a c r) (hb : Close A b c r) : A.dist a b ≤ r + r := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  refine iInf_le_of_le (p.append q.reverse) ?_
  simpa using add_le_add hp hq

private theorem first_edge [Fintype V] (G : WGraph V) {U : Set V} {x z : V}
    (hne : x ≠ z) (hfin : G.distIn U x z ≠ ∞) :
    ∃ y ∈ U, G.graph.Adj x y ∧
      ENNReal.ofReal (G.w s(x, y)) + G.distIn U y z ≤ G.distIn U x z := by
  obtain ⟨p, hp, hw⟩ := route_min G le_rfl hfin
  cases p with
  | nil => exact (hne rfl).elim
  | @cons x y z he p =>
    have hmem : ∀ a ∈ p.support, a ∈ U := fun a ha => hp a (by simp [ha])
    refine ⟨y, hmem y p.start_mem_support, he, ?_⟩
    have hle : G.distIn U y z ≤ G.walkWeight p := iInf_le_of_le p (iInf_le _ hmem)
    exact (add_le_add le_rfl hle).trans (by simpa [WGraph.walkWeight] using hw)

private theorem spanning_bound (G : WGraph V) (A : WForest V) (h : A.IsSpanning G)
    (u v : V) : G.dist u v ≤ A.dist u v := by
  refine le_iInf fun p => iInf_le_of_le (p.mapLe h.1) ?_
  rw [WGraph.walkWeight, Walk.edges_mapLe_eq_edges, List.map_congr_left (l := p.edges)
    (fun e he => h.2 e (p.edges_subset_edgeSet he))]

variable [Fintype V] [DecidableEq V]

private theorem strong_layer (G : WGraph V) (P : Finpartition (Finset.univ : Finset V)) (R : ℝ)
    (hrad : ∀ B ∈ P.parts, RadiusLE G true B R) :
    ∃ A : WForest V, A.IsSpanning G ∧
      ∀ x y, P.part x = P.part y → A.dist x y ≤ ENNReal.ofReal R + ENNReal.ofReal R := by
  classical
  have hcent : ∀ B : ↥P.parts, ∃ c ∈ B.val, ∀ x ∈ B.val,
      G.distIn B.val c x ≤ ENNReal.ofReal R := fun B => hrad B.val B.property
  choose center _ hbound using hcent
  let c := fun x : V => center ⟨P.part x, P.part_mem.mpr (Finset.mem_univ _)⟩
  have heq : ∀ x y, P.part x = P.part y → c x = c y := fun _ _ h => congrArg center (Subtype.ext h)
  let d := fun x : V => G.distIn (P.part x) x (c x)
  have hd : ∀ x, d x ≤ ENNReal.ofReal R := by
    intro x
    have h := hbound ⟨P.part x, P.part_mem.mpr (Finset.mem_univ _)⟩ x (P.mem_part (Finset.mem_univ _))
    exact route_le G (route_rev G (route_min G h ENNReal.ofReal_ne_top))
  have hfin : ∀ x, d x ≠ ∞ := fun x => (hd x).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hparent : ∀ x, ∃ y, (x = c x ∧ y = x) ∨
      (G.graph.Adj x y ∧ c x = c y ∧ d y < d x ∧ ENNReal.ofReal (G.w s(x, y)) + d y ≤ d x) := by
    intro x
    by_cases hx : x = c x
    · exact ⟨x, Or.inl ⟨hx, rfl⟩⟩
    obtain ⟨y, hy, he, hw⟩ := first_edge G hx (hfin x)
    have hy' := P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ x)) hy
    have hc := heq y x hy'
    have hw' : ENNReal.ofReal (G.w s(x, y)) + d y ≤ d x := by
      simpa only [d, hy', hc] using hw
    have hp := ENNReal.ofReal_pos.mpr (G.w_pos _ (G.graph.mem_edgeSet.mpr he))
    exact ⟨y, Or.inr ⟨he, hc.symm,
      (ENNReal.lt_add_right (hfin y) hp.ne').trans_le (by rw [add_comm]; exact hw'), hw'⟩⟩
  choose p hp using hparent
  have hgraph : arrows p d ≤ G.graph := by
    have hdir : ∀ x, d (p x) < d x → G.graph.Adj x (p x) := by
      intro x hx
      rcases hp x with ⟨_, h⟩ | h
      · rw [h] at hx
        exact (lt_irrefl _ hx).elim
      exact h.1
    intro x y he
    rcases he with ⟨rfl, he⟩ | ⟨rfl, he⟩
    · exact hdir _ he
    · exact (hdir _ he).symm
  let A : WForest V := ⟨arrows p d, arrows_acyclic p d, fun e => ENNReal.ofReal (G.w e),
    fun e he => ENNReal.ofReal_pos.mpr (G.w_pos e (edgeSet_mono hgraph he))⟩
  have reach : ∀ x, Close A x (c x) (d x) := by
    by_contra! hn
    let bad := Finset.univ.filter fun x => ¬ Close A x (c x) (d x)
    have hb : bad.Nonempty := by
      obtain ⟨x, hx⟩ := hn
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    obtain ⟨x, hx, hmin⟩ := bad.exists_min_image d hb
    apply (Finset.mem_filter.mp hx).2
    rcases hp x with ⟨he, _⟩ | ⟨_, hc, hlt, hw⟩
    · rw [← he]
      exact ⟨Walk.nil, by simp⟩
    have hr : Close A (p x) (c (p x)) (d (p x)) := by
      by_contra h
      exact hlt.not_ge (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    obtain ⟨w, hcost⟩ := hr
    rw [hc]
    have he : A.graph.Adj x (p x) := Or.inl ⟨rfl, hlt⟩
    refine ⟨.cons he w, ?_⟩
    rw [Walk.edges_cons, List.map_cons, List.sum_cons]
    exact (add_le_add le_rfl hcost).trans hw
  refine ⟨A, ⟨hgraph, fun _ _ => rfl⟩, ?_⟩
  intro x y h
  have hy := reach y
  rw [← heq x y h] at hy
  obtain ⟨p, hp⟩ := reach x
  obtain ⟨q, hq⟩ := hy
  exact through_root A ⟨p, hp.trans (hd x)⟩ ⟨q, hq.trans (hd y)⟩

private theorem weak_layer (G : WGraph V) (P : Finpartition (Finset.univ : Finset V)) (R : ℝ)
    (hr : 0 < R) (hrad : ∀ B ∈ P.parts, RadiusLE G false B R) :
    ∃ F : Fin 2 → WForest V, (∀ i u v, G.dist u v ≤ (F i).dist u v) ∧
      ∀ u, ∃ i, ∀ v, P.part u = P.part v →
        (F i).dist u v ≤ ENNReal.ofReal R + ENNReal.ofReal R := by
  classical
  have hcent : ∀ B : ↥P.parts, ∃ z : V, ∀ x ∈ B.val, G.dist z x ≤ ENNReal.ofReal R :=
    fun B => hrad B.val B.property
  choose center hbound using hcent
  let c := fun x : V => center ⟨P.part x, P.part_mem.mpr (Finset.mem_univ _)⟩
  have heq : ∀ x y, P.part x = P.part y → c x = c y := fun _ _ h => congrArg center (Subtype.ext h)
  have hroute : ∀ x, Route G Set.univ (c x) x (ENNReal.ofReal R) := by
    intro x
    exact route_ball G
      (hbound ⟨P.part x, P.part_mem.mpr (Finset.mem_univ _)⟩ x (P.mem_part (Finset.mem_univ _)))
      ENNReal.ofReal_ne_top (fun _ _ => trivial)
  let idx : V → ℤ := fun x => ((Fintype.equivFin (Finset V) (P.part x)).val : ℤ)
  have idx_eq : ∀ x y, idx x = idx y → c x = c y := by
    intro x y h
    exact heq _ _ ((Fintype.equivFin (Finset V)).injective (Fin.ext (Int.ofNat_inj.mp h)))
  let rank : Fin 2 → V → ℤ := fun i x =>
    2 * (if i = 0 then idx x else -idx x) + (if x = c x then 0 else 1)
  let F : Fin 2 → WForest V := fun i => ⟨arrows c (rank i), arrows_acyclic c (rank i),
    fun _ => ENNReal.ofReal R, fun _ _ => ENNReal.ofReal_pos.mpr hr⟩
  refine ⟨F, ?_, ?_⟩
  · intro i u v
    refine le_iInf fun w => ?_
    have path : Route G Set.univ u v (w.edges.map (F i).w).sum := by
      induction w with
      | nil => exact ⟨.nil, by simp, by simp [WGraph.walkWeight]⟩
      | @cons x y z he p ih =>
        have edge : Route G Set.univ x y (ENNReal.ofReal R) := by
          rcases he with ⟨hc, _⟩ | ⟨hc, _⟩
          · rw [← hc]
            exact route_rev G (hroute x)
          · rw [← hc]
            exact hroute y
        rw [Walk.edges_cons, List.map_cons, List.sum_cons]
        exact route_add G edge ih
    obtain ⟨p, _, hp⟩ := path
    exact iInf_le_of_le p hp
  · intro u
    have horder : ∃ i : Fin 2, ∀ x, P.part u = P.part x → x ≠ c x → rank i (c x) < rank i x := by
      have helper : ∀ x, P.part u = P.part x → idx u = idx x ∧ idx (c u) = idx (c x) := by
        intro x he
        exact ⟨by simp only [idx, he], by rw [heq u x he]⟩
      by_cases h : idx (c u) ≤ idx u
      · refine ⟨0, ?_⟩
        intro x he hn
        obtain ⟨h₁, h₂⟩ := helper x he
        have he' : idx (c x) = idx x → c x = c (c x) := fun h => (idx_eq _ _ h).symm
        simp only [rank, if_true, if_neg hn]
        split
        · omega
        next hc =>
          have hne := mt he' hc
          omega
      · refine ⟨1, ?_⟩
        intro x he hn
        obtain ⟨h₁, h₂⟩ := helper x he
        simp only [rank, one_ne_zero, if_false, if_neg hn]
        split <;> omega
    obtain ⟨i, hi⟩ := horder
    have hpath : ∀ x, P.part u = P.part x → Close (F i) x (c u) (ENNReal.ofReal R) := by
      intro x he
      rw [heq u x he]
      by_cases hx : x = c x
      · rw [← hx]
        exact ⟨.nil, by simp⟩
      have ha : (F i).graph.Adj x (c x) := Or.inl ⟨rfl, hi x he hx⟩
      exact ⟨.cons ha .nil, by simp [F]⟩
    exact ⟨i, fun v hv => through_root (F i) (hpath u rfl) (hpath v hv)⟩

private theorem single_layer (G : WGraph V) (P : Finpartition (Finset.univ : Finset V))
    (strong : Bool) (R : ℝ) (hr : 0 < R) (hrad : ∀ B ∈ P.parts, RadiusLE G strong B R) :
    ∃ F : Fin (if strong = true then 1 else 2) → WForest V,
      (∀ i u v, G.dist u v ≤ (F i).dist u v) ∧
      (strong = true → ∀ i, (F i).IsSpanning G) ∧
      ∀ u, ∃ i, ∀ v, P.part u = P.part v →
        (F i).dist u v ≤ ENNReal.ofReal R + ENNReal.ofReal R := by
  cases strong with
  | false =>
    obtain ⟨F, hf, hd⟩ := weak_layer G P R hr hrad
    exact ⟨F, hf, by simp, hd⟩
  | true =>
    obtain ⟨A, hs, hd⟩ := strong_layer G P R hrad
    exact ⟨fun _ => A, fun _ => spanning_bound G A hs, fun _ _ => hs, fun x => ⟨0, hd x⟩⟩

end Forests

private noncomputable def clusterHST {V : Type} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (t : ℝ≥0∞) : HST V where
  leaves := Set.univ
  ρ x y := if x = y then 0 else if P.part x = P.part y then t else ∞
  self := by simp
  symm := by intro x y; simp only [eq_comm (a := y) (b := x), eq_comm (a := P.part y) (b := P.part x)]
  ultra := by
    intro x _ y _ z _
    split_ifs <;> first | exact le_top | exact bot_le | exact le_max_left _ _ | exact le_max_right _ _ | grind
  off := by simp

private theorem partition_scale {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (strong nbhd : Bool)
    (Δ α : ℝ) (s : ℕ) (Pi : Fin s → Finpartition (Finset.univ : Finset V))
    (hΔ : 0 < Δ) (hα : 0 < α) (hC : IsPairwiseCover G strong Δ α Pi)
    (hN : nbhd = true → IsNeighborhoodCover G strong Δ α Pi) :
    (∃ m ≤ (if strong = true then s else 2 * s), ∃ F : Fin m → WForest V,
        IsForestCover G F ∧ ForestScaleLE G F Δ (2 * α) ∧
        (strong = true → ∀ i, (F i).IsSpanning G) ∧
        (nbhd = true → ForestRamseyScale G F Δ (2 * α))) ∧
    (∃ m ≤ s, ∃ H : Fin m → HST V,
        IsHSTCover G H ∧ HSTScaleLE G H Δ (2 * α) ∧
        (nbhd = true → HSTRamseyScale G H Δ (2 * α))) := by
  classical
  let d := if strong = true then 1 else 2
  let t := ENNReal.ofReal (2 * α * Δ)
  have ht : ENNReal.ofReal (α * Δ) + ENNReal.ofReal (α * Δ) = t := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    unfold t
    congr 1
    ring
  choose F hdom hspan hdiam using fun i => single_layer G (Pi i) strong (α * Δ)
    (by positivity) (hC.1 i)
  have pair : ∀ u v, G.dist u v ≤ ENNReal.ofReal Δ → ∃ i, (Pi i).part u = (Pi i).part v := by
    intro u v h
    obtain ⟨i, C, hC, hu, hv⟩ := hC.2 u v h
    exact ⟨i, ((Pi i).part_eq_of_mem hC hu).trans ((Pi i).part_eq_of_mem hC hv).symm⟩
  have ball : nbhd = true → ∀ u, ∃ i, ∀ v, G.dist u v ≤ ENNReal.ofReal Δ →
      (Pi i).part u = (Pi i).part v := by
    intro h u
    obtain ⟨i, C, hC, hall⟩ := (hN h).2 u
    exact ⟨i, fun v hv => ((Pi i).part_eq_of_mem hC (hall u (by simp [graph_self]))).trans
      ((Pi i).part_eq_of_mem hC (hall v hv)).symm⟩
  constructor
  · let e : (Fin d × Fin s) ≃ Fin (d * s) := Fintype.equivFinOfCardEq (by simp)
    let A := fun j => F (e.symm j).2 (e.symm j).1
    refine ⟨d * s, by cases strong <;> simp [d], A,
      fun _ => hdom _ _, ?_, fun h _ => hspan _ h _, ?_⟩
    · intro u v h
      obtain ⟨i, he⟩ := pair u v h
      obtain ⟨j, hj⟩ := hdiam i u
      exact ⟨e (j,i), by simpa [A, ht, t] using (hj v he).trans_eq ht⟩
    · intro h u
      obtain ⟨i, hi⟩ := ball h u
      obtain ⟨j, hj⟩ := hdiam i u
      exact ⟨e (j,i), fun v hv => by simpa [A, t] using (hj v (hi v hv)).trans_eq ht⟩
  · let H := fun i => clusterHST (Pi i) t
    have hclose : ∀ i u v, (Pi i).part u = (Pi i).part v → (H i).ρ u v ≤ t := by
      intro i u v h
      simp [H, clusterHST, h]
      split <;> simp
    refine ⟨s, le_rfl, H, ?_, ?_, ?_⟩
    · intro i u v
      simp only [H, clusterHST]
      split
      next he => simp [he, graph_self]
      split
      next he =>
        obtain ⟨j, hj⟩ := hdiam i u
        exact (hdom i j u v).trans ((hj v he).trans_eq ht)
      exact le_top
    · intro u v h
      obtain ⟨i, hi⟩ := pair u v h
      exact ⟨i, hclose _ _ _ hi⟩
    · intro h u
      obtain ⟨i, hi⟩ := ball h u
      exact ⟨i, fun v hv => hclose _ _ _ (hi v hv)⟩

private theorem reduce_layers :
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : WGraph V) (ε α : ℝ) (s : ℕ)
        (strong nbhd : Bool),
        1 ≤ α → 0 < ε → ε ≤ 1 →
        (∀ Δ : ℝ, 0 < Δ → ∀ (W : Type) [Fintype W] [DecidableEq W] (H : WGraph W), WMinor H G →
          ∃ Pi : Fin s → Finpartition (Finset.univ : Finset W),
            IsPairwiseCover H strong Δ α Pi ∧
            (nbhd = true → IsNeighborhoodCover H strong Δ α Pi)) →
        (∃ m : ℕ, (m : ℝ) ≤ 360 * s * ε⁻¹ * logL (Fintype.card V) ∧
          ∃ F : Fin m → WForest V,
            IsForestCover G F ∧ ForestStretchLE G F ((2 + ε) * α) ∧
            (strong = true → ∀ i, (F i).IsSpanning G) ∧
            (nbhd = true → ForestAlmostRamsey G F ((2 + ε) * α))) ∧
        (∃ m : ℕ, (m : ℝ) ≤ 360 * s * ε⁻¹ * logL (Fintype.card V) ∧
          ∃ T : Fin m → HST V,
            IsHSTCover G T ∧ HSTStretchLE G T ((2 + ε) * α) ∧
            (nbhd = true → HSTAlmostRamsey G T ((2 + ε) * α))) := by
  classical
  intro V _ _ G ε α s strong nbhd ha he he' hall
  have hα : 0 < α := by linarith
  have h2 : 1 ≤ 2 * α := by linarith
  have hε : 0 < ε / 2 := by positivity
  have hε' : ε / 2 ≤ 1 := by linarith
  have heq : (1 + ε / 2) * (2 * α) = (2 + ε) * α := by ring
  constructor
  · obtain ⟨m, hm, F, hf, hs, hr, hp⟩ := global_forest G (2 * α) (ε / 2) (2 * s) nbhd strong
      h2 hε hε' (by
        intro d hd W _ H hminor
        obtain ⟨P, hP, hN⟩ := hall d hd W H hminor
        obtain ⟨m, hm, B, hb, hbd, hbs, hbr⟩ :=
          (partition_scale H strong nbhd d α s P hd hα hP hN).1
        exact ⟨m, hm.trans (by split <;> omega), B, hb, hbd, hbr, hbs⟩)
    rw [heq] at hs hr
    refine ⟨m, hm.trans_eq ?_, F, hf, hs, hp, hr⟩
    push_cast
    rw [inv_div]
    ring
  · obtain ⟨m, hm, H, hh, hs, hr⟩ := global_hst G (2 * α) (ε / 2) s nbhd h2 hε hε' (by
      intro d hd
      obtain ⟨P, hP, hN⟩ := hall d hd V G (self_minor G)
      exact (partition_scale G strong nbhd d α s P hd hα hP hN).2)
    rw [heq] at hs hr
    refine ⟨m, hm.trans ?_, H, hh, hs, hr⟩
    have hl : 0 ≤ logL (Fintype.card V) := le_trans zero_le_one (le_max_left _ _)
    rw [inv_div, div_eq_mul_inv]
    linarith only [show 0 ≤ s * ε⁻¹ * logL (Fintype.card V) by positivity]

private theorem minor_card {V W : Type} [Fintype V] [Fintype W] {G : WGraph V} {H : WGraph W}
    (h : WMinor H G) : Fintype.card W ≤ Fintype.card V := by
  obtain ⟨B, hb, hd, _⟩ := h
  choose f hf using fun a => (hb a).1
  apply Fintype.card_le_of_injective f
  intro x y he
  by_contra hxy
  exact Set.disjoint_left.mp (hd hxy) (hf x) (by rw [he]; exact hf y)

private theorem pad_clusters {V : Type} [Fintype V] [DecidableEq V]
    (G : WGraph V) {s m : ℕ} {Δ α : ℝ} {nbhd : Bool}
    (hms : m ≤ s) (P : Fin m → Finpartition (Finset.univ : Finset V))
    (hp : IsPairwiseCover G true Δ α P)
    (hn : nbhd = true → IsNeighborhoodCover G true Δ α P) :
    ∃ Q : Fin s → Finpartition (Finset.univ : Finset V),
      IsPairwiseCover G true Δ α Q ∧ (nbhd = true → IsNeighborhoodCover G true Δ α Q) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    have hr : ∀ i : Fin s, ∀ C ∈ (⊥ : Finpartition (Finset.univ : Finset V)).parts,
        RadiusLE G true C (α * Δ) := by
      intro _ C hc
      obtain ⟨x, _⟩ := (⊥ : Finpartition (Finset.univ : Finset V)).nonempty_of_mem_parts hc
      exact isEmptyElim x
    exact ⟨fun _ => ⊥, ⟨hr, fun x => isEmptyElim x⟩, fun _ => ⟨hr, fun x => isEmptyElim x⟩⟩
  | inr h =>
    obtain ⟨x⟩ := h
    obtain ⟨i, _⟩ := hp.2 x x (by simp [graph_self])
    obtain ⟨f, hf⟩ := pad (Nat.zero_lt_of_lt i.isLt) hms
    refine ⟨fun j => P (f j), ⟨fun j => hp.1 _, ?_⟩, fun h => ⟨fun j => hp.1 _, ?_⟩⟩
    · intro u v huv
      obtain ⟨i, hi⟩ := hp.2 u v huv
      obtain ⟨j, rfl⟩ := hf i
      exact ⟨j, hi⟩
    · intro u
      obtain ⟨i, hi⟩ := (hn h).2 u
      obtain ⟨j, rfl⟩ := hf i
      exact ⟨j, hi⟩

private theorem log_mono_nat {a b : ℕ} (h : a ≤ b) : logL a ≤ logL b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [logL]
  exact max_le_max le_rfl (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h))

private theorem uniform_paths {V : Type} [Fintype V] [DecidableEq V]
    (G : WGraph V) (ℓ π k : ℕ) (ε : ℝ) (tree : Bool)
    (he : 0 < ε) (hk : 0 < k)
    (hall : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : WGraph W), WMinor H G →
      IsLPiPathSeparable H ℓ π tree) :
    let a := (2 * (k : ℝ) - 1) * (1 + ε)
    let size := 192 * ℓ * (if tree then (k : ℝ) else logL (Fintype.card V)) *
      ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k) * logL (Fintype.card V)
    ∀ nb : Bool, ∀ Δ : ℝ, 0 < Δ → ∀ (W : Type) [Fintype W] [DecidableEq W] (H : WGraph W), WMinor H G →
      ∃ P : Fin ⌊size⌋₊ → Finpartition (Finset.univ : Finset W),
        IsPairwiseCover H true Δ (if nb then 2 * a else a) P ∧
          (nb = true → IsNeighborhoodCover H true Δ (if nb then 2 * a else a) P) := by
  classical
  intro a size nb Δ hΔ W _ _ H hm
  have hc := minor_card hm
  have hlog : 0 ≤ logL (Fintype.card W) := zero_le_one.trans (le_max_left _ _)
  have hl : 0 ≤ logL (Fintype.card V) := zero_le_one.trans (le_max_left _ _)
  have hsize : ((ℓ * stage_count (Fintype.card W) k π ε tree : ℕ) : ℝ) * logL (Fintype.card W) ≤ size := by
    have hs := stage_count_le (Fintype.card W) k π ε tree hk he
    have ht : (if tree then (k : ℝ) else logL (Fintype.card W)) ≤
        (if tree then (k : ℝ) else logL (Fintype.card V)) := by split <;> first | exact le_rfl | exact log_mono_nat hc
    have hb := hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity))
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left (log_mono_nat hc) (by positivity : 0 ≤ (ℓ : ℝ) * stage_count (Fintype.card W) k π ε tree)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg ℓ)) hl).trans_eq (by unfold size; ring)
  obtain ⟨hp,hn⟩ := cut_result H Δ a size hΔ _ hsize (fun d hd => path_cut (hall W H hm) d ε hd he k hk)
  cases nb with
  | false =>
    obtain ⟨s,hs,P,hP⟩ := hp
    exact pad_clusters H (Nat.le_floor hs) P hP (by simp)
  | true =>
    obtain ⟨s,hs,P,hP⟩ := hn
    have hpair : IsPairwiseCover H true Δ (2*a) P := by
      refine ⟨hP.1,?_⟩
      intro x y hxy
      obtain ⟨i,B,hb,hm⟩ := hP.2 x
      exact ⟨i,B,hb,hm x (by simp [graph_self]),hm y hxy⟩
    exact pad_clusters H (Nat.le_floor hs) P hpair (fun _ => hP)

private theorem paths_global {V : Type} [Fintype V] [DecidableEq V]
    (G : WGraph V) (ℓ π k : ℕ) (ε : ℝ) (tree : Bool)
    (he : 0 < ε) (he' : ε ≤ 1) (hk : 0 < k)
    (hall : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : WGraph W), WMinor H G →
      IsLPiPathSeparable H ℓ π tree) :
    let L := logL (Fintype.card V)
    let bound := 276480 * ε⁻¹ * ℓ * (if tree then (k : ℝ) else L) * ((π : ℝ) / ε) ^ ((1 : ℝ) / k) * L ^ 2
    (∃ m : ℕ, (m : ℝ) ≤ bound ∧ ∃ F : Fin m → WForest V,
      (∀ i, (F i).IsSpanning G) ∧ IsForestCover G F ∧ ForestStretchLE G F ((4 * k - 2) * (1 + ε))) ∧
    (∃ m : ℕ, (m : ℝ) ≤ bound ∧ ∃ H : Fin m → HST V,
      IsHSTCover G H ∧ HSTStretchLE G H ((4 * k - 2) * (1 + ε))) ∧
    (∃ m : ℕ, (m : ℝ) ≤ bound ∧ ∃ F : Fin m → WForest V,
      (∀ i, (F i).IsSpanning G) ∧ IsForestCover G F ∧ ForestStretchLE G F ((8 * k - 4) * (1 + ε)) ∧
      ForestAlmostRamsey G F ((8 * k - 4) * (1 + ε))) ∧
    (∃ m : ℕ, (m : ℝ) ≤ bound ∧ ∃ H : Fin m → HST V,
      IsHSTCover G H ∧ HSTStretchLE G H ((8 * k - 4) * (1 + ε)) ∧
      HSTAlmostRamsey G H ((8 * k - 4) * (1 + ε))) := by
  intro L bound
  let η := ε / (1 + ε / 2)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := (div_le_self he.le (by linarith)).trans he'
  have hηinv : η⁻¹ ≤ 2 * ε⁻¹ := by
    unfold η
    rw [inv_div,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) he.le
  let a := (2 * (k : ℝ) - 1) * (1 + ε / 2)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have h₁ : (2 + η) * a = (4 * k - 2) * (1 + ε) := by
    unfold η a
    have h : 0 < 1 + ε / 2 := by positivity
    field_simp
    ring
  have h₂ : (2 + η) * (2 * a) = (8 * k - 4) * (1 + ε) := by linarith
  let u := if tree then (k : ℝ) else L
  let size := 192 * ℓ * u * ((π : ℝ) / min (ε / 2) 1) ^ ((1 : ℝ) / k) * L
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hu : 0 ≤ u := by unfold u; split <;> positivity
  have hpow : ((π : ℝ) / min (ε / 2) 1) ^ ((1 : ℝ) / k) ≤ 2 * ((π : ℝ) / ε) ^ ((1 : ℝ) / k) := by
    rw [min_eq_left (by linarith : ε / 2 ≤ 1),show (π : ℝ) / (ε / 2) = 2 * (π / ε) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      ((div_le_iff₀ (by positivity)).mpr (by linarith))) (by positivity)
  have hsize : 360 * (⌊size⌋₊ : ℝ) * η⁻¹ * L ≤ bound := by
    have hh := Nat.floor_le (show 0 ≤ size by unfold size; positivity)
    have hb : (⌊size⌋₊ : ℝ) ≤ 192 * ℓ * u * (2 * ((π : ℝ) / ε) ^ ((1 : ℝ) / k)) * L := by
      exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hL)
    calc
      _ ≤ 360 * (192 * ℓ * u * (2 * ((π : ℝ) / ε) ^ ((1 : ℝ) / k)) * L) * (2 * ε⁻¹) * L := by gcongr
      _ = bound := by unfold bound u; ring
  have hc := uniform_paths G ℓ π k (ε / 2) tree (by positivity) hk hall
  obtain ⟨⟨m,hm,F,hF,hs,hp,_⟩,m',hm',H,hH,hs',_⟩ :=
    reduce_layers V G η a ⌊size⌋₊ true false ha hη hη' (hc false)
  obtain ⟨⟨l,hl,U,hU,hu',hp',hr⟩,l',hl',Z,hZ,hz,hz'⟩ :=
    reduce_layers V G η (2*a) ⌊size⌋₊ true true (by linarith) hη hη' (hc true)
  rw [h₁] at hs hs'
  rw [h₂] at hu' hr hz hz'
  exact ⟨⟨m,hm.trans hsize,F,hp rfl,hF,hs⟩,⟨m',hm'.trans hsize,H,hH,hs'⟩,
    ⟨l,hl.trans hsize,U,hp' rfl,hU,hu',hr rfl⟩,⟨l',hl'.trans hsize,Z,hZ,hz,hz' rfl⟩⟩

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : WGraph V) (ℓ π k : ℕ) (ε : ℝ),
        0 < ε → ε ≤ 1 → 0 < k →
        IsLPiPathSeparable G ℓ π false →
        (∀ (W : Type) [Fintype W] [DecidableEq W] (H : WGraph W), WMinor H G →
          IsLPiPathSeparable H ℓ π false) →
        ((∃ m : ℕ, (m : ℝ) ≤ C * ε⁻¹ * ℓ * ((π : ℝ) / ε) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ^ 3 ∧ ∃ T : Fin m → WForest V,
            (∀ i, (T i).IsSpanning G) ∧
            IsForestCover G T ∧
            ForestStretchLE G T ((4 * (k : ℝ) - 2) * (1 + ε))) ∧
          (∃ m : ℕ, (m : ℝ) ≤ C * ε⁻¹ * ℓ * ((π : ℝ) / ε) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ^ 3 ∧ ∃ H : Fin m → HST V,
            IsHSTCover G H ∧
            HSTStretchLE G H ((4 * (k : ℝ) - 2) * (1 + ε))) ∧
          (∃ m : ℕ, (m : ℝ) ≤ C * ε⁻¹ * ℓ * ((π : ℝ) / ε) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ^ 3 ∧ ∃ T : Fin m → WForest V,
            (∀ i, (T i).IsSpanning G) ∧
            IsForestCover G T ∧
            ForestStretchLE G T ((8 * (k : ℝ) - 4) * (1 + ε)) ∧
            ForestAlmostRamsey G T ((8 * (k : ℝ) - 4) * (1 + ε))) ∧
          (∃ m : ℕ, (m : ℝ) ≤ C * ε⁻¹ * ℓ * ((π : ℝ) / ε) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ^ 3 ∧ ∃ H : Fin m → HST V,
            IsHSTCover G H ∧
            HSTStretchLE G H ((8 * (k : ℝ) - 4) * (1 + ε)) ∧
            HSTAlmostRamsey G H ((8 * (k : ℝ) - 4) * (1 + ε)))) ∧
        ((IsLPiPathSeparable G ℓ π true ∧
            ∀ (W : Type) [Fintype W] [DecidableEq W] (H : WGraph W), WMinor H G →
              IsLPiPathSeparable H ℓ π true) →
          (∃ m : ℕ, (m : ℝ) ≤ C * ε⁻¹ * ℓ * k * ((π : ℝ) / ε) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ^ 2 ∧ ∃ T : Fin m → WForest V,
            (∀ i, (T i).IsSpanning G) ∧
            IsForestCover G T ∧
            ForestStretchLE G T ((4 * (k : ℝ) - 2) * (1 + ε))) ∧
          (∃ m : ℕ, (m : ℝ) ≤ C * ε⁻¹ * ℓ * k * ((π : ℝ) / ε) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ^ 2 ∧ ∃ H : Fin m → HST V,
            IsHSTCover G H ∧
            HSTStretchLE G H ((4 * (k : ℝ) - 2) * (1 + ε))) ∧
          (∃ m : ℕ, (m : ℝ) ≤ C * ε⁻¹ * ℓ * k * ((π : ℝ) / ε) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ^ 2 ∧ ∃ T : Fin m → WForest V,
            (∀ i, (T i).IsSpanning G) ∧
            IsForestCover G T ∧
            ForestStretchLE G T ((8 * (k : ℝ) - 4) * (1 + ε)) ∧
            ForestAlmostRamsey G T ((8 * (k : ℝ) - 4) * (1 + ε))) ∧
          (∃ m : ℕ, (m : ℝ) ≤ C * ε⁻¹ * ℓ * k * ((π : ℝ) / ε) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ^ 2 ∧ ∃ H : Fin m → HST V,
            IsHSTCover G H ∧
            HSTStretchLE G H ((8 * (k : ℝ) - 4) * (1 + ε)) ∧
            HSTAlmostRamsey G H ((8 * (k : ℝ) - 4) * (1 + ε)))) := by
  refine ⟨276480, by norm_num, ?_⟩
  intro V _ _ G ℓ π k ε he he' hk _ hall
  constructor
  · have h := paths_global G ℓ π k ε false he he' hk hall
    have hsize : 276480 * ε⁻¹ * ℓ * logL (Fintype.card V) * ((π : ℝ) / ε) ^ ((1 : ℝ) / k) *
        logL (Fintype.card V) ^ 2 = 276480 * ε⁻¹ * ℓ * ((π : ℝ) / ε) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ^ 3 := by ring
    simpa only [Bool.false_eq_true, if_false, hsize] using h
  · rintro ⟨_,ht⟩
    exact paths_global G ℓ π k ε true he he' hk ht
