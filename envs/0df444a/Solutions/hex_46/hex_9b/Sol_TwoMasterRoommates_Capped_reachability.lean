-- Prove2me | solution 1 for TwoMasterRoommates.Capped.reachability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:56:00.217235+00:00
-- url     : https://prove2.me/submissions/3ba6bbcc-18c7-4344-bb25-bc5fb691d72d

import Definitions.hex_0a.hex_41.Def_TwoMasterRoommates_Capped_Batch
import Theorems.hex_a1.hex_ad.Thm_TwoMasterRoommates_Capped_lemma_B_2
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
variable {n : ℕ}
def Proc (F : Instance ℤ n) (s : BatchState n) (x : Fin n) : Prop :=
  F.a x ≤ s.i ∨ F.b x < s.j
def qOf (F : Instance ℤ n) (s : BatchState n) (m : Fin n → Option (Fin n)) (x : Fin n) : ℤ :=
  match m x with
  | some y => F.r x y
  | none => s.j
def Dec (m : Fin n → Option (Fin n)) (Don : Finset (Fin n)) (x : Fin n) : Prop :=
  (m x).isSome ∨ x ∈ Don
structure SInv (F : Instance ℤ n) (s : BatchState n) (m : Fin n → Option (Fin n))
    (Don : Finset (Fin n)) : Prop where
  invol : ∀ x y, m x = some y → m y = some x
  nofix : ∀ x, m x ≠ some x
  dom : ∀ x, (m x).isSome ↔
    ((Proc F s x ∧ x ∉ Don) ∨ x ∈ endpoints (inputEdges s) ∨ x ∈ s.h)
  don_proc : ∀ d ∈ Don, Proc F s d
  don_none : ∀ d ∈ Don, m d = none
  card : Don.card = s.q
  don_cls : ∀ d ∈ Don, F.isA d = false ∧ F.a d = s.i ∧ ((s.j : ℤ) : WithTop ℤ) ≤ F.κ d
  edges : ∀ e ∈ inputEdges s, m e.1 = some e.2
  caps : ∀ x y, m x = some y → ((F.r x y : ℤ) : WithTop ℤ) ≤ F.κ x
  stab : ∀ x y, x ≠ y → Dec m Don x → Dec m Don y →
    ¬ (F.r x y < qOf F s m x ∧ F.r y x < qOf F s m y)
  inact : ∀ x, Dec m Don x → x ∉ endpoints (inputEdges s) →
    qOf F s m x ≤ (if F.isA x then s.i else s.j)
noncomputable def Fall (s t : BatchState n) (hl ht : Option (ActualEdge n)) :
    Finset (ActualEdge n) :=
  inputEdges s ∪ optEdges t.eb ∪ optEdges t.z ∪ optEdges hl ∪ optEdges ht
noncomputable def outE (s t : BatchState n) : Finset (ActualEdge n) :=
  optEdges t.eb ∪ optEdges s.eb ∪ optEdges t.z
structure BStep (F : Instance ℤ n) (s t : BatchState n) : Type where
  hl : Option (ActualEdge n)
  ht : Option (ActualEdge n)
  MK : BatchPopulation F s t.j (Fall s t hl ht) t.q → BatchPopulation F s t.j (Fall s t hl ht) t.q
  bounds : StateBounds F s
  lt : s.i < t.j
  le_max : t.j ≤ maxRank F.a
  ti : t.i = s.j
  tq : t.q ≤ n
  tea : t.ea = s.eb
  disj : DisjointEdges (Fall s t hl ht)
  fresh : ∀ e ∈ Fall s t hl ht, e ∈ inputEdges s ∨ endpoints {e} ⊆ freeRegion F s
  hnew : ∀ e ∈ optEdges hl ∪ optEdges ht, e ∉ inputEdges s
  sh_eb : ∀ e ∈ optEdges t.eb, EdgeShape e fun u v => F.isA u = true ∧ F.a u ≤ t.j ∧ t.j < F.a v
  sh_z : ∀ e ∈ optEdges t.z, EdgeShape e fun u v => F.isA u = true ∧ F.isA v = false ∧
      F.a u < t.j ∧ F.a v = t.j ∧ s.j < F.b v
  sh_hl : ∀ e ∈ optEdges hl, EdgeShape e fun u v => u ∈ freeRegion F s ∧ F.isA u = true ∧
      F.a u < t.j ∧ v ∈ terminalA F t.j s.j
  sh_ht : ∀ e ∈ optEdges ht, EdgeShape e fun u v => u ∈ freeRegion F s ∧ F.isA u = true ∧
      F.a u = t.j ∧ F.b u = s.j ∧ v ∈ terminalA F t.j s.j
  capV : ∀ v ∈ endpoints (Fall s t hl ht), (actualQ F (Fall s t hl ht) v : WithTop ℤ) ≤ F.κ v
  rowB : ∀ v ∈ endpoints (Fall s t hl ht), v ∈ freeRegion F s → F.isA v = false → F.b v = s.j →
      actualQ F (Fall s t hl ht) v = s.j
  ownA : ∀ v ∈ endpoints (Fall s t hl ht), F.isA v = true → F.a v ≤ t.j →
      t.j < actualQ F (Fall s t hl ht) v → v ∈ endpoints (optEdges t.eb)
  ownB : ∀ v ∈ endpoints (Fall s t hl ht), F.isA v = false → F.b v ≤ s.j →
      s.j < actualQ F (Fall s t hl ht) v → v ∈ endpoints (optEdges s.eb)
  noWA : ∀ v ∈ endpoints (Fall s t hl ht), F.isA v = true → t.j < F.a v → F.b v ≤ s.j →
      actualQ F (Fall s t hl ht) v ≤ t.j
  wrongB : ∀ v ∈ endpoints (Fall s t hl ht), F.isA v = false → s.j < F.b v → F.a v ≤ t.j →
      s.j < actualQ F (Fall s t hl ht) v → F.a v = t.j ∧ v ∈ endpoints (optEdges t.z)
  rect : ∀ v ∈ endpoints (Fall s t hl ht), t.j < F.a v → s.j < F.b v →
      v ∈ endpoints (optEdges t.eb ∪ optEdges s.eb)
  bndB : ∀ v ∈ endpoints (Fall s t hl ht), F.isA v = false → F.a v = t.j → s.j < F.b v →
      v ∈ endpoints (outE s t)
  th : t.h = (terminalA F t.j s.j ∩ endpoints (Fall s t hl ht)) \ endpoints (outE s t)
  thc : t.h.card ≤ 2
  inact : ∀ v ∈ endpoints (Fall s t hl ht) \ endpoints (outE s t),
      inactive F (Fall s t hl ht) t.j s.j v
  tokCap : ∀ y ∈ batchJ F s (Fall s t hl ht) ∪ batchD F s t.j (Fall s t hl ht),
      ((s.j : ℤ) : WithTop ℤ) ≤ F.κ y
  laCap : ∀ y ∈ terminalA F t.j s.j \ endpoints (Fall s t hl ht), ((t.j : ℤ) : WithTop ℤ) ≤ F.κ y
  qle : t.q ≤ ((Finset.univ.filter fun y => F.isA y = false ∧ F.a y = t.j ∧ s.j < F.b y) \
      endpoints (Fall s t hl ht)).card
  pairV : ∀ u ∈ endpoints (Fall s t hl ht), ∀ v ∈ endpoints (Fall s t hl ht), u ≠ v →
      ¬ (F.r u v < actualQ F (Fall s t hl ht) u ∧ F.r v u < actualQ F (Fall s t hl ht) v)
  pairTok : ∀ y ∈ batchJ F s (Fall s t hl ht) ∪ batchD F s t.j (Fall s t hl ht),
      ∀ f ∈ endpoints (Fall s t hl ht), ¬ (F.r y f < s.j ∧ F.r f y < actualQ F (Fall s t hl ht) f)
  pairLA : ∀ y ∈ terminalA F t.j s.j \ endpoints (Fall s t hl ht), ∀ f ∈ endpoints (Fall s t hl ht),
      ¬ (F.r y f < t.j ∧ F.r f y < actualQ F (Fall s t hl ht) f)
  recv : 0 < t.q → ∀ f ∈ endpoints (Fall s t hl ht), F.isA f = true →
      ¬ (t.j < actualQ F (Fall s t hl ht) f ∧ F.b f < s.j)
  ksol : KSolution (kernelOf F s t.j (Fall s t hl ht) t.q) MK
noncomputable def mkM {F : Instance ℤ n} {s t : BatchState n} (B : BStep F s t)
    (m : Fin n → Option (Fin n)) (Don : Finset (Fin n)) (σ : Fin s.q ≃ {x // x ∈ Don})
    (x : Fin n) : Option (Fin n) := by
  classical
  exact if (m x).isSome then m x
  else if x ∈ endpoints (Fall s t B.hl B.ht) then some (actualMate (Fall s t B.hl B.ht) x)
  else if hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht) then
    match B.MK (Sum.inl ⟨x, hx⟩) with
    | Sum.inl y => some y.val
    | Sum.inr (Sum.inl k) => some (σ k).val
    | Sum.inr (Sum.inr _) => none
  else if hd : x ∈ Don then
    match B.MK (Sum.inr (Sum.inl (σ.symm ⟨x, hd⟩))) with
    | Sum.inl y => some y.val
    | _ => none
  else none
noncomputable def mkDon {F : Instance ℤ n} {s t : BatchState n} (B : BStep F s t) :
    Finset (Fin n) := by
  classical
  exact (batchActual F s t.j (Fall s t B.hl B.ht)).filter fun x =>
    ∃ hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht), ∃ k : Fin t.q,
      B.MK (Sum.inl ⟨x, hx⟩) = Sum.inr (Sum.inr k)
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
variable {n : ℕ}
theorem swap_swap (I : Instance ℤ n) : I.swap.swap = I := by
  cases I; simp [Instance.swap]
theorem swap_r (I : Instance ℤ n) : I.swap.r = I.r := by
  funext v x; unfold Instance.r Instance.swap; cases h : I.isA v <;> simp [h]
theorem swap_κ (I : Instance ℤ n) : I.swap.κ = I.κ := rfl
theorem loc_r (I : Instance ℤ n) (s : BatchState n) : (localInstance I s).r = I.r := by
  unfold localInstance; split
  · rfl
  · exact swap_r I
theorem loc_κ (I : Instance ℤ n) (s : BatchState n) : (localInstance I s).κ = I.κ := by
  unfold localInstance; split <;> rfl
theorem loc_arc (I : Instance ℤ n) {s t : BatchState n} (h : t.orientA = !s.orientA) :
    localInstance I t = (localInstance I s).swap := by
  unfold localInstance
  cases hs : s.orientA <;> simp [hs] at h <;> simp [h, swap_swap]
theorem le_foldl_max (l : List ℤ) : ∀ b : ℤ, b ≤ l.foldl max b ∧ ∀ a ∈ l, a ≤ l.foldl max b := by
  induction l with
  | nil => intro b; simp
  | cons c l ih =>
    intro b
    obtain ⟨h1, h2⟩ := ih (max b c)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact le_trans (le_max_right _ _) h1
    · exact h2 a ha
theorem le_maxRank (f : Fin n → ℤ) (x : Fin n) : f x ≤ maxRank f := by
  unfold maxRank
  apply (le_foldl_max _ _).2
  rw [Finset.mem_toList]
  unfold attained
  classical
  exact Finset.mem_image_of_mem f (Finset.mem_univ x)
theorem dense_nonneg {f : Fin n → ℤ} (h : DenseMap f) (x : Fin n) : 0 ≤ f x := by
  classical
  have hx : f x ∈ attained f := by
    unfold attained; exact Finset.mem_image_of_mem f (Finset.mem_univ x)
  unfold DenseMap at h
  rw [h] at hx
  obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hx
  rw [← ht]; exact Int.natCast_nonneg t
theorem bstep_of_ABatch {F : Instance ℤ n} {s t : BatchState n} (hb : ABatch F s t) :
    Nonempty (BStep F s t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hl, ht, hrest⟩ := hb
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, MK, hMK⟩ := hrest
  exact ⟨⟨hl, ht, MK, h1, h2, h3, h4, h5, h6, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, hMK⟩⟩
theorem mk_old {F : Instance ℤ n} {s t : BatchState n} {m : Fin n → Option (Fin n)}
    {Don : Finset (Fin n)} (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) {x : Fin n}
    (hx : (m x).isSome) : mkM B m Don σ x = m x := by
  unfold mkM; simp [hx]
theorem mem_endpoints {F : Finset (ActualEdge n)} {x : Fin n} :
    x ∈ endpoints F ↔ ∃ e ∈ F, x = e.1 ∨ x = e.2 := by
  unfold endpoints; simp [Finset.mem_biUnion]
theorem disj_eq {F : Finset (ActualEdge n)} (hF : DisjointEdges F) {e f : ActualEdge n}
    (he : e ∈ F) (hf : f ∈ F) {x : Fin n} (hxe : x = e.1 ∨ x = e.2) (hxf : x = f.1 ∨ x = f.2) :
    e = f := by
  by_contra hne
  have hd : Disjoint ({e.1, e.2} : Set (Fin n)) {f.1, f.2} := hF.2 he hf hne
  rw [Set.disjoint_left] at hd
  apply hd (a := x)
  · rcases hxe with h | h <;> simp [h]
  · rcases hxf with h | h <;> simp [h]
theorem actualMate_spec {F : Finset (ActualEdge n)} (hF : DisjointEdges F) {e : ActualEdge n}
    (he : e ∈ F) : actualMate F e.1 = e.2 ∧ actualMate F e.2 = e.1 := by
  have hlt := hF.1 e he
  have key : ∀ v, (v = e.1 ∨ v = e.2) →
      F.toList.find? (fun e' => decide (e'.1 = v ∨ e'.2 = v)) = some e := by
    intro v hv
    cases hfind : F.toList.find? (fun e' => decide (e'.1 = v ∨ e'.2 = v)) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hfind
      have := hfind e (Finset.mem_toList.2 he)
      simp only [decide_eq_true_eq] at this
      rcases hv with h | h
      · exact this (Or.inl h.symm)
      · exact this (Or.inr h.symm)
    | some e' =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hp := List.find?_some hfind
      simp only [decide_eq_true_eq] at hp
      rw [Finset.mem_toList] at hmem
      congr 1
      symm
      exact disj_eq hF he hmem hv (by rcases hp with h | h <;> simp [h])
  constructor
  · unfold actualMate; rw [key e.1 (Or.inl rfl)]; simp
  · unfold actualMate; rw [key e.2 (Or.inr rfl)]
    have : e.1 ≠ e.2 := ne_of_lt hlt
    simp [this]
theorem actualMate_mem {F : Finset (ActualEdge n)} (hF : DisjointEdges F) {x : Fin n}
    (hx : x ∈ endpoints F) :
    ∃ e ∈ F, (x = e.1 ∧ actualMate F x = e.2) ∨ (x = e.2 ∧ actualMate F x = e.1) := by
  obtain ⟨e, he, hxe⟩ := mem_endpoints.1 hx
  obtain ⟨h1, h2⟩ := actualMate_spec hF he
  refine ⟨e, he, ?_⟩
  rcases hxe with rfl | rfl
  · exact Or.inl ⟨rfl, h1⟩
  · exact Or.inr ⟨rfl, h2⟩
theorem actualMate_invol {F : Finset (ActualEdge n)} (hF : DisjointEdges F) {x : Fin n}
    (hx : x ∈ endpoints F) :
    actualMate F x ∈ endpoints F ∧ actualMate F (actualMate F x) = x ∧ actualMate F x ≠ x := by
  obtain ⟨e, he, h⟩ := actualMate_mem hF hx
  have hlt := hF.1 e he
  obtain ⟨h1, h2⟩ := actualMate_spec hF he
  rcases h with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · rw [hm]; exact ⟨mem_endpoints.2 ⟨e, he, Or.inr rfl⟩, h2, (ne_of_lt hlt).symm⟩
  · rw [hm]; exact ⟨mem_endpoints.2 ⟨e, he, Or.inl rfl⟩, h1, ne_of_lt hlt⟩
theorem ksol_invol {ι R : Type} [LinearOrder R] {K : Kernel ι R} {M : ι → ι}
    (h : KSolution K M) (v : ι) : M (M v) = v := h.1.1 v
theorem ksol_ne {ι R : Type} [LinearOrder R] {K : Kernel ι R} {M : ι → ι}
    (h : KSolution K M) (v : ι) : M v ≠ v := h.1.2 v
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
variable {n : ℕ}
section
variable {F : Instance ℤ n} {s t : BatchState n} {m : Fin n → Option (Fin n)}
  {Don : Finset (Fin n)}
theorem free_props {x : Fin n} (hx : x ∈ freeRegion F s) :
    ¬ Proc F s x ∧ x ∉ s.h ∧ x ∉ endpoints (inputEdges s) := by
  unfold freeRegion boundary rectangle at hx
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, not_or] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨?_, h2, h3⟩
  unfold Proc; omega
theorem free_none (h : SInv F s m Don) {x : Fin n} (hx : x ∈ freeRegion F s) : m x = none := by
  obtain ⟨h1, h2, h3⟩ := free_props hx
  cases hm : m x with
  | none => rfl
  | some y =>
    exfalso
    have := (h.dom x).1 (by simp [hm])
    rcases this with ⟨hp, -⟩ | hp | hp
    · exact h1 hp
    · exact h3 hp
    · exact h2 hp
theorem inputEdges_sub_Fall (hl ht : Option (ActualEdge n)) :
    inputEdges s ⊆ Fall s t hl ht := by
  intro e he; unfold Fall
  simp only [Finset.mem_union]; tauto
theorem endpoints_mono {G H : Finset (ActualEdge n)} (hGH : G ⊆ H) {x : Fin n}
    (hx : x ∈ endpoints G) : x ∈ endpoints H := by
  obtain ⟨e, he, hxe⟩ := mem_endpoints.1 hx
  exact mem_endpoints.2 ⟨e, hGH he, hxe⟩
theorem actual_props (hsb : StateBounds F s) {τ : ℤ} {G : Finset (ActualEdge n)} {x : Fin n}
    (hx : x ∈ batchActual F s τ G) :
    s.i < F.a x ∧ ¬ Proc F s x ∧ x ∉ s.h ∧ x ∉ endpoints G := by
  have hh := hsb.2.2.2.2.2.2
  unfold batchActual batchW batchJ batchD at hx
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and, not_or] at hx
  unfold Proc
  rcases hx with (⟨⟨hA, hr⟩, hG⟩ | ⟨⟨hB, hb, ha⟩, hs, hG⟩) | ⟨⟨hB, h1, h2, h3⟩, hG⟩
  · refine ⟨by omega, by omega, ?_, hG⟩
    intro hs; have := (hh x hs).1; rw [hA] at this; exact Bool.noConfusion this
  · exact ⟨ha, by omega, hs, hG⟩
  · refine ⟨h1, by omega, ?_, hG⟩
    intro hs; have := (hh x hs).2
    unfold boundary at this; simp only [Finset.mem_filter] at this; omega
theorem actual_none (h : SInv F s m Don) (B : BStep F s t) {x : Fin n}
    (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)) :
    m x = none ∧ x ∉ endpoints (Fall s t B.hl B.ht) := by
  obtain ⟨-, h1, h2, h3⟩ := actual_props B.bounds hx
  refine ⟨?_, h3⟩
  cases hm : m x with
  | none => rfl
  | some y =>
    exfalso
    rcases (h.dom x).1 (by simp [hm]) with ⟨hp, -⟩ | hp | hp
    · exact h1 hp
    · exact h3 (endpoints_mono (inputEdges_sub_Fall _ _) hp)
    · exact h2 hp
theorem fall_some (h : SInv F s m Don) (B : BStep F s t) {x : Fin n}
    (hx : x ∈ endpoints (Fall s t B.hl B.ht)) (hs : (m x).isSome) :
    m x = some (actualMate (Fall s t B.hl B.ht) x) := by
  obtain ⟨e, he, hxe⟩ := mem_endpoints.1 hx
  obtain ⟨h1, h2⟩ := actualMate_spec B.disj he
  rcases B.fresh e he with hin | hfr
  · have he1 := h.edges e hin
    rcases hxe with rfl | rfl
    · rw [he1, h1]
    · rw [h.invol _ _ he1, h2]
  · exfalso
    have hxf : x ∈ freeRegion F s := hfr (mem_endpoints.2 ⟨e, Finset.mem_singleton_self e, hxe⟩)
    rw [free_none h hxf] at hs; exact Bool.noConfusion hs
theorem fall_none_or (h : SInv F s m Don) (B : BStep F s t) {x : Fin n}
    (hx : x ∈ endpoints (Fall s t B.hl B.ht)) :
    m x = none ∨ m x = some (actualMate (Fall s t B.hl B.ht) x) := by
  cases hm : m x with
  | none => exact Or.inl rfl
  | some y => exact Or.inr (hm ▸ fall_some h B hx (by simp [hm]))
theorem don_not_fall (h : SInv F s m Don) (B : BStep F s t) {d : Fin n} (hd : d ∈ Don) :
    d ∉ endpoints (Fall s t B.hl B.ht) := by
  intro hx
  obtain ⟨e, he, hxe⟩ := mem_endpoints.1 hx
  rcases B.fresh e he with hin | hfr
  · have : d ∈ endpoints (inputEdges s) := mem_endpoints.2 ⟨e, hin, hxe⟩
    have hs := (h.dom d).2 (Or.inr (Or.inl this))
    rw [h.don_none d hd] at hs; exact Bool.noConfusion hs
  · have hxf : d ∈ freeRegion F s := hfr (mem_endpoints.2 ⟨e, Finset.mem_singleton_self e, hxe⟩)
    exact (free_props hxf).1 (h.don_proc d hd)
theorem don_not_actual (h : SInv F s m Don) (B : BStep F s t) {d : Fin n} (hd : d ∈ Don) :
    d ∉ batchActual F s t.j (Fall s t B.hl B.ht) := by
  intro hx
  exact (actual_props B.bounds hx).2.1 (h.don_proc d hd)
variable (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don})
theorem mkM_fall {x : Fin n} (hm : m x = none) (hx : x ∈ endpoints (Fall s t B.hl B.ht)) :
    mkM B m Don σ x = some (actualMate (Fall s t B.hl B.ht) x) := by
  unfold mkM; simp [hm, hx]
theorem mkM_act_inl {x : Fin n} (hm : m x = none) (hx' : x ∉ endpoints (Fall s t B.hl B.ht))
    (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)) {y}
    (hy : B.MK (Sum.inl ⟨x, hx⟩) = Sum.inl y) : mkM B m Don σ x = some y.val := by
  unfold mkM; simp only [hm, Option.isSome_none, hx', Bool.false_eq_true, if_false]
  rw [dif_pos hx]; simp only [hy]
theorem mkM_act_tok {x : Fin n} (hm : m x = none) (hx' : x ∉ endpoints (Fall s t B.hl B.ht))
    (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)) {k}
    (hy : B.MK (Sum.inl ⟨x, hx⟩) = Sum.inr (Sum.inl k)) : mkM B m Don σ x = some (σ k).val := by
  unfold mkM; simp only [hm, Option.isSome_none, hx', Bool.false_eq_true, if_false]
  rw [dif_pos hx]; simp only [hy]
theorem mkM_act_syn {x : Fin n} (hm : m x = none) (hx' : x ∉ endpoints (Fall s t B.hl B.ht))
    (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)) {k}
    (hy : B.MK (Sum.inl ⟨x, hx⟩) = Sum.inr (Sum.inr k)) : mkM B m Don σ x = none := by
  unfold mkM; simp only [hm, Option.isSome_none, hx', Bool.false_eq_true, if_false]
  rw [dif_pos hx]; simp only [hy]
theorem mkM_don_inl (h : SInv F s m Don) {k : Fin s.q} {y}
    (hy : B.MK (Sum.inr (Sum.inl k)) = Sum.inl y) : mkM B m Don σ (σ k).val = some y.val := by
  have hd := (σ k).2
  have hm := h.don_none _ hd
  have h1 := don_not_fall h B hd
  have h2 := don_not_actual h B hd
  unfold mkM; simp only [hm, Option.isSome_none, h1, Bool.false_eq_true, if_false]
  rw [dif_neg h2, dif_pos hd]
  have : σ.symm ⟨(σ k).val, hd⟩ = k := by simp
  simp only [this, hy]
theorem mkM_don_tok (h : SInv F s m Don) {k : Fin s.q} {k'}
    (hy : B.MK (Sum.inr (Sum.inl k)) = Sum.inr k') : mkM B m Don σ (σ k).val = none := by
  have hd := (σ k).2
  have hm := h.don_none _ hd
  have h1 := don_not_fall h B hd
  have h2 := don_not_actual h B hd
  unfold mkM; simp only [hm, Option.isSome_none, h1, Bool.false_eq_true, if_false]
  rw [dif_neg h2, dif_pos hd]
  have : σ.symm ⟨(σ k).val, hd⟩ = k := by simp
  simp only [this, hy]
theorem mkM_none_else {x : Fin n} (hm : m x = none) (h1 : x ∉ endpoints (Fall s t B.hl B.ht))
    (h2 : x ∉ batchActual F s t.j (Fall s t B.hl B.ht)) (h3 : x ∉ Don) :
    mkM B m Don σ x = none := by
  unfold mkM; simp only [hm, Option.isSome_none, h1, Bool.false_eq_true, if_false]
  rw [dif_neg h2, dif_neg h3]
theorem mkM_fall_edge (h : SInv F s m Don) {e : ActualEdge n} (he : e ∈ Fall s t B.hl B.ht) :
    mkM B m Don σ e.1 = some e.2 ∧ mkM B m Don σ e.2 = some e.1 := by
  obtain ⟨h1, h2⟩ := actualMate_spec B.disj he
  have key : ∀ x, x ∈ endpoints (Fall s t B.hl B.ht) →
      mkM B m Don σ x = some (actualMate (Fall s t B.hl B.ht) x) := by
    intro x hx
    rcases fall_none_or h B hx with hm | hm
    · exact mkM_fall B σ hm hx
    · rw [mk_old B σ (by simp [hm]), hm]
  constructor
  · rw [key _ (mem_endpoints.2 ⟨e, he, Or.inl rfl⟩), h1]
  · rw [key _ (mem_endpoints.2 ⟨e, he, Or.inr rfl⟩), h2]
end
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
variable {n : ℕ}
section Step
variable {F : Instance ℤ n} {s t : BatchState n} {m : Fin n → Option (Fin n)}
  {Don : Finset (Fin n)}
theorem mk_invol (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) :
    ∀ x y, mkM B m Don σ x = some y → mkM B m Don σ y = some x := by
  intro x y hxy
  have hK := B.ksol
  by_cases hs : (m x).isSome
  · rw [mk_old B σ hs] at hxy
    have hy := h.invol _ _ hxy
    rw [mk_old B σ (by simp [hy]), hy]
  have hm : m x = none := by simpa using hs
  by_cases hf : x ∈ endpoints (Fall s t B.hl B.ht)
  · rw [mkM_fall B σ hm hf] at hxy
    cases hxy
    obtain ⟨hy, hyy, -⟩ := actualMate_invol B.disj hf
    rcases fall_none_or h B hy with hm' | hm'
    · rw [mkM_fall B σ hm' hy, hyy]
    · rw [mk_old B σ (by simp [hm']), hm', hyy]
  by_cases ha : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)
  · rcases hc : B.MK (Sum.inl ⟨x, ha⟩) with y' | (k | k)
    · rw [mkM_act_inl B σ hm hf ha hc] at hxy
      cases hxy
      have hinv : B.MK (Sum.inl y') = Sum.inl ⟨x, ha⟩ := by rw [← hc]; exact ksol_invol hK _
      obtain ⟨hm2, hf2⟩ := actual_none h B y'.2
      exact mkM_act_inl B σ hm2 hf2 y'.2 hinv
    · rw [mkM_act_tok B σ hm hf ha hc] at hxy
      cases hxy
      have hinv : B.MK (Sum.inr (Sum.inl k)) = Sum.inl ⟨x, ha⟩ := by
        rw [← hc]; exact ksol_invol hK _
      exact mkM_don_inl B σ h hinv
    · rw [mkM_act_syn B σ hm hf ha hc] at hxy; exact absurd hxy (by simp)
  by_cases hd : x ∈ Don
  · obtain ⟨k, rfl⟩ : ∃ k, (σ k).val = x := ⟨σ.symm ⟨x, hd⟩, by simp⟩
    rcases hc : B.MK (Sum.inr (Sum.inl k)) with y' | k'
    · rw [mkM_don_inl B σ h hc] at hxy
      cases hxy
      have hinv : B.MK (Sum.inl y') = Sum.inr (Sum.inl k) := by rw [← hc]; exact ksol_invol hK _
      obtain ⟨hm2, hf2⟩ := actual_none h B y'.2
      exact mkM_act_tok B σ hm2 hf2 y'.2 hinv
    · rw [mkM_don_tok B σ h hc] at hxy; exact absurd hxy (by simp)
  · rw [mkM_none_else B σ hm hf ha hd] at hxy; exact absurd hxy (by simp)
theorem mk_nofix (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) :
    ∀ x, mkM B m Don σ x ≠ some x := by
  intro x hxx
  have hK := B.ksol
  by_cases hs : (m x).isSome
  · rw [mk_old B σ hs] at hxx; exact h.nofix x hxx
  have hm : m x = none := by simpa using hs
  by_cases hf : x ∈ endpoints (Fall s t B.hl B.ht)
  · rw [mkM_fall B σ hm hf] at hxx
    exact (actualMate_invol B.disj hf).2.2 (Option.some.inj hxx)
  by_cases ha : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)
  · rcases hc : B.MK (Sum.inl ⟨x, ha⟩) with y' | (k | k)
    · rw [mkM_act_inl B σ hm hf ha hc] at hxx
      have hy : y' = ⟨x, ha⟩ := Subtype.ext (Option.some.inj hxx)
      exact ksol_ne hK _ (by rw [hc, hy])
    · rw [mkM_act_tok B σ hm hf ha hc] at hxx
      have hk := (σ k).2
      rw [Option.some.inj hxx] at hk
      exact don_not_actual h B hk ha
    · rw [mkM_act_syn B σ hm hf ha hc] at hxx; simp at hxx
  by_cases hd : x ∈ Don
  · obtain ⟨k, rfl⟩ : ∃ k, (σ k).val = x := ⟨σ.symm ⟨x, hd⟩, by simp⟩
    rcases hc : B.MK (Sum.inr (Sum.inl k)) with y' | k'
    · rw [mkM_don_inl B σ h hc] at hxx
      have hy := y'.2
      rw [Option.some.inj hxx] at hy
      exact don_not_actual h B hd hy
    · rw [mkM_don_tok B σ h hc] at hxx; simp at hxx
  · rw [mkM_none_else B σ hm hf ha hd] at hxx; simp at hxx
theorem mk_edges (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) :
    ∀ e ∈ inputEdges t, mkM B m Don σ e.1 = some e.2 := by
  intro e he
  apply (mkM_fall_edge B σ h _).1
  unfold inputEdges at he; unfold Fall inputEdges
  rw [B.tea] at he
  simp only [Finset.mem_union] at he ⊢; tauto
end Step
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
variable {n : ℕ}
theorem rsb_ep_mono {A B : Finset (ActualEdge n)} (hAB : A ⊆ B) {x : Fin n}
    (hx : x ∈ endpoints A) : x ∈ endpoints B := by
  obtain ⟨e, he, hxe⟩ := mem_endpoints.1 hx
  exact mem_endpoints.2 ⟨e, hAB he, hxe⟩
theorem rsb_actual {F : Instance ℤ n} {s : BatchState n} {I : ℤ} {Fa : Finset (ActualEdge n)}
    {x : Fin n} (hx : x ∈ batchActual F s I Fa) :
    x ∉ endpoints Fa ∧ s.i < F.a x ∧ s.j ≤ F.b x ∧ (F.b x = s.j ∨ F.a x < I) ∧
      (F.isA x = false → F.b x = s.j → x ∉ s.h) := by
  simp only [batchActual, batchW, batchJ, batchD, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hx
  rcases hx with (⟨⟨hA, h1⟩, hV⟩ | ⟨⟨hA, h1, h2⟩, hh, hV⟩) | ⟨⟨hA, h1, h2, h3⟩, hV⟩
  · rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨hV, h2, by omega, Or.inl h1, by simp [hA]⟩
    · exact ⟨hV, h1, by omega, Or.inr h2, by simp [hA]⟩
  · exact ⟨hV, h2, by omega, Or.inl h1, fun _ _ => hh⟩
  · exact ⟨hV, h1, by omega, Or.inr h2, fun _ hb => absurd h3 (by omega)⟩
theorem rsb_actual_of {F : Instance ℤ n} {s : BatchState n} {I : ℤ} {Fa : Finset (ActualEdge n)}
    {x : Fin n} (hV : x ∉ endpoints Fa) (hh : x ∉ s.h) (h1 : s.i < F.a x) (h2 : s.j ≤ F.b x)
    (h3 : F.b x = s.j ∨ F.a x < I) : x ∈ batchActual F s I Fa := by
  simp only [batchActual, batchW, batchJ, batchD, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_filter, Finset.mem_univ, true_and, not_or]
  cases hA : F.isA x
  · by_cases hb : F.b x = s.j
    · exact Or.inl (Or.inr ⟨⟨rfl, hb, h1⟩, hh, hV⟩)
    · exact Or.inr ⟨⟨rfl, h1, h3.resolve_left hb, by omega⟩, hV⟩
  · by_cases hb : F.b x = s.j
    · exact Or.inl (Or.inl ⟨⟨rfl, Or.inl ⟨hb, h1⟩⟩, hV⟩)
    · exact Or.inl (Or.inl ⟨⟨rfl, Or.inr ⟨h1, h3.resolve_left hb, by omega⟩⟩, hV⟩)
theorem rsb_tok {ι : Type} {K : Kernel ι ℤ} {M : ι → ι} (h : KSolution K M) {v : ι}
    (hv : K.kind v = .token) : K.kind (M v) = .active ∧ K.marked (M v) = true := by
  rcases h.2.1 v with ⟨h1, -⟩ | ⟨h1, -, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, -⟩
  · rw [hv] at h1; cases h1
  · rw [hv] at h1; cases h1
  · exact ⟨h1, h2⟩
  · rw [hv] at h1; cases h1
theorem rsb_tok' {ι : Type} {K : Kernel ι ℤ} {M : ι → ι} (h : KSolution K M) {v : ι}
    (hv : K.kind (M v) = .token) : K.kind v = .active ∧ K.marked v = true := by
  have := rsb_tok h hv
  rwa [ksol_invol h] at this
section Step
variable {F : Instance ℤ n} {s t : BatchState n} {m : Fin n → Option (Fin n)}
  {Don : Finset (Fin n)}
theorem rsb_kind_inr (B : BStep F s t) (k : Fin s.q ⊕ Fin t.q) :
    (kernelOf F s t.j (Fall s t B.hl B.ht) t.q).kind (Sum.inr k) = .token := rfl
theorem rsb_input_sub (B : BStep F s t) : inputEdges s ⊆ Fall s t B.hl B.ht := by
  intro e he; unfold Fall; simp [he]
theorem rsb_inT (B : BStep F s t) : inputEdges t = outE s t := by
  unfold inputEdges outE; rw [B.tea]; ext e; simp only [Finset.mem_union]; tauto
theorem rsb_out_sub (B : BStep F s t) : outE s t ⊆ Fall s t B.hl B.ht := by
  intro e he
  unfold outE at he; unfold Fall inputEdges
  simp only [Finset.mem_union] at he ⊢
  tauto
theorem rsb_V_class (B : BStep F s t) {x : Fin n} (hx : x ∈ endpoints (Fall s t B.hl B.ht)) :
    (F.b x ≤ s.j ∨ F.a x < t.j) ∨ x ∈ endpoints (outE s t) ∨ x ∈ t.h := by
  by_contra hc
  simp only [not_or, not_le, not_lt] at hc
  obtain ⟨⟨hb, ha⟩, hout, hth⟩ := hc
  rcases lt_or_eq_of_le ha with ha | ha
  · apply hout
    have := B.rect x hx ha hb
    refine rsb_ep_mono ?_ this
    intro e he; unfold outE; simp only [Finset.mem_union] at he ⊢; tauto
  · cases hA : F.isA x
    · exact hout (B.bndB x hx hA ha.symm hb)
    · apply hth
      rw [B.th]
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      refine ⟨⟨?_, hx⟩, hout⟩
      simp [terminalA, hA, ha.symm, hb]
theorem rsb_m_none (h : SInv F s m Don) (B : BStep F s t) {x : Fin n}
    (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)) : m x = none := by
  obtain ⟨hV, h1, h2, -, hh⟩ := rsb_actual hx
  have hnot : ¬ (m x).isSome := by
    rw [h.dom x]
    rintro (⟨hp, -⟩ | hi | hsh)
    · unfold Proc at hp; omega
    · exact hV (rsb_ep_mono (rsb_input_sub B) hi)
    · have := B.bounds.2.2.2.2.2.2 x hsh
      have hb : F.b x = s.j := by
        simp only [boundary, Finset.mem_filter] at this; exact this.2.2.1
      exact hh this.1 hb hsh
  simpa using hnot
theorem rsb_don_not (h : SInv F s m Don) (B : BStep F s t) {x : Fin n} (hd : x ∈ Don) :
    x ∉ endpoints (Fall s t B.hl B.ht) ∧ x ∉ batchActual F s t.j (Fall s t B.hl B.ht) := by
  have hcls := h.don_cls x hd
  have hmn := h.don_none x hd
  constructor
  · intro hV
    obtain ⟨e, he, hxe⟩ := mem_endpoints.1 hV
    rcases B.fresh e he with hin | hfr
    · have : x ∈ endpoints (inputEdges s) := mem_endpoints.2 ⟨e, hin, hxe⟩
      have h2 := (h.dom x).2 (Or.inr (Or.inl this))
      rw [hmn] at h2; simp at h2
    · have hxf : x ∈ freeRegion F s := hfr (mem_endpoints.2 ⟨e, Finset.mem_singleton_self e, hxe⟩)
      simp only [freeRegion, boundary, rectangle, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and] at hxf
      have ha := hcls.2.1
      rcases hxf.1 with hb | hr
      · have := hb.2; omega
      · have := hr.1; omega
  · intro ha
    have := (rsb_actual ha).2.1
    omega
theorem rsb_mk_V (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) {x : Fin n} (hm : m x = none)
    (hV : x ∈ endpoints (Fall s t B.hl B.ht)) :
    mkM B m Don σ x = some (actualMate (Fall s t B.hl B.ht) x) := by
  unfold mkM; rw [if_neg (by simp [hm]), if_pos hV]
theorem rsb_mk_act (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) {x : Fin n} (hm : m x = none)
    (hV : x ∉ endpoints (Fall s t B.hl B.ht)) (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)) :
    (mkM B m Don σ x).isSome ↔ ∀ k, B.MK (Sum.inl ⟨x, hx⟩) ≠ Sum.inr (Sum.inr k) := by
  unfold mkM; rw [if_neg (by simp [hm]), if_neg hV, dif_pos hx]
  rcases hM : B.MK (Sum.inl ⟨x, hx⟩) with y | k | k <;> simp
theorem rsb_mk_don (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) {x : Fin n} (hm : m x = none)
    (hV : x ∉ endpoints (Fall s t B.hl B.ht)) (hx : x ∉ batchActual F s t.j (Fall s t B.hl B.ht))
    (hd : x ∈ Don) : (mkM B m Don σ x).isSome := by
  have hk := (rsb_tok B.ksol (rsb_kind_inr B (Sum.inl (σ.symm ⟨x, hd⟩)))).1
  unfold mkM; rw [if_neg (by simp [hm]), if_neg hV, dif_neg hx, dif_pos hd]
  rcases hM : B.MK (Sum.inr (Sum.inl (σ.symm ⟨x, hd⟩))) with y | k
  · simp
  · rw [hM] at hk; rw [rsb_kind_inr B k] at hk; cases hk
theorem rsb_mk_none (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) {x : Fin n} (hm : m x = none)
    (hV : x ∉ endpoints (Fall s t B.hl B.ht)) (hx : x ∉ batchActual F s t.j (Fall s t B.hl B.ht))
    (hd : x ∉ Don) : mkM B m Don σ x = none := by
  unfold mkM; rw [if_neg (by simp [hm]), if_neg hV, dif_neg hx, dif_neg hd]
theorem rsb_mkDon_mem (B : BStep F s t) {x : Fin n} :
    x ∈ mkDon B ↔ ∃ hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht), ∃ k : Fin t.q,
      B.MK (Sum.inl ⟨x, hx⟩) = Sum.inr (Sum.inr k) := by
  unfold mkDon
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨hx, h⟩; exact ⟨hx, hx, h⟩
theorem rsb_mkDon_actual (B : BStep F s t) {x : Fin n} (hx : x ∈ mkDon B) :
    x ∈ batchActual F s t.j (Fall s t B.hl B.ht) := ((rsb_mkDon_mem B).1 hx).1
theorem rsb_V_some (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) {x : Fin n}
    (hV : x ∈ endpoints (Fall s t B.hl B.ht)) : (mkM B m Don σ x).isSome := by
  by_cases hm : (m x).isSome
  · rw [mk_old B σ hm]; exact hm
  · have hm' : m x = none := by simpa using hm
    rw [rsb_mk_V B σ hm' hV]; rfl
theorem rsb_proc' (B : BStep F s t) (x : Fin n) :
    Proc F.swap t x ↔ F.b x ≤ s.j ∨ F.a x < t.j := by
  show (F.b x ≤ t.i ∨ F.a x < t.j) ↔ _
  rw [B.ti]
theorem rsb_ker_W (B : BStep F s t) {x : Fin n} (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht))
    (hk : (kernelOf F s t.j (Fall s t B.hl B.ht) t.q).kind (Sum.inl ⟨x, hx⟩) = .active) :
    x ∈ batchW F s t.j (Fall s t B.hl B.ht) := by
  by_contra hW
  simp only [kernelOf, hW, if_false] at hk
  split_ifs at hk
theorem rsb_ker_U (B : BStep F s t) {x : Fin n} (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht))
    (hk : (kernelOf F s t.j (Fall s t B.hl B.ht) t.q).marked (Sum.inl ⟨x, hx⟩) = true) :
    F.b x = s.j := by
  simp only [kernelOf, decide_eq_true_eq] at hk
  simp only [batchU, Finset.mem_filter] at hk
  exact hk.2
theorem rsb_W_isA {I : ℤ} {Fa : Finset (ActualEdge n)} {x : Fin n} (hx : x ∈ batchW F s I Fa) :
    F.isA x = true := by
  simp only [batchW, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx.1.1
theorem rsb_don_kernel (B : BStep F s t) {x : Fin n}
    (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)) {k : Fin t.q}
    (hk : B.MK (Sum.inl ⟨x, hx⟩) = Sum.inr (Sum.inr k)) :
    F.isA x = true ∧ F.b x = s.j ∧ ((t.j : ℤ) : WithTop ℤ) ≤ F.κ x := by
  have htok := rsb_tok' B.ksol (v := Sum.inl ⟨x, hx⟩) (by rw [hk]; rfl)
  refine ⟨rsb_W_isA (rsb_ker_W B hx htok.1), rsb_ker_U B hx htok.2, ?_⟩
  have hc := B.ksol.2.2.1 (Sum.inl ⟨x, hx⟩) htok.1
  rw [hk] at hc
  have h1 : (kernelOf F s t.j (Fall s t B.hl B.ht) t.q).r (Sum.inr (Sum.inr k)) = t.j := rfl
  have h2 : (kernelOf F s t.j (Fall s t B.hl B.ht) t.q).c (Sum.inl ⟨x, hx⟩) =
      batchCap F t.j (Fall s t B.hl B.ht) x := rfl
  rw [h1, h2] at hc
  refine le_trans hc ?_
  unfold batchCap
  exact min_le_of_left_le (min_le_right _ _)
theorem mk_dom (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) :
    ∀ x, (mkM B m Don σ x).isSome ↔
      ((Proc F.swap t x ∧ x ∉ mkDon B) ∨ x ∈ endpoints (inputEdges t) ∨ x ∈ t.h) := by
  intro x
  rw [rsb_proc' B x, rsb_inT B]
  have hlt := B.lt
  have hthV : x ∈ t.h → x ∈ endpoints (Fall s t B.hl B.ht) := by
    intro hx; rw [B.th] at hx
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hx
    exact hx.1.2
  have houtV : x ∈ endpoints (outE s t) → x ∈ endpoints (Fall s t B.hl B.ht) :=
    rsb_ep_mono (rsb_out_sub B)
  have hVnD : x ∈ endpoints (Fall s t B.hl B.ht) → x ∉ mkDon B :=
    fun hV hD => (rsb_actual (rsb_mkDon_actual B hD)).1 hV
  have hVcase : x ∈ endpoints (Fall s t B.hl B.ht) →
      (((F.b x ≤ s.j ∨ F.a x < t.j) ∧ x ∉ mkDon B) ∨ x ∈ endpoints (outE s t) ∨ x ∈ t.h) := by
    intro hV
    rcases rsb_V_class B hV with hp | ho | hth
    · exact Or.inl ⟨hp, hVnD hV⟩
    · exact Or.inr (Or.inl ho)
    · exact Or.inr (Or.inr hth)
  constructor
  · intro hs
    by_cases hm : (m x).isSome
    · rcases (h.dom x).1 hm with ⟨hp, -⟩ | hi | hsh
      · unfold Proc at hp
        refine Or.inl ⟨by omega, fun hD => ?_⟩
        have := rsb_actual (rsb_mkDon_actual B hD)
        omega
      · exact hVcase (rsb_ep_mono (rsb_input_sub B) hi)
      · have hb := B.bounds.2.2.2.2.2.2 x hsh
        have hbj : F.b x = s.j := by
          simp only [boundary, Finset.mem_filter] at hb; exact hb.2.2.1
        refine Or.inl ⟨Or.inl (le_of_eq hbj), fun hD => ?_⟩
        exact (rsb_actual (rsb_mkDon_actual B hD)).2.2.2.2 hb.1 hbj hsh
    · have hm' : m x = none := by simpa using hm
      by_cases hV : x ∈ endpoints (Fall s t B.hl B.ht)
      · exact hVcase hV
      by_cases ha : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)
      · have hA := rsb_actual ha
        refine Or.inl ⟨?_, fun hD => ?_⟩
        · rcases hA.2.2.2.1 with h1 | h1
          · exact Or.inl (le_of_eq h1)
          · exact Or.inr h1
        · obtain ⟨hx', k, hk⟩ := (rsb_mkDon_mem B).1 hD
          exact (rsb_mk_act B σ hm' hV ha).1 hs k hk
      by_cases hd : x ∈ Don
      · have hc := h.don_cls x hd
        exact Or.inl ⟨Or.inr (by omega), fun hD => ha (rsb_mkDon_actual B hD)⟩
      · rw [rsb_mk_none B σ hm' hV ha hd] at hs; simp at hs
  · rintro (⟨hp, hnD⟩ | ho | hth)
    · by_cases hm : (m x).isSome
      · rw [mk_old B σ hm]; exact hm
      have hm' : m x = none := by simpa using hm
      by_cases hV : x ∈ endpoints (Fall s t B.hl B.ht)
      · exact rsb_V_some B σ hV
      by_cases ha : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)
      · rw [rsb_mk_act B σ hm' hV ha]
        intro k hk
        exact hnD ((rsb_mkDon_mem B).2 ⟨ha, k, hk⟩)
      by_cases hd : x ∈ Don
      · rw [rsb_mk_don B σ hm' hV ha hd]
      exfalso
      have hno : ¬ ((Proc F s x ∧ x ∉ Don) ∨ x ∈ endpoints (inputEdges s) ∨ x ∈ s.h) := by
        rw [← h.dom x]; exact hm
      simp only [not_or, not_and, not_not] at hno
      obtain ⟨hnp, -, hsh⟩ := hno
      have hnp' := fun hp => hd (hnp hp)
      have hn2 : ¬ (F.a x ≤ s.i ∨ F.b x < s.j) := hnp'
      simp only [not_or, not_le, not_lt] at hn2
      exact ha (rsb_actual_of hV hsh (by omega) (by omega) (by omega))
    · exact rsb_V_some B σ (houtV ho)
    · exact rsb_V_some B σ (hthV hth)
theorem mk_don (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) :
    (∀ d ∈ mkDon B, Proc F.swap t d) ∧ (∀ d ∈ mkDon B, mkM B m Don σ d = none) ∧
    (mkDon B).card = t.q ∧
    ∀ d ∈ mkDon B, F.swap.isA d = false ∧ F.swap.a d = t.i ∧
      ((t.j : ℤ) : WithTop ℤ) ≤ F.swap.κ d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hD
    rw [rsb_proc' B d]
    rcases (rsb_actual (rsb_mkDon_actual B hD)).2.2.2.1 with h1 | h1
    · exact Or.inl (le_of_eq h1)
    · exact Or.inr h1
  · intro d hD
    obtain ⟨hx, k, hk⟩ := (rsb_mkDon_mem B).1 hD
    have hm := rsb_m_none h B hx
    have hV := (rsb_actual hx).1
    unfold mkM
    rw [if_neg (by simp [hm]), if_neg hV, dif_pos hx, hk]
  · have hex : ∀ k : Fin t.q, ∃ y, B.MK (Sum.inr (Sum.inr k)) = Sum.inl y := by
      intro k
      have hk := (rsb_tok B.ksol (rsb_kind_inr B (Sum.inr k))).1
      rcases hM : B.MK (Sum.inr (Sum.inr k)) with y | k'
      · exact ⟨y, rfl⟩
      · rw [hM, rsb_kind_inr B k'] at hk; cases hk
    have hinv := ksol_invol B.ksol
    have := Finset.card_bij (s := (Finset.univ : Finset (Fin t.q))) (t := mkDon B)
      (fun k _ => (Classical.choose (hex k)).val)
      (by
        intro k _
        have hc := Classical.choose_spec (hex k)
        refine (rsb_mkDon_mem B).2 ⟨(Classical.choose (hex k)).2, k, ?_⟩
        have : B.MK (B.MK (Sum.inr (Sum.inr k))) = Sum.inr (Sum.inr k) := hinv _
        rw [hc] at this
        exact this)
      (by
        intro k1 _ k2 _ he
        have hc1 := Classical.choose_spec (hex k1)
        have hc2 := Classical.choose_spec (hex k2)
        have hy : Classical.choose (hex k1) = Classical.choose (hex k2) := Subtype.ext he
        have : B.MK (Sum.inr (Sum.inr k1)) = B.MK (Sum.inr (Sum.inr k2)) := by
          rw [hc1, hc2, hy]
        have h3 := congrArg B.MK this
        rw [hinv, hinv] at h3
        simpa using h3)
      (by
        intro d hD
        obtain ⟨hx, k, hk⟩ := (rsb_mkDon_mem B).1 hD
        refine ⟨k, Finset.mem_univ _, ?_⟩
        have hc := Classical.choose_spec (hex k)
        have : B.MK (Sum.inr (Sum.inr k)) = Sum.inl ⟨d, hx⟩ := by
          rw [← hk, hinv]
        have h4 := Sum.inl_injective (hc.symm.trans this)
        exact congrArg Subtype.val h4)
    rw [← this, Finset.card_univ, Fintype.card_fin]
  · intro d hD
    obtain ⟨hx, k, hk⟩ := (rsb_mkDon_mem B).1 hD
    obtain ⟨hA, hb, hc⟩ := rsb_don_kernel B hx hk
    refine ⟨?_, ?_, hc⟩
    · show (!F.isA d) = false
      rw [hA]; rfl
    · show F.b d = t.i
      rw [hb, B.ti]
end Step
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
variable {n : ℕ}
theorem rsc_rA {F : Instance ℤ n} {v : Fin n} (h : F.isA v = true) (x : Fin n) :
    F.r v x = F.a x := by simp [Instance.r, h]
theorem rsc_rB {F : Instance ℤ n} {v : Fin n} (h : F.isA v = false) (x : Fin n) :
    F.r v x = F.b x := by simp [Instance.r, h]
section K
variable {F : Instance ℤ n} {s : BatchState n} {T : ℤ} {Fa : Finset (ActualEdge n)} {q : ℕ}
theorem rsc_kind_W (x : {v // v ∈ batchActual F s T Fa}) (hx : x.val ∈ batchW F s T Fa) :
    (kernelOf F s T Fa q).kind (Sum.inl x) = .active := by
  simp [kernelOf, hx]
theorem rsc_kind_nW (x : {v // v ∈ batchActual F s T Fa}) (hx : x.val ∉ batchW F s T Fa) :
    (kernelOf F s T Fa q).kind (Sum.inl x) ≠ .active := by
  simp only [kernelOf, hx, if_false]
  split_ifs <;> simp
theorem rsc_kind_opt (x : {v // v ∈ batchActual F s T Fa})
    (h : (kernelOf F s T Fa q).kind (Sum.inl x) = .optional) : x.val ∈ batchJ F s Fa := by
  simp only [kernelOf] at h
  split_ifs at h with h1 h2
  · exact h2
theorem rsc_kind_inr (k : Fin s.q ⊕ Fin q) : (kernelOf F s T Fa q).kind (Sum.inr k) = .token := by
  simp [kernelOf]
theorem rsc_marked_inl (x : {v // v ∈ batchActual F s T Fa}) :
    (kernelOf F s T Fa q).marked (Sum.inl x) = true ↔ x.val ∈ batchU F s T Fa := by
  simp [kernelOf]
theorem rsc_marked_inr (k : Fin s.q ⊕ Fin q) : (kernelOf F s T Fa q).marked (Sum.inr k) = false := by
  simp [kernelOf]
theorem rsc_r_inl (x : {v // v ∈ batchActual F s T Fa}) :
    (kernelOf F s T Fa q).r (Sum.inl x) = F.a x.val := by simp [kernelOf]
theorem rsc_r_inh (k : Fin s.q) : (kernelOf F s T Fa q).r (Sum.inr (Sum.inl k)) = s.i := by
  simp [kernelOf]
theorem rsc_r_syn (k : Fin q) : (kernelOf F s T Fa q).r (Sum.inr (Sum.inr k)) = T := by
  simp [kernelOf]
theorem rsc_c_inl (x : {v // v ∈ batchActual F s T Fa}) :
    (kernelOf F s T Fa q).c (Sum.inl x) = batchCap F T Fa x.val := by simp [kernelOf]
theorem rsc_memW {x : Fin n} : x ∈ batchW F s T Fa ↔
    (F.isA x = true ∧ ((F.b x = s.j ∧ s.i < F.a x) ∨ (s.i < F.a x ∧ F.a x < T ∧ s.j < F.b x))) ∧
      x ∉ endpoints Fa := by
  simp only [batchW, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
theorem rsc_memU {x : Fin n} (h : x ∈ batchU F s T Fa) : x ∈ batchW F s T Fa ∧ F.b x = s.j := by
  simp only [batchU, Finset.mem_filter] at h; exact h
theorem rsc_memJ {x : Fin n} : x ∈ batchJ F s Fa ↔
    (F.isA x = false ∧ F.b x = s.j ∧ s.i < F.a x) ∧ x ∉ s.h ∪ endpoints Fa := by
  simp only [batchJ, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
theorem rsc_memD {x : Fin n} : x ∈ batchD F s T Fa ↔
    (F.isA x = false ∧ s.i < F.a x ∧ F.a x < T ∧ s.j < F.b x) ∧ x ∉ endpoints Fa := by
  simp only [batchD, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
theorem rsc_memAct {x : Fin n} : x ∈ batchActual F s T Fa ↔
    x ∈ batchW F s T Fa ∨ x ∈ batchJ F s Fa ∨ x ∈ batchD F s T Fa := by
  simp only [batchActual, Finset.mem_union, or_assoc]
theorem rsc_cap_le_κ (w : Fin n) : batchCap F T Fa w ≤ F.κ w := by
  unfold batchCap
  exact le_trans (min_le_left _ _) (min_le_right _ _)
theorem rsc_cap_le_a {w f : Fin n} (hf : f ∈ endpoints Fa) (hlt : F.r f w < actualQ F Fa f) :
    batchCap F T Fa w ≤ (F.a f : WithTop ℤ) := by
  classical
  unfold batchCap
  refine le_trans (min_le_right _ _) ?_
  have := Finset.inf_le (f := fun f => if F.r f w < actualQ F Fa f then (F.a f : WithTop ℤ) else ⊤) hf
  simp only [hlt, if_true] at this
  convert this
theorem rsc_free {x : Fin n} (hx : x ∈ freeRegion F s) :
    s.i < F.a x ∧ s.j ≤ F.b x ∧ x ∉ s.h ∧ x ∉ endpoints (inputEdges s) := by
  simp only [freeRegion, boundary, rectangle, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨?_, ?_, h2, h3⟩
  · rcases h1 with h | h
    · exact h.2
    · exact h.1
  · rcases h1 with h | h
    · exact le_of_eq h.1.symm
    · exact le_of_lt h.2
end K
theorem rsc_perm {ι : Type} {K : Kernel ι ℤ} {M : ι → ι} (hK : KSolution K M) (u : ι)
    (hu : K.kind u ≠ .active) :
    (K.kind (M u) = .active ∧ K.marked (M u) = true) ∨
      (K.kind u = .optional ∧ K.kind (M u) = .optional) := by
  rcases hK.2.1 u with h | h | h | h
  · exact absurd h.1 hu
  · exact absurd h.1 hu
  · exact Or.inl ⟨h.1, h.2.1⟩
  · exact Or.inr h
section Step
variable {F : Instance ℤ n} {s t : BatchState n} {m : Fin n → Option (Fin n)}
  {Don : Finset (Fin n)}
theorem rsc_undec (h : SInv F s m Don) {x : Fin n} (ha : s.i < F.a x) (hb : s.j ≤ F.b x)
    (hh : x ∉ s.h) (he : x ∉ endpoints (inputEdges s)) : m x = none ∧ x ∉ Don := by
  have hP : ¬ Proc F s x := by unfold Proc; omega
  constructor
  · cases hm : m x with
    | none => rfl
    | some y =>
      exfalso
      have := (h.dom x).1 (by simp [hm])
      rcases this with ⟨hp, _⟩ | h1 | h1
      · exact hP hp
      · exact he h1
      · exact hh h1
  · intro hd; exact hP (h.don_proc x hd)
theorem rsc_input_m (h : SInv F s m Don) (B : BStep F s t) {x : Fin n}
    (hx : x ∈ endpoints (inputEdges s)) :
    x ∈ endpoints (Fall s t B.hl B.ht) ∧ m x = some (actualMate (Fall s t B.hl B.ht) x) := by
  obtain ⟨e, he, hxe⟩ := mem_endpoints.1 hx
  have heF : e ∈ Fall s t B.hl B.ht := by unfold Fall; simp [he]
  obtain ⟨h1, h2⟩ := actualMate_spec B.disj heF
  have m1 := h.edges e he
  have m2 := h.invol _ _ m1
  refine ⟨mem_endpoints.2 ⟨e, heF, hxe⟩, ?_⟩
  rcases hxe with rfl | rfl
  · rw [h1]; exact m1
  · rw [h2]; exact m2
theorem rsc_V_free (h : SInv F s m Don) (B : BStep F s t) {y : Fin n}
    (hy : y ∈ endpoints (Fall s t B.hl B.ht)) (hm : m y = none) : y ∈ freeRegion F s := by
  obtain ⟨e, he, hye⟩ := mem_endpoints.1 hy
  rcases B.fresh e he with hin | hsub
  · exfalso
    have := (rsc_input_m h B (mem_endpoints.2 ⟨e, hin, hye⟩)).2
    rw [hm] at this; simp at this
  · exact hsub (mem_endpoints.2 ⟨e, Finset.mem_singleton_self e, hye⟩)
theorem rsc_act_bnd (B : BStep F s t) {x : Fin n}
    (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)) :
    s.i < F.a x ∧ s.j ≤ F.b x ∧ x ∉ s.h ∧ x ∉ endpoints (Fall s t B.hl B.ht) := by
  have hsh := B.bounds.2.2.2.2.2.2
  rcases rsc_memAct.1 hx with hW | hJ | hD
  · obtain ⟨⟨hA, hr⟩, hE⟩ := rsc_memW.1 hW
    refine ⟨?_, ?_, ?_, hE⟩
    · rcases hr with h1 | h1
      · exact h1.2
      · exact h1.1
    · rcases hr with h1 | h1
      · exact le_of_eq h1.1.symm
      · exact le_of_lt h1.2.2
    · intro hh; have := (hsh x hh).1; rw [hA] at this; exact Bool.noConfusion this
  · obtain ⟨⟨_, hb, ha⟩, hE⟩ := rsc_memJ.1 hJ
    simp only [Finset.mem_union, not_or] at hE
    exact ⟨ha, le_of_eq hb.symm, hE.1, hE.2⟩
  · obtain ⟨⟨_, ha, _, hb⟩, hE⟩ := rsc_memD.1 hD
    refine ⟨ha, le_of_lt hb, ?_, hE⟩
    intro hh
    have := (hsh x hh).2
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at this
    omega
theorem rsc_act_undec (h : SInv F s m Don) (B : BStep F s t) {x : Fin n}
    (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)) : m x = none ∧ x ∉ Don := by
  obtain ⟨ha, hb, hh, hE⟩ := rsc_act_bnd B hx
  refine rsc_undec h ha hb hh ?_
  intro hi; exact hE (rsc_input_m h B hi).1
theorem rsc_don_out (h : SInv F s m Don) (B : BStep F s t) {d : Fin n} (hd : d ∈ Don) :
    d ∉ endpoints (Fall s t B.hl B.ht) ∧ d ∉ batchActual F s t.j (Fall s t B.hl B.ht) := by
  have ha := (h.don_cls d hd).2.1
  constructor
  · intro hV
    have := (rsc_free (rsc_V_free h B hV (h.don_none d hd))).1
    omega
  · intro hA
    have := (rsc_act_bnd B hA).1
    omega
theorem rsc_mk_V (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) {y : Fin n} (hm : m y = none)
    (hV : y ∈ endpoints (Fall s t B.hl B.ht)) :
    mkM B m Don σ y = some (actualMate (Fall s t B.hl B.ht) y) := by
  unfold mkM; simp [hm, hV]
theorem rsc_mk_inl (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) {y : Fin n} (hm : m y = none)
    (hV : y ∉ endpoints (Fall s t B.hl B.ht)) (hA : y ∈ batchActual F s t.j (Fall s t B.hl B.ht))
    (z : {v // v ∈ batchActual F s t.j (Fall s t B.hl B.ht)})
    (hMK : B.MK (Sum.inl ⟨y, hA⟩) = Sum.inl z) : mkM B m Don σ y = some z.val := by
  unfold mkM; simp [hm, hV, hA, hMK]
theorem rsc_mk_inh (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) {y : Fin n} (hm : m y = none)
    (hV : y ∉ endpoints (Fall s t B.hl B.ht)) (hA : y ∈ batchActual F s t.j (Fall s t B.hl B.ht))
    (k : Fin s.q) (hMK : B.MK (Sum.inl ⟨y, hA⟩) = Sum.inr (Sum.inl k)) :
    mkM B m Don σ y = some (σ k).val := by
  unfold mkM; simp [hm, hV, hA, hMK]
theorem rsc_mk_syn (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) {y : Fin n} (hm : m y = none)
    (hV : y ∉ endpoints (Fall s t B.hl B.ht)) (hA : y ∈ batchActual F s t.j (Fall s t B.hl B.ht))
    (k : Fin t.q) (hMK : B.MK (Sum.inl ⟨y, hA⟩) = Sum.inr (Sum.inr k)) :
    mkM B m Don σ y = none := by
  unfold mkM; simp [hm, hV, hA, hMK]
theorem rsc_mk_don (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) {y : Fin n} (hm : m y = none)
    (hV : y ∉ endpoints (Fall s t B.hl B.ht)) (hA : y ∉ batchActual F s t.j (Fall s t B.hl B.ht))
    (hd : y ∈ Don) (z : {v // v ∈ batchActual F s t.j (Fall s t B.hl B.ht)})
    (hMK : B.MK (Sum.inr (Sum.inl (σ.symm ⟨y, hd⟩))) = Sum.inl z) : mkM B m Don σ y = some z.val := by
  unfold mkM; simp [hm, hV, hA, hd, hMK]
theorem rsc_mk_none (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) {y : Fin n} (hm : m y = none)
    (hV : y ∉ endpoints (Fall s t B.hl B.ht)) (hA : y ∉ batchActual F s t.j (Fall s t B.hl B.ht))
    (hd : y ∉ Don) : mkM B m Don σ y = none := by
  unfold mkM; simp [hm, hV, hA, hd]
theorem rsc_swr (x y : Fin n) : F.swap.r x y = F.r x y := by rw [swap_r]
theorem rsc_partner (B : BStep F s t) (u : BatchPopulation F s t.j (Fall s t B.hl B.ht) t.q)
    (hu : (kernelOf F s t.j (Fall s t B.hl B.ht) t.q).kind u ≠ .active) :
    ∃ z, B.MK u = Sum.inl z ∧ F.b z.val = s.j := by
  rcases rsc_perm B.ksol u hu with ⟨hk, hmk⟩ | ⟨_, hk⟩
  · cases hM : B.MK u with
    | inl z => rw [hM] at hmk; exact ⟨z, rfl, (rsc_memU ((rsc_marked_inl z).1 hmk)).2⟩
    | inr k => rw [hM, rsc_kind_inr] at hk; exact absurd hk (by decide)
  · cases hM : B.MK u with
    | inl z => rw [hM] at hk; exact ⟨z, rfl, ((rsc_memJ.1 (rsc_kind_opt z hk)).1.2.1)⟩
    | inr k => rw [hM, rsc_kind_inr] at hk; exact absurd hk (by decide)
theorem rsc_JD (B : BStep F s t) {x : Fin n} (hA : x ∈ batchActual F s t.j (Fall s t B.hl B.ht))
    (hW : x ∉ batchW F s t.j (Fall s t B.hl B.ht)) :
    x ∈ batchJ F s (Fall s t B.hl B.ht) ∪ batchD F s t.j (Fall s t B.hl B.ht) ∧ F.isA x = false := by
  rcases rsc_memAct.1 hA with h1 | h1 | h1
  · exact absurd h1 hW
  · exact ⟨Finset.mem_union_left _ h1, (rsc_memJ.1 h1).1.1⟩
  · exact ⟨Finset.mem_union_right _ h1, (rsc_memD.1 h1).1.1⟩
theorem rsc_new_q (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) {y : Fin n}
    (hy0 : ¬ Dec m Don y) (hy : Dec (mkM B m Don σ) (mkDon B) y) :
    (y ∈ endpoints (Fall s t B.hl B.ht) ∧ m y = none ∧
        qOf F.swap t (mkM B m Don σ) y = actualQ F (Fall s t B.hl B.ht) y) ∨
    (y ∈ batchActual F s t.j (Fall s t B.hl B.ht) ∧
        y ∈ batchJ F s (Fall s t B.hl B.ht) ∪ batchD F s t.j (Fall s t B.hl B.ht) ∧
        F.isA y = false ∧ qOf F.swap t (mkM B m Don σ) y = s.j) ∨
    (∃ hA : y ∈ batchActual F s t.j (Fall s t B.hl B.ht), y ∈ batchW F s t.j (Fall s t B.hl B.ht) ∧
        qOf F.swap t (mkM B m Don σ) y =
          (kernelOf F s t.j (Fall s t B.hl B.ht) t.q).r (B.MK (Sum.inl ⟨y, hA⟩))) := by
  have hm : m y = none := by
    cases hmy : m y with
    | none => rfl
    | some z => exact absurd (Or.inl (by simp [hmy])) hy0
  have hnd : y ∉ Don := fun hd => hy0 (Or.inr hd)
  by_cases hV : y ∈ endpoints (Fall s t B.hl B.ht)
  · left
    refine ⟨hV, hm, ?_⟩
    unfold qOf; rw [rsc_mk_V B σ hm hV]; simp only [rsc_swr, actualQ]
  by_cases hA : y ∈ batchActual F s t.j (Fall s t B.hl B.ht)
  · by_cases hW : y ∈ batchW F s t.j (Fall s t B.hl B.ht)
    · right; right
      refine ⟨hA, hW, ?_⟩
      have hcA : F.isA y = true := (rsc_memW.1 hW).1.1
      cases hMK : B.MK (Sum.inl ⟨y, hA⟩) with
      | inl z =>
        unfold qOf; rw [rsc_mk_inl B σ hm hV hA z hMK, rsc_r_inl]
        simp only [rsc_swr, rsc_rA hcA]
      | inr k =>
        cases k with
        | inl k =>
          unfold qOf; rw [rsc_mk_inh B σ hm hV hA k hMK, rsc_r_inh]
          simp only [rsc_swr, rsc_rA hcA]
          exact (h.don_cls _ (σ k).2).2.1
        | inr k =>
          unfold qOf; rw [rsc_mk_syn B σ hm hV hA k hMK, rsc_r_syn]
    · right; left
      obtain ⟨hJD, hcB⟩ := rsc_JD B hA hW
      refine ⟨hA, hJD, hcB, ?_⟩
      obtain ⟨z, hMK, hb⟩ := rsc_partner B (Sum.inl ⟨y, hA⟩) (rsc_kind_nW _ hW)
      unfold qOf; rw [rsc_mk_inl B σ hm hV hA z hMK]
      simp only [rsc_swr, rsc_rB hcB]; exact hb
  · exfalso
    rcases hy with h1 | h1
    · rw [rsc_mk_none B σ hm hV hA hnd] at h1; simp at h1
    · unfold mkDon at h1; exact hA (Finset.mem_filter.1 h1).1
theorem rsc_new_bnd (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don})
    {y : Fin n} (hy0 : ¬ Dec m Don y) (hy : Dec (mkM B m Don σ) (mkDon B) y) :
    s.i < F.a y ∧ s.j ≤ F.b y := by
  rcases rsc_new_q h B σ hy0 hy with ⟨hyV, hm, _⟩ | ⟨hA, _, _, _⟩ | ⟨hA, _, _⟩
  · have := rsc_free (rsc_V_free h B hyV hm); exact ⟨this.1, this.2.1⟩
  · have := rsc_act_bnd B hA; exact ⟨this.1, this.2.1⟩
  · have := rsc_act_bnd B hA; exact ⟨this.1, this.2.1⟩
theorem mk_caps (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) :
    ∀ x y, mkM B m Don σ x = some y → ((F.swap.r x y : ℤ) : WithTop ℤ) ≤ F.swap.κ x := by
  intro x y hxy
  rw [rsc_swr, swap_κ]
  cases hmx : m x with
  | some w =>
    rw [mk_old B σ (by simp [hmx]), hmx] at hxy
    cases hxy; exact h.caps x _ hmx
  | none =>
  by_cases hV : x ∈ endpoints (Fall s t B.hl B.ht)
  · rw [rsc_mk_V B σ hmx hV] at hxy; cases hxy
    exact B.capV x hV
  by_cases hA : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)
  · by_cases hW : x ∈ batchW F s t.j (Fall s t B.hl B.ht)
    · have hcA : F.isA x = true := (rsc_memW.1 hW).1.1
      have hcap := B.ksol.2.2.1 (Sum.inl ⟨x, hA⟩) (rsc_kind_W _ hW)
      rw [rsc_c_inl] at hcap
      refine le_trans ?_ (rsc_cap_le_κ (T := t.j) (Fa := Fall s t B.hl B.ht) x)
      cases hMK : B.MK (Sum.inl ⟨x, hA⟩) with
      | inl z =>
        rw [rsc_mk_inl B σ hmx hV hA z hMK] at hxy; cases hxy
        rw [hMK, rsc_r_inl] at hcap; rw [rsc_rA hcA]; exact hcap
      | inr k =>
        cases k with
        | inl k =>
          rw [rsc_mk_inh B σ hmx hV hA k hMK] at hxy; cases hxy
          rw [hMK, rsc_r_inh] at hcap; rw [rsc_rA hcA, (h.don_cls _ (σ k).2).2.1]; exact hcap
        | inr k =>
          rw [rsc_mk_syn B σ hmx hV hA k hMK] at hxy; simp at hxy
    · obtain ⟨hJD, hcB⟩ := rsc_JD B hA hW
      obtain ⟨z, hMK, hb⟩ := rsc_partner B (Sum.inl ⟨x, hA⟩) (rsc_kind_nW _ hW)
      rw [rsc_mk_inl B σ hmx hV hA z hMK] at hxy; cases hxy
      rw [rsc_rB hcB, hb]; exact B.tokCap x hJD
  · by_cases hd : x ∈ Don
    · obtain ⟨z, hMK, hb⟩ := rsc_partner B (Sum.inr (Sum.inl (σ.symm ⟨x, hd⟩)))
        (by rw [rsc_kind_inr]; decide)
      rw [rsc_mk_don B σ hmx hV hA hd z hMK] at hxy; cases hxy
      rw [rsc_rB (h.don_cls x hd).1, hb]; exact (h.don_cls x hd).2.2
    · rw [rsc_mk_none B σ hmx hV hA hd] at hxy; simp at hxy
theorem mk_q_old (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don})
    {x : Fin n} (hx : Dec m Don x) :
    Dec (mkM B m Don σ) (mkDon B) x ∧ qOf F.swap t (mkM B m Don σ) x = qOf F s m x := by
  cases hmx : m x with
  | some w =>
    have hmk : mkM B m Don σ x = some w := by rw [mk_old B σ (by simp [hmx]), hmx]
    refine ⟨Or.inl (by simp [hmk]), ?_⟩
    unfold qOf; rw [hmk, hmx]; simp only [rsc_swr]
  | none =>
    have hd : x ∈ Don := by
      rcases hx with h1 | h1
      · simp [hmx] at h1
      · exact h1
    obtain ⟨hV, hA⟩ := rsc_don_out h B hd
    obtain ⟨z, hMK, hb⟩ := rsc_partner B (Sum.inr (Sum.inl (σ.symm ⟨x, hd⟩)))
      (by rw [rsc_kind_inr]; decide)
    have hmk := rsc_mk_don B σ hmx hV hA hd z hMK
    refine ⟨Or.inl (by simp [hmk]), ?_⟩
    unfold qOf; rw [hmk, hmx]; simp only [rsc_swr, rsc_rB (h.don_cls x hd).1]; exact hb
theorem rsc_V_pair (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don})
    {x y : Fin n} (hxy : x ≠ y) (hxV : x ∈ endpoints (Fall s t B.hl B.ht)) {qx : ℤ}
    (hqx : qx = actualQ F (Fall s t B.hl B.ht) x)
    (hy0 : ¬ Dec m Don y) (hy : Dec (mkM B m Don σ) (mkDon B) y) :
    ¬ (F.r x y < qx ∧ F.r y x < qOf F.swap t (mkM B m Don σ) y) := by
  subst hqx
  rcases rsc_new_q h B σ hy0 hy with ⟨hyV, _, hq⟩ | ⟨_, hJD, _, hq⟩ | ⟨hA, hW, hq⟩
  · rw [hq]; exact B.pairV x hxV y hyV hxy
  · rw [hq]; intro hc; exact B.pairTok y hJD x hxV ⟨hc.2, hc.1⟩
  · rw [hq]; rintro ⟨h1, h2⟩
    have hcap := B.ksol.2.2.1 (Sum.inl ⟨y, hA⟩) (rsc_kind_W _ hW)
    rw [rsc_c_inl] at hcap
    have hle := le_trans hcap (rsc_cap_le_a hxV h1)
    have hcA : F.isA y = true := (rsc_memW.1 hW).1.1
    rw [rsc_rA hcA] at h2
    exact absurd (WithTop.coe_le_coe.1 hle) (not_le.2 h2)
theorem mk_stab_old (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don})
    {x y : Fin n} (hxy : x ≠ y) (hx : Dec m Don x) (hy : Dec (mkM B m Don σ) (mkDon B) y) :
    ¬ (F.swap.r x y < qOf F.swap t (mkM B m Don σ) x ∧
       F.swap.r y x < qOf F.swap t (mkM B m Don σ) y) := by
  simp only [rsc_swr]
  rw [(mk_q_old h B σ hx).2]
  by_cases hy0 : Dec m Don y
  · rw [(mk_q_old h B σ hy0).2]; exact h.stab x y hxy hx hy0
  by_cases hxi : x ∈ endpoints (inputEdges s)
  · obtain ⟨hxV, hmx⟩ := rsc_input_m h B hxi
    have hq : qOf F s m x = actualQ F (Fall s t B.hl B.ht) x := by
      unfold qOf; rw [hmx]; rfl
    exact rsc_V_pair h B σ hxy hxV hq hy0 hy
  · have hin := h.inact x hx hxi
    have hyb := rsc_new_bnd h B σ hy0 hy
    rintro ⟨h1, _⟩
    cases hc : F.isA x
    · rw [rsc_rB hc] at h1; simp only [hc] at hin; simp at hin; omega
    · rw [rsc_rA hc] at h1; simp only [hc] at hin; simp at hin; omega
theorem mk_stab_new (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don})
    {x y : Fin n} (hxy : x ≠ y) (hx0 : ¬ Dec m Don x) (hy0 : ¬ Dec m Don y)
    (hx : Dec (mkM B m Don σ) (mkDon B) x) (hy : Dec (mkM B m Don σ) (mkDon B) y) :
    ¬ (F.swap.r x y < qOf F.swap t (mkM B m Don σ) x ∧
       F.swap.r y x < qOf F.swap t (mkM B m Don σ) y) := by
  simp only [rsc_swr]
  rcases rsc_new_q h B σ hx0 hx with ⟨hxV, _, hqx⟩ | ⟨_, _, hcx, hqx⟩ | ⟨hxA, hxW, hqx⟩
  · exact rsc_V_pair h B σ hxy hxV hqx hy0 hy
  · rw [hqx, rsc_rB hcx]; rintro ⟨h1, _⟩
    have := (rsc_new_bnd h B σ hy0 hy).2; omega
  · rcases rsc_new_q h B σ hy0 hy with ⟨hyV, _, hqy⟩ | ⟨_, _, hcy, hqy⟩ | ⟨hyA, hyW, hqy⟩
    · intro hc; exact rsc_V_pair h B σ (Ne.symm hxy) hyV hqy hx0 hx ⟨hc.2, hc.1⟩
    · rw [hqy, rsc_rB hcy]; rintro ⟨_, h2⟩
      have := (rsc_new_bnd h B σ hx0 hx).2; omega
    · rw [hqx, hqy]
      have hcx : F.isA x = true := (rsc_memW.1 hxW).1.1
      have hcy : F.isA y = true := (rsc_memW.1 hyW).1.1
      rw [rsc_rA hcx, rsc_rA hcy]
      have hne : (Sum.inl ⟨x, hxA⟩ : BatchPopulation F s t.j (Fall s t B.hl B.ht) t.q) ≠
          Sum.inl ⟨y, hyA⟩ := by
        intro he; apply hxy; have := Sum.inl.inj he; exact congrArg Subtype.val this
      have := B.ksol.2.2.2 _ _ hne (rsc_kind_W _ hxW) (rsc_kind_W _ hyW)
      simp only [rsc_r_inl] at this
      exact this
end Step
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
variable {n : ℕ}
section KF
variable {F : Instance ℤ n} {s : BatchState n} {T : ℤ} {E : Finset (ActualEdge n)} {q : ℕ}
theorem rsd_kind_active {x : {v // v ∈ batchActual F s T E}}
    (h : (kernelOf F s T E q).kind (Sum.inl x) = .active) : x.val ∈ batchW F s T E := by
  unfold kernelOf at h
  simp only at h
  split_ifs at h with h1 h2
  · exact h1
theorem rsd_kind_optional {x : {v // v ∈ batchActual F s T E}}
    (h : (kernelOf F s T E q).kind (Sum.inl x) = .optional) : x.val ∈ batchJ F s E := by
  unfold kernelOf at h
  simp only at h
  split_ifs at h with h1 h2
  · exact h2
theorem rsd_kind_of_W {x : {v // v ∈ batchActual F s T E}} (h : x.val ∈ batchW F s T E) :
    (kernelOf F s T E q).kind (Sum.inl x) = .active := by
  unfold kernelOf
  simp only
  rw [if_pos h]
theorem rsd_kind_inr (k : Fin s.q ⊕ Fin q) :
    (kernelOf F s T E q).kind (Sum.inr k) = .token := by
  unfold kernelOf; rfl
theorem rsd_marked {x : {v // v ∈ batchActual F s T E}}
    (h : (kernelOf F s T E q).marked (Sum.inl x) = true) : x.val ∈ batchU F s T E := by
  unfold kernelOf at h
  simpa using h
theorem rsd_r_inl (x : {v // v ∈ batchActual F s T E}) :
    (kernelOf F s T E q).r (Sum.inl x) = F.a x.val := by
  unfold kernelOf; rfl
theorem rsd_c_inl (x : {v // v ∈ batchActual F s T E}) :
    (kernelOf F s T E q).c (Sum.inl x) = batchCap F T E x.val := by
  unfold kernelOf; rfl
theorem rsd_W_isA {x : Fin n} (h : x ∈ batchW F s T E) : F.isA x = true := by
  unfold batchW at h
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1.1
theorem rsd_U_b {x : Fin n} (h : x ∈ batchU F s T E) : F.b x = s.j := by
  unfold batchU at h
  rw [Finset.mem_filter] at h
  exact h.2
theorem rsd_J_b {x : Fin n} (h : x ∈ batchJ F s E) : F.b x = s.j := by
  unfold batchJ at h
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1.2.1
theorem rsd_J_isA {x : Fin n} (h : x ∈ batchJ F s E) : F.isA x = false := by
  unfold batchJ at h
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1.1
theorem rsd_D_isA {x : Fin n} (h : x ∈ batchD F s T E) : F.isA x = false := by
  unfold batchD at h
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1.1
theorem rsd_actual_W {x : Fin n} (h : x ∈ batchActual F s T E) (hA : F.isA x = true) :
    x ∈ batchW F s T E := by
  unfold batchActual at h
  rcases Finset.mem_union.1 h with h | h
  · rcases Finset.mem_union.1 h with h | h
    · exact h
    · rw [rsd_J_isA h] at hA; exact absurd hA (by decide)
  · rw [rsd_D_isA h] at hA; exact absurd hA (by decide)
theorem rsd_actual_not_ep {x : Fin n} (h : x ∈ batchActual F s T E) : x ∉ endpoints E := by
  unfold batchActual at h
  rcases Finset.mem_union.1 h with h | h
  · rcases Finset.mem_union.1 h with h | h
    · unfold batchW at h; exact (Finset.mem_sdiff.1 h).2
    · unfold batchJ at h
      intro he; exact (Finset.mem_sdiff.1 h).2 (Finset.mem_union_right _ he)
  · unfold batchD at h; exact (Finset.mem_sdiff.1 h).2
theorem rsd_cap_le (x : Fin n) : batchCap F T E x ≤ (T : WithTop ℤ) := by
  unfold batchCap
  exact min_le_of_left_le (min_le_left _ _)
end KF
section MK
variable {F : Instance ℤ n} {s t : BatchState n} {m : Fin n → Option (Fin n)}
  {Don : Finset (Fin n)} (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don})
theorem rsd_mk_ep {x : Fin n} (hm : m x = none) (he : x ∈ endpoints (Fall s t B.hl B.ht)) :
    mkM B m Don σ x = some (actualMate (Fall s t B.hl B.ht) x) := by
  unfold mkM; simp [hm, he]
theorem rsd_mk_inl {x : Fin n} (hm : m x = none)
    (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)) {y}
    (hMK : B.MK (Sum.inl ⟨x, hx⟩) = Sum.inl y) : mkM B m Don σ x = some y.val := by
  have he := rsd_actual_not_ep hx
  unfold mkM; simp [hm, he, hx, hMK]
theorem rsd_mk_inh {x : Fin n} (hm : m x = none)
    (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)) {k : Fin s.q}
    (hMK : B.MK (Sum.inl ⟨x, hx⟩) = Sum.inr (Sum.inl k)) : mkM B m Don σ x = some (σ k).val := by
  have he := rsd_actual_not_ep hx
  unfold mkM; simp [hm, he, hx, hMK]
theorem rsd_mk_syn {x : Fin n} (hm : m x = none)
    (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)) {k : Fin t.q}
    (hMK : B.MK (Sum.inl ⟨x, hx⟩) = Sum.inr (Sum.inr k)) : mkM B m Don σ x = none := by
  have he := rsd_actual_not_ep hx
  unfold mkM; simp [hm, he, hx, hMK]
theorem rsd_mk_out {x : Fin n} (hm : m x = none) (he : x ∉ endpoints (Fall s t B.hl B.ht))
    (hx : x ∉ batchActual F s t.j (Fall s t B.hl B.ht)) (hd : x ∉ Don) :
    mkM B m Don σ x = none := by
  unfold mkM; simp [hm, he, hx, hd]
theorem rsd_mkDon_sub {x : Fin n} (h : x ∈ mkDon B) : x ∈ batchActual F s t.j (Fall s t B.hl B.ht) := by
  unfold mkDon at h
  exact (Finset.mem_filter.1 h).1
theorem rsd_isA_of_tok {x : Fin n} (hx : x ∈ batchActual F s t.j (Fall s t B.hl B.ht))
    {k : Fin s.q ⊕ Fin t.q} (hMK : B.MK (Sum.inl ⟨x, hx⟩) = Sum.inr k) : F.isA x = true := by
  have hp := B.ksol.2.1 (Sum.inl ⟨x, hx⟩)
  rw [hMK] at hp
  unfold KPermitted at hp
  rw [rsd_kind_inr] at hp
  have hk : (kernelOf F s t.j (Fall s t B.hl B.ht) t.q).kind (Sum.inl ⟨x, hx⟩) = .active := by
    rcases hp with h | h | h | h
    · exact h.1
    · exact h.1
    · exact absurd h.1 (by decide)
    · exact absurd h.2 (by decide)
  exact rsd_W_isA (rsd_kind_active hk)
end MK
section Step
variable {F : Instance ℤ n} {s t : BatchState n} {m : Fin n → Option (Fin n)}
  {Don : Finset (Fin n)}
theorem rsd_out_sub (B : BStep F s t) : outE s t ⊆ inputEdges t := by
  intro e he
  unfold outE at he
  unfold inputEdges
  rw [B.tea]
  simp only [Finset.mem_union] at he ⊢
  tauto
theorem rsd_ep_mono {E E' : Finset (ActualEdge n)} (h : E ⊆ E') {x : Fin n}
    (hx : x ∈ endpoints E) : x ∈ endpoints E' := by
  obtain ⟨e, he, hxe⟩ := mem_endpoints.1 hx
  exact mem_endpoints.2 ⟨e, h he, hxe⟩
theorem rsd_in_Fall (B : BStep F s t) : inputEdges s ⊆ Fall s t B.hl B.ht := by
  intro e he
  unfold Fall
  simp only [Finset.mem_union]
  tauto
theorem mk_inact' (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don})
    (hq : ∀ x, Dec m Don x →
      Dec (mkM B m Don σ) (mkDon B) x ∧ qOf F.swap t (mkM B m Don σ) x = qOf F s m x) :
    ∀ x, Dec (mkM B m Don σ) (mkDon B) x → x ∉ endpoints (inputEdges t) →
      qOf F.swap t (mkM B m Don σ) x ≤ (if F.swap.isA x then t.i else t.j) := by
  intro x hdec hnin
  have hsw : F.swap.isA x = !F.isA x := rfl
  rw [hsw, B.ti]
  have hout : x ∉ endpoints (outE s t) := fun hx => hnin (rsd_ep_mono (rsd_out_sub B) hx)
  have hlt := B.lt
  have hFall : x ∈ endpoints (Fall s t B.hl B.ht) →
      actualQ F (Fall s t B.hl B.ht) x ≤ (if !F.isA x then s.j else t.j) := by
    intro hx
    have := B.inact x (Finset.mem_sdiff.2 ⟨hx, hout⟩)
    unfold inactive at this
    cases hA : F.isA x <;> simp only [hA] at this ⊢ <;> simpa using this
  by_cases hold : Dec m Don x
  · rw [(hq x hold).2]
    by_cases hin : x ∈ endpoints (inputEdges s)
    · have hxF : x ∈ endpoints (Fall s t B.hl B.ht) := rsd_ep_mono (rsd_in_Fall B) hin
      obtain ⟨e, he, hxe⟩ := mem_endpoints.1 hin
      have heF : e ∈ Fall s t B.hl B.ht := rsd_in_Fall B he
      have hm1 := h.edges e he
      have hm2 := h.invol _ _ hm1
      obtain ⟨a1, a2⟩ := actualMate_spec B.disj heF
      have hqa : qOf F s m x = actualQ F (Fall s t B.hl B.ht) x := by
        rcases hxe with rfl | rfl
        · unfold qOf actualQ; rw [hm1, a1]
        · unfold qOf actualQ; rw [hm2, a2]
      rw [hqa]; exact hFall hxF
    · have := h.inact x hold hin
      cases hA : F.isA x <;> simp only [hA, if_true, Bool.not_true, Bool.not_false] at this ⊢
      · simpa using this
      · simp only [Bool.false_eq_true, if_false]; omega
  · have hm : m x = none := by
      unfold Dec at hold
      push Not at hold
      exact Option.not_isSome_iff_eq_none.1 (by simpa using hold.1)
    have hD : x ∉ Don := by unfold Dec at hold; push Not at hold; exact hold.2
    by_cases hep : x ∈ endpoints (Fall s t B.hl B.ht)
    · unfold qOf
      rw [rsd_mk_ep B σ hm hep]
      simp only
      rw [swap_r]
      exact hFall hep
    · by_cases hA : x ∈ batchActual F s t.j (Fall s t B.hl B.ht)
      · cases hMK : B.MK (Sum.inl ⟨x, hA⟩) with
        | inl y =>
          unfold qOf
          rw [rsd_mk_inl B σ hm hA hMK]
          simp only
          rw [swap_r]
          unfold Instance.r
          cases hAx : F.isA x
          · 
            simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true]
            have hp := B.ksol.2.1 (Sum.inl ⟨x, hA⟩)
            rw [hMK] at hp
            have hna : (kernelOf F s t.j (Fall s t B.hl B.ht) t.q).kind (Sum.inl ⟨x, hA⟩) ≠ .active := by
              intro hk
              have := rsd_W_isA (rsd_kind_active hk)
              simp only at this
              rw [hAx] at this; exact absurd this (by decide)
            unfold KPermitted at hp
            rcases hp with hp | hp | hp | hp
            · exact absurd hp.1 hna
            · exact absurd hp.1 hna
            · exact le_of_eq (rsd_U_b (rsd_marked hp.2.1))
            · exact le_of_eq (rsd_J_b (rsd_kind_optional hp.2))
          · 
            simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]
            have hW := rsd_actual_W hA hAx
            have hc := B.ksol.2.2.1 (Sum.inl ⟨x, hA⟩) (rsd_kind_of_W hW)
            rw [hMK, rsd_r_inl, rsd_c_inl] at hc
            have := le_trans hc (rsd_cap_le x)
            exact WithTop.coe_le_coe.1 this
        | inr k =>
          cases k with
          | inl k =>
            have hAx := rsd_isA_of_tok B hA hMK
            unfold qOf
            rw [rsd_mk_inh B σ hm hA hMK]
            simp only
            rw [swap_r]
            unfold Instance.r
            have hd := h.don_cls _ (σ k).2
            simp only [hAx, if_true, Bool.not_true, Bool.false_eq_true, if_false]
            rw [hd.2.1]; omega
          | inr k =>
            have hAx := rsd_isA_of_tok B hA hMK
            unfold qOf
            rw [rsd_mk_syn B σ hm hA hMK]
            simp [hAx]
      · exfalso
        have hn := rsd_mk_out B σ hm hep hA hD
        unfold Dec at hdec
        rcases hdec with hd | hd
        · rw [hn] at hd; simp at hd
        · exact hA (rsd_mkDon_sub B hd)
end Step
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
variable {n : ℕ}
section Step
variable {F : Instance ℤ n} {s t : BatchState n} {m : Fin n → Option (Fin n)}
  {Don : Finset (Fin n)}
theorem mk_inact (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) :
    ∀ x, Dec (mkM B m Don σ) (mkDon B) x → x ∉ endpoints (inputEdges t) →
      qOf F.swap t (mkM B m Don σ) x ≤ (if F.swap.isA x then t.i else t.j) :=
  mk_inact' h B σ (fun x hx => mk_q_old h B σ hx)
theorem mk_stab (h : SInv F s m Don) (B : BStep F s t) (σ : Fin s.q ≃ {x // x ∈ Don}) :
    ∀ x y, x ≠ y → Dec (mkM B m Don σ) (mkDon B) x → Dec (mkM B m Don σ) (mkDon B) y →
      ¬ (F.swap.r x y < qOf F.swap t (mkM B m Don σ) x ∧
         F.swap.r y x < qOf F.swap t (mkM B m Don σ) y) := by
  intro x y hxy hx hy
  by_cases hx0 : Dec m Don x
  · exact mk_stab_old h B σ hxy hx0 hy
  · by_cases hy0 : Dec m Don y
    · intro hc
      exact mk_stab_old h B σ (Ne.symm hxy) hy0 hx ⟨hc.2, hc.1⟩
    · exact mk_stab_new h B σ hxy hx0 hy0 hx hy
theorem step (h : SInv F s m Don) (B : BStep F s t) :
    ∃ m' Don', SInv F.swap t m' Don' := by
  have hc : Fintype.card {x // x ∈ Don} = s.q := by rw [Fintype.card_coe]; exact h.card
  let σ : Fin s.q ≃ {x // x ∈ Don} := (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨d1, d2, d3, d4⟩ := mk_don h B σ
  exact ⟨mkM B m Don σ, mkDon B,
    { invol := mk_invol h B σ
      nofix := mk_nofix h B σ
      dom := mk_dom h B σ
      don_proc := d1
      don_none := d2
      card := d3
      don_cls := d4
      edges := mk_edges h B σ
      caps := mk_caps h B σ
      stab := mk_stab h B σ
      inact := mk_inact h B σ }⟩
end Step
theorem inputEdges_init (I : Instance ℤ n) : inputEdges (init I) = ∅ := by
  simp [inputEdges, init, optEdges]
theorem sinv_init (I : Instance ℤ n) (hd : Dense I) :
    SInv (localInstance I (init I)) (init I) (fun _ => none) ∅ := by
  have hloc : localInstance I (init I) = I := by simp [localInstance, init]
  rw [hloc]
  have hP : ∀ x, ¬ Proc I (init I) x := by
    intro x hx
    have ha := dense_nonneg hd.1 x
    have hb := dense_nonneg hd.2 x
    unfold Proc at hx; simp only [init] at hx
    omega
  refine
    { invol := by intro x y h; simp at h
      nofix := by intro x; simp
      dom := ?_
      don_proc := by intro d hd; simp at hd
      don_none := by intro d hd; simp at hd
      card := by simp [init]
      don_cls := by intro d hd; simp at hd
      edges := by intro e he; rw [inputEdges_init] at he; simp at he
      caps := by intro x y h; simp at h
      stab := by intro x y _ hx; simp [Dec] at hx
      inact := by intro x hx; simp [Dec] at hx }
  intro x
  simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_or, inputEdges_init]
  refine ⟨fun h => hP x h.1, ?_, ?_⟩
  · simp [endpoints]
  · simp [init]
theorem sinv_final (I : Instance ℤ n) (s : BatchState n) (m : Fin n → Option (Fin n))
    (Don : Finset (Fin n)) (h : SInv (localInstance I s) s m Don) (ha : Accepting I s) :
    ∃ M, IsSolution I M := by
  obtain ⟨hi, _, hq, hea, heb, hz, hh⟩ := ha
  have hDon : Don = ∅ := by
    rw [← Finset.card_eq_zero, h.card, hq]
  have hin : inputEdges s = ∅ := by simp [inputEdges, hea, heb, hz, optEdges]
  have hsome : ∀ x, (m x).isSome := by
    intro x
    rw [h.dom x]
    left
    refine ⟨Or.inl ?_, by simp [hDon]⟩
    rw [hi]; exact le_maxRank _ x
  let M : Fin n → Fin n := fun x => (m x).get (hsome x)
  have hM : ∀ x, m x = some (M x) := fun x => by simp [M]
  have hr := loc_r I s
  have hk := loc_κ I s
  refine ⟨M, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro x
    have := h.invol x (M x) (hM x)
    rw [hM] at this
    exact Option.some_injective _ this
  · intro x hx
    exact h.nofix x (by rw [hM x, hx])
  · intro v
    have := h.caps v (M v) (hM v)
    rw [hr, hk] at this
    exact this
  · intro u v hb
    obtain ⟨huv, h1, h2⟩ := hb
    apply h.stab u v huv (Or.inl (hsome u)) (Or.inl (hsome v))
    have qu : qOf (localInstance I s) s m u = Q I M u := by
      unfold qOf Q; rw [hM u]; simp [hr]
    have qv : qOf (localInstance I s) s m v = Q I M v := by
      unfold qOf Q; rw [hM v]; simp [hr]
    rw [qu, qv, hr]
    exact ⟨h1, h2⟩
theorem sinv_reach (I : Instance ℤ n) (hd : Dense I) (s : BatchState n)
    (hr : Relation.ReflTransGen (BatchArc I) (init I) s) :
    ∃ m Don, SInv (localInstance I s) s m Don := by
  induction hr with
  | refl => exact ⟨_, _, sinv_init I hd⟩
  | tail _ hab ih =>
    obtain ⟨m, Don, hinv⟩ := ih
    obtain ⟨ho, hb⟩ := hab
    obtain ⟨B⟩ := bstep_of_ABatch hb
    rw [loc_arc I ho]
    exact step hinv B
theorem reach_sound (I : Instance ℤ n) (hd : Dense I) (s : BatchState n)
    (hr : Relation.ReflTransGen (BatchArc I) (init I) s) (ha : Accepting I s) :
    ∃ M, IsSolution I M := by
  obtain ⟨m, Don, h⟩ := sinv_reach I hd s hr
  exact sinv_final I s m Don h ha
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.RC
open TwoMasterRoommates.Capped
variable {n : ℕ}
def ord (x y : Fin n) : ActualEdge n := if x < y then (x, y) else (y, x)
noncomputable def edgeOf (M : Fin n → Fin n) (p : Fin n → Prop) : Option (ActualEdge n) := by
  classical
  exact if h : ∃ x, p x then some (ord h.choose (M h.choose)) else none
noncomputable def ownA (F : Instance ℤ n) (M : Fin n → Fin n) (i : ℤ) : Option (ActualEdge n) :=
  edgeOf M fun x => F.isA x = true ∧ F.a x ≤ i ∧ i < Q F M x
noncomputable def ownB (F : Instance ℤ n) (M : Fin n → Fin n) (j : ℤ) : Option (ActualEdge n) :=
  edgeOf M fun x => F.isA x = false ∧ F.b x ≤ j ∧ j < Q F M x
noncomputable def qset (F : Instance ℤ n) (M : Fin n → Fin n) (i j : ℤ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => F.isA x = false ∧ F.a x = i ∧
    F.isA (M x) = true ∧ F.b (M x) = j ∧ i < F.a (M x)
noncomputable def hset (F : Instance ℤ n) (M : Fin n → Fin n) (i j : ℤ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => F.isA v = false ∧ F.b v = j ∧ i < F.a v ∧
    (F.a (M v) ≤ i ∨ F.b (M v) < j)
structure CInvF (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) : Prop where
  i_lo : -1 ≤ s.i
  i_hi : s.i ≤ maxRank F.a
  j_lo : -1 ≤ s.j
  j_hi : s.j ≤ maxRank F.b
  top : s.i = maxRank F.a → s.j = maxRank F.b
  ea : s.ea = ownA F M s.i
  eb : s.eb = ownB F M s.j
  z1 : ∀ e, s.z = some e → ∃ x, F.isA x = false ∧ F.b x < s.j ∧ F.isA (M x) = true ∧
    F.b (M x) = s.j ∧ s.i < F.a (M x) ∧ e = ord x (M x)
  z2 : ∀ x, F.isA x = false → F.b x < s.j → F.isA (M x) = true → F.b (M x) = s.j →
    s.i < F.a (M x) → F.a x ≠ s.i → s.z = some (ord x (M x))
  q : s.q = (qset F M s.i s.j \ endpoints (optEdges s.z)).card
  h : s.h = hset F M s.i s.j \ endpoints (inputEdges s)
  wrongB : ∀ x, F.isA x = false → s.j < F.b x → F.a x ≤ s.i → Q F M x ≤ s.j
  wrongA : ∀ x, F.isA x = true → s.i < F.a x → F.b x < s.j → Q F M x ≤ s.i
  hcard : s.h.card ≤ 2
def CInv (I : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) : Prop :=
  CInvF (localInstance I s) M s
def cutOK (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) (k : ℕ) : Prop :=
  maxRank F.a ≤ s.i + 1 + k ∨ ¬ ∃ x, F.isA x = true ∧ s.i + 1 + k < F.a x ∧ F.b x ≤ s.j ∧
    s.i + 1 + k < Q F M x
theorem cutOK_ex (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) :
    ∃ k, cutOK F M s k :=
  ⟨(maxRank F.a - s.i - 1).toNat, Or.inl (by omega)⟩
noncomputable def cI (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) : ℤ := by
  classical
  exact if s.j = maxRank F.b then maxRank F.a else s.i + 1 + (Nat.find (cutOK_ex F M s) : ℤ)
noncomputable def cteb (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) :
    Option (ActualEdge n) := ownA F M (cI F M s)
noncomputable def ctz (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) :
    Option (ActualEdge n) :=
  edgeOf M fun x => F.isA x = true ∧ F.a x < cI F M s ∧ F.isA (M x) = false ∧
    F.a (M x) = cI F M s ∧ s.j < F.b (M x) ∧ (s.j < F.b x ∨ x ∈ endpoints (inputEdges s))
noncomputable def chl (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) :
    Option (ActualEdge n) :=
  edgeOf M fun x => F.isA x = true ∧ F.a x < cI F M s ∧ F.isA (M x) = true ∧
    F.a (M x) = cI F M s ∧ s.j < F.b (M x) ∧ x ∈ freeRegion F s ∧ M x ∈ freeRegion F s
noncomputable def cht (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) :
    Option (ActualEdge n) :=
  edgeOf M fun x => F.isA x = true ∧ F.a x = cI F M s ∧ F.b x = s.j ∧ F.isA (M x) = true ∧
    F.a (M x) = cI F M s ∧ s.j < F.b (M x) ∧ x ∈ freeRegion F s ∧ M x ∈ freeRegion F s
noncomputable def cnext (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) :
    BatchState n :=
  ⟨!s.orientA, s.j, cI F M s,
    (qset F.swap M s.j (cI F M s) \ endpoints (optEdges (ctz F M s))).card,
    s.eb, cteb F M s, ctz F M s,
    hset F.swap M s.j (cI F M s) \
      endpoints (optEdges s.eb ∪ optEdges (cteb F M s) ∪ optEdges (ctz F M s))⟩
noncomputable def cF (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) :
    Finset (ActualEdge n) :=
  inputEdges s ∪ optEdges (cteb F M s) ∪ optEdges (ctz F M s) ∪ optEdges (chl F M s) ∪
    optEdges (cht F M s)
noncomputable def cout (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) :
    Finset (ActualEdge n) :=
  optEdges (cteb F M s) ∪ optEdges s.eb ∪ optEdges (ctz F M s)
structure StepHyp (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) : Prop where
  sol : IsSolution F M
  nf : NormalForm F M
  dense : Dense F
  inv : CInvF F M s
  lt : s.i < maxRank F.a
end WSR.RC
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.RC
open TwoMasterRoommates.Capped
variable {n : ℕ}
theorem swap_swap (I : Instance ℤ n) : I.swap.swap = I := by
  cases I; simp [Instance.swap]
theorem swap_r (I : Instance ℤ n) : I.swap.r = I.r := by
  funext v x; unfold Instance.r Instance.swap; cases h : I.isA v <;> simp [h]
theorem Q_swap (I : Instance ℤ n) (M : Fin n → Fin n) : Q I.swap M = Q I M := by
  funext v; unfold Q; rw [swap_r]
theorem sol_swap {I : Instance ℤ n} {M : Fin n → Fin n} (h : IsSolution I M) :
    IsSolution I.swap M := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · intro v; rw [Q_swap]; exact h2 v
  · intro u v hb; apply h3 u v
    unfold Blocks at hb ⊢; rw [Q_swap, swap_r] at hb; exact hb
theorem dense_swap {I : Instance ℤ n} (h : Dense I) : Dense I.swap := ⟨h.2, h.1⟩
theorem tierList_swap (I : Instance ℤ n) (M : Fin n → Fin n) (cls : Bool) (t : ℤ) :
    tierList I.swap M cls t = tierList I M (!cls) t := by
  unfold tierList Instance.swap
  cases cls <;> simp
theorem nf_swap {I : Instance ℤ n} {M : Fin n → Fin n} (h : NormalForm I M) :
    NormalForm I.swap M := by
  intro cls t; rw [tierList_swap]; exact h _ _
theorem loc_arc (I : Instance ℤ n) {s t : BatchState n} (h : t.orientA = !s.orientA) :
    localInstance I t = (localInstance I s).swap := by
  unfold localInstance
  cases hs : s.orientA <;> simp [hs] at h <;> simp [h, swap_swap]
theorem loc_sol {I : Instance ℤ n} {M : Fin n → Fin n} (h : IsSolution I M) (s : BatchState n) :
    IsSolution (localInstance I s) M := by
  unfold localInstance; split
  · exact h
  · exact sol_swap h
theorem loc_nf {I : Instance ℤ n} {M : Fin n → Fin n} (h : NormalForm I M) (s : BatchState n) :
    NormalForm (localInstance I s) M := by
  unfold localInstance; split
  · exact h
  · exact nf_swap h
theorem loc_dense {I : Instance ℤ n} (h : Dense I) (s : BatchState n) :
    Dense (localInstance I s) := by
  unfold localInstance; split
  · exact h
  · exact dense_swap h
theorem loc_sum (I : Instance ℤ n) (s : BatchState n) :
    maxRank (localInstance I s).a + maxRank (localInstance I s).b = maxRank I.a + maxRank I.b := by
  unfold localInstance; split
  · rfl
  · simp only [Instance.swap]; ring
theorem le_foldl_max (l : List ℤ) : ∀ b : ℤ, b ≤ l.foldl max b ∧ ∀ a ∈ l, a ≤ l.foldl max b := by
  induction l with
  | nil => intro b; simp
  | cons c l ih =>
    intro b
    obtain ⟨h1, h2⟩ := ih (max b c)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact le_trans (le_max_right _ _) h1
    · exact h2 a ha
theorem foldl_max_le (l : List ℤ) (c : ℤ) (hl : ∀ a ∈ l, a ≤ c) :
    ∀ b : ℤ, b ≤ c → l.foldl max b ≤ c := by
  induction l with
  | nil => intro b hb; simpa using hb
  | cons d l ih =>
    intro b hb
    simp only [List.foldl_cons]
    exact ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) _
      (max_le hb (hl d (List.mem_cons_self)))
theorem le_maxRank (f : Fin n → ℤ) (x : Fin n) : f x ≤ maxRank f := by
  unfold maxRank
  apply (le_foldl_max _ _).2
  rw [Finset.mem_toList]
  unfold attained
  classical
  exact Finset.mem_image_of_mem f (Finset.mem_univ x)
theorem neg_one_le_maxRank (f : Fin n → ℤ) : -1 ≤ maxRank f := by
  unfold maxRank; exact (le_foldl_max _ _).1
theorem maxRank_le (f : Fin n → ℤ) (c : ℤ) (hc : -1 ≤ c) (h : ∀ x, f x ≤ c) : maxRank f ≤ c := by
  unfold maxRank
  apply foldl_max_le _ _ _ _ hc
  intro a ha
  rw [Finset.mem_toList] at ha
  unfold attained at ha
  classical
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
  exact h x
theorem dense_nonneg {f : Fin n → ℤ} (h : DenseMap f) (x : Fin n) : 0 ≤ f x := by
  classical
  have hx : f x ∈ attained f := by
    unfold attained; exact Finset.mem_image_of_mem f (Finset.mem_univ x)
  unfold DenseMap at h
  rw [h] at hx
  obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hx
  rw [← ht]; exact Int.natCast_nonneg t
theorem edgeOf_none {M : Fin n → Fin n} {p : Fin n → Prop} (h : ∀ x, ¬ p x) : edgeOf M p = none := by
  unfold edgeOf; rw [dif_neg]; rintro ⟨x, hx⟩; exact h x hx
theorem edgeOf_some {M : Fin n → Fin n} {p : Fin n → Prop} {e : ActualEdge n}
    (h : edgeOf M p = some e) : ∃ x, p x ∧ e = ord x (M x) := by
  unfold edgeOf at h
  split at h
  · rename_i hx; exact ⟨hx.choose, hx.choose_spec, (Option.some.inj h).symm⟩
  · cases h
theorem Q_eq (F : Instance ℤ n) (M : Fin n → Fin n) (x : Fin n) :
    Q F M x = if F.isA x then F.a (M x) else F.b (M x) := rfl
end WSR.RC
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.RC
open TwoMasterRoommates.Capped
variable {n : ℕ}
theorem mem_endpoints' {E : Finset (ActualEdge n)} {v : Fin n} :
    v ∈ endpoints E ↔ ∃ e ∈ E, v = e.1 ∨ v = e.2 := by
  unfold endpoints; simp [Finset.mem_biUnion]
theorem mem_endpoints_single {e : ActualEdge n} {v : Fin n} :
    v ∈ endpoints {e} ↔ v = e.1 ∨ v = e.2 := by
  rw [mem_endpoints']; simp
theorem mem_optEdges' {o : Option (ActualEdge n)} {e : ActualEdge n} :
    e ∈ optEdges o ↔ o = some e := by
  unfold optEdges; cases o <;> simp [eq_comm]
theorem ord_cases (x y : Fin n) :
    ((ord x y).1 = x ∧ (ord x y).2 = y) ∨ ((ord x y).1 = y ∧ (ord x y).2 = x) := by
  unfold ord; split <;> simp
theorem ord_comm (x y : Fin n) : ord x y = ord y x := by
  unfold ord
  by_cases h1 : x < y
  · have : ¬ y < x := not_lt.2 h1.le
    simp [h1, this]
  · by_cases h2 : y < x
    · simp [h1, h2]
    · have : x = y := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      subst this; simp
theorem ord_lt {x y : Fin n} (h : x ≠ y) : (ord x y).1 < (ord x y).2 := by
  unfold ord; split
  · assumption
  · rename_i h'
    exact lt_of_le_of_ne (not_lt.1 h') (Ne.symm h)
theorem ord_left_mem (x y : Fin n) : x = (ord x y).1 ∨ x = (ord x y).2 := by
  rcases ord_cases x y with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact h1.symm
  · right; exact h2.symm
theorem ord_right_mem (x y : Fin n) : y = (ord x y).1 ∨ y = (ord x y).2 := by
  rcases ord_cases x y with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; exact h2.symm
  · left; exact h1.symm
theorem ord_eq_of_mem {M : Fin n → Fin n} (hM : Function.Involutive M) {x v : Fin n}
    (hv : v = (ord x (M x)).1 ∨ v = (ord x (M x)).2) : ord x (M x) = ord v (M v) := by
  have : v = x ∨ v = M x := by
    rcases ord_cases x (M x) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv with hv | hv <;>
      [left; right; right; left] <;> rw [hv] <;> assumption
  rcases this with rfl | rfl
  · rfl
  · rw [hM x, ord_comm]
theorem Q_eq' (F : Instance ℤ n) (M : Fin n → Fin n) (x : Fin n) :
    Q F M x = if F.isA x then F.a (M x) else F.b (M x) := rfl
theorem ownA_eq {F : Instance ℤ n} {M : Fin n → Fin n} (hs : IsSolution F M) {i : ℤ} {x : Fin n}
    (hx : F.isA x = true ∧ F.a x ≤ i ∧ i < Q F M x) : ownA F M i = some (ord x (M x)) := by
  unfold ownA edgeOf
  split
  · rename_i h
    have hx' := h.choose_spec
    have : h.choose = x := by
      by_contra hne
      apply hs.2.2 x h.choose
      refine ⟨Ne.symm hne, ?_, ?_⟩
      · unfold Instance.r; rw [hx.1]; simp only [if_true]; exact lt_of_le_of_lt hx'.2.1 hx.2.2
      · unfold Instance.r; rw [hx'.1]; simp only [if_true]; exact lt_of_le_of_lt hx.2.1 hx'.2.2
    rw [this]
  · rename_i h; exact absurd ⟨x, hx⟩ h
theorem ownB_eq {F : Instance ℤ n} {M : Fin n → Fin n} (hs : IsSolution F M) {j : ℤ} {x : Fin n}
    (hx : F.isA x = false ∧ F.b x ≤ j ∧ j < Q F M x) : ownB F M j = some (ord x (M x)) := by
  unfold ownB edgeOf
  split
  · rename_i h
    have hx' := h.choose_spec
    have : h.choose = x := by
      by_contra hne
      apply hs.2.2 x h.choose
      refine ⟨Ne.symm hne, ?_, ?_⟩
      · unfold Instance.r; rw [hx.1]; simp only [Bool.false_eq_true, if_false]
        exact lt_of_le_of_lt hx'.2.1 hx.2.2
      · unfold Instance.r; rw [hx'.1]; simp only [Bool.false_eq_true, if_false]
        exact lt_of_le_of_lt hx.2.1 hx'.2.2
    rw [this]
  · rename_i h; exact absurd ⟨x, hx⟩ h
theorem mem_free {F : Instance ℤ n} {s : BatchState n} {v : Fin n} :
    v ∈ freeRegion F s ↔ ((F.b v = s.j ∧ s.i < F.a v) ∨ (s.i < F.a v ∧ s.j < F.b v)) ∧
      v ∉ s.h ∧ v ∉ endpoints (inputEdges s) := by
  unfold freeRegion boundary rectangle
  simp [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, not_or]
theorem free_of {F : Instance ℤ n} {s : BatchState n} {v : Fin n}
    (h1 : s.i < F.a v) (h2 : s.j ≤ F.b v) (h3 : v ∉ s.h) (h4 : v ∉ endpoints (inputEdges s)) :
    v ∈ freeRegion F s := by
  rw [mem_free]
  refine ⟨?_, h3, h4⟩
  rcases lt_or_eq_of_le h2 with h | h
  · right; exact ⟨h1, h⟩
  · left; exact ⟨h.symm, h1⟩
theorem cF_ord {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n} (H : StepHyp F M s) :
    ∀ e ∈ cF F M s, ∃ x, e = ord x (M x) := by
  have hv := H.inv
  intro e he
  simp only [cF, inputEdges, Finset.mem_union] at he
  rcases he with (((((h | h) | h) | h) | h) | h) | h
  · rw [hv.ea, mem_optEdges'] at h
    obtain ⟨x, -, hx⟩ := edgeOf_some h; exact ⟨x, hx⟩
  · rw [hv.eb, mem_optEdges'] at h
    obtain ⟨x, -, hx⟩ := edgeOf_some h; exact ⟨x, hx⟩
  · obtain ⟨x, -, -, -, -, -, rfl⟩ := hv.z1 e (mem_optEdges'.1 h); exact ⟨x, rfl⟩
  all_goals (rw [mem_optEdges'] at h; obtain ⟨x, -, hx⟩ := edgeOf_some h; exact ⟨x, hx⟩)
theorem inputEdges_sub_cF {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n} :
    inputEdges s ⊆ cF F M s := by
  intro e he; simp only [cF, Finset.mem_union]; tauto
theorem cF_eq_ord {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n} (H : StepHyp F M s)
    {e : ActualEdge n} (he : e ∈ cF F M s) {v : Fin n} (hv : v = e.1 ∨ v = e.2) :
    e = ord v (M v) := by
  obtain ⟨x, rfl⟩ := cF_ord H e he
  exact ord_eq_of_mem H.sol.1.1 hv
theorem inp_ord {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n} (H : StepHyp F M s)
    {v : Fin n} (hv : v ∈ endpoints (inputEdges s)) : ord v (M v) ∈ inputEdges s := by
  obtain ⟨e, he, hve⟩ := mem_endpoints'.1 hv
  have := cF_eq_ord H (inputEdges_sub_cF he) hve
  rw [← this]; exact he
theorem ord_mem_endpoints {E : Finset (ActualEdge n)} {x y : Fin n} (h : ord x y ∈ E) :
    x ∈ endpoints E ∧ y ∈ endpoints E :=
  ⟨mem_endpoints'.2 ⟨_, h, ord_left_mem x y⟩, mem_endpoints'.2 ⟨_, h, ord_right_mem x y⟩⟩
theorem inp_of_ea {s : BatchState n} {e : ActualEdge n} (h : s.ea = some e) :
    e ∈ inputEdges s := by
  simp only [inputEdges, Finset.mem_union, mem_optEdges']; tauto
theorem inp_of_eb {s : BatchState n} {e : ActualEdge n} (h : s.eb = some e) :
    e ∈ inputEdges s := by
  simp only [inputEdges, Finset.mem_union, mem_optEdges']; tauto
theorem inp_of_z {s : BatchState n} {e : ActualEdge n} (h : s.z = some e) :
    e ∈ inputEdges s := by
  simp only [inputEdges, Finset.mem_union, mem_optEdges']; tauto
theorem h_mem {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n} (H : StepHyp F M s)
    {v : Fin n} (hv : v ∈ s.h) : F.isA v = false ∧ F.b v = s.j ∧ s.i < F.a v ∧
      (F.a (M v) ≤ s.i ∨ F.b (M v) < s.j) := by
  rw [H.inv.h] at hv
  simp only [hset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact hv.1
theorem rc1_a_gt {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n} (H : StepHyp F M s)
    {x : Fin n} (hA : F.isA x = true) (hx : x ∉ endpoints (inputEdges s))
    (hQ : s.i < Q F M x) : s.i < F.a x := by
  by_contra hc
  push Not at hc
  have h1 := ownA_eq H.sol ⟨hA, hc, hQ⟩
  rw [← H.inv.ea] at h1
  exact hx (ord_mem_endpoints (inp_of_ea h1)).1
theorem rc1_b_ge {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n} (H : StepHyp F M s)
    {x : Fin n} (hA : F.isA x = true) (hi : s.i < F.a x) (hQ : s.i < Q F M x) : s.j ≤ F.b x := by
  by_contra hc
  push Not at hc
  have := H.inv.wrongA x hA hi hc
  omega
theorem rc1_bown {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n} (H : StepHyp F M s)
    {y : Fin n} (hB : F.isA y = false) (hy : y ∉ endpoints (inputEdges s)) (hb : F.b y ≤ s.j) :
    Q F M y ≤ s.j := by
  by_contra hc
  push Not at hc
  have h1 := ownB_eq H.sol ⟨hB, hb, hc⟩
  rw [← H.inv.eb] at h1
  exact hy (ord_mem_endpoints (inp_of_eb h1)).1
theorem rc1_notin_h_A {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n}
    (H : StepHyp F M s) {x : Fin n} (hA : F.isA x = true) : x ∉ s.h := by
  intro hx; have := (h_mem H hx).1; rw [hA] at this; cases this
end WSR.RC
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.RC
open TwoMasterRoommates.Capped
variable {n : ℕ} {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n}
theorem rc1_cI_bounds (H : StepHyp F M s) : s.i < cI F M s ∧ cI F M s ≤ maxRank F.a := by
  classical
  have hlt := H.lt
  unfold cI
  split
  · exact ⟨hlt, le_rfl⟩
  · refine ⟨by omega, ?_⟩
    by_contra hc
    push Not at hc
    have hk : 0 < Nat.find (cutOK_ex F M s) := by omega
    have := Nat.find_min (cutOK_ex F M s) (m := Nat.find (cutOK_ex F M s) - 1) (by omega)
    apply this
    left
    have : ((Nat.find (cutOK_ex F M s) - 1 : ℕ) : ℤ) = (Nat.find (cutOK_ex F M s) : ℤ) - 1 := by
      omega
    rw [this]; omega
theorem rc1_ord_cases_mem {x y v : Fin n} (hv : v = (ord x y).1 ∨ v = (ord x y).2) :
    v = x ∨ v = y := by
  rcases ord_cases x y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv with hv | hv
  · left; rw [hv, h1]
  · right; rw [hv, h2]
  · right; rw [hv, h1]
  · left; rw [hv, h2]
theorem rc1_shape_ord {x y : Fin n} {p : Fin n → Fin n → Prop} (h : p x y) :
    EdgeShape (ord x y) p := by
  unfold EdgeShape
  rcases ord_cases x y with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [h1, h2]; exact h
  · right; rw [h1, h2]; exact h
theorem rc1_avail (H : StepHyp F M s) {x : Fin n}
    (hfree : x ∉ endpoints (inputEdges s) → M x ∉ endpoints (inputEdges s) →
      x ∈ freeRegion F s ∧ M x ∈ freeRegion F s) :
    ord x (M x) ∈ inputEdges s ∨ endpoints {ord x (M x)} ⊆ freeRegion F s := by
  by_cases hx : x ∈ endpoints (inputEdges s)
  · left; exact inp_ord H hx
  by_cases hy : M x ∈ endpoints (inputEdges s)
  · left; have := inp_ord H hy; rw [H.sol.1.1 x, ord_comm] at this; exact this
  right
  obtain ⟨h1, h2⟩ := hfree hx hy
  intro v hv
  rw [mem_endpoints_single] at hv
  rcases rc1_ord_cases_mem hv with rfl | rfl
  · exact h1
  · exact h2
theorem rc1_teb_free (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = true ∧ F.a x ≤ cI F M s ∧ cI F M s < Q F M x) :
    x ∉ endpoints (inputEdges s) → M x ∉ endpoints (inputEdges s) →
      x ∈ freeRegion F s ∧ M x ∈ freeRegion F s := by
  intro hxi hyi
  have hM : Function.Involutive M := H.sol.1.1
  have hI := (rc1_cI_bounds H).1
  have hQx : Q F M x = F.a (M x) := by rw [Q_eq', hx.1]; simp
  have hax : s.i < F.a x := rc1_a_gt H hx.1 hxi (by omega)
  have hbx : s.j ≤ F.b x := rc1_b_ge H hx.1 hax (by omega)
  refine ⟨free_of hax hbx (rc1_notin_h_A H hx.1) hxi, ?_⟩
  have hay : s.i < F.a (M x) := by omega
  have hby : s.j ≤ F.b (M x) := by
    by_contra hb
    push Not at hb
    cases hyA : F.isA (M x)
    · have hQy := rc1_bown H hyA hyi hb.le
      rw [Q_eq', hyA, hM x] at hQy
      simp only [Bool.false_eq_true, if_false] at hQy
      have hbxj : F.b x = s.j := le_antisymm hQy hbx
      have hz := H.inv.z2 (M x) hyA hb (by rw [hM x]; exact hx.1) (by rw [hM x]; exact hbxj)
        (by rw [hM x]; exact hax) (by omega)
      exact hyi (ord_mem_endpoints (inp_of_z hz)).1
    · have := H.inv.wrongA (M x) hyA hay hb
      rw [Q_eq', hyA, hM x] at this
      simp at this
      omega
  have hyh : M x ∉ s.h := by
    intro hh
    have := (h_mem H hh).2.2.2
    rw [hM x] at this
    omega
  exact free_of hay hby hyh hyi
theorem rc1_tz_free (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = true ∧ F.a x < cI F M s ∧ F.isA (M x) = false ∧
      F.a (M x) = cI F M s ∧ s.j < F.b (M x) ∧ (s.j < F.b x ∨ x ∈ endpoints (inputEdges s))) :
    x ∉ endpoints (inputEdges s) → M x ∉ endpoints (inputEdges s) →
      x ∈ freeRegion F s ∧ M x ∈ freeRegion F s := by
  intro hxi hyi
  have hI := (rc1_cI_bounds H).1
  obtain ⟨hA, -, hyB, hay, hby, hor⟩ := hx
  have hbx : s.j < F.b x := by
    rcases hor with h | h
    · exact h
    · exact absurd h hxi
  have hQx : Q F M x = F.a (M x) := by rw [Q_eq', hA]; simp
  have hax : s.i < F.a x := rc1_a_gt H hA hxi (by omega)
  refine ⟨free_of hax hbx.le (rc1_notin_h_A H hA) hxi, ?_⟩
  have hyh : M x ∉ s.h := by
    intro hh
    have := (h_mem H hh).2.1
    omega
  exact free_of (by omega) hby.le hyh hyi
theorem step_struct (H : StepHyp F M s) :
    DisjointEdges (cF F M s) ∧
    (∀ e ∈ cF F M s, e ∈ inputEdges s ∨ endpoints {e} ⊆ freeRegion F s) ∧
    (∀ e ∈ optEdges (chl F M s) ∪ optEdges (cht F M s), e ∉ inputEdges s) ∧
    (∀ e ∈ optEdges (cteb F M s), EdgeShape e fun u v =>
      F.isA u = true ∧ F.a u ≤ cI F M s ∧ cI F M s < F.a v) ∧
    (∀ e ∈ optEdges (ctz F M s), EdgeShape e fun u v => F.isA u = true ∧ F.isA v = false ∧
      F.a u < cI F M s ∧ F.a v = cI F M s ∧ s.j < F.b v) ∧
    (∀ e ∈ optEdges (chl F M s), EdgeShape e fun u v => u ∈ freeRegion F s ∧ F.isA u = true ∧
      F.a u < cI F M s ∧ v ∈ terminalA F (cI F M s) s.j) ∧
    (∀ e ∈ optEdges (cht F M s), EdgeShape e fun u v => u ∈ freeRegion F s ∧ F.isA u = true ∧
      F.a u = cI F M s ∧ F.b u = s.j ∧ v ∈ terminalA F (cI F M s) s.j) := by
  have hM : Function.Involutive M := H.sol.1.1
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, rfl⟩ := cF_ord H e he
    exact ord_lt (H.sol.1.2 x).symm
  · intro e he f hf hne
    rw [Finset.mem_coe] at he hf
    rw [Set.disjoint_left]
    intro v hv hv'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hv'
    exact hne ((cF_eq_ord H he hv).trans (cF_eq_ord H hf hv').symm)
  · intro e he
    have he' := he
    simp only [cF, Finset.mem_union] at he
    rcases he with ((((h | h) | h) | h) | h)
    · left; exact h
    · rw [mem_optEdges'] at h
      obtain ⟨x, hx, rfl⟩ := edgeOf_some h
      exact rc1_avail H (rc1_teb_free H hx)
    · rw [mem_optEdges'] at h
      obtain ⟨x, hx, rfl⟩ := edgeOf_some h
      exact rc1_avail H (rc1_tz_free H hx)
    · rw [mem_optEdges'] at h
      obtain ⟨x, hx, rfl⟩ := edgeOf_some h
      exact rc1_avail H (fun _ _ => ⟨hx.2.2.2.2.2.1, hx.2.2.2.2.2.2⟩)
    · rw [mem_optEdges'] at h
      obtain ⟨x, hx, rfl⟩ := edgeOf_some h
      exact rc1_avail H (fun _ _ => ⟨hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2⟩)
  · intro e he hin
    have hx : ∃ x, x ∈ freeRegion F s ∧ e = ord x (M x) := by
      rw [Finset.mem_union, mem_optEdges', mem_optEdges'] at he
      rcases he with h | h
      · obtain ⟨x, hx, rfl⟩ := edgeOf_some h; exact ⟨x, hx.2.2.2.2.2.1, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := edgeOf_some h; exact ⟨x, hx.2.2.2.2.2.2.1, rfl⟩
    obtain ⟨x, hxf, rfl⟩ := hx
    exact (mem_free.1 hxf).2.2 (ord_mem_endpoints hin).1
  · intro e he
    rw [mem_optEdges'] at he
    obtain ⟨x, hx, rfl⟩ := edgeOf_some he
    apply rc1_shape_ord
    have hQx : Q F M x = F.a (M x) := by rw [Q_eq', hx.1]; simp
    exact ⟨hx.1, hx.2.1, by rw [← hQx]; exact hx.2.2⟩
  · intro e he
    rw [mem_optEdges'] at he
    obtain ⟨x, hx, rfl⟩ := edgeOf_some he
    exact rc1_shape_ord ⟨hx.1, hx.2.2.1, hx.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩
  · intro e he
    rw [mem_optEdges'] at he
    obtain ⟨x, hx, rfl⟩ := edgeOf_some he
    apply rc1_shape_ord
    refine ⟨hx.2.2.2.2.2.1, hx.1, hx.2.1, ?_⟩
    simp only [terminalA, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩
  · intro e he
    rw [mem_optEdges'] at he
    obtain ⟨x, hx, rfl⟩ := edgeOf_some he
    apply rc1_shape_ord
    refine ⟨hx.2.2.2.2.2.2.1, hx.1, hx.2.1, hx.2.2.1, ?_⟩
    simp only [terminalA, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩
theorem rc1_actualMate (H : StepHyp F M s) {v : Fin n} (hv : v ∈ endpoints (cF F M s)) :
    actualMate (cF F M s) v = M v := by
  obtain ⟨e0, he0, hve0⟩ := mem_endpoints'.1 hv
  unfold actualMate
  split
  · rename_i h
    exfalso
    have := List.find?_eq_none.1 h e0 (Finset.mem_toList.2 he0)
    simp only [decide_eq_true_eq, not_or] at this
    rcases hve0 with h1 | h1
    · exact this.1 h1.symm
    · exact this.2 h1.symm
  · rename_i e h
    have he : e ∈ cF F M s := Finset.mem_toList.1 (List.mem_of_find?_eq_some h)
    have hp := List.find?_some h
    simp only [decide_eq_true_eq] at hp
    have heq := cF_eq_ord H he (by rcases hp with h1 | h1 <;> [left; right] <;> exact h1.symm)
    have hne := H.sol.1.2 v
    subst heq
    rcases ord_cases v (M v) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1, h2]
    · rw [if_neg (by rw [h1]; exact hne), h1]
theorem step_actualQ (H : StepHyp F M s) :
    ∀ v ∈ endpoints (cF F M s), actualQ F (cF F M s) v = Q F M v := by
  intro v hv
  unfold actualQ Q
  rw [rc1_actualMate H hv]
theorem step_qual (H : StepHyp F M s) :
    (∀ v ∈ endpoints (cF F M s), (actualQ F (cF F M s) v : WithTop ℤ) ≤ F.κ v) ∧
    (∀ v ∈ endpoints (cF F M s), v ∈ freeRegion F s → F.isA v = false → F.b v = s.j →
      actualQ F (cF F M s) v = s.j) := by
  have hM : Function.Involutive M := H.sol.1.1
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [step_actualQ H v hv]
    exact H.sol.2.1 v
  · intro v hv hfree hB hbj
    rw [step_actualQ H v hv]
    have hvi : v ∉ endpoints (inputEdges s) := (mem_free.1 hfree).2.2
    have hI := (rc1_cI_bounds H).1
    obtain ⟨e, he, hve⟩ := mem_endpoints'.1 hv
    simp only [cF, Finset.mem_union] at he
    rcases he with ((((h | h) | h) | h) | h)
    · exact absurd (mem_endpoints'.2 ⟨e, h, hve⟩) hvi
    · rw [mem_optEdges'] at h
      obtain ⟨x, hx, rfl⟩ := edgeOf_some h
      rcases rc1_ord_cases_mem hve with rfl | rfl
      · rw [hx.1] at hB; cases hB
      · have hQy := rc1_bown H hB hvi hbj.le
        have hxi : x ∉ endpoints (inputEdges s) := by
          intro hxi
          exact hvi (ord_mem_endpoints (inp_ord H hxi)).2
        have hQx : Q F M x = F.a (M x) := by rw [Q_eq', hx.1]; simp
        have hax : s.i < F.a x := rc1_a_gt H hx.1 hxi (by have := hx.2.2; omega)
        have hbx : s.j ≤ F.b x := rc1_b_ge H hx.1 hax (by have := hx.2.2; omega)
        rw [Q_eq', hB, hM x] at hQy ⊢
        simp only [Bool.false_eq_true, if_false] at hQy ⊢
        omega
    · rw [mem_optEdges'] at h
      obtain ⟨x, hx, rfl⟩ := edgeOf_some h
      rcases rc1_ord_cases_mem hve with rfl | rfl
      · rw [hx.1] at hB; cases hB
      · have := hx.2.2.2.2.1; omega
    · rw [mem_optEdges'] at h
      obtain ⟨x, hx, rfl⟩ := edgeOf_some h
      rcases rc1_ord_cases_mem hve with rfl | rfl
      · rw [hx.1] at hB; cases hB
      · rw [hx.2.2.1] at hB; cases hB
    · rw [mem_optEdges'] at h
      obtain ⟨x, hx, rfl⟩ := edgeOf_some h
      rcases rc1_ord_cases_mem hve with rfl | rfl
      · rw [hx.1] at hB; cases hB
      · rw [hx.2.2.2.1] at hB; cases hB
end WSR.RC
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.RC
open TwoMasterRoommates.Capped
variable {n : ℕ} {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n}
theorem rc2_mem_opt {o : Option (ActualEdge n)} {v : Fin n} :
    v ∈ endpoints (optEdges o) ↔ ∃ e, o = some e ∧ (v = e.1 ∨ v = e.2) := by
  cases o with
  | none => simp [optEdges, endpoints]
  | some e => simp [optEdges, endpoints]
theorem rc2_ep_union {A B : Finset (ActualEdge n)} {v : Fin n} :
    v ∈ endpoints (A ∪ B) ↔ v ∈ endpoints A ∨ v ∈ endpoints B := by
  unfold endpoints; simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨e, h | h, hv⟩
    · exact Or.inl ⟨e, h, hv⟩
    · exact Or.inr ⟨e, h, hv⟩
  · rintro (⟨e, h, hv⟩ | ⟨e, h, hv⟩)
    · exact ⟨e, Or.inl h, hv⟩
    · exact ⟨e, Or.inr h, hv⟩
theorem rc2_ord_mem {x y v : Fin n} : (v = (ord x y).1 ∨ v = (ord x y).2) ↔ (v = x ∨ v = y) := by
  unfold ord; split <;> simp; tauto
theorem rc2_mem_edgeOf {p : Fin n → Prop} {v : Fin n}
    (h : v ∈ endpoints (optEdges (edgeOf M p))) : ∃ x, p x ∧ (v = x ∨ v = M x) := by
  obtain ⟨e, he, hv⟩ := rc2_mem_opt.1 h
  obtain ⟨x, hx, rfl⟩ := edgeOf_some he
  exact ⟨x, hx, rc2_ord_mem.1 hv⟩
theorem rc2_edgeOf_mem (hM : Function.Involutive M) {p : Fin n → Prop}
    (hu : ∀ x y, p x → p y → y = x ∨ y = M x) {x : Fin n} (hx : p x) :
    x ∈ endpoints (optEdges (edgeOf M p)) ∧ M x ∈ endpoints (optEdges (edgeOf M p)) := by
  classical
  have hex : ∃ x, p x := ⟨x, hx⟩
  have hdef : edgeOf M p = some (ord hex.choose (M hex.choose)) := by
    unfold edgeOf; rw [dif_pos hex]
  have hc := hex.choose_spec
  rw [hdef]
  constructor
  · apply rc2_mem_opt.2
    refine ⟨_, rfl, rc2_ord_mem.2 ?_⟩
    rcases hu _ _ hc hx with h | h
    · exact Or.inl h
    · right; rw [h]
  · apply rc2_mem_opt.2
    refine ⟨_, rfl, rc2_ord_mem.2 ?_⟩
    rcases hu _ _ hc hx with h | h
    · right; rw [h]
    · left; rw [h, hM]
theorem rc2_r (v x : Fin n) : F.r v x = if F.isA v then F.a x else F.b x := rfl
theorem rc2_nb (H : StepHyp F M s) (u v : Fin n) (huv : u ≠ v)
    (h1 : F.r u v < Q F M u) (h2 : F.r v u < Q F M v) : False :=
  H.sol.2.2 u v ⟨huv, h1, h2⟩
theorem rc2_AA (H : StepHyp F M s) (x y : Fin n) (hx : F.isA x = true) (hy : F.isA y = true)
    (hxy : x ≠ y) (h1 : F.a y < Q F M x) (h2 : F.a x < Q F M y) : False :=
  rc2_nb H x y hxy (by rw [rc2_r, hx, if_pos rfl]; exact h1) (by rw [rc2_r, hy, if_pos rfl]; exact h2)
theorem rc2_BB (H : StepHyp F M s) (x y : Fin n) (hx : F.isA x = false) (hy : F.isA y = false)
    (hxy : x ≠ y) (h1 : F.b y < Q F M x) (h2 : F.b x < Q F M y) : False :=
  rc2_nb H x y hxy (by rw [rc2_r, hx]; exact h1) (by rw [rc2_r, hy]; exact h2)
theorem rc2_uniqA (H : StepHyp F M s) (c : ℤ) :
    ∀ x y, (fun x => F.isA x = true ∧ F.a x ≤ c ∧ c < Q F M x) x →
      (fun x => F.isA x = true ∧ F.a x ≤ c ∧ c < Q F M x) y → y = x ∨ y = M x := by
  rintro x y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
  by_contra hc; push Not at hc
  exact rc2_AA H x y h1 h4 (Ne.symm hc.1) (by omega) (by omega)
theorem rc2_uniqB (H : StepHyp F M s) (c : ℤ) :
    ∀ x y, (fun x => F.isA x = false ∧ F.b x ≤ c ∧ c < Q F M x) x →
      (fun x => F.isA x = false ∧ F.b x ≤ c ∧ c < Q F M x) y → y = x ∨ y = M x := by
  rintro x y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
  by_contra hc; push Not at hc
  exact rc2_BB H x y h1 h4 (Ne.symm hc.1) (by omega) (by omega)
theorem rc2_cI_spec (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) :
    (s.j = maxRank F.b ∧ cI F M s = maxRank F.a) ∨
    (s.j ≠ maxRank F.b ∧ ∃ N : ℕ, cI F M s = s.i + 1 + N ∧ cutOK F M s N ∧
      ∀ k < N, ¬ cutOK F M s k) := by
  classical
  unfold cI
  split
  · left; exact ⟨by assumption, rfl⟩
  · right
    exact ⟨by assumption, _, rfl, Nat.find_spec (cutOK_ex F M s),
      fun k hk => Nat.find_min (cutOK_ex F M s) hk⟩
theorem rc2_cI_bounds (H : StepHyp F M s) : s.i < cI F M s ∧ cI F M s ≤ maxRank F.a := by
  have hlt := H.lt
  rcases rc2_cI_spec F M s with ⟨-, hc⟩ | ⟨-, N, hc, -, hmin⟩
  · omega
  · refine ⟨by omega, ?_⟩
    by_contra hc'; push Not at hc'
    have hk : 0 < N := by omega
    have := hmin (N - 1) (by omega)
    apply this; left
    have : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    rw [this]; omega
theorem rc2_cut (H : StepHyp F M s) (y : Fin n) (hy : F.isA y = true)
    (h1 : cI F M s < F.a y) (h2 : F.b y ≤ s.j) : Q F M y ≤ cI F M s := by
  have hle := le_maxRank F.a y
  rcases rc2_cI_spec F M s with ⟨-, hc⟩ | ⟨-, N, hc, hok, -⟩
  · omega
  · by_contra hq; push Not at hq
    rcases hok with h | h
    · omega
    · exact h ⟨y, hy, by omega, h2, by omega⟩
theorem rc2_rectB (H : StepHyp F M s) (u : Fin n) (hu : F.isA u = false) (hb : s.j < F.b u)
    (ha : F.a u < cI F M s) (hq : s.j < Q F M u) : False := by
  by_cases hai : F.a u ≤ s.i
  · have := H.inv.wrongB u hu hb hai; omega
  · push Not at hai
    have hle := le_maxRank F.b u
    rcases rc2_cI_spec F M s with ⟨hj, -⟩ | ⟨-, N, hc, -, hmin⟩
    · omega
    · have hk : (F.a u - s.i - 1).toNat < N := by omega
      have hn := hmin _ hk
      have he : s.i + 1 + ((F.a u - s.i - 1).toNat : ℤ) = F.a u := by omega
      unfold cutOK at hn; rw [he] at hn
      push Not at hn
      obtain ⟨-, y, hy, h1, h2, h3⟩ := hn
      refine rc2_nb H u y (fun h => by rw [h, hy] at hu; cases hu) ?_ ?_
      · rw [rc2_r, hu]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · rw [rc2_r, hy, if_pos rfl]; exact h3
theorem rc2_tie (H : StepHyp F M s) (c t : ℤ) (v v' : Fin n)
    (h1 : F.isA v = true) (h2 : F.a v = t) (h3 : F.isA (M v) = true) (h4 : F.a (M v) = t)
    (h5 : F.b (M v) ≤ c) (h6 : c < F.b v)
    (h1' : F.isA v' = true) (h2' : F.a v' = t) (h3' : F.isA (M v') = true) (h4' : F.a (M v') = t)
    (h5' : F.b (M v') ≤ c) (h6' : c < F.b v') : v = v' := by
  classical
  have hM : Function.Involutive M := H.sol.1.1
  have hcons := H.nf true t
  set L := tierList F M true t with hL
  have hmem : ∀ w, F.isA w = true → F.a w = t → F.isA (M w) = true → F.a (M w) = t → w ∈ L := by
    intro w a1 a2 a3 a4
    rw [hL]; unfold tierList
    simp [List.mem_mergeSort, a1, a2, a3, a4]
  have hsort : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
      F.b L[i] < F.b L[j] ∨ (F.b L[i] = F.b L[j] ∧ L[i] ≤ L[j]) := by
    intro i j hi hj hij
    have hp : L.Pairwise (fun x y => decide (F.b x < F.b y ∨ (F.b x = F.b y ∧ x ≤ y)) = true) := by
      rw [hL]; unfold tierList
      simp only [if_true]
      apply List.pairwise_mergeSort
      · intro a b c hab hbc
        simp only [decide_eq_true_eq] at *
        rcases hab with h | ⟨h, h'⟩ <;> rcases hbc with g | ⟨g, g'⟩
        · left; omega
        · left; omega
        · left; omega
        · right; exact ⟨by omega, le_trans h' g'⟩
      · intro a b
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rcases lt_trichotomy (F.b a) (F.b b) with h | h | h
        · left; left; exact h
        · rcases le_total a b with g | g
          · left; right; exact ⟨h, g⟩
          · right; right; exact ⟨h.symm, g⟩
        · right; left; exact h
    have := List.pairwise_iff_getElem.1 hp i j hi hj hij
    simpa using this
  have hpos : ∀ w, F.isA w = true → F.a w = t → F.isA (M w) = true → F.a (M w) = t →
      F.b (M w) < F.b w → ∃ k, ∃ h : 2 * k + 1 < L.length, L[2 * k + 1] = w ∧ L[2 * k] = M w := by
    intro w a1 a2 a3 a4 a5
    obtain ⟨p, hp, hpw⟩ := List.mem_iff_getElem.1 (hmem w a1 a2 a3 a4)
    obtain ⟨hev, hk⟩ := hcons
    obtain ⟨m, hm⟩ := hev
    rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
    · exfalso
      obtain ⟨u, x, hu, hx, hux⟩ := hk k (by omega)
      rw [List.getElem?_eq_some_iff] at hu hx
      obtain ⟨hu1, hu2⟩ := hu; obtain ⟨hx1, hx2⟩ := hx
      have hs := hsort (2 * k) (2 * k + 1) hu1 hx1 (by omega)
      rw [hu2, hx2] at hs
      have huw : u = w := by rw [← hu2, hpw]
      rw [huw] at hux hs; rw [← hux] at hs
      rcases hs with h | ⟨h, -⟩ <;> omega
    · obtain ⟨u, x, hu, hx, hux⟩ := hk k (by omega)
      rw [List.getElem?_eq_some_iff] at hu hx
      obtain ⟨hu1, hu2⟩ := hu; obtain ⟨hx1, hx2⟩ := hx
      have hxw : x = w := by rw [← hx2, hpw]
      refine ⟨k, hx1, by rw [hx2, hxw], ?_⟩
      rw [hu2, ← hxw, ← hux, hM]
  obtain ⟨k, hk, e1, e2⟩ := hpos v h1 h2 h3 h4 (by omega)
  obtain ⟨k', hk', e1', e2'⟩ := hpos v' h1' h2' h3' h4' (by omega)
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exfalso
    have := hsort (2 * k + 1) (2 * k') hk (by omega) (by omega)
    rw [e1, e2'] at this
    rcases this with h | ⟨h, -⟩ <;> omega
  · subst heq; rw [← e1, ← e1']
  · exfalso
    have := hsort (2 * k' + 1) (2 * k) hk' (by omega) (by omega)
    rw [e1', e2] at this
    rcases this with h | ⟨h, -⟩ <;> omega
theorem rc2_QA {x : Fin n} (hx : F.isA x = true) : Q F M x = F.a (M x) := by
  rw [Q_eq, hx, if_pos rfl]
theorem rc2_QB {x : Fin n} (hx : F.isA x = false) : Q F M x = F.b (M x) := by
  rw [Q_eq, hx]; rfl
theorem rc2_V {v : Fin n} (hv : v ∈ endpoints (cF F M s)) :
    v ∈ endpoints (optEdges s.ea) ∨ v ∈ endpoints (optEdges s.eb) ∨ v ∈ endpoints (optEdges s.z) ∨
    v ∈ endpoints (optEdges (cteb F M s)) ∨ v ∈ endpoints (optEdges (ctz F M s)) ∨
    v ∈ endpoints (optEdges (chl F M s)) ∨ v ∈ endpoints (optEdges (cht F M s)) := by
  unfold cF inputEdges at hv
  simp only [rc2_ep_union] at hv
  tauto
theorem rc2_inV {v : Fin n}
    (hv : v ∈ endpoints (optEdges s.ea) ∨ v ∈ endpoints (optEdges s.eb) ∨
      v ∈ endpoints (optEdges s.z) ∨
      v ∈ endpoints (optEdges (cteb F M s)) ∨ v ∈ endpoints (optEdges (ctz F M s)) ∨
      v ∈ endpoints (optEdges (chl F M s)) ∨ v ∈ endpoints (optEdges (cht F M s))) :
    v ∈ endpoints (cF F M s) := by
  unfold cF inputEdges
  simp only [rc2_ep_union]
  tauto
theorem rc2_cout {v : Fin n} :
    v ∈ endpoints (cout F M s) ↔ v ∈ endpoints (optEdges (cteb F M s)) ∨
      v ∈ endpoints (optEdges s.eb) ∨ v ∈ endpoints (optEdges (ctz F M s)) := by
  unfold cout; simp only [rc2_ep_union]; tauto
theorem rc2_ea (H : StepHyp F M s) {v : Fin n} (h : v ∈ endpoints (optEdges s.ea)) :
    ∃ x, (v = x ∨ v = M x) ∧ F.isA x = true ∧ F.a x ≤ s.i ∧ s.i < Q F M x := by
  rw [H.inv.ea] at h; unfold ownA at h
  obtain ⟨x, hx, hv⟩ := rc2_mem_edgeOf h
  exact ⟨x, hv, hx⟩
theorem rc2_eb (H : StepHyp F M s) {v : Fin n} (h : v ∈ endpoints (optEdges s.eb)) :
    ∃ x, (v = x ∨ v = M x) ∧ F.isA x = false ∧ F.b x ≤ s.j ∧ s.j < Q F M x := by
  rw [H.inv.eb] at h; unfold ownB at h
  obtain ⟨x, hx, hv⟩ := rc2_mem_edgeOf h
  exact ⟨x, hv, hx⟩
theorem rc2_z (H : StepHyp F M s) {v : Fin n} (h : v ∈ endpoints (optEdges s.z)) :
    ∃ x, (v = x ∨ v = M x) ∧ F.isA x = false ∧ F.b x < s.j ∧ F.isA (M x) = true ∧
      F.b (M x) = s.j ∧ s.i < F.a (M x) := by
  obtain ⟨e, he, hv⟩ := rc2_mem_opt.1 h
  obtain ⟨x, h1, h2, h3, h4, h5, rfl⟩ := H.inv.z1 e he
  exact ⟨x, rc2_ord_mem.1 hv, h1, h2, h3, h4, h5⟩
theorem rc2_teb {v : Fin n} (h : v ∈ endpoints (optEdges (cteb F M s))) :
    ∃ x, (v = x ∨ v = M x) ∧ F.isA x = true ∧ F.a x ≤ cI F M s ∧ cI F M s < Q F M x := by
  unfold cteb ownA at h
  obtain ⟨x, hx, hv⟩ := rc2_mem_edgeOf h
  exact ⟨x, hv, hx⟩
theorem rc2_tz {v : Fin n} (h : v ∈ endpoints (optEdges (ctz F M s))) :
    ∃ x, (v = x ∨ v = M x) ∧ F.isA x = true ∧ F.a x < cI F M s ∧ F.isA (M x) = false ∧
      F.a (M x) = cI F M s ∧ s.j < F.b (M x) := by
  unfold ctz at h
  obtain ⟨x, hx, hv⟩ := rc2_mem_edgeOf h
  exact ⟨x, hv, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩
theorem rc2_hl {v : Fin n} (h : v ∈ endpoints (optEdges (chl F M s))) :
    ∃ x, (v = x ∨ v = M x) ∧ F.isA x = true ∧ F.a x < cI F M s ∧ F.isA (M x) = true ∧
      F.a (M x) = cI F M s := by
  unfold chl at h
  obtain ⟨x, hx, hv⟩ := rc2_mem_edgeOf h
  exact ⟨x, hv, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
theorem rc2_ht {v : Fin n} (h : v ∈ endpoints (optEdges (cht F M s))) :
    ∃ x, (v = x ∨ v = M x) ∧ F.isA x = true ∧ F.a x = cI F M s ∧ F.b x = s.j ∧
      F.isA (M x) = true ∧ F.a (M x) = cI F M s := by
  unfold cht at h
  obtain ⟨x, hx, hv⟩ := rc2_mem_edgeOf h
  exact ⟨x, hv, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩
theorem rc2_mem_ea (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = true ∧ F.a x ≤ s.i ∧ s.i < Q F M x) :
    x ∈ endpoints (optEdges s.ea) ∧ M x ∈ endpoints (optEdges s.ea) := by
  rw [H.inv.ea]; unfold ownA
  exact rc2_edgeOf_mem H.sol.1.1 (rc2_uniqA H s.i) hx
theorem rc2_mem_eb (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = false ∧ F.b x ≤ s.j ∧ s.j < Q F M x) :
    x ∈ endpoints (optEdges s.eb) ∧ M x ∈ endpoints (optEdges s.eb) := by
  rw [H.inv.eb]; unfold ownB
  exact rc2_edgeOf_mem H.sol.1.1 (rc2_uniqB H s.j) hx
theorem rc2_mem_teb (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = true ∧ F.a x ≤ cI F M s ∧ cI F M s < Q F M x) :
    x ∈ endpoints (optEdges (cteb F M s)) ∧ M x ∈ endpoints (optEdges (cteb F M s)) := by
  unfold cteb ownA
  exact rc2_edgeOf_mem H.sol.1.1 (rc2_uniqA H _) hx
theorem rc2_mem_tz (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = true ∧ F.a x < cI F M s ∧ F.isA (M x) = false ∧ F.a (M x) = cI F M s ∧
      s.j < F.b (M x) ∧ (s.j < F.b x ∨ x ∈ endpoints (inputEdges s))) :
    M x ∈ endpoints (optEdges (ctz F M s)) := by
  unfold ctz
  refine (rc2_edgeOf_mem H.sol.1.1 ?_ hx).2
  rintro x y ⟨a1, a2, -, a4, -⟩ ⟨b1, b2, -, b4, -⟩
  by_contra hc; push Not at hc
  exact rc2_AA H x y a1 b1 (Ne.symm hc.1) (by rw [rc2_QA a1]; omega) (by rw [rc2_QA b1]; omega)
theorem rc2_mem_hl (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = true ∧ F.a x < cI F M s ∧ F.isA (M x) = true ∧ F.a (M x) = cI F M s ∧
      s.j < F.b (M x) ∧ x ∈ freeRegion F s ∧ M x ∈ freeRegion F s) :
    M x ∈ endpoints (optEdges (chl F M s)) := by
  unfold chl
  refine (rc2_edgeOf_mem H.sol.1.1 ?_ hx).2
  rintro x y ⟨a1, a2, -, a4, -⟩ ⟨b1, b2, -, b4, -⟩
  by_contra hc; push Not at hc
  exact rc2_AA H x y a1 b1 (Ne.symm hc.1) (by rw [rc2_QA a1]; omega) (by rw [rc2_QA b1]; omega)
theorem rc2_mem_ht (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = true ∧ F.a x = cI F M s ∧ F.b x = s.j ∧ F.isA (M x) = true ∧
      F.a (M x) = cI F M s ∧ s.j < F.b (M x) ∧ x ∈ freeRegion F s ∧ M x ∈ freeRegion F s) :
    M x ∈ endpoints (optEdges (cht F M s)) := by
  have hM : Function.Involutive M := H.sol.1.1
  unfold cht
  refine (rc2_edgeOf_mem hM ?_ hx).2
  rintro x y ⟨a1, a2, a3, a4, a5, a6, -⟩ ⟨b1, b2, b3, b4, b5, b6, -⟩
  left
  have := rc2_tie H s.j (cI F M s) (M y) (M x) b4 b5 (by rw [hM]; exact b1) (by rw [hM]; exact b2)
    (by rw [hM]; omega) b6 a4 a5 (by rw [hM]; exact a1) (by rw [hM]; exact a2)
    (by rw [hM]; omega) a6
  exact hM.injective this
theorem rc2_free (H : StepHyp F M s) {x : Fin n} (h1 : F.isA x = true) (h2 : F.isA (M x) = true)
    (h3 : s.i < F.a x) (h4 : s.i < F.a (M x)) (h5 : s.j ≤ F.b x) : x ∈ freeRegion F s := by
  have hM : Function.Involutive M := H.sol.1.1
  simp only [freeRegion, Finset.mem_sdiff, Finset.mem_union, boundary, rectangle,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le h5 with h | h
    · exact Or.inl ⟨h.symm, h3⟩
    · exact Or.inr ⟨h3, h⟩
  · rintro (h | h)
    · rw [H.inv.h] at h
      simp only [hset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [h1] at h; exact absurd h.1.1 (by simp)
    · unfold inputEdges at h
      simp only [rc2_ep_union] at h
      rcases h with (h | h) | h
      · obtain ⟨y, rfl | rfl, y1, y2, -⟩ := rc2_ea H h
        · omega
        · rw [hM] at h4; omega
      · obtain ⟨y, rfl | rfl, y1, -⟩ := rc2_eb H h
        · rw [h1] at y1; cases y1
        · rw [hM, y1] at h2; cases h2
      · obtain ⟨y, rfl | rfl, y1, -⟩ := rc2_z H h
        · rw [h1] at y1; cases y1
        · rw [hM, y1] at h2; cases h2
theorem rc2_c13 (H : StepHyp F M s) (v : Fin n) (hV : v ∈ endpoints (cF F M s))
    (hB : F.isA v = false) (hb : s.j < F.b v) (ha : F.a v ≤ cI F M s) (hq : s.j < Q F M v) :
    F.a v = cI F M s ∧ v ∈ endpoints (optEdges (ctz F M s)) := by
  have hM : Function.Involutive M := H.sol.1.1
  obtain ⟨hlt, hle⟩ := rc2_cI_bounds H
  have haI : F.a v = cI F M s := by
    by_contra hne; exact rc2_rectB H v hB hb (lt_of_le_of_ne ha hne) hq
  refine ⟨haI, ?_⟩
  have hu : F.isA (M v) = true ∧ F.a (M v) < cI F M s := by
    rcases rc2_V hV with h | h | h | h | h | h | h
    · obtain ⟨x, rfl | rfl, hx1, hx2, -⟩ := rc2_ea H h
      · rw [hx1] at hB; cases hB
      · rw [hM]; exact ⟨hx1, by omega⟩
    · obtain ⟨x, rfl | rfl, -, hx2, -⟩ := rc2_eb H h
      · omega
      · rw [rc2_QB hB, hM] at hq; omega
    · obtain ⟨x, rfl | rfl, -, hx2, hx3, -⟩ := rc2_z H h
      · omega
      · rw [hx3] at hB; cases hB
    · obtain ⟨x, rfl | rfl, hx1, -, hx3⟩ := rc2_teb h
      · rw [hx1] at hB; cases hB
      · rw [rc2_QA hx1] at hx3; omega
    · obtain ⟨x, rfl | rfl, hx1, hx2, -⟩ := rc2_tz h
      · rw [hx1] at hB; cases hB
      · rw [hM]; exact ⟨hx1, hx2⟩
    · obtain ⟨x, rfl | rfl, hx1, -, hx3, -⟩ := rc2_hl h
      · rw [hx1] at hB; cases hB
      · rw [hx3] at hB; cases hB
    · obtain ⟨x, rfl | rfl, hx1, -, -, hx4, -⟩ := rc2_ht h
      · rw [hx1] at hB; cases hB
      · rw [hx4] at hB; cases hB
  have := rc2_mem_tz H (x := M v) ⟨hu.1, hu.2, by rw [hM]; exact hB, by rw [hM]; exact haI,
    by rw [hM]; exact hb, Or.inl (by rw [rc2_QB hB] at hq; exact hq)⟩
  rw [hM] at this; exact this
theorem rc2_c14 (H : StepHyp F M s) (v : Fin n) (hV : v ∈ endpoints (cF F M s))
    (ha : cI F M s < F.a v) (hb : s.j < F.b v) :
    v ∈ endpoints (optEdges (cteb F M s) ∪ optEdges s.eb) := by
  have hM : Function.Involutive M := H.sol.1.1
  obtain ⟨hlt, hle⟩ := rc2_cI_bounds H
  rw [rc2_ep_union]
  rcases rc2_V hV with h | h | h | h | h | h | h
  · obtain ⟨x, rfl | rfl, hx1, hx2, -⟩ := rc2_ea H h
    · omega
    · exact Or.inl (rc2_mem_teb H ⟨hx1, by omega, by rw [rc2_QA hx1]; exact ha⟩).2
  · exact Or.inr h
  · obtain ⟨x, rfl | rfl, -, hx2, -, hx4, -⟩ := rc2_z H h
    · omega
    · omega
  · exact Or.inl h
  · obtain ⟨x, rfl | rfl, -, hx2, -, hx4, -⟩ := rc2_tz h
    · omega
    · omega
  · obtain ⟨x, rfl | rfl, -, hx2, -, hx4⟩ := rc2_hl h
    · omega
    · omega
  · obtain ⟨x, rfl | rfl, -, hx2, -, -, hx4⟩ := rc2_ht h
    · omega
    · omega
theorem rc2_c15 (H : StepHyp F M s) (v : Fin n) (hV : v ∈ endpoints (cF F M s))
    (hB : F.isA v = false) (ha : F.a v = cI F M s) (hb : s.j < F.b v) :
    v ∈ endpoints (cout F M s) := by
  have hM : Function.Involutive M := H.sol.1.1
  obtain ⟨hlt, hle⟩ := rc2_cI_bounds H
  rw [rc2_cout]
  rcases rc2_V hV with h | h | h | h | h | h | h
  · obtain ⟨x, rfl | rfl, hx1, hx2, hx3⟩ := rc2_ea H h
    · rw [hx1] at hB; cases hB
    · right; right
      refine rc2_mem_tz H ⟨hx1, by omega, hB, ha, hb, Or.inr ?_⟩
      unfold inputEdges; simp only [rc2_ep_union]
      exact Or.inl (Or.inl (rc2_mem_ea H ⟨hx1, hx2, hx3⟩).1)
  · exact Or.inr (Or.inl h)
  · obtain ⟨x, rfl | rfl, -, hx2, hx3, -⟩ := rc2_z H h
    · omega
    · rw [hx3] at hB; cases hB
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · obtain ⟨x, rfl | rfl, hx1, -, hx3, -⟩ := rc2_hl h
    · rw [hx1] at hB; cases hB
    · rw [hx3] at hB; cases hB
  · obtain ⟨x, rfl | rfl, hx1, -, -, hx4, -⟩ := rc2_ht h
    · rw [hx1] at hB; cases hB
    · rw [hx4] at hB; cases hB
theorem step_class' (H : StepHyp F M s)
    (hQ : ∀ v ∈ endpoints (cF F M s), actualQ F (cF F M s) v = Q F M v) :
    (∀ v ∈ endpoints (cF F M s), F.isA v = true → F.a v ≤ cI F M s →
      cI F M s < actualQ F (cF F M s) v → v ∈ endpoints (optEdges (cteb F M s))) ∧
    (∀ v ∈ endpoints (cF F M s), F.isA v = false → F.b v ≤ s.j →
      s.j < actualQ F (cF F M s) v → v ∈ endpoints (optEdges s.eb)) ∧
    (∀ v ∈ endpoints (cF F M s), F.isA v = true → cI F M s < F.a v → F.b v ≤ s.j →
      actualQ F (cF F M s) v ≤ cI F M s) ∧
    (∀ v ∈ endpoints (cF F M s), F.isA v = false → s.j < F.b v → F.a v ≤ cI F M s →
      s.j < actualQ F (cF F M s) v →
      F.a v = cI F M s ∧ v ∈ endpoints (optEdges (ctz F M s))) ∧
    (∀ v ∈ endpoints (cF F M s), cI F M s < F.a v → s.j < F.b v →
      v ∈ endpoints (optEdges (cteb F M s) ∪ optEdges s.eb)) ∧
    (∀ v ∈ endpoints (cF F M s), F.isA v = false → F.a v = cI F M s → s.j < F.b v →
      v ∈ endpoints (cout F M s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv h1 h2 h3; rw [hQ v hv] at h3
    exact (rc2_mem_teb H ⟨h1, h2, h3⟩).1
  · intro v hv h1 h2 h3; rw [hQ v hv] at h3
    exact (rc2_mem_eb H ⟨h1, h2, h3⟩).1
  · intro v hv h1 h2 h3; rw [hQ v hv]; exact rc2_cut H v h1 h2 h3
  · intro v hv h1 h2 h3 h4; rw [hQ v hv] at h4; exact rc2_c13 H v hv h1 h2 h3 h4
  · intro v hv h1 h2; exact rc2_c14 H v hv h1 h2
  · intro v hv h1 h2 h3; exact rc2_c15 H v hv h1 h2 h3
theorem rc2_c18 (H : StepHyp F M s) (v : Fin n) (hV : v ∈ endpoints (cF F M s))
    (hn : v ∉ endpoints (cout F M s)) :
    Q F M v ≤ if F.isA v then cI F M s else s.j := by
  have hM : Function.Involutive M := H.sol.1.1
  obtain ⟨hlt, hle⟩ := rc2_cI_bounds H
  rw [rc2_cout] at hn
  rcases rc2_V hV with h | h | h | h | h | h | h
  · obtain ⟨x, rfl | rfl, hx1, hx2, hx3⟩ := rc2_ea H h
    · rw [hx1, if_pos rfl]
      by_contra hc; push Not at hc
      exact hn (Or.inl (rc2_mem_teb H ⟨hx1, by omega, hc⟩).1)
    · by_cases hy : F.isA (M x) = true
      · rw [hy, if_pos rfl, rc2_QA hy, hM]; omega
      · have hy' : F.isA (M x) = false := by simpa using hy
        rw [hy', rc2_QB hy', hM]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_contra hc; push Not at hc
        rw [rc2_QA hx1] at hx3
        by_cases hby : F.b (M x) ≤ s.j
        · exact hn (Or.inr (Or.inl (rc2_mem_eb H ⟨hy', hby, by rw [rc2_QB hy', hM]; exact hc⟩).1))
        · push Not at hby
          rcases lt_trichotomy (F.a (M x)) (cI F M s) with g | g | g
          · exact rc2_rectB H (M x) hy' hby g (by rw [rc2_QB hy', hM]; exact hc)
          · exact hn (Or.inr (Or.inr (rc2_mem_tz H ⟨hx1, by omega, hy', g, hby, Or.inl hc⟩)))
          · exact hn (Or.inl (rc2_mem_teb H ⟨hx1, by omega, by rw [rc2_QA hx1]; exact g⟩).2)
  · exact absurd (Or.inr (Or.inl h)) hn
  · obtain ⟨x, rfl | rfl, hx1, hx2, hx3, hx4, hx5⟩ := rc2_z H h
    · rw [hx1, rc2_QB hx1, hx4]; simp
    · rw [hx3, if_pos rfl, rc2_QA hx3, hM]
      by_contra hc; push Not at hc
      by_cases hay : F.a (M x) ≤ cI F M s
      · exact hn (Or.inl (rc2_mem_teb H ⟨hx3, hay, by rw [rc2_QA hx3, hM]; exact hc⟩).1)
      · push Not at hay
        have := rc2_cut H (M x) hx3 hay (by omega)
        rw [rc2_QA hx3, hM] at this; omega
  · exact absurd (Or.inl h) hn
  · exact absurd (Or.inr (Or.inr h)) hn
  · obtain ⟨x, rfl | rfl, hx1, hx2, hx3, hx4⟩ := rc2_hl h
    · rw [hx1, if_pos rfl, rc2_QA hx1]; omega
    · rw [hx3, if_pos rfl, rc2_QA hx3, hM]; omega
  · obtain ⟨x, rfl | rfl, hx1, hx2, hx3, hx4, hx5⟩ := rc2_ht h
    · rw [hx1, if_pos rfl, rc2_QA hx1]; omega
    · rw [hx4, if_pos rfl, rc2_QA hx4, hM]; omega
theorem rc2_bge (H : StepHyp F M s) (u : Fin n) (hu : F.isA u = true) (ha : s.i < F.a u)
    (hq : s.i < Q F M u) : s.j ≤ F.b u := by
  by_contra hc; push Not at hc
  have := H.inv.wrongA u hu ha hc; omega
theorem rc2_h_to (H : StepHyp F M s) (v : Fin n) (hA : F.isA v = true) (ha : F.a v = cI F M s)
    (hb : s.j < F.b v) (hd : F.b (M v) ≤ s.j ∨ F.a (M v) < cI F M s) :
    v ∈ endpoints (cF F M s) := by
  have hM : Function.Involutive M := H.sol.1.1
  obtain ⟨hlt, hle⟩ := rc2_cI_bounds H
  apply rc2_inV
  by_cases hu : F.isA (M v) = true
  · have hQu : Q F M (M v) = cI F M s := by rw [rc2_QA hu, hM, ha]
    rcases lt_trichotomy (F.a (M v)) (cI F M s) with g | g | g
    · by_cases hs : F.a (M v) ≤ s.i
      · left
        have := (rc2_mem_ea H ⟨hu, hs, by rw [hQu]; exact hlt⟩).2
        rw [hM] at this; exact this
      · push Not at hs
        have hbu := rc2_bge H (M v) hu hs (by rw [hQu]; exact hlt)
        have := rc2_mem_hl H (x := M v) ⟨hu, g, by rw [hM]; exact hA, by rw [hM]; exact ha,
          by rw [hM]; exact hb, rc2_free H hu (by rw [hM]; exact hA) hs (by rw [hM]; omega) hbu,
          by rw [hM]; exact rc2_free H hA hu (by omega) hs (by omega)⟩
        rw [hM] at this
        right; right; right; right; right; left; exact this
    · have hbu := rc2_bge H (M v) hu (by omega) (by rw [hQu]; exact hlt)
      have hbu' : F.b (M v) = s.j := by rcases hd with h | h <;> omega
      have := rc2_mem_ht H (x := M v) ⟨hu, g, hbu', by rw [hM]; exact hA, by rw [hM]; exact ha,
        by rw [hM]; exact hb, rc2_free H hu (by rw [hM]; exact hA) (by omega) (by rw [hM]; omega)
          hbu, by rw [hM]; exact rc2_free H hA hu (by omega) (by omega) (by omega)⟩
      rw [hM] at this
      right; right; right; right; right; right; exact this
    · right; right; right; left
      exact (rc2_mem_teb H ⟨hA, by omega, by rw [rc2_QA hA]; exact g⟩).1
  · have hu' : F.isA (M v) = false := by simpa using hu
    by_cases hbu : F.b (M v) ≤ s.j
    · right; left
      have := (rc2_mem_eb H ⟨hu', hbu, by rw [rc2_QB hu', hM]; exact hb⟩).2
      rw [hM] at this; exact this
    · push Not at hbu
      have g : F.a (M v) < cI F M s := by rcases hd with h | h <;> omega
      exact (rc2_rectB H (M v) hu' hbu g (by rw [rc2_QB hu', hM]; exact hb)).elim
theorem rc2_h_from (H : StepHyp F M s) (v : Fin n) (hA : F.isA v = true)
    (ha : F.a v = cI F M s) (hb : s.j < F.b v) (hV : v ∈ endpoints (cF F M s))
    (hn : v ∉ endpoints (cout F M s)) : F.b (M v) ≤ s.j ∨ F.a (M v) < cI F M s := by
  have hM : Function.Involutive M := H.sol.1.1
  obtain ⟨hlt, hle⟩ := rc2_cI_bounds H
  rw [rc2_cout] at hn
  by_contra hc; push Not at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hae : F.a (M v) = cI F M s := by
    rcases eq_or_lt_of_le hc2 with g | g
    · exact g.symm
    · exact absurd (Or.inl (rc2_mem_teb H ⟨hA, by omega, by rw [rc2_QA hA]; exact g⟩).1) hn
  rcases rc2_V hV with h | h | h | h | h | h | h
  · obtain ⟨x, rfl | rfl, -, hx2, -⟩ := rc2_ea H h
    · omega
    · rw [hM] at hae; omega
  · exact hn (Or.inr (Or.inl h))
  · obtain ⟨x, rfl | rfl, hx1, -, -, hx4, -⟩ := rc2_z H h
    · rw [hx1] at hA; cases hA
    · omega
  · exact hn (Or.inl h)
  · exact hn (Or.inr (Or.inr h))
  · obtain ⟨x, rfl | rfl, -, hx2, -⟩ := rc2_hl h
    · omega
    · rw [hM] at hae; omega
  · obtain ⟨x, rfl | rfl, -, -, hx3, -⟩ := rc2_ht h
    · omega
    · rw [hM] at hc1; omega
theorem rc2_cnext_h :
    (cnext F M s).h = hset F.swap M s.j (cI F M s) \
      endpoints (optEdges s.eb ∪ optEdges (cteb F M s) ∪ optEdges (ctz F M s)) := rfl
theorem rc2_c16 (H : StepHyp F M s) :
    (cnext F M s).h = (terminalA F (cI F M s) s.j ∩ endpoints (cF F M s)) \
      endpoints (cout F M s) := by
  have he : endpoints (optEdges s.eb ∪ optEdges (cteb F M s) ∪ optEdges (ctz F M s)) =
      endpoints (cout F M s) := by
    unfold cout; rw [Finset.union_comm (optEdges s.eb)]
  rw [rc2_cnext_h, he]
  ext v
  simp only [hset, terminalA, Instance.swap, Finset.mem_sdiff, Finset.mem_inter,
    Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false']
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨⟨⟨h1, h2, h3⟩, rc2_h_to H v h1 h2 h3 h4⟩, h5⟩
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    exact ⟨⟨h1, h2, h3, rc2_h_from H v h1 h2 h3 h4 h5⟩, h5⟩
theorem rc2_c17 (H : StepHyp F M s) : (cnext F M s).h.card ≤ 2 := by
  classical
  have hM : Function.Involutive M := H.sol.1.1
  obtain ⟨hlt, hle⟩ := rc2_cI_bounds H
  set S1 := Finset.univ.filter fun v => F.isA v = true ∧ F.a v = cI F M s ∧
    F.isA (M v) = true ∧ F.a (M v) < cI F M s with hS1
  set S2 := Finset.univ.filter fun v => F.isA v = true ∧ F.a v = cI F M s ∧
    F.isA (M v) = true ∧ F.a (M v) = cI F M s ∧ F.b (M v) ≤ s.j ∧ s.j < F.b v with hS2
  have hsub : (cnext F M s).h ⊆ S1 ∪ S2 := by
    intro v hv
    rw [rc2_c16 H] at hv
    simp only [terminalA, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and] at hv
    obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hv
    have hd := rc2_h_from H v h1 h2 h3 h4 h5
    rw [rc2_cout] at h5
    rw [Finset.mem_union, hS1, hS2]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hu : F.isA (M v) = true
    · rcases lt_trichotomy (F.a (M v)) (cI F M s) with g | g | g
      · exact Or.inl ⟨h1, h2, hu, g⟩
      · exact Or.inr ⟨h1, h2, hu, g, by rcases hd with h | h <;> omega, h3⟩
      · exact absurd (Or.inl (rc2_mem_teb H ⟨h1, by omega, by rw [rc2_QA h1]; exact g⟩).1) h5
    · have hu' : F.isA (M v) = false := by simpa using hu
      by_cases hbu : F.b (M v) ≤ s.j
      · have := (rc2_mem_eb H ⟨hu', hbu, by rw [rc2_QB hu', hM]; exact h3⟩).2
        rw [hM] at this
        exact absurd (Or.inr (Or.inl this)) h5
      · push Not at hbu
        have g : F.a (M v) < cI F M s := by rcases hd with h | h <;> omega
        exact (rc2_rectB H (M v) hu' hbu g (by rw [rc2_QB hu', hM]; exact h3)).elim
  have hc1 : S1.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro x hx y hy
    rw [hS1] at hx hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    by_contra hxy
    have hne : M x ≠ M y := fun h => hxy (hM.injective h)
    exact rc2_AA H (M x) (M y) hx.2.2.1 hy.2.2.1 hne
      (by rw [rc2_QA hx.2.2.1, hM]; omega) (by rw [rc2_QA hy.2.2.1, hM]; omega)
  have hc2 : S2.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro x hx y hy
    rw [hS2] at hx hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact rc2_tie H s.j (cI F M s) x y hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
      hx.2.2.2.2.2 hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2
  calc (cnext F M s).h.card ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le _ _
    _ ≤ 2 := by omega
theorem step_hand' (H : StepHyp F M s)
    (hQ : ∀ v ∈ endpoints (cF F M s), actualQ F (cF F M s) v = Q F M v) :
    (cnext F M s).h = (terminalA F (cI F M s) s.j ∩ endpoints (cF F M s)) \
      endpoints (cout F M s) ∧
    (cnext F M s).h.card ≤ 2 ∧
    (∀ v ∈ endpoints (cF F M s) \ endpoints (cout F M s),
      inactive F (cF F M s) (cI F M s) s.j v) := by
  refine ⟨rc2_c16 H, rc2_c17 H, ?_⟩
  intro v hv
  rw [Finset.mem_sdiff] at hv
  unfold inactive
  rw [hQ v hv.1]
  exact rc2_c18 H v hv.1 hv.2
end WSR.RC
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.RC
open TwoMasterRoommates.Capped
variable {n : ℕ} {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n}
theorem rc3_mem_optEdges {o : Option (ActualEdge n)} {e : ActualEdge n} :
    e ∈ optEdges o ↔ o = some e := by
  unfold optEdges; cases o <;> simp [eq_comm]
theorem rc3_mem_endpoints {S : Finset (ActualEdge n)} {v : Fin n} :
    v ∈ endpoints S ↔ ∃ e ∈ S, v = e.1 ∨ v = e.2 := by
  unfold endpoints
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
theorem rc3_ep_mono {S T : Finset (ActualEdge n)} (h : S ⊆ T) {v : Fin n}
    (hv : v ∈ endpoints S) : v ∈ endpoints T := by
  rw [rc3_mem_endpoints] at hv ⊢
  obtain ⟨e, he, h2⟩ := hv
  exact ⟨e, h he, h2⟩
theorem rc3_ord_mem (x y : Fin n) :
    x ∈ endpoints (optEdges (some (ord x y))) ∧ y ∈ endpoints (optEdges (some (ord x y))) := by
  constructor <;> rw [rc3_mem_endpoints] <;> refine ⟨ord x y, rc3_mem_optEdges.2 rfl, ?_⟩ <;>
    unfold ord <;> split <;> simp
theorem rc3_edgeOf_mem {p : Fin n → Prop} {x : Fin n} (hM : Function.Involutive M) (hp : p x)
    (hu : ∀ x', p x' → x' = x ∨ x' = M x) :
    x ∈ endpoints (optEdges (edgeOf M p)) ∧ M x ∈ endpoints (optEdges (edgeOf M p)) := by
  have hex : ∃ x, p x := ⟨x, hp⟩
  cases he : edgeOf M p with
  | none => unfold edgeOf at he; rw [dif_pos hex] at he; cases he
  | some e =>
    obtain ⟨x', hx', rfl⟩ := edgeOf_some he
    obtain ⟨h1, h2⟩ := rc3_ord_mem x' (M x')
    rcases hu x' hx' with rfl | rfl
    · exact ⟨h1, h2⟩
    · rw [hM x] at h1 h2 ⊢; exact ⟨h2, h1⟩
theorem rc3_noblock (hsol : IsSolution F M) {u v : Fin n} (huv : u ≠ v)
    (h1 : F.r u v < Q F M u) (h2 : F.r v u < Q F M v) : False :=
  hsol.2.2 u v ⟨huv, h1, h2⟩
theorem rc3_rA {x : Fin n} (hx : F.isA x = true) (y : Fin n) : F.r x y = F.a y := by
  unfold Instance.r; rw [if_pos hx]
theorem rc3_rB {x : Fin n} (hx : F.isA x = false) (y : Fin n) : F.r x y = F.b y := by
  unfold Instance.r; rw [if_neg (by simp [hx])]
theorem rc3_QA {x : Fin n} (hx : F.isA x = true) : Q F M x = F.a (M x) := rc3_rA hx _
theorem rc3_QB {x : Fin n} (hx : F.isA x = false) : Q F M x = F.b (M x) := rc3_rB hx _
theorem rc3_ownA_mem (hsol : IsSolution F M) (c : ℤ) {x : Fin n} (hA : F.isA x = true)
    (h1 : F.a x ≤ c) (h2 : c < Q F M x) :
    x ∈ endpoints (optEdges (ownA F M c)) ∧ M x ∈ endpoints (optEdges (ownA F M c)) := by
  unfold ownA
  refine rc3_edgeOf_mem hsol.1.1 ⟨hA, h1, h2⟩ ?_
  rintro x' ⟨hA', h1', h2'⟩
  by_contra hne
  push Not at hne
  exact rc3_noblock hsol (Ne.symm hne.1) (by rw [rc3_rA hA]; omega) (by rw [rc3_rA hA']; omega)
theorem rc3_ownB_mem (hsol : IsSolution F M) (c : ℤ) {x : Fin n} (hB : F.isA x = false)
    (h1 : F.b x ≤ c) (h2 : c < Q F M x) :
    x ∈ endpoints (optEdges (ownB F M c)) ∧ M x ∈ endpoints (optEdges (ownB F M c)) := by
  unfold ownB
  refine rc3_edgeOf_mem hsol.1.1 ⟨hB, h1, h2⟩ ?_
  rintro x' ⟨hB', h1', h2'⟩
  by_contra hne
  push Not at hne
  exact rc3_noblock hsol (Ne.symm hne.1) (by rw [rc3_rB hB]; omega) (by rw [rc3_rB hB']; omega)
theorem rc3_chl_mem (hsol : IsSolution F M) {x : Fin n} (hA : F.isA x = true)
    (h1 : F.a x < cI F M s) (h2 : F.isA (M x) = true) (h3 : F.a (M x) = cI F M s)
    (h4 : s.j < F.b (M x)) (h5 : x ∈ freeRegion F s) (h6 : M x ∈ freeRegion F s) :
    M x ∈ endpoints (optEdges (chl F M s)) := by
  unfold chl
  refine (rc3_edgeOf_mem hsol.1.1 ⟨hA, h1, h2, h3, h4, h5, h6⟩ ?_).2
  rintro x' ⟨hA', h1', -, h3', -⟩
  by_contra hne
  push Not at hne
  exact rc3_noblock hsol (Ne.symm hne.1) (by rw [rc3_rA hA, rc3_QA hA]; omega)
    (by rw [rc3_rA hA', rc3_QA hA']; omega)
theorem rc3_ctz_mem (hsol : IsSolution F M) {x : Fin n} (hA : F.isA x = true)
    (h1 : F.a x < cI F M s) (h2 : F.isA (M x) = false) (h3 : F.a (M x) = cI F M s)
    (h4 : s.j < F.b (M x)) (h5 : s.j < F.b x ∨ x ∈ endpoints (inputEdges s)) :
    x ∈ endpoints (optEdges (ctz F M s)) := by
  unfold ctz
  refine (rc3_edgeOf_mem hsol.1.1 ⟨hA, h1, h2, h3, h4, h5⟩ ?_).1
  rintro x' ⟨hA', h1', -, h3', -⟩
  by_contra hne
  push Not at hne
  exact rc3_noblock hsol (Ne.symm hne.1) (by rw [rc3_rA hA, rc3_QA hA]; omega)
    (by rw [rc3_rA hA', rc3_QA hA']; omega)
theorem rc3_in_ea {v : Fin n} (h : v ∈ endpoints (optEdges s.ea)) :
    v ∈ endpoints (cF F M s) :=
  rc3_ep_mono (by intro e he; unfold cF inputEdges; simp only [Finset.mem_union]; tauto) h
theorem rc3_in_eb {v : Fin n} (h : v ∈ endpoints (optEdges s.eb)) :
    v ∈ endpoints (cF F M s) :=
  rc3_ep_mono (by intro e he; unfold cF inputEdges; simp only [Finset.mem_union]; tauto) h
theorem rc3_in_input {v : Fin n} (h : v ∈ endpoints (inputEdges s)) :
    v ∈ endpoints (cF F M s) :=
  rc3_ep_mono (by intro e he; unfold cF; simp only [Finset.mem_union]; tauto) h
theorem rc3_in_ctz {v : Fin n} (h : v ∈ endpoints (optEdges (ctz F M s))) :
    v ∈ endpoints (cF F M s) :=
  rc3_ep_mono (by intro e he; unfold cF; simp only [Finset.mem_union]; tauto) h
theorem rc3_in_chl {v : Fin n} (h : v ∈ endpoints (optEdges (chl F M s))) :
    v ∈ endpoints (cF F M s) :=
  rc3_ep_mono (by intro e he; unfold cF; simp only [Finset.mem_union]; tauto) h
theorem rc3_input_medge (H : StepHyp F M s) {e : ActualEdge n} (he : e ∈ inputEdges s) :
    M e.1 = e.2 ∧ M e.2 = e.1 := by
  have hM : Function.Involutive M := H.sol.1.1
  have hv := H.inv
  have key : ∀ x : Fin n, M (ord x (M x)).1 = (ord x (M x)).2 ∧ M (ord x (M x)).2 = (ord x (M x)).1 := by
    intro x; unfold ord; split
    · exact ⟨rfl, hM x⟩
    · exact ⟨hM x, rfl⟩
  unfold inputEdges at he
  simp only [Finset.mem_union] at he
  rcases he with (h | h) | h
  · rw [hv.ea, rc3_mem_optEdges] at h; obtain ⟨x, -, rfl⟩ := edgeOf_some h; exact key x
  · rw [hv.eb, rc3_mem_optEdges] at h; obtain ⟨x, -, rfl⟩ := edgeOf_some h; exact key x
  · obtain ⟨x, -, -, -, -, -, rfl⟩ := hv.z1 e (rc3_mem_optEdges.1 h); exact key x
theorem rc3_input_mate (H : StepHyp F M s) {v : Fin n} (hv : v ∈ endpoints (inputEdges s)) :
    M v ∈ endpoints (inputEdges s) := by
  rw [rc3_mem_endpoints] at hv ⊢
  obtain ⟨e, he, h⟩ := hv
  obtain ⟨h1, h2⟩ := rc3_input_medge H he
  refine ⟨e, he, ?_⟩
  rcases h with rfl | rfl
  · right; exact h1
  · left; exact h2
theorem rc3_h_B {v : Fin n} (H : StepHyp F M s) (hv : v ∈ s.h) : F.isA v = false := by
  have := H.inv.h
  rw [this] at hv
  simp only [hset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact hv.1.1
theorem rc3_cI_bounds (H : StepHyp F M s) : s.i < cI F M s ∧ cI F M s ≤ maxRank F.a := by
  classical
  have hlt := H.lt
  unfold cI
  split
  · exact ⟨hlt, le_rfl⟩
  · refine ⟨by omega, ?_⟩
    by_contra hc
    push Not at hc
    have hk : 0 < Nat.find (cutOK_ex F M s) := by omega
    have := Nat.find_min (cutOK_ex F M s) (m := Nat.find (cutOK_ex F M s) - 1) (by omega)
    apply this
    left
    have : ((Nat.find (cutOK_ex F M s) - 1 : ℕ) : ℤ) = (Nat.find (cutOK_ex F M s) : ℤ) - 1 := by
      omega
    rw [this]; omega
theorem rc3_cI_min (hj : s.j ≠ maxRank F.b) {c : ℤ} (h1 : s.i < c) (h2 : c < cI F M s) :
    ∃ x, F.isA x = true ∧ c < F.a x ∧ F.b x ≤ s.j ∧ c < Q F M x := by
  classical
  by_contra hne
  have hk : cutOK F M s (c - s.i - 1).toNat := by
    right
    have : s.i + 1 + (((c - s.i - 1).toNat : ℕ) : ℤ) = c := by omega
    rw [this]; exact hne
  have hm := Nat.find_min' (cutOK_ex F M s) hk
  have hc : cI F M s = s.i + 1 + (Nat.find (cutOK_ex F M s) : ℤ) := by
    unfold cI; rw [if_neg hj]
  omega
theorem rc3_QJD (H : StepHyp F M s) {y : Fin n}
    (hy : y ∈ batchJ F s (cF F M s) ∪ batchD F s (cI F M s) (cF F M s)) : s.j ≤ Q F M y := by
  classical
  have hsol := H.sol
  have hv := H.inv
  simp only [batchJ, batchD, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and] at hy
  rcases hy with ⟨⟨hB, hb, ha⟩, hnot⟩ | ⟨⟨hB, ha, -, hb⟩, hnot⟩
  · 
    rw [rc3_QB hB]
    by_contra hlt
    push Not at hlt
    apply hnot
    left
    have hin : y ∉ endpoints (inputEdges s) := fun h => hnot (Or.inr (rc3_in_input h))
    rw [hv.h]
    simp only [hset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨hB, hb, ha, Or.inr hlt⟩, hin⟩
  · 
    rw [rc3_QB hB]
    by_contra hlt
    push Not at hlt
    apply hnot
    set w := M y with hw
    have hMw : M w = y := hsol.1.1 y
    cases hwA : F.isA w
    · 
      have hQ : s.j < Q F M w := by rw [rc3_QB hwA, hMw]; omega
      have := (rc3_ownB_mem hsol s.j hwA (by omega) hQ).2
      rw [hMw, ← hv.eb] at this
      exact rc3_in_eb this
    · by_cases haw : F.a w ≤ s.i
      · have hQ : s.i < Q F M w := by rw [rc3_QA hwA, hMw]; omega
        have := (rc3_ownA_mem hsol s.i hwA haw hQ).2
        rw [hMw, ← hv.ea] at this
        exact rc3_in_ea this
      · have := hv.wrongA w hwA (by omega) hlt
        rw [rc3_QA hwA, hMw] at this
        omega
theorem rc3_QLA (H : StepHyp F M s) {y : Fin n}
    (hy : y ∈ terminalA F (cI F M s) s.j \ endpoints (cF F M s)) : cI F M s ≤ Q F M y := by
  classical
  have hsol := H.sol
  have hv := H.inv
  have hM : Function.Involutive M := hsol.1.1
  simp only [terminalA, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨⟨hA, hay, hby⟩, hnot⟩ := hy
  obtain ⟨hlt0, hle0⟩ := rc3_cI_bounds H
  rw [rc3_QA hA]
  by_contra hlt
  push Not at hlt
  apply hnot
  set w := M y with hw
  have hMw : M w = y := hM y
  have hjne : s.j ≠ maxRank F.b := by
    intro h; have := le_maxRank F.b y; omega
  cases hwA : F.isA w
  · 
    by_cases hbw : F.b w ≤ s.j
    · have hQ : s.j < Q F M w := by rw [rc3_QB hwA, hMw]; omega
      have := (rc3_ownB_mem hsol s.j hwA hbw hQ).2
      rw [hMw, ← hv.eb] at this
      exact rc3_in_eb this
    · by_cases haw : F.a w ≤ s.i
      · have := hv.wrongB w hwA (by omega) haw
        rw [rc3_QB hwA, hMw] at this; omega
      · 
        exfalso
        obtain ⟨x, hxA, hx1, hx2, hx3⟩ := rc3_cI_min (M := M) hjne (c := cI F M s - 1)
          (by omega) (by omega)
        apply rc3_noblock hsol (u := x) (v := w) (by intro h; rw [h] at hxA; rw [hxA] at hwA; cases hwA)
        · rw [rc3_rA hxA]; omega
        · rw [rc3_rB hwA, rc3_QB hwA, hMw]; omega
  · by_cases haw : F.a w ≤ s.i
    · have hQ : s.i < Q F M w := by rw [rc3_QA hwA, hMw]; omega
      have := (rc3_ownA_mem hsol s.i hwA haw hQ).2
      rw [hMw, ← hv.ea] at this
      exact rc3_in_ea this
    · by_cases hbw : F.b w < s.j
      · have := hv.wrongA w hwA (by omega) hbw
        rw [rc3_QA hwA, hMw] at this; omega
      · 
        have hwin : w ∉ endpoints (inputEdges s) := by
          intro h; exact hnot (rc3_in_input (by have := rc3_input_mate H h; rwa [hMw] at this))
        have hwfree : w ∈ freeRegion F s := by
          simp only [freeRegion, boundary, rectangle, Finset.mem_sdiff, Finset.mem_union,
            Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · by_cases hbj : F.b w = s.j
            · left; exact ⟨hbj, by omega⟩
            · right; exact ⟨by omega, by omega⟩
          · rintro (h | h)
            · rw [rc3_h_B H h] at hwA; cases hwA
            · exact hwin h
        have hyfree : y ∈ freeRegion F s := by
          simp only [freeRegion, boundary, rectangle, Finset.mem_sdiff, Finset.mem_union,
            Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Or.inr ⟨by omega, hby⟩, ?_⟩
          rintro (h | h)
          · rw [rc3_h_B H h] at hA; cases hA
          · exact hnot (rc3_in_input h)
        have := rc3_chl_mem (s := s) hsol hwA (by omega) (by rw [hMw]; exact hA) (by rw [hMw]; exact hay)
          (by rw [hMw]; exact hby) hwfree (by rw [hMw]; exact hyfree)
        rw [hMw] at this
        exact rc3_in_chl this
theorem rc3_ord_cases {x y v : Fin n} (h : v = (ord x y).1 ∨ v = (ord x y).2) : v = x ∨ v = y := by
  unfold ord at h; split at h <;> rcases h with h | h <;> simp_all
theorem rc3_ep_edgeOf {p : Fin n → Prop} {v : Fin n} (h : v ∈ endpoints (optEdges (edgeOf M p))) :
    ∃ x', p x' ∧ (v = x' ∨ v = M x') := by
  rw [rc3_mem_endpoints] at h
  obtain ⟨e, he, h⟩ := h
  obtain ⟨x', hx', rfl⟩ := edgeOf_some (rc3_mem_optEdges.1 he)
  exact ⟨x', hx', rc3_ord_cases h⟩
theorem rc3_edgeOf_mate (hM : Function.Involutive M) {p : Fin n → Prop} {v : Fin n}
    (h : v ∈ endpoints (optEdges (edgeOf M p))) : M v ∈ endpoints (optEdges (edgeOf M p)) := by
  rw [rc3_mem_endpoints] at h
  obtain ⟨e, he, h⟩ := h
  have he' := rc3_mem_optEdges.1 he
  obtain ⟨x', -, rfl⟩ := edgeOf_some he'
  obtain ⟨h1, h2⟩ := rc3_ord_mem x' (M x')
  rw [he']
  rcases rc3_ord_cases h with rfl | rfl
  · exact h2
  · rw [hM]; exact h1
theorem rc3_ep_cF {v : Fin n} (h : v ∈ endpoints (cF F M s)) :
    v ∈ endpoints (optEdges s.ea) ∨ v ∈ endpoints (optEdges s.eb) ∨
    v ∈ endpoints (optEdges s.z) ∨ v ∈ endpoints (optEdges (cteb F M s)) ∨
    v ∈ endpoints (optEdges (ctz F M s)) ∨ v ∈ endpoints (optEdges (chl F M s)) ∨
    v ∈ endpoints (optEdges (cht F M s)) := by
  rw [rc3_mem_endpoints] at h
  obtain ⟨e, he, h⟩ := h
  unfold cF inputEdges at he
  simp only [Finset.mem_union] at he
  have hm : ∀ o : Option (ActualEdge n), e ∈ optEdges o → v ∈ endpoints (optEdges o) :=
    fun o ho => rc3_mem_endpoints.2 ⟨e, ho, h⟩
  rcases he with (((((h1 | h1) | h1) | h1) | h1) | h1) | h1
  · exact Or.inl (hm _ h1)
  · exact Or.inr (Or.inl (hm _ h1))
  · exact Or.inr (Or.inr (Or.inl (hm _ h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hm _ h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hm _ h1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hm _ h1))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hm _ h1))))))
theorem step_tokens (H : StepHyp F M s) :
    (∀ y ∈ batchJ F s (cF F M s) ∪ batchD F s (cI F M s) (cF F M s),
      (s.j : WithTop ℤ) ≤ F.κ y) ∧
    (∀ y ∈ terminalA F (cI F M s) s.j \ endpoints (cF F M s),
      (cI F M s : WithTop ℤ) ≤ F.κ y) ∧
    (cnext F M s).q ≤ ((Finset.univ.filter fun y => F.isA y = false ∧ F.a y = cI F M s ∧
      s.j < F.b y) \ endpoints (cF F M s)).card := by
  classical
  have hsol := H.sol
  have hv := H.inv
  have hM : Function.Involutive M := hsol.1.1
  have hlt0 := (rc3_cI_bounds H).1
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    exact le_trans (WithTop.coe_le_coe.2 (rc3_QJD H hy)) (hsol.2.1 y)
  · intro y hy
    exact le_trans (WithTop.coe_le_coe.2 (rc3_QLA H hy)) (hsol.2.1 y)
  · show (qset F.swap M s.j (cI F M s) \ endpoints (optEdges (ctz F M s))).card ≤ _
    apply Finset.card_le_card_of_injOn M
    · intro x hx
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, qset, Instance.swap,
        Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false', Bool.not_eq_true'] at hx
      obtain ⟨⟨hxA, hbx, hMB, haM, hbM⟩, hnot⟩ := hx
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨⟨hMB, haM, hbM⟩, ?_⟩
      intro hV
      have hxB : F.isA x ≠ F.isA (M x) := by rw [hxA, hMB]; simp
      rcases rc3_ep_cF hV with h | h | h | h | h | h | h
      · rw [hv.ea] at h
        obtain ⟨x', ⟨hA', h1', h2'⟩, h | h⟩ := rc3_ep_edgeOf h
        · rw [h, hA'] at hMB; cases hMB
        · have hx : x = x' := hM.injective h
          subst hx
          apply hnot
          refine rc3_ctz_mem hsol hxA (by omega) hMB haM hbM (Or.inr ?_)
          have := (rc3_ownA_mem hsol s.i hxA h1' h2').1
          rw [← hv.ea] at this
          exact rc3_ep_mono (by intro e he; unfold inputEdges; simp only [Finset.mem_union]; tauto) this
      · rw [hv.eb] at h
        obtain ⟨x', ⟨hB', h1', h2'⟩, h | h⟩ := rc3_ep_edgeOf h
        · rw [← h] at h1'; omega
        · have hx : x = x' := hM.injective h
          subst hx; rw [hxA] at hB'; cases hB'
      · rw [rc3_mem_endpoints] at h
        obtain ⟨e, he, h⟩ := h
        obtain ⟨x', -, h1', h2', -, -, rfl⟩ := hv.z1 e (rc3_mem_optEdges.1 he)
        have h' := rc3_ord_cases (x := x') (y := M x') h
        rcases h' with h | h
        · rw [← h] at h1'; omega
        · rw [← h, hMB] at h2'; cases h2'
      · unfold cteb ownA at h
        obtain ⟨x', ⟨hA', h1', h2'⟩, h | h⟩ := rc3_ep_edgeOf h
        · rw [h, hA'] at hMB; cases hMB
        · have hx : x = x' := hM.injective h
          subst hx; rw [rc3_QA hxA] at h2'; omega
      · exact hnot (by have := rc3_edgeOf_mate hM h; rwa [hM] at this)
      · unfold chl at h
        obtain ⟨x', ⟨hA1, -, hA', -⟩, h | h⟩ := rc3_ep_edgeOf h
        · rw [h, hA1] at hMB; cases hMB
        · rw [h, hA'] at hMB; cases hMB
      · unfold cht at h
        obtain ⟨x', ⟨hA1, -, -, hA', -⟩, h | h⟩ := rc3_ep_edgeOf h
        · rw [h, hA1] at hMB; cases hMB
        · rw [h, hA'] at hMB; cases hMB
    · intro x _ y _ h; exact hM.injective h
end WSR.RC
namespace WSR.RC
open TwoMasterRoommates.Capped
variable {n : ℕ} {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n}
theorem step_pairs' (H : StepHyp F M s)
    (hQ : ∀ v ∈ endpoints (cF F M s), actualQ F (cF F M s) v = Q F M v) :
    (∀ u ∈ endpoints (cF F M s), ∀ v ∈ endpoints (cF F M s), u ≠ v →
      ¬ (F.r u v < actualQ F (cF F M s) u ∧ F.r v u < actualQ F (cF F M s) v)) ∧
    (∀ y ∈ batchJ F s (cF F M s) ∪ batchD F s (cI F M s) (cF F M s), ∀ f ∈ endpoints (cF F M s),
      ¬ (F.r y f < s.j ∧ F.r f y < actualQ F (cF F M s) f)) ∧
    (∀ y ∈ terminalA F (cI F M s) s.j \ endpoints (cF F M s), ∀ f ∈ endpoints (cF F M s),
      ¬ (F.r y f < cI F M s ∧ F.r f y < actualQ F (cF F M s) f)) ∧
    (0 < (cnext F M s).q → ∀ f ∈ endpoints (cF F M s), F.isA f = true →
      ¬ (cI F M s < actualQ F (cF F M s) f ∧ F.b f < s.j)) := by
  classical
  have hsol := H.sol
  have hM : Function.Involutive M := hsol.1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv ⟨h1, h2⟩
    rw [hQ u hu] at h1; rw [hQ v hv] at h2
    exact rc3_noblock hsol huv h1 h2
  · intro y hy f hf ⟨h1, h2⟩
    rw [hQ f hf] at h2
    have hyV : y ∉ endpoints (cF F M s) := by
      simp only [batchJ, batchD, Finset.mem_union, Finset.mem_sdiff] at hy
      rcases hy with ⟨-, h⟩ | ⟨-, h⟩
      · exact fun h' => h (Or.inr h')
      · exact h
    have := rc3_QJD H hy
    exact rc3_noblock hsol (fun h => hyV (by rw [h]; exact hf)) (by omega) h2
  · intro y hy f hf ⟨h1, h2⟩
    rw [hQ f hf] at h2
    have := rc3_QLA H hy
    exact rc3_noblock hsol (fun h => (Finset.mem_sdiff.1 hy).2 (by rw [h]; exact hf)) (by omega) h2
  · intro hq f hf hfA ⟨h1, h2⟩
    rw [hQ f hf] at h1
    have hq' : 0 < (qset F.swap M s.j (cI F M s) \ endpoints (optEdges (ctz F M s))).card := hq
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hq'
    simp only [qset, Instance.swap, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Bool.not_eq_false', Bool.not_eq_true'] at hx
    obtain ⟨⟨hxA, hbx, hMB, haM, -⟩, -⟩ := hx
    apply rc3_noblock hsol (u := f) (v := M x)
      (by intro h; rw [h, hMB] at hfA; cases hfA)
    · rw [rc3_rA hfA]; omega
    · rw [rc3_rB hMB, rc3_QB hMB, hM x]; omega
end WSR.RC
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.RC
open TwoMasterRoommates.Capped
variable {n : ℕ} {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n}
theorem rc5_cI_bounds (H : StepHyp F M s) : s.i < cI F M s ∧ cI F M s ≤ maxRank F.a := by
  classical
  have hlt := H.lt
  unfold cI
  split
  · exact ⟨hlt, le_rfl⟩
  · refine ⟨by omega, ?_⟩
    by_contra hc
    push Not at hc
    have hk : 0 < Nat.find (cutOK_ex F M s) := by omega
    have := Nat.find_min (cutOK_ex F M s) (m := Nat.find (cutOK_ex F M s) - 1) (by omega)
    apply this
    left
    have : ((Nat.find (cutOK_ex F M s) - 1 : ℕ) : ℤ) = (Nat.find (cutOK_ex F M s) : ℤ) - 1 := by
      omega
    rw [this]; omega
theorem rc5_cI_top (h : s.j = maxRank F.b) : cI F M s = maxRank F.a := by
  classical
  unfold cI; rw [if_pos h]
theorem rc5_cI_ne (h : s.j ≠ maxRank F.b) :
    ∃ k : ℕ, cI F M s = s.i + 1 + (k : ℤ) ∧ cutOK F M s k ∧ ∀ m < k, ¬ cutOK F M s m := by
  classical
  refine ⟨Nat.find (cutOK_ex F M s), ?_, Nat.find_spec (cutOK_ex F M s),
    fun m hm => Nat.find_min (cutOK_ex F M s) hm⟩
  unfold cI; rw [if_neg h]
theorem rc5_edgeOf_eq {p : Fin n → Prop} {x : Fin n} (hx : p x) (hu : ∀ y, p y → y = x) :
    edgeOf M p = some (ord x (M x)) := by
  classical
  unfold edgeOf
  have he : ∃ y, p y := ⟨x, hx⟩
  rw [dif_pos he]
  have := hu _ he.choose_spec
  rw [this]
theorem rc5_mem_ord (x y : Fin n) : x ∈ endpoints (optEdges (some (ord x y))) := by
  classical
  unfold endpoints optEdges ord
  split <;> simp
theorem rc5_noblock (H : StepHyp F M s) {x y : Fin n} (hxy : x ≠ y)
    (h1 : F.r x y < Q F M x) (h2 : F.r y x < Q F M y) : False :=
  H.sol.2.2 x y ⟨hxy, h1, h2⟩
theorem rc5_rA {x y : Fin n} (hx : F.isA x = true) : F.r x y = F.a y := by
  unfold Instance.r; rw [if_pos hx]
theorem rc5_rB {x y : Fin n} (hx : F.isA x = false) : F.r x y = F.b y := by
  unfold Instance.r; simp [hx]
theorem rc5_QA {x : Fin n} (hx : F.isA x = true) : Q F M x = F.a (M x) := rc5_rA hx
theorem rc5_QB {x : Fin n} (hx : F.isA x = false) : Q F M x = F.b (M x) := rc5_rB hx
theorem step_inv' (H : StepHyp F M s) (hcard : (cnext F M s).h.card ≤ 2) :
    CInvF F.swap M (cnext F M s) := by
  classical
  have hv := H.inv
  obtain ⟨hI1, hI2⟩ := rc5_cI_bounds H
  refine
    { i_lo := hv.j_lo
      i_hi := hv.j_hi
      j_lo := by show -1 ≤ cI F M s; have := hv.i_lo; omega
      j_hi := hI2
      top := ?_
      ea := ?_
      eb := ?_
      z1 := ?_
      z2 := ?_
      q := rfl
      h := rfl
      wrongB := ?_
      wrongA := ?_
      hcard := hcard }
  · intro h
    exact rc5_cI_top h
  · show s.eb = ownA F.swap M s.j
    rw [hv.eb]
    unfold ownA ownB
    rw [Q_swap]
    congr 1
    funext x
    simp [Instance.swap]
  · show ownA F M (cI F M s) = ownB F.swap M (cI F M s)
    unfold ownA ownB
    rw [Q_swap]
    congr 1
    funext x
    simp [Instance.swap]
  · intro e he
    change ctz F M s = some e at he
    obtain ⟨x, ⟨h1, h2, h3, h4, h5, -⟩, rfl⟩ := edgeOf_some he
    refine ⟨x, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
      simp only [Instance.swap, h1, h3, Bool.not_true, Bool.not_false] <;>
      first | rfl | exact h2 | exact h4 | exact h5
  · intro x hx1 hx2 hx3 hx4 hx5 hx6
    simp only [Instance.swap, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.not_true] at hx1 hx3
    change F.a x < cI F M s at hx2
    change F.a (M x) = cI F M s at hx4
    change s.j < F.b (M x) at hx5
    change F.b x ≠ s.j at hx6
    change ctz F M s = some (ord x (M x))
    have hQx : Q F M x = cI F M s := by rw [rc5_QA hx1, hx4]
    have hP : s.j < F.b x ∨ x ∈ endpoints (inputEdges s) := by
      rcases lt_or_gt_of_ne hx6 with hb | hb
      · right
        have hai : F.a x ≤ s.i := by
          by_contra hc
          push Not at hc
          have := hv.wrongA x hx1 hc hb
          omega
        have hown : F.isA x = true ∧ F.a x ≤ s.i ∧ s.i < Q F M x :=
          ⟨hx1, hai, by omega⟩
        have hea : s.ea = some (ord x (M x)) := by
          rw [hv.ea]
          unfold ownA
          refine rc5_edgeOf_eq hown ?_
          rintro y ⟨hy1, hy2, hy3⟩
          by_contra hyx
          refine rc5_noblock H (Ne.symm hyx) ?_ ?_
          · rw [rc5_rA hx1]; omega
          · rw [rc5_rA hy1]; omega
        have hsub : endpoints (optEdges s.ea) ⊆ endpoints (inputEdges s) := by
          unfold endpoints inputEdges
          intro v hv'
          simp only [Finset.mem_biUnion] at hv' ⊢
          obtain ⟨e, he, hve⟩ := hv'
          exact ⟨e, by simp [he], hve⟩
        apply hsub
        rw [hea]; exact rc5_mem_ord x (M x)
      · left; exact hb
    unfold ctz
    refine rc5_edgeOf_eq ⟨hx1, hx2, hx3, hx4, hx5, hP⟩ ?_
    rintro y ⟨hy1, hy2, hy3, hy4, hy5, -⟩
    by_contra hyx
    have hQy : Q F M y = cI F M s := by rw [rc5_QA hy1, hy4]
    refine rc5_noblock H (Ne.symm hyx) ?_ ?_
    · rw [rc5_rA hx1, hQx]; exact hy2
    · rw [rc5_rA hy1, hQy]; exact hx2
  · 
    intro x hx1 hx2 hx3
    simp only [Instance.swap, Bool.not_eq_eq_eq_not, Bool.not_false] at hx1
    change cI F M s < F.a x at hx2
    change F.b x ≤ s.j at hx3
    change Q F.swap M x ≤ cI F M s
    rw [Q_swap]
    have hxm := le_maxRank F.a x
    by_cases hj : s.j = maxRank F.b
    · rw [rc5_cI_top hj] at hx2; omega
    · obtain ⟨k, hIe, hok, -⟩ := rc5_cI_ne (M := M) hj
      rcases hok with hok | hok
      · omega
      · by_contra hc
        push Not at hc
        apply hok
        refine ⟨x, hx1, ?_, hx3, ?_⟩ <;> omega
  · 
    intro x hx1 hx2 hx3
    simp only [Instance.swap, Bool.not_eq_eq_eq_not, Bool.not_true] at hx1
    change s.j < F.b x at hx2
    change F.a x < cI F M s at hx3
    change Q F.swap M x ≤ s.j
    rw [Q_swap]
    by_cases hai : F.a x ≤ s.i
    · exact hv.wrongB x hx1 hx2 hai
    · push Not at hai
      have hj : s.j ≠ maxRank F.b := by
        have := le_maxRank F.b x; omega
      obtain ⟨k, hIe, -, hmin⟩ := rc5_cI_ne (M := M) hj
      by_contra hQ
      push Not at hQ
      have hk : (F.a x - s.i - 1).toNat < k := by omega
      have hnot := hmin _ hk
      unfold cutOK at hnot
      push Not at hnot
      obtain ⟨-, z, hz1, hz2, hz3, hz4⟩ := hnot
      have hk' : s.i + 1 + ((F.a x - s.i - 1).toNat : ℤ) = F.a x := by omega
      rw [hk'] at hz2 hz4
      have hxz : x ≠ z := by intro h; rw [h, hz1] at hx1; cases hx1
      refine rc5_noblock H hxz ?_ ?_
      · rw [rc5_rB hx1]; omega
      · rw [rc5_rA hz1]; exact hz4
end WSR.RC
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.RC
open TwoMasterRoommates.Capped
variable {n : ℕ}
theorem rc4_mem_optEdges {o : Option (ActualEdge n)} {e : ActualEdge n} :
    e ∈ optEdges o ↔ o = some e := by
  unfold optEdges; cases o <;> simp [eq_comm]
theorem rc4_mem_endpoints {E : Finset (ActualEdge n)} {v : Fin n} :
    v ∈ endpoints E ↔ ∃ e ∈ E, v = e.1 ∨ v = e.2 := by
  unfold endpoints
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
theorem rc4_ord_ends (x y v : Fin n) : (v = (ord x y).1 ∨ v = (ord x y).2) ↔ (v = x ∨ v = y) := by
  unfold ord; split <;> simp; tauto
theorem rc4_ep_opt {o : Option (ActualEdge n)} {v : Fin n} :
    v ∈ endpoints (optEdges o) ↔ ∃ e, o = some e ∧ (v = e.1 ∨ v = e.2) := by
  rw [rc4_mem_endpoints]
  constructor
  · rintro ⟨e, he, hv⟩; exact ⟨e, rc4_mem_optEdges.1 he, hv⟩
  · rintro ⟨e, he, hv⟩; exact ⟨e, rc4_mem_optEdges.2 he, hv⟩
theorem rc4_ep_edgeOf {M : Fin n → Fin n} {p : Fin n → Prop} {v : Fin n}
    (h : v ∈ endpoints (optEdges (edgeOf M p))) : ∃ x, p x ∧ (v = x ∨ v = M x) := by
  obtain ⟨e, he, hv⟩ := rc4_ep_opt.1 h
  obtain ⟨x, hx, rfl⟩ := edgeOf_some he
  exact ⟨x, hx, (rc4_ord_ends x (M x) v).1 hv⟩
theorem rc4_in_edgeOf {M : Fin n → Fin n} {p : Fin n → Prop} {x : Fin n} (hx : p x)
    (hu : ∀ x0, p x0 → x = x0 ∨ x = M x0) : x ∈ endpoints (optEdges (edgeOf M p)) := by
  classical
  have hex : ∃ y, p y := ⟨x, hx⟩
  have he : edgeOf M p = some (ord hex.choose (M hex.choose)) := by
    unfold edgeOf; rw [dif_pos hex]
  rw [rc4_ep_opt]
  refine ⟨_, he, ?_⟩
  rw [rc4_ord_ends]
  exact hu _ hex.choose_spec
theorem rc4_ord_medge {M : Fin n → Fin n} (hM : Function.Involutive M) (x : Fin n) :
    M (ord x (M x)).1 = (ord x (M x)).2 ∧ M (ord x (M x)).2 = (ord x (M x)).1 := by
  unfold ord; split
  · exact ⟨rfl, hM x⟩
  · exact ⟨hM x, rfl⟩
theorem rc4_edgeOf_medge {M : Fin n → Fin n} (hM : Function.Involutive M) {p : Fin n → Prop}
    {e : ActualEdge n} (he : e ∈ optEdges (edgeOf M p)) : M e.1 = e.2 ∧ M e.2 = e.1 := by
  obtain ⟨x, -, rfl⟩ := edgeOf_some (rc4_mem_optEdges.1 he)
  exact rc4_ord_medge hM x
section
variable {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n}
theorem rc4_noblock (hs : IsSolution F M) {u v : Fin n} (huv : u ≠ v)
    (h1 : F.r u v < Q F M u) (h2 : F.r v u < Q F M v) : False :=
  hs.2.2 u v ⟨huv, h1, h2⟩
theorem rc4_QA {x : Fin n} (hx : F.isA x = true) : Q F M x = F.a (M x) := by
  rw [Q_eq, hx, if_pos rfl]
theorem rc4_QB {x : Fin n} (hx : F.isA x = false) : Q F M x = F.b (M x) := by
  rw [Q_eq, hx]; rfl
theorem rc4_rA {x y : Fin n} (hx : F.isA x = true) : F.r x y = F.a y := by
  simp [Instance.r, hx]
theorem rc4_rB {x y : Fin n} (hx : F.isA x = false) : F.r x y = F.b y := by
  simp [Instance.r, hx]
theorem rc4_ownA_uniq (hs : IsSolution F M) {c : ℤ} {x x0 : Fin n}
    (hx : F.isA x = true ∧ F.a x ≤ c ∧ c < Q F M x)
    (hx0 : F.isA x0 = true ∧ F.a x0 ≤ c ∧ c < Q F M x0) : x = x0 ∨ x = M x0 := by
  by_contra hne
  push Not at hne
  refine rc4_noblock hs hne.1 ?_ ?_
  · rw [rc4_rA hx.1]; omega
  · rw [rc4_rA hx0.1]; omega
theorem rc4_ownB_uniq (hs : IsSolution F M) {c : ℤ} {x x0 : Fin n}
    (hx : F.isA x = false ∧ F.b x ≤ c ∧ c < Q F M x)
    (hx0 : F.isA x0 = false ∧ F.b x0 ≤ c ∧ c < Q F M x0) : x = x0 ∨ x = M x0 := by
  by_contra hne
  push Not at hne
  refine rc4_noblock hs hne.1 ?_ ?_
  · rw [rc4_rB hx.1]; omega
  · rw [rc4_rB hx0.1]; omega
theorem rc4_in_ownA (hs : IsSolution F M) {c : ℤ} {x : Fin n}
    (hx : F.isA x = true ∧ F.a x ≤ c ∧ c < Q F M x) : x ∈ endpoints (optEdges (ownA F M c)) :=
  rc4_in_edgeOf hx fun _ hx0 => rc4_ownA_uniq hs hx hx0
theorem rc4_in_ownB (hs : IsSolution F M) {c : ℤ} {x : Fin n}
    (hx : F.isA x = false ∧ F.b x ≤ c ∧ c < Q F M x) : x ∈ endpoints (optEdges (ownB F M c)) :=
  rc4_in_edgeOf hx fun _ hx0 => rc4_ownB_uniq hs hx hx0
theorem rc4_V_iff {v : Fin n} :
    v ∈ endpoints (cF F M s) ↔
      v ∈ endpoints (optEdges s.ea) ∨ v ∈ endpoints (optEdges s.eb) ∨
      v ∈ endpoints (optEdges s.z) ∨ v ∈ endpoints (optEdges (cteb F M s)) ∨
      v ∈ endpoints (optEdges (ctz F M s)) ∨ v ∈ endpoints (optEdges (chl F M s)) ∨
      v ∈ endpoints (optEdges (cht F M s)) := by
  unfold cF inputEdges endpoints
  simp only [Finset.union_biUnion, Finset.mem_union, or_assoc]
theorem rc4_in_V_of_input {v : Fin n} (h : v ∈ endpoints (inputEdges s)) :
    v ∈ endpoints (cF F M s) := by
  rw [rc4_V_iff]
  unfold inputEdges endpoints at h
  simp only [Finset.union_biUnion, Finset.mem_union] at h
  unfold endpoints
  tauto
theorem rc4_medge (H : StepHyp F M s) : ∀ e ∈ cF F M s, M e.1 = e.2 ∧ M e.2 = e.1 := by
  have hM : Function.Involutive M := H.sol.1.1
  have hv := H.inv
  intro e he
  simp only [cF, inputEdges, Finset.mem_union] at he
  rcases he with (((((h | h) | h) | h) | h) | h) | h
  · rw [hv.ea] at h; exact rc4_edgeOf_medge hM h
  · rw [hv.eb] at h; exact rc4_edgeOf_medge hM h
  · obtain ⟨x, -, -, -, -, -, rfl⟩ := hv.z1 e (rc4_mem_optEdges.1 h)
    exact rc4_ord_medge hM x
  · exact rc4_edgeOf_medge hM h
  · exact rc4_edgeOf_medge hM h
  · exact rc4_edgeOf_medge hM h
  · exact rc4_edgeOf_medge hM h
theorem rc4_V_M (H : StepHyp F M s) {v : Fin n} (hv : v ∈ endpoints (cF F M s)) :
    M v ∈ endpoints (cF F M s) := by
  obtain ⟨e, he, hve⟩ := rc4_mem_endpoints.1 hv
  have := rc4_medge H e he
  rw [rc4_mem_endpoints]
  refine ⟨e, he, ?_⟩
  rcases hve with rfl | rfl
  · right; exact this.1
  · left; exact this.2
theorem rc4_notV_M (H : StepHyp F M s) {v : Fin n} (hv : v ∉ endpoints (cF F M s)) :
    M v ∉ endpoints (cF F M s) := by
  intro h
  apply hv
  have := rc4_V_M H h
  rwa [H.sol.1.1 v] at this
theorem rc4_cI_noWA {x : Fin n} (hx : F.isA x = true)
    (h1 : cI F M s < F.a x) (h2 : F.b x ≤ s.j) : Q F M x ≤ cI F M s := by
  classical
  by_contra hc
  push Not at hc
  have hle := le_maxRank F.a x
  revert h1 hc
  unfold cI
  split
  · intro h1 _; omega
  · intro h1 hc
    rcases Nat.find_spec (cutOK_ex F M s) with h | h
    · omega
    · exact h ⟨x, hx, h1, h2, hc⟩
theorem rc4_cI_gt (H : StepHyp F M s) : s.i < cI F M s := by
  classical
  have hlt := H.lt
  unfold cI
  split
  · exact hlt
  · omega
theorem rc4_cI_min (hj : s.j ≠ maxRank F.b) {I' : ℤ} (h1 : s.i < I') (h2 : I' < cI F M s) :
    ∃ x, F.isA x = true ∧ I' < F.a x ∧ F.b x ≤ s.j ∧ I' < Q F M x := by
  classical
  revert h2
  unfold cI
  rw [if_neg hj]
  intro h2
  have hm := Nat.find_min (cutOK_ex F M s) (m := (I' - s.i - 1).toNat) (by omega)
  unfold cutOK at hm
  push Not at hm
  have he : s.i + 1 + ((I' - s.i - 1).toNat : ℤ) = I' := by omega
  rw [he] at hm
  exact hm.2
theorem rc4_nf_uniq (hnf : NormalForm F M) (hM : Function.Involutive M) {t j : ℤ} {x x0 : Fin n}
    (hx : F.isA x = true ∧ F.a x = t ∧ F.b x ≤ j ∧ F.isA (M x) = true ∧ F.a (M x) = t ∧
      j < F.b (M x))
    (hx0 : F.isA x0 = true ∧ F.a x0 = t ∧ F.b x0 ≤ j ∧ F.isA (M x0) = true ∧ F.a (M x0) = t ∧
      j < F.b (M x0)) : x = x0 := by
  classical
  have hc := hnf true t
  obtain ⟨l, f, hLe, hf, hl⟩ : ∃ (l : List (Fin n)) (f : Fin n → Fin n → Bool),
      tierList F M true t = l.mergeSort f ∧
      (∀ u w, f u w = decide (F.b u < F.b w ∨ (F.b u = F.b w ∧ u ≤ w))) ∧
      (∀ v, v ∈ l ↔ (F.isA v = true ∧ F.a v = t ∧ F.isA (M v) = true ∧ F.a (M v) = t)) :=
    ⟨_, _, rfl, fun u w => by simp, fun v => by simp⟩
  set L := tierList F M true t with hL
  have hsort : L.Pairwise (fun u w => f u w = true) := by
    rw [hLe]
    refine List.pairwise_mergeSort (fun a b c h1 h2 => ?_) (fun a b => ?_) l
    · rw [hf] at h1 h2 ⊢
      simp only [decide_eq_true_eq] at h1 h2 ⊢
      rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
      · left; omega
      · left; omega
      · left; omega
      · right; exact ⟨by omega, le_trans h1' h2'⟩
    · rw [hf, hf]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases lt_trichotomy (F.b a) (F.b b) with h | h | h
      · left; left; exact h
      · rcases le_total a b with h' | h'
        · left; right; exact ⟨h, h'⟩
        · right; right; exact ⟨h.symm, h'⟩
      · right; left; exact h
  have hmem : ∀ v, v ∈ L ↔ (F.isA v = true ∧ F.a v = t ∧ F.isA (M v) = true ∧ F.a (M v) = t) := by
    intro v; rw [hLe, List.mem_mergeSort, hl]
  have hle : ∀ (p p' : ℕ) (hp : p < L.length) (hp' : p' < L.length), p < p' →
      F.b L[p] ≤ F.b L[p'] := by
    intro p p' hp hp' hpp
    have := List.pairwise_iff_getElem.1 hsort p p' hp hp' hpp
    rw [hf] at this
    simp only [decide_eq_true_eq] at this
    rcases this with h | ⟨h, -⟩ <;> omega
  have hpos : ∀ y : Fin n, (F.isA y = true ∧ F.a y = t ∧ F.b y ≤ j ∧ F.isA (M y) = true ∧
      F.a (M y) = t ∧ j < F.b (M y)) →
      ∃ (k : ℕ) (hk : 2 * k + 1 < L.length), L[2 * k] = y ∧ L[2 * k + 1] = M y := by
    intro y hy
    have hyL : y ∈ L := (hmem y).2 ⟨hy.1, hy.2.1, hy.2.2.2.1, hy.2.2.2.2.1⟩
    obtain ⟨p, hp, hpy⟩ := List.mem_iff_getElem.1 hyL
    obtain ⟨r, hr⟩ := hc.1
    have hk : 2 * (p / 2) + 1 < L.length := by omega
    obtain ⟨u, v, hu, hv, huv⟩ := hc.2 (p / 2) hk
    rw [List.getElem?_eq_getElem (by omega)] at hu
    rw [List.getElem?_eq_getElem hk] at hv
    have hu' := Option.some.inj hu
    have hv' := Option.some.inj hv
    rcases Nat.even_or_odd p with ⟨r', hr'⟩ | ⟨r', hr'⟩
    · have hp2 : 2 * (p / 2) = p := by omega
      refine ⟨p / 2, hk, ?_, ?_⟩
      · simp only [hp2]; exact hpy
      · rw [hv', ← huv, ← hu']; simp only [hp2, hpy]
    · exfalso
      have hp2 : 2 * (p / 2) + 1 = p := by omega
      have hMy : M y = L[2 * (p / 2)] := by
        rw [hu']
        have : y = v := by rw [← hv']; simp only [hp2, hpy]
        rw [this, ← huv, hM u]
      have := hle (2 * (p / 2)) p (by omega) hp (by omega)
      rw [← hMy, hpy] at this
      omega
  obtain ⟨k, hk, hxk, hMxk⟩ := hpos x hx
  obtain ⟨k0, hk0, hx0k, hMx0k⟩ := hpos x0 hx0
  rcases lt_trichotomy k k0 with h | h | h
  · exfalso
    have := hle (2 * k + 1) (2 * k0) hk (by omega) (by omega)
    rw [hMxk, hx0k] at this
    omega
  · subst h; rw [← hxk, ← hx0k]
  · exfalso
    have := hle (2 * k0 + 1) (2 * k) hk0 (by omega) (by omega)
    rw [hMx0k, hxk] at this
    omega
theorem rc4_V_ea (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = true ∧ F.a x ≤ s.i ∧ s.i < Q F M x) : x ∈ endpoints (cF F M s) := by
  have h := rc4_in_ownA H.sol hx
  rw [← H.inv.ea] at h
  exact rc4_V_iff.2 (Or.inl h)
theorem rc4_V_eb (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = false ∧ F.b x ≤ s.j ∧ s.j < Q F M x) : x ∈ endpoints (cF F M s) := by
  have h := rc4_in_ownB H.sol hx
  rw [← H.inv.eb] at h
  exact rc4_V_iff.2 (Or.inr (Or.inl h))
theorem rc4_V_teb (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = true ∧ F.a x ≤ cI F M s ∧ cI F M s < Q F M x) :
    x ∈ endpoints (cF F M s) := by
  have h : x ∈ endpoints (optEdges (cteb F M s)) := rc4_in_ownA H.sol hx
  exact rc4_V_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl h))))
theorem rc4_in_ctz (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = true ∧ F.a x < cI F M s ∧ F.isA (M x) = false ∧ F.a (M x) = cI F M s ∧
      s.j < F.b (M x) ∧ (s.j < F.b x ∨ x ∈ endpoints (inputEdges s))) :
    x ∈ endpoints (optEdges (ctz F M s)) := by
  unfold ctz
  refine rc4_in_edgeOf hx fun x0 hx0 => rc4_ownA_uniq H.sol (c := cI F M s - 1) ?_ ?_
  · refine ⟨hx.1, by omega, ?_⟩; rw [rc4_QA hx.1, hx.2.2.2.1]; omega
  · refine ⟨hx0.1, by omega, ?_⟩; rw [rc4_QA hx0.1, hx0.2.2.2.1]; omega
theorem rc4_V_ctz (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = true ∧ F.a x < cI F M s ∧ F.isA (M x) = false ∧ F.a (M x) = cI F M s ∧
      s.j < F.b (M x) ∧ (s.j < F.b x ∨ x ∈ endpoints (inputEdges s))) :
    x ∈ endpoints (cF F M s) :=
  rc4_V_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rc4_in_ctz H hx))))))
theorem rc4_V_chl (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = true ∧ F.a x < cI F M s ∧ F.isA (M x) = true ∧ F.a (M x) = cI F M s ∧
      s.j < F.b (M x) ∧ x ∈ freeRegion F s ∧ M x ∈ freeRegion F s) :
    x ∈ endpoints (cF F M s) := by
  have h : x ∈ endpoints (optEdges (chl F M s)) := by
    unfold chl
    refine rc4_in_edgeOf hx fun x0 hx0 => rc4_ownA_uniq H.sol (c := cI F M s - 1) ?_ ?_
    · refine ⟨hx.1, by omega, ?_⟩; rw [rc4_QA hx.1, hx.2.2.2.1]; omega
    · refine ⟨hx0.1, by omega, ?_⟩; rw [rc4_QA hx0.1, hx0.2.2.2.1]; omega
  exact rc4_V_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
theorem rc4_V_cht (H : StepHyp F M s) {x : Fin n}
    (hx : F.isA x = true ∧ F.a x = cI F M s ∧ F.b x = s.j ∧ F.isA (M x) = true ∧
      F.a (M x) = cI F M s ∧ s.j < F.b (M x) ∧ x ∈ freeRegion F s ∧ M x ∈ freeRegion F s) :
    x ∈ endpoints (cF F M s) := by
  have h : x ∈ endpoints (optEdges (cht F M s)) := by
    unfold cht
    refine rc4_in_edgeOf hx fun x0 hx0 => Or.inl ?_
    exact rc4_nf_uniq H.nf H.sol.1.1 (j := s.j)
      ⟨hx.1, hx.2.1, le_of_eq hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩
      ⟨hx0.1, hx0.2.1, le_of_eq hx0.2.2.1, hx0.2.2.2.1, hx0.2.2.2.2.1, hx0.2.2.2.2.2.1⟩
  exact rc4_V_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
theorem rc4_mem_h (H : StepHyp F M s) {v : Fin n} :
    v ∈ s.h ↔ (F.isA v = false ∧ F.b v = s.j ∧ s.i < F.a v ∧
      (F.a (M v) ≤ s.i ∨ F.b (M v) < s.j)) ∧ v ∉ endpoints (inputEdges s) := by
  rw [H.inv.h]
  simp only [hset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
theorem rc4_h_B (H : StepHyp F M s) {v : Fin n} (hv : v ∈ s.h) : F.isA v = false :=
  ((rc4_mem_h H).1 hv).1.1
theorem rc4_free {x : Fin n} (hxV : x ∉ endpoints (cF F M s))
    (hreg : (F.b x = s.j ∧ s.i < F.a x) ∨ (s.i < F.a x ∧ s.j < F.b x)) (hxh : x ∉ s.h) :
    x ∈ freeRegion F s := by
  unfold freeRegion boundary rectangle
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hreg, ?_⟩
  rintro (h | h)
  · exact hxh h
  · exact hxV (rc4_in_V_of_input h)
theorem rc4_W_Q (H : StepHyp F M s) {x : Fin n} (hxA : F.isA x = true)
    (hxV : x ∉ endpoints (cF F M s))
    (hreg : (F.b x = s.j ∧ s.i < F.a x) ∨ (s.i < F.a x ∧ F.a x < cI F M s ∧ s.j < F.b x)) :
    Q F M x ≤ cI F M s := by
  by_contra hc
  push Not at hc
  by_cases ha : F.a x ≤ cI F M s
  · exact hxV (rc4_V_teb H ⟨hxA, ha, hc⟩)
  · push Not at ha
    rcases hreg with ⟨hb, -⟩ | ⟨-, h2, -⟩
    · exact absurd (rc4_cI_noWA hxA ha (le_of_eq hb)) (not_le.2 hc)
    · omega
theorem rc4_memW {t : ℤ} {E : Finset (ActualEdge n)} {x : Fin n} :
    x ∈ batchW F s t E ↔ F.isA x = true ∧
      ((F.b x = s.j ∧ s.i < F.a x) ∨ (s.i < F.a x ∧ F.a x < t ∧ s.j < F.b x)) ∧
      x ∉ endpoints E := by
  unfold batchW
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
theorem rc4_memU {t : ℤ} {E : Finset (ActualEdge n)} {x : Fin n} :
    x ∈ batchU F s t E ↔ x ∈ batchW F s t E ∧ F.b x = s.j := by
  unfold batchU
  simp only [Finset.mem_filter]
theorem rc4_memJ {E : Finset (ActualEdge n)} {x : Fin n} :
    x ∈ batchJ F s E ↔ F.isA x = false ∧ F.b x = s.j ∧ s.i < F.a x ∧ x ∉ s.h ∧
      x ∉ endpoints E := by
  unfold batchJ
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    not_or, and_assoc]
theorem rc4_memD {t : ℤ} {E : Finset (ActualEdge n)} {x : Fin n} :
    x ∈ batchD F s t E ↔ F.isA x = false ∧ s.i < F.a x ∧ F.a x < t ∧ s.j < F.b x ∧
      x ∉ endpoints E := by
  unfold batchD
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
theorem rc4_memBA {t : ℤ} {E : Finset (ActualEdge n)} {x : Fin n} :
    x ∈ batchActual F s t E ↔ x ∈ batchW F s t E ∨ x ∈ batchJ F s E ∨ x ∈ batchD F s t E := by
  unfold batchActual
  simp only [Finset.mem_union, or_assoc]
noncomputable def rc4QS (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) :
    Finset (Fin n) :=
  qset F M s.i s.j \ endpoints (optEdges s.z)
noncomputable def rc4QS' (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) :
    Finset (Fin n) :=
  qset F.swap M s.j (cI F M s) \ endpoints (optEdges (ctz F M s))
theorem rc4_memQS {y : Fin n} :
    y ∈ rc4QS F M s ↔ (F.isA y = false ∧ F.a y = s.i ∧ F.isA (M y) = true ∧ F.b (M y) = s.j ∧
      s.i < F.a (M y)) ∧ y ∉ endpoints (optEdges s.z) := by
  unfold rc4QS qset
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
theorem rc4_memQS' {x : Fin n} :
    x ∈ rc4QS' F M s ↔ (F.isA x = true ∧ F.b x = s.j ∧ F.isA (M x) = false ∧
      F.a (M x) = cI F M s ∧ s.j < F.b (M x)) ∧ x ∉ endpoints (optEdges (ctz F M s)) := by
  unfold rc4QS' qset Instance.swap
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.not_eq_false', Bool.not_eq_true']
theorem rc4_z_V {v : Fin n} (h : v ∈ endpoints (optEdges s.z)) : v ∈ endpoints (cF F M s) :=
  rc4_V_iff.2 (Or.inr (Or.inr (Or.inl h)))
theorem rc4_ctzV {v : Fin n} (h : v ∈ endpoints (optEdges (ctz F M s))) :
    v ∈ endpoints (cF F M s) :=
  rc4_V_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
def rc4Cov (F : Instance ℤ n) (M : Fin n → Fin n) (s : BatchState n) : Prop :=
  ∀ x, (F.a x ≤ s.i ∨ F.b x < s.j) →
    (F.a (M x) ≤ s.i ∨ F.b (M x) < s.j) ∨ x ∈ endpoints (inputEdges s) ∨
      x ∈ qset F M s.i s.j ∨ M x ∈ s.h
theorem rc4_caseW (H : StepHyp F M s) (hcov : rc4Cov F M s) {x : Fin n}
    (hx : x ∈ batchW F s (cI F M s) (cF F M s)) :
    M x ∈ batchW F s (cI F M s) (cF F M s) ∨
      (x ∈ batchU F s (cI F M s) (cF F M s) ∧
        (M x ∈ batchJ F s (cF F M s) ∨ M x ∈ batchD F s (cI F M s) (cF F M s) ∨
          M x ∈ rc4QS F M s ∨ x ∈ rc4QS' F M s)) := by
  have hM : Function.Involutive M := H.sol.1.1
  obtain ⟨hxA, hreg, hxV⟩ := rc4_memW.1 hx
  have hyV := rc4_notV_M H hxV
  have hQx : Q F M x = F.a (M x) := rc4_QA hxA
  have hQI := rc4_W_Q H hxA hxV hreg
  have hax : s.i < F.a x := by rcases hreg with ⟨-, h⟩ | ⟨h, -⟩ <;> exact h
  by_cases hyA : F.isA (M x) = true
  · have hQy : Q F M (M x) = F.a x := by rw [rc4_QA hyA, hM x]
    by_cases hay : F.a (M x) ≤ s.i
    · exact absurd (rc4_V_ea H ⟨hyA, hay, by rw [hQy]; exact hax⟩) hyV
    push Not at hay
    rcases lt_trichotomy (F.b (M x)) s.j with hb | hb | hb
    · have := H.inv.wrongA (M x) hyA hay hb
      omega
    · left; exact rc4_memW.2 ⟨hyA, Or.inl ⟨hb, hay⟩, hyV⟩
    · by_cases hyI : F.a (M x) < cI F M s
      · left; exact rc4_memW.2 ⟨hyA, Or.inr ⟨hay, hyI, hb⟩, hyV⟩
      exfalso
      have hyI' : F.a (M x) = cI F M s := by omega
      have hyfree : M x ∈ freeRegion F s :=
        rc4_free hyV (Or.inr ⟨hay, hb⟩) (fun h => by rw [rc4_h_B H h] at hyA; cases hyA)
      have hxfree : x ∈ freeRegion F s := by
        refine rc4_free hxV ?_ (fun h => by rw [rc4_h_B H h] at hxA; cases hxA)
        rcases hreg with h | ⟨h1, -, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h3⟩
      rcases lt_trichotomy (F.a x) (cI F M s) with h | h | h
      · exact hxV (rc4_V_chl H ⟨hxA, h, hyA, hyI', hb, hxfree, hyfree⟩)
      · have hbx : F.b x = s.j := by
          rcases hreg with ⟨h1, -⟩ | ⟨-, h2, -⟩
          · exact h1
          · omega
        exact hxV (rc4_V_cht H ⟨hxA, h, hbx, hyA, hyI', hb, hxfree, hyfree⟩)
      · exact hyV (rc4_V_teb H ⟨hyA, le_of_eq hyI', by rw [hQy]; exact h⟩)
  · have hyB : F.isA (M x) = false := by simpa using hyA
    have hQy : Q F M (M x) = F.b x := by rw [rc4_QB hyB, hM x]
    rcases hreg with ⟨hbx, _⟩ | ⟨_, haxI, hbx⟩
    · right
      refine ⟨rc4_memU.2 ⟨hx, hbx⟩, ?_⟩
      by_cases hay : F.a (M x) ≤ s.i
      · rcases hcov (M x) (Or.inl hay) with hp | hin | hq | hh
        · rw [hM x] at hp; omega
        · exact absurd (rc4_in_V_of_input hin) hyV
        · right; right; left
          exact rc4_memQS.2 ⟨by simpa [qset] using hq, fun h => hyV (rc4_z_V h)⟩
        · rw [hM x] at hh; rw [rc4_h_B H hh] at hxA; cases hxA
      push Not at hay
      rcases lt_trichotomy (F.b (M x)) s.j with hb | hb | hb
      · exfalso
        rcases hcov (M x) (Or.inr hb) with hp | hin | hq | hh
        · rw [hM x] at hp; omega
        · exact hyV (rc4_in_V_of_input hin)
        · simp only [qset, Finset.mem_filter, Finset.mem_univ, true_and] at hq; omega
        · rw [hM x] at hh; rw [rc4_h_B H hh] at hxA; cases hxA
      · left
        refine rc4_memJ.2 ⟨hyB, hb, hay, fun hh => ?_, hyV⟩
        have := ((rc4_mem_h H).1 hh).1.2.2.2
        rw [hM x] at this; omega
      · rw [hQx] at hQI
        by_cases hyI : F.a (M x) < cI F M s
        · right; left; exact rc4_memD.2 ⟨hyB, hay, hyI, hb, hyV⟩
        · right; right; right
          exact rc4_memQS'.2 ⟨⟨hxA, hbx, hyB, by omega, hb⟩, fun h => hxV (rc4_ctzV h)⟩
    · exfalso
      have hQyj : s.j < Q F M (M x) := by rw [hQy]; exact hbx
      by_cases hby : F.b (M x) ≤ s.j
      · exact hyV (rc4_V_eb H ⟨hyB, hby, hQyj⟩)
      push Not at hby
      rw [hQx] at hQI
      by_cases hay : F.a (M x) ≤ s.i
      · have := H.inv.wrongB (M x) hyB hby hay; omega
      push Not at hay
      by_cases hyI : F.a (M x) < cI F M s
      · have hj : s.j ≠ maxRank F.b := by
          have := le_maxRank F.b (M x); omega
        obtain ⟨x', hx'A, h1, h2, h3⟩ := rc4_cI_min hj hay hyI
        refine rc4_noblock H.sol (u := x') (v := M x) (fun h => by rw [h, hyB] at hx'A; cases hx'A)
          ?_ ?_
        · rw [rc4_rA hx'A]; exact h3
        · rw [rc4_rB hyB]; omega
      · exact hxV (rc4_V_ctz H ⟨hxA, haxI, hyB, by omega, hby, Or.inl hbx⟩)
theorem rc4_caseJ (H : StepHyp F M s) {x : Fin n} (hx : x ∈ batchJ F s (cF F M s)) :
    M x ∈ batchU F s (cI F M s) (cF F M s) ∨ M x ∈ batchJ F s (cF F M s) := by
  have hM : Function.Involutive M := H.sol.1.1
  obtain ⟨hxB, hbx, hax, hxh, hxV⟩ := rc4_memJ.1 hx
  have hyV := rc4_notV_M H hxV
  have hQx : Q F M x = F.b (M x) := rc4_QB hxB
  have hnh : ¬ (F.a (M x) ≤ s.i ∨ F.b (M x) < s.j) := fun hc =>
    hxh ((rc4_mem_h H).2 ⟨⟨hxB, hbx, hax, hc⟩, fun h => hxV (rc4_in_V_of_input h)⟩)
  push Not at hnh
  obtain ⟨hay, hby⟩ := hnh
  have hby' : F.b (M x) = s.j := by
    by_contra hc
    exact hxV (rc4_V_eb H ⟨hxB, le_of_eq hbx, by rw [hQx]; omega⟩)
  by_cases hyA : F.isA (M x) = true
  · left
    exact rc4_memU.2 ⟨rc4_memW.2 ⟨hyA, Or.inl ⟨hby', hay⟩, hyV⟩, hby'⟩
  · right
    have hyB : F.isA (M x) = false := by simpa using hyA
    refine rc4_memJ.2 ⟨hyB, hby', hay, fun hh => ?_, hyV⟩
    have := ((rc4_mem_h H).1 hh).1.2.2.2
    rw [hM x] at this; omega
theorem rc4_caseD (H : StepHyp F M s) {x : Fin n}
    (hx : x ∈ batchD F s (cI F M s) (cF F M s)) : M x ∈ batchU F s (cI F M s) (cF F M s) := by
  have hM : Function.Involutive M := H.sol.1.1
  obtain ⟨hxB, hax, haxI, hbx, hxV⟩ := rc4_memD.1 hx
  have hyV := rc4_notV_M H hxV
  have hQx : Q F M x = F.b (M x) := rc4_QB hxB
  have hj : s.j ≠ maxRank F.b := by have := le_maxRank F.b x; omega
  have hby : F.b (M x) ≤ s.j := by
    by_contra hc
    push Not at hc
    obtain ⟨x', hx'A, h1, h2, h3⟩ := rc4_cI_min hj hax haxI
    refine rc4_noblock H.sol (u := x') (v := x) (fun h => by rw [h, hxB] at hx'A; cases hx'A)
      ?_ ?_
    · rw [rc4_rA hx'A]; exact h3
    · rw [rc4_rB hxB, hQx]; omega
  by_cases hyA : F.isA (M x) = true
  · have hQy : Q F M (M x) = F.a x := by rw [rc4_QA hyA, hM x]
    have hay : s.i < F.a (M x) := by
      by_contra hc
      push Not at hc
      exact hyV (rc4_V_ea H ⟨hyA, hc, by rw [hQy]; exact hax⟩)
    have hby' : F.b (M x) = s.j := by
      by_contra hc
      have := H.inv.wrongA (M x) hyA hay (by omega)
      omega
    exact rc4_memU.2 ⟨rc4_memW.2 ⟨hyA, Or.inl ⟨hby', hay⟩, hyV⟩, hby'⟩
  · exfalso
    have hyB : F.isA (M x) = false := by simpa using hyA
    have hQy : Q F M (M x) = F.b x := by rw [rc4_QB hyB, hM x]
    exact hyV (rc4_V_eb H ⟨hyB, hby, by rw [hQy]; exact hbx⟩)
theorem rc4_QS_notV (H : StepHyp F M s) {y : Fin n} (hy : y ∈ rc4QS F M s) :
    y ∉ endpoints (cF F M s) := by
  have hM : Function.Involutive M := H.sol.1.1
  obtain ⟨⟨hyB, hay, hxA, hbx, hax⟩, hyz⟩ := rc4_memQS.1 hy
  have hQy : Q F M y = F.b (M y) := rc4_QB hyB
  have hIi := rc4_cI_gt H
  intro hV
  rcases rc4_V_iff.1 hV with h | h | h | h | h | h | h
  · rw [H.inv.ea] at h
    obtain ⟨x0, ⟨hx0A, h1, -⟩, rfl | rfl⟩ := rc4_ep_edgeOf h
    · rw [hx0A] at hyB; cases hyB
    · rw [hM x0] at hax; omega
  · rw [H.inv.eb] at h
    obtain ⟨x0, ⟨hx0B, -, h2⟩, rfl | rfl⟩ := rc4_ep_edgeOf h
    · rw [hQy] at h2; omega
    · rw [hM x0, hx0B] at hxA; cases hxA
  · exact hyz h
  · obtain ⟨x0, ⟨hx0A, -, h2⟩, rfl | rfl⟩ := rc4_ep_edgeOf (p := fun x =>
      F.isA x = true ∧ F.a x ≤ cI F M s ∧ cI F M s < Q F M x) h
    · rw [hx0A] at hyB; cases hyB
    · rw [rc4_QA hx0A] at h2; omega
  · obtain ⟨x0, ⟨hx0A, -, -, h4, -⟩, rfl | rfl⟩ := rc4_ep_edgeOf h
    · rw [hx0A] at hyB; cases hyB
    · omega
  · obtain ⟨x0, ⟨hx0A, -, h3, -⟩, rfl | rfl⟩ := rc4_ep_edgeOf h
    · rw [hx0A] at hyB; cases hyB
    · rw [h3] at hyB; cases hyB
  · obtain ⟨x0, ⟨hx0A, -, -, h3, -⟩, rfl | rfl⟩ := rc4_ep_edgeOf h
    · rw [hx0A] at hyB; cases hyB
    · rw [h3] at hyB; cases hyB
theorem rc4_caseQS (H : StepHyp F M s) {y : Fin n} (hy : y ∈ rc4QS F M s) :
    M y ∈ batchU F s (cI F M s) (cF F M s) ∧ y ∉ batchActual F s (cI F M s) (cF F M s) := by
  obtain ⟨⟨hyB, hay, hxA, hbx, hax⟩, -⟩ := rc4_memQS.1 hy
  have hyV := rc4_QS_notV H hy
  refine ⟨rc4_memU.2 ⟨rc4_memW.2 ⟨hxA, Or.inl ⟨hbx, hax⟩, rc4_notV_M H hyV⟩, hbx⟩, ?_⟩
  rw [rc4_memBA, rc4_memW, rc4_memJ, rc4_memD]
  rintro (⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩)
  · rw [hyB] at h; cases h
  · omega
  · omega
theorem rc4_caseQS' (H : StepHyp F M s) {x : Fin n} (hx : x ∈ rc4QS' F M s) :
    x ∈ batchU F s (cI F M s) (cF F M s) ∧ M x ∉ batchActual F s (cI F M s) (cF F M s) ∧
      M x ∉ rc4QS F M s := by
  have hM : Function.Involutive M := H.sol.1.1
  obtain ⟨⟨hxA, hbx, hyB, hayI, hby⟩, hxz⟩ := rc4_memQS'.1 hx
  have hIi := rc4_cI_gt H
  have hQx : Q F M x = cI F M s := by rw [rc4_QA hxA, hayI]
  have hax : s.i < F.a x := by
    by_contra hc
    push Not at hc
    have hea : x ∈ endpoints (optEdges s.ea) := by
      rw [H.inv.ea]; exact rc4_in_ownA H.sol ⟨hxA, hc, by rw [hQx]; exact hIi⟩
    have hin : x ∈ endpoints (inputEdges s) := by
      unfold inputEdges endpoints at *
      simp only [Finset.union_biUnion, Finset.mem_union]
      exact Or.inl (Or.inl hea)
    exact hxz (rc4_in_ctz H ⟨hxA, by omega, hyB, hayI, hby, Or.inr hin⟩)
  have hxV : x ∉ endpoints (cF F M s) := by
    intro hV
    rcases rc4_V_iff.1 hV with h | h | h | h | h | h | h
    · rw [H.inv.ea] at h
      obtain ⟨x0, ⟨hx0A, h1, -⟩, rfl | rfl⟩ := rc4_ep_edgeOf h
      · omega
      · rw [hM x0, hx0A] at hyB; cases hyB
    · rw [H.inv.eb] at h
      obtain ⟨x0, ⟨hx0B, h1, -⟩, rfl | rfl⟩ := rc4_ep_edgeOf h
      · rw [hx0B] at hxA; cases hxA
      · rw [hM x0] at hby; omega
    · obtain ⟨e, he, hv⟩ := rc4_ep_opt.1 h
      obtain ⟨x0, hx0B, hbx0, -, -, -, rfl⟩ := H.inv.z1 e he
      rcases (rc4_ord_ends x0 (M x0) x).1 hv with rfl | rfl
      · rw [hx0B] at hxA; cases hxA
      · rw [hM x0] at hby; omega
    · obtain ⟨x0, ⟨hx0A, -, h2⟩, rfl | rfl⟩ := rc4_ep_edgeOf (p := fun x =>
        F.isA x = true ∧ F.a x ≤ cI F M s ∧ cI F M s < Q F M x) h
      · omega
      · rw [hM x0, hx0A] at hyB; cases hyB
    · exact hxz h
    · obtain ⟨x0, ⟨hx0A, -, h3, -⟩, rfl | rfl⟩ := rc4_ep_edgeOf h
      · rw [h3] at hyB; cases hyB
      · rw [hM x0, hx0A] at hyB; cases hyB
    · obtain ⟨x0, ⟨hx0A, -, -, h3, -⟩, rfl | rfl⟩ := rc4_ep_edgeOf h
      · rw [h3] at hyB; cases hyB
      · rw [hM x0, hx0A] at hyB; cases hyB
  refine ⟨rc4_memU.2 ⟨rc4_memW.2 ⟨hxA, Or.inl ⟨hbx, hax⟩, hxV⟩, hbx⟩, ?_, ?_⟩
  · rw [rc4_memBA, rc4_memW, rc4_memJ, rc4_memD]
    rintro (⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩)
    · rw [hyB] at h; cases h
    · omega
    · omega
  · intro h
    obtain ⟨⟨-, h2, -⟩, -⟩ := rc4_memQS.1 h
    omega
end
noncomputable def rc4Mk {q0 q1 : ℕ} (M : Fin n → Fin n) (BA QS QS' : Finset (Fin n))
    (e0 : Fin q0 ≃ {x // x ∈ QS}) (e1 : Fin q1 ≃ {x // x ∈ QS'}) :
    {v // v ∈ BA} ⊕ (Fin q0 ⊕ Fin q1) → {v // v ∈ BA} ⊕ (Fin q0 ⊕ Fin q1)
  | .inl x => if h : M x.1 ∈ BA then .inl ⟨M x.1, h⟩
      else if h' : M x.1 ∈ QS then .inr (.inl (e0.symm ⟨M x.1, h'⟩))
      else if h'' : x.1 ∈ QS' then .inr (.inr (e1.symm ⟨x.1, h''⟩)) else .inl x
  | .inr (.inl k) => if h : M (e0 k).1 ∈ BA then .inl ⟨_, h⟩ else .inr (.inl k)
  | .inr (.inr k) => if h : (e1 k).1 ∈ BA then .inl ⟨_, h⟩ else .inr (.inr k)
section Mk
variable {q0 q1 : ℕ} {M : Fin n → Fin n} {BA QS QS' : Finset (Fin n)}
  {e0 : Fin q0 ≃ {x // x ∈ QS}} {e1 : Fin q1 ≃ {x // x ∈ QS'}}
theorem rc4Mk_ba {x : {v // v ∈ BA}} (h : M x.1 ∈ BA) :
    rc4Mk M BA QS QS' e0 e1 (.inl x) = .inl ⟨M x.1, h⟩ := by
  simp only [rc4Mk, dif_pos h]
theorem rc4Mk_qs {x : {v // v ∈ BA}} (h : M x.1 ∉ BA) (h' : M x.1 ∈ QS) :
    rc4Mk M BA QS QS' e0 e1 (.inl x) = .inr (.inl (e0.symm ⟨M x.1, h'⟩)) := by
  simp only [rc4Mk, dif_neg h, dif_pos h']
theorem rc4Mk_qs' {x : {v // v ∈ BA}} (h : M x.1 ∉ BA) (h' : M x.1 ∉ QS) (h'' : x.1 ∈ QS') :
    rc4Mk M BA QS QS' e0 e1 (.inl x) = .inr (.inr (e1.symm ⟨x.1, h''⟩)) := by
  simp only [rc4Mk, dif_neg h, dif_neg h', dif_pos h'']
theorem rc4Mk_tok {k : Fin q0} (h : M (e0 k).1 ∈ BA) :
    rc4Mk M BA QS QS' e0 e1 (.inr (.inl k)) = .inl ⟨_, h⟩ := by
  simp only [rc4Mk, dif_pos h]
theorem rc4Mk_syn {k : Fin q1} (h : (e1 k).1 ∈ BA) :
    rc4Mk M BA QS QS' e0 e1 (.inr (.inr k)) = .inl ⟨_, h⟩ := by
  simp only [rc4Mk, dif_pos h]
theorem rc4Mk_perfect (hM : Function.Involutive M) (hfix : ∀ x, M x ≠ x)
    (h1 : ∀ x ∈ BA, M x ∈ BA ∨ M x ∈ QS ∨ x ∈ QS')
    (h2 : ∀ y ∈ QS, M y ∈ BA ∧ y ∉ BA)
    (h3 : ∀ x ∈ QS', x ∈ BA ∧ M x ∉ BA ∧ M x ∉ QS) :
    IsPerfectMatching (rc4Mk M BA QS QS' e0 e1) := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rcases v with x | k | k
    · by_cases hb : M x.1 ∈ BA
      · rw [rc4Mk_ba hb, rc4Mk_ba (by simp only [hM x.1]; exact x.2)]
        congr 1; exact Subtype.ext (hM x.1)
      by_cases hq : M x.1 ∈ QS
      · rw [rc4Mk_qs hb hq]
        have hk : M (e0 (e0.symm ⟨M x.1, hq⟩)).1 ∈ BA := by
          simp only [Equiv.apply_symm_apply, hM x.1]; exact x.2
        rw [rc4Mk_tok hk]
        congr 1; exact Subtype.ext (by simp [hM x.1])
      have hq' : x.1 ∈ QS' := by
        rcases h1 x.1 x.2 with h | h | h
        · exact absurd h hb
        · exact absurd h hq
        · exact h
      rw [rc4Mk_qs' hb hq hq', rc4Mk_syn (by simp only [Equiv.apply_symm_apply]; exact x.2)]
      congr 1; exact Subtype.ext (by simp)
    · have hy := (e0 k).2
      obtain ⟨hyb, hyn⟩ := h2 _ hy
      rw [rc4Mk_tok hyb]
      have hb : M (M (e0 k).1) ∉ BA := by rw [hM]; exact hyn
      have hq : M (M (e0 k).1) ∈ QS := by rw [hM]; exact hy
      rw [rc4Mk_qs (x := ⟨_, hyb⟩) hb hq]
      congr 2
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext (by simp [hM _])
    · have hx := (e1 k).2
      obtain ⟨hxb, hyb, hyq⟩ := h3 _ hx
      rw [rc4Mk_syn hxb, rc4Mk_qs' (x := ⟨_, hxb⟩) hyb hyq hx]
      congr 2
      rw [Equiv.symm_apply_eq]
  · rcases v with x | k | k
    · by_cases hb : M x.1 ∈ BA
      · rw [rc4Mk_ba hb]
        intro h
        exact hfix x.1 (congrArg Subtype.val (Sum.inl.inj h))
      by_cases hq : M x.1 ∈ QS
      · rw [rc4Mk_qs hb hq]; exact Sum.inr_ne_inl
      have hq' : x.1 ∈ QS' := by
        rcases h1 x.1 x.2 with h | h | h
        · exact absurd h hb
        · exact absurd h hq
        · exact h
      rw [rc4Mk_qs' hb hq hq']; exact Sum.inr_ne_inl
    · rw [rc4Mk_tok (h2 _ (e0 k).2).1]; exact Sum.inl_ne_inr
    · rw [rc4Mk_syn (h3 _ (e1 k).2).1]; exact Sum.inl_ne_inr
end Mk
section KF
variable {F : Instance ℤ n} {s : BatchState n} {t : ℤ} {E : Finset (ActualEdge n)} {qp : ℕ}
theorem rc4_kind_act {x : {v // v ∈ batchActual F s t E}} :
    (kernelOf F s t E qp).kind (.inl x) = .active ↔ x.1 ∈ batchW F s t E := by
  unfold kernelOf; dsimp only; split_ifs with h1 <;> simp [h1]
theorem rc4_kind_opt {x : {v // v ∈ batchActual F s t E}} (hW : x.1 ∉ batchW F s t E) :
    (kernelOf F s t E qp).kind (.inl x) = .optional ↔ x.1 ∈ batchJ F s E := by
  unfold kernelOf; dsimp only; split_ifs <;> simp_all
theorem rc4_kind_inr {k : Fin s.q ⊕ Fin qp} : (kernelOf F s t E qp).kind (.inr k) = .token := by
  unfold kernelOf; rfl
theorem rc4_marked_inl {x : {v // v ∈ batchActual F s t E}} :
    (kernelOf F s t E qp).marked (.inl x) = true ↔ x.1 ∈ batchU F s t E := by
  unfold kernelOf; simp
theorem rc4_r_inl {x : {v // v ∈ batchActual F s t E}} :
    (kernelOf F s t E qp).r (.inl x) = F.a x.1 := by
  unfold kernelOf; rfl
theorem rc4_r_tok {k : Fin s.q} : (kernelOf F s t E qp).r (.inr (.inl k)) = s.i := by
  unfold kernelOf; rfl
theorem rc4_r_syn {k : Fin qp} : (kernelOf F s t E qp).r (.inr (.inr k)) = t := by
  unfold kernelOf; rfl
theorem rc4_c_inl {x : {v // v ∈ batchActual F s t E}} :
    (kernelOf F s t E qp).c (.inl x) = batchCap F t E x.1 := by
  unfold kernelOf; rfl
end KF
section Main
variable {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n}
theorem rc4_U_BA {t : ℤ} {E : Finset (ActualEdge n)} {x : Fin n} (h : x ∈ batchU F s t E) :
    x ∈ batchActual F s t E :=
  rc4_memBA.2 (Or.inl (rc4_memU.1 h).1)
theorem step_kernel' (H : StepHyp F M s)
    (hAQ : ∀ v ∈ endpoints (cF F M s), actualQ F (cF F M s) v = Q F M v)
    (hcov : rc4Cov F M s) :
    ∃ K, KSolution (kernelOf F s (cI F M s) (cF F M s) (cnext F M s).q) K := by
  classical
  have hM : Function.Involutive M := H.sol.1.1
  have hq : s.q = (rc4QS F M s).card := H.inv.q
  have hq' : (cnext F M s).q = (rc4QS' F M s).card := rfl
  let e0 : Fin s.q ≃ {x // x ∈ rc4QS F M s} := (finCongr hq).trans (rc4QS F M s).equivFin.symm
  let e1 : Fin (cnext F M s).q ≃ {x // x ∈ rc4QS' F M s} :=
    (finCongr hq').trans (rc4QS' F M s).equivFin.symm
  set BA := batchActual F s (cI F M s) (cF F M s) with hBA
  set K := kernelOf F s (cI F M s) (cF F M s) (cnext F M s).q with hK
  have h1 : ∀ x ∈ BA, M x ∈ BA ∨ M x ∈ rc4QS F M s ∨ x ∈ rc4QS' F M s := by
    intro x hx
    rcases rc4_memBA.1 hx with hW | hJ | hD
    · rcases rc4_caseW H hcov hW with h | ⟨-, h | h | h | h⟩
      · exact Or.inl (rc4_memBA.2 (Or.inl h))
      · exact Or.inl (rc4_memBA.2 (Or.inr (Or.inl h)))
      · exact Or.inl (rc4_memBA.2 (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases rc4_caseJ H hJ with h | h
      · exact Or.inl (rc4_U_BA h)
      · exact Or.inl (rc4_memBA.2 (Or.inr (Or.inl h)))
    · exact Or.inl (rc4_U_BA (rc4_caseD H hD))
  have h2 : ∀ y ∈ rc4QS F M s, M y ∈ BA ∧ y ∉ BA := fun y hy =>
    ⟨rc4_U_BA (rc4_caseQS H hy).1, (rc4_caseQS H hy).2⟩
  have h3 : ∀ x ∈ rc4QS' F M s, x ∈ BA ∧ M x ∉ BA ∧ M x ∉ rc4QS F M s := fun x hx =>
    ⟨rc4_U_BA (rc4_caseQS' H hx).1, (rc4_caseQS' H hx).2⟩
  have hr : ∀ x : {v // v ∈ BA},
      K.r (rc4Mk M BA (rc4QS F M s) (rc4QS' F M s) e0 e1 (.inl x)) = F.a (M x.1) := by
    intro x
    by_cases hb : M x.1 ∈ BA
    · rw [rc4Mk_ba hb, rc4_r_inl]
    by_cases hqs : M x.1 ∈ rc4QS F M s
    · rw [rc4Mk_qs hb hqs, rc4_r_tok]
      exact ((rc4_memQS.1 hqs).1.2.1).symm
    have hq3 : x.1 ∈ rc4QS' F M s := by
      rcases h1 x.1 x.2 with h | h | h
      · exact absurd h hb
      · exact absurd h hqs
      · exact h
    rw [rc4Mk_qs' hb hqs hq3, rc4_r_syn]
    exact ((rc4_memQS'.1 hq3).1.2.2.2.1).symm
  have hmark : ∀ x : {v // v ∈ BA}, x.1 ∈ batchW F s (cI F M s) (cF F M s) →
      M x.1 ∉ batchW F s (cI F M s) (cF F M s) → x.1 ∈ batchU F s (cI F M s) (cF F M s) := by
    intro x hW hn
    rcases rc4_caseW H hcov hW with h | ⟨h, -⟩
    · exact absurd h hn
    · exact h
  have hWA : ∀ y, y ∈ batchW F s (cI F M s) (cF F M s) → F.isA y = true :=
    fun y h => (rc4_memW.1 h).1
  refine ⟨rc4Mk M BA (rc4QS F M s) (rc4QS' F M s) e0 e1,
    rc4Mk_perfect hM H.sol.1.2 h1 h2 h3, ?_, ?_, ?_⟩
  · 
    intro v
    rcases v with x | k | k
    · by_cases hW : x.1 ∈ batchW F s (cI F M s) (cF F M s)
      · by_cases hb : M x.1 ∈ BA
        · rw [rc4Mk_ba hb]
          by_cases hW' : M x.1 ∈ batchW F s (cI F M s) (cF F M s)
          · left; exact ⟨rc4_kind_act.2 hW, rc4_kind_act.2 hW'⟩
          · right; left
            exact ⟨rc4_kind_act.2 hW, rc4_marked_inl.2 (hmark x hW hW'),
              fun h => hW' (rc4_kind_act.1 h)⟩
        · have hnW : M x.1 ∉ batchW F s (cI F M s) (cF F M s) := fun h =>
            hb (rc4_memBA.2 (Or.inl h))
          right; left
          refine ⟨rc4_kind_act.2 hW, rc4_marked_inl.2 (hmark x hW hnW), ?_⟩
          by_cases hqs : M x.1 ∈ rc4QS F M s
          · rw [rc4Mk_qs hb hqs, rc4_kind_inr]; simp
          · have hq3 : x.1 ∈ rc4QS' F M s := by
              rcases h1 x.1 x.2 with h | h | h
              · exact absurd h hb
              · exact absurd h hqs
              · exact h
            rw [rc4Mk_qs' hb hqs hq3, rc4_kind_inr]; simp
      · by_cases hJ : x.1 ∈ batchJ F s (cF F M s)
        · rcases rc4_caseJ H hJ with h | h
          · rw [rc4Mk_ba (rc4_U_BA h)]
            right; right; left
            exact ⟨rc4_kind_act.2 (rc4_memU.1 h).1, rc4_marked_inl.2 h,
              fun h' => hW (rc4_kind_act.1 h')⟩
          · rw [rc4Mk_ba (rc4_memBA.2 (Or.inr (Or.inl h)))]
            right; right; right
            have hnW : M x.1 ∉ batchW F s (cI F M s) (cF F M s) := by
              intro h'
              have h4 := (rc4_memJ.1 h).1
              rw [hWA _ h'] at h4; cases h4
            exact ⟨(rc4_kind_opt hW).2 hJ, (rc4_kind_opt hnW).2 h⟩
        · have hD : x.1 ∈ batchD F s (cI F M s) (cF F M s) := by
            rcases rc4_memBA.1 x.2 with h | h | h
            · exact absurd h hW
            · exact absurd h hJ
            · exact h
          have h := rc4_caseD H hD
          rw [rc4Mk_ba (rc4_U_BA h)]
          right; right; left
          exact ⟨rc4_kind_act.2 (rc4_memU.1 h).1, rc4_marked_inl.2 h,
            fun h' => hW (rc4_kind_act.1 h')⟩
    · have h := (rc4_caseQS H (e0 k).2).1
      rw [rc4Mk_tok (rc4_U_BA h)]
      right; right; left
      exact ⟨rc4_kind_act.2 (rc4_memU.1 h).1, rc4_marked_inl.2 h, by rw [rc4_kind_inr]; simp⟩
    · have h := (rc4_caseQS' H (e1 k).2).1
      rw [rc4Mk_syn (rc4_U_BA h)]
      right; right; left
      exact ⟨rc4_kind_act.2 (rc4_memU.1 h).1, rc4_marked_inl.2 h, by rw [rc4_kind_inr]; simp⟩
  · 
    intro w hw
    rcases w with x | k
    swap
    · rw [rc4_kind_inr] at hw; cases hw
    have hW := rc4_kind_act.1 hw
    obtain ⟨hxA, hreg, hxV⟩ := rc4_memW.1 hW
    have hQx : Q F M x.1 = F.a (M x.1) := rc4_QA hxA
    rw [hr, rc4_c_inl]
    unfold batchCap
    refine le_min (le_min ?_ ?_) (Finset.le_inf fun f hf => ?_)
    · have := rc4_W_Q H hxA hxV hreg
      rw [hQx] at this
      exact WithTop.coe_le_coe.2 this
    · have := H.sol.2.1 x.1
      rwa [hQx] at this
    · split_ifs with hc
      · rw [hAQ f hf] at hc
        refine WithTop.coe_le_coe.2 (not_lt.1 fun hlt => ?_)
        refine rc4_noblock H.sol (u := x.1) (v := f) (fun h => hxV (h ▸ hf)) ?_ hc
        rw [rc4_rA hxA, hQx]; exact hlt
      · exact le_top
  · 
    intro u v huv hu hv
    rcases u with x | k
    swap
    · rw [rc4_kind_inr] at hu; cases hu
    rcases v with y | k
    swap
    · rw [rc4_kind_inr] at hv; cases hv
    have hxA := hWA _ (rc4_kind_act.1 hu)
    have hyA := hWA _ (rc4_kind_act.1 hv)
    rw [hr, hr, rc4_r_inl, rc4_r_inl]
    rintro ⟨h1', h2'⟩
    have hne : x.1 ≠ y.1 := fun h => huv (congrArg Sum.inl (Subtype.ext h))
    refine rc4_noblock H.sol hne ?_ ?_
    · rw [rc4_rA hxA, rc4_QA hxA]; exact h1'
    · rw [rc4_rA hyA, rc4_QA hyA]; exact h2'
end Main
end WSR.RC
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.RC
open TwoMasterRoommates.Capped
variable {n : ℕ}
theorem rc6_init_cov {I : Instance ℤ n} (hd : Dense I) (M : Fin n → Fin n) :
    rc4Cov (localInstance I (init I)) M (init I) := by
  intro x hx
  exfalso
  have ha := dense_nonneg hd.1 x
  have hb := dense_nonneg hd.2 x
  change I.a x ≤ -1 ∨ I.b x < -1 at hx
  omega
section
variable {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n}
theorem rc6_ep_l {E1 E2 : Finset (ActualEdge n)} {v : Fin n} (h : v ∈ endpoints E1) :
    v ∈ endpoints (E1 ∪ E2) := by
  obtain ⟨e, he, hv⟩ := rc4_mem_endpoints.1 h
  exact rc4_mem_endpoints.2 ⟨e, Finset.mem_union_left _ he, hv⟩
theorem rc6_ep_r {E1 E2 : Finset (ActualEdge n)} {v : Fin n} (h : v ∈ endpoints E2) :
    v ∈ endpoints (E1 ∪ E2) := by
  obtain ⟨e, he, hv⟩ := rc4_mem_endpoints.1 h
  exact rc4_mem_endpoints.2 ⟨e, Finset.mem_union_right _ he, hv⟩
theorem rc6_inT_cF (e : ActualEdge n)
    (he : e ∈ optEdges s.eb ∪ optEdges (cteb F M s) ∪ optEdges (ctz F M s)) : e ∈ cF F M s := by
  unfold cF inputEdges
  simp only [Finset.mem_union] at he ⊢
  tauto
theorem rc6_mate_in (H : StepHyp F M s) {v : Fin n}
    (h : v ∈ endpoints (optEdges s.eb ∪ optEdges (cteb F M s) ∪ optEdges (ctz F M s))) :
    M v ∈ endpoints (optEdges s.eb ∪ optEdges (cteb F M s) ∪ optEdges (ctz F M s)) := by
  obtain ⟨e, he, hv⟩ := rc4_mem_endpoints.1 h
  have hm := rc4_medge H e (rc6_inT_cF e he)
  refine rc4_mem_endpoints.2 ⟨e, he, ?_⟩
  rcases hv with rfl | rfl
  · right; exact hm.1
  · left; exact hm.2
theorem rc6_step_cov (H : StepHyp F M s) (hcov : rc4Cov F M s) :
    rc4Cov F.swap M (cnext F M s) := by
  classical
  intro x hx
  change F.b x ≤ s.j ∨ F.a x < cI F M s at hx
  change (F.b (M x) ≤ s.j ∨ F.a (M x) < cI F M s) ∨
    x ∈ endpoints (optEdges s.eb ∪ optEdges (cteb F M s) ∪ optEdges (ctz F M s)) ∨
    x ∈ qset F.swap M s.j (cI F M s) ∨
    M x ∈ hset F.swap M s.j (cI F M s) \
      endpoints (optEdges s.eb ∪ optEdges (cteb F M s) ∪ optEdges (ctz F M s))
  have hM : Function.Involutive M := H.sol.1.1
  by_cases hy : F.b (M x) ≤ s.j ∨ F.a (M x) < cI F M s
  · exact Or.inl hy
  push Not at hy
  obtain ⟨hyb, hya⟩ := hy
  have hj : s.j ≠ maxRank F.b := fun h => by
    have := le_maxRank F.b (M x); omega
  have hgtI := rc4_cI_gt H
  right
  cases hxA : F.isA x with
  | true =>
    by_cases hgt : cI F M s < F.a (M x)
    · by_cases hax : F.a x ≤ cI F M s
      · left
        have := rc4_in_ownA H.sol (c := cI F M s) (x := x)
          ⟨hxA, hax, by rw [rc4_QA hxA]; exact hgt⟩
        exact rc6_ep_l (rc6_ep_r this)
      · exfalso
        have hbx : F.b x ≤ s.j := by omega
        have := rc4_cI_noWA (M := M) hxA (by omega) hbx
        rw [rc4_QA hxA] at this; omega
    · have hyI : F.a (M x) = cI F M s := by omega
      cases hyA : F.isA (M x) with
      | true =>
        have hmem : M x ∈ hset F.swap M s.j (cI F M s) := by
          simp only [hset, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simp [Instance.swap, hyA], hyI, hyb, ?_⟩
          change F.b (M (M x)) ≤ s.j ∨ F.a (M (M x)) < cI F M s
          rw [hM x]; exact hx
        by_cases hin : M x ∈ endpoints (optEdges s.eb ∪ optEdges (cteb F M s) ∪ optEdges (ctz F M s))
        · left
          have := rc6_mate_in H hin
          rwa [hM x] at this
        · right; right
          exact Finset.mem_sdiff.2 ⟨hmem, hin⟩
      | false =>
        by_cases hbx : F.b x = s.j
        · right; left
          simp only [qset, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simp [Instance.swap, hxA], hbx, by simp [Instance.swap, hyA], hyI, hyb⟩
        by_cases hbx' : s.j < F.b x
        · left
          have hax : F.a x < cI F M s := by omega
          exact rc6_ep_r (rc4_in_ctz H ⟨hxA, hax, hyA, hyI, hyb, Or.inl hbx'⟩)
        have hbl : F.b x < s.j := by omega
        by_cases hai : s.i < F.a x
        · exfalso
          have := H.inv.wrongA x hxA hai hbl
          rw [rc4_QA hxA] at this; omega
        · rcases hcov x (Or.inl (by omega)) with h | h | h | h
          · exfalso; omega
          · left
            exact rc6_ep_r (rc4_in_ctz H ⟨hxA, by omega, hyA, hyI, hyb, Or.inr h⟩)
          · exfalso
            simp only [qset, Finset.mem_filter, Finset.mem_univ, true_and] at h
            rw [hxA] at h; exact absurd h.1 (by simp)
          · exfalso
            rw [H.inv.h] at h
            simp only [hset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
              true_and] at h
            omega
  | false =>
    by_cases hbx : F.b x ≤ s.j
    · left
      have := rc4_in_ownB H.sol (c := s.j) (x := x) ⟨hxA, hbx, by rw [rc4_QB hxA]; exact hyb⟩
      rw [← H.inv.eb] at this
      exact rc6_ep_l (rc6_ep_l this)
    · exfalso
      have hax : F.a x < cI F M s := by omega
      by_cases hai : s.i < F.a x
      · obtain ⟨z, hzA, hz1, hz2, hz3⟩ := rc4_cI_min (M := M) hj hai hax
        have hxz : x ≠ z := by
          intro h; rw [h, hzA] at hxA; exact absurd hxA (by simp)
        refine rc4_noblock H.sol hxz ?_ ?_
        · rw [rc4_rB hxA, rc4_QB hxA]; omega
        · rw [rc4_rA hzA]; exact hz3
      · have := H.inv.wrongB x hxA (by omega) (by omega)
        rw [rc4_QB hxA] at this; omega
end
end WSR.RC
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.RC
open TwoMasterRoommates.Capped
variable {n : ℕ} {F : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n}
theorem cI_bounds (H : StepHyp F M s) : s.i < cI F M s ∧ cI F M s ≤ maxRank F.a := by
  classical
  have hlt := H.lt
  unfold cI
  split
  · exact ⟨hlt, le_rfl⟩
  · refine ⟨by omega, ?_⟩
    by_contra hc
    push Not at hc
    have hk : 0 < Nat.find (cutOK_ex F M s) := by omega
    have := Nat.find_min (cutOK_ex F M s) (m := Nat.find (cutOK_ex F M s) - 1) (by omega)
    apply this
    left
    have : ((Nat.find (cutOK_ex F M s) - 1 : ℕ) : ℤ) = (Nat.find (cutOK_ex F M s) : ℤ) - 1 := by
      omega
    rw [this]; omega
theorem step_bounds (H : StepHyp F M s) :
    StateBounds F s ∧ s.i < cI F M s ∧ cI F M s ≤ maxRank F.a ∧ (cnext F M s).q ≤ n := by
  classical
  have hv := H.inv
  obtain ⟨h1, h2⟩ := cI_bounds H
  refine ⟨⟨hv.i_lo, hv.i_hi, hv.j_lo, hv.j_hi, ?_, hv.hcard, ?_⟩, h1, h2, ?_⟩
  · rw [hv.q]; exact le_trans (Finset.card_le_univ _) (by simp)
  · intro v hvh
    rw [hv.h] at hvh
    simp only [hset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hvh
    refine ⟨hvh.1.1, ?_⟩
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hvh.1.2.1, hvh.1.2.2.1⟩
  · exact le_trans (Finset.card_le_univ _) (by simp)
theorem mem_optEdges {o : Option (ActualEdge n)} {e : ActualEdge n} :
    e ∈ optEdges o ↔ o = some e := by
  unfold optEdges; cases o <;> simp [eq_comm]
theorem ord_medge {M : Fin n → Fin n} (hM : Function.Involutive M) (x : Fin n) :
    M (ord x (M x)).1 = (ord x (M x)).2 ∧ M (ord x (M x)).2 = (ord x (M x)).1 := by
  unfold ord; split
  · exact ⟨rfl, hM x⟩
  · exact ⟨hM x, rfl⟩
theorem edgeOf_medge {M : Fin n → Fin n} (hM : Function.Involutive M) {p : Fin n → Prop}
    {e : ActualEdge n} (he : e ∈ optEdges (edgeOf M p)) : M e.1 = e.2 ∧ M e.2 = e.1 := by
  obtain ⟨x, -, rfl⟩ := edgeOf_some (mem_optEdges.1 he)
  exact ord_medge hM x
theorem step_medge (H : StepHyp F M s) : ∀ e ∈ cF F M s, M e.1 = e.2 ∧ M e.2 = e.1 := by
  have hM : Function.Involutive M := H.sol.1.1
  have hv := H.inv
  intro e he
  simp only [cF, inputEdges, Finset.mem_union] at he
  rcases he with (((((h | h) | h) | h) | h) | h) | h
  · rw [hv.ea] at h; exact edgeOf_medge hM h
  · rw [hv.eb] at h; exact edgeOf_medge hM h
  · obtain ⟨x, -, -, -, -, -, rfl⟩ := hv.z1 e (mem_optEdges.1 h)
    exact ord_medge hM x
  · exact edgeOf_medge hM h
  · exact edgeOf_medge hM h
  · exact edgeOf_medge hM h
  · exact edgeOf_medge hM h
theorem step_class (H : StepHyp F M s) :
    (∀ v ∈ endpoints (cF F M s), F.isA v = true → F.a v ≤ cI F M s →
      cI F M s < actualQ F (cF F M s) v → v ∈ endpoints (optEdges (cteb F M s))) ∧
    (∀ v ∈ endpoints (cF F M s), F.isA v = false → F.b v ≤ s.j →
      s.j < actualQ F (cF F M s) v → v ∈ endpoints (optEdges s.eb)) ∧
    (∀ v ∈ endpoints (cF F M s), F.isA v = true → cI F M s < F.a v → F.b v ≤ s.j →
      actualQ F (cF F M s) v ≤ cI F M s) ∧
    (∀ v ∈ endpoints (cF F M s), F.isA v = false → s.j < F.b v → F.a v ≤ cI F M s →
      s.j < actualQ F (cF F M s) v →
      F.a v = cI F M s ∧ v ∈ endpoints (optEdges (ctz F M s))) ∧
    (∀ v ∈ endpoints (cF F M s), cI F M s < F.a v → s.j < F.b v →
      v ∈ endpoints (optEdges (cteb F M s) ∪ optEdges s.eb)) ∧
    (∀ v ∈ endpoints (cF F M s), F.isA v = false → F.a v = cI F M s → s.j < F.b v →
      v ∈ endpoints (cout F M s)) :=
  step_class' H (step_actualQ H)
theorem step_hand (H : StepHyp F M s) :
    (cnext F M s).h = (terminalA F (cI F M s) s.j ∩ endpoints (cF F M s)) \
      endpoints (cout F M s) ∧
    (cnext F M s).h.card ≤ 2 ∧
    (∀ v ∈ endpoints (cF F M s) \ endpoints (cout F M s),
      inactive F (cF F M s) (cI F M s) s.j v) :=
  step_hand' H (step_actualQ H)
theorem step_pairs (H : StepHyp F M s) :
    (∀ u ∈ endpoints (cF F M s), ∀ v ∈ endpoints (cF F M s), u ≠ v →
      ¬ (F.r u v < actualQ F (cF F M s) u ∧ F.r v u < actualQ F (cF F M s) v)) ∧
    (∀ y ∈ batchJ F s (cF F M s) ∪ batchD F s (cI F M s) (cF F M s), ∀ f ∈ endpoints (cF F M s),
      ¬ (F.r y f < s.j ∧ F.r f y < actualQ F (cF F M s) f)) ∧
    (∀ y ∈ terminalA F (cI F M s) s.j \ endpoints (cF F M s), ∀ f ∈ endpoints (cF F M s),
      ¬ (F.r y f < cI F M s ∧ F.r f y < actualQ F (cF F M s) f)) ∧
    (0 < (cnext F M s).q → ∀ f ∈ endpoints (cF F M s), F.isA f = true →
      ¬ (cI F M s < actualQ F (cF F M s) f ∧ F.b f < s.j)) :=
  step_pairs' H (step_actualQ H)
theorem step_kernel (H : StepHyp F M s) (hcov : rc4Cov F M s) :
    ∃ K, KSolution (kernelOf F s (cI F M s) (cF F M s) (cnext F M s).q) K :=
  step_kernel' H (step_actualQ H) hcov
theorem step_inv (H : StepHyp F M s) : CInvF F.swap M (cnext F M s) :=
  step_inv' H (step_hand H).2.1
theorem step_abatch (H : StepHyp F M s) (hcov : rc4Cov F M s) : ABatch F s (cnext F M s) := by
  obtain ⟨hSB, hlt, hle, hq⟩ := step_bounds H
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := step_struct H
  obtain ⟨c8, c9⟩ := step_qual H
  obtain ⟨c10, c11, c12, c13, c14, c15⟩ := step_class H
  obtain ⟨c16, c17, c18⟩ := step_hand H
  obtain ⟨c19, c20, c21⟩ := step_tokens H
  obtain ⟨c22, c23, c24, c25⟩ := step_pairs H
  have c26 := step_kernel H hcov
  exact ⟨hSB, hlt, hle, rfl, hq, rfl, chl F M s, cht F M s, c1, c2, c3, c4, c5, c6, c7, c8, c9,
    c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26⟩
theorem accept_of_top (hinv : CInvF F M s) (hi : s.i = maxRank F.a) :
    s.q = 0 ∧ s.ea = none ∧ s.eb = none ∧ s.z = none ∧ s.h = ∅ := by
  classical
  have hj := hinv.top hi
  have hea : s.ea = none := by
    rw [hinv.ea]; unfold ownA; apply edgeOf_none
    rintro x ⟨hx, -, h2⟩
    rw [Q_eq, hx, if_pos rfl, hi] at h2
    exact absurd (le_maxRank F.a (M x)) (not_le.2 h2)
  have heb : s.eb = none := by
    rw [hinv.eb]; unfold ownB; apply edgeOf_none
    rintro x ⟨hx, -, h2⟩
    rw [Q_eq, hx, if_neg (by simp), hj] at h2
    exact absurd (le_maxRank F.b (M x)) (not_le.2 h2)
  have hz : s.z = none := by
    cases hzz : s.z with
    | none => rfl
    | some e =>
      obtain ⟨x, -, -, -, -, h5, -⟩ := hinv.z1 e hzz
      rw [hi] at h5; exact absurd (le_maxRank F.a (M x)) (not_le.2 h5)
  refine ⟨?_, hea, heb, hz, ?_⟩
  · rw [hinv.q]
    apply Finset.card_eq_zero.2
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [qset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have := hx.1.2.2.2.2; rw [hi] at this
    exact absurd (le_maxRank F.a (M x)) (not_le.2 this)
  · rw [hinv.h]
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [hset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have := hx.1.2.2.1; rw [hi] at this
    exact absurd (le_maxRank F.a x) (not_le.2 this)
theorem init_inv {I : Instance ℤ n} (hn : 0 < n) (hd : Dense I) (M : Fin n → Fin n) :
    CInv I M (init I) := by
  classical
  have ha : ∀ x, 0 ≤ I.a x := dense_nonneg hd.1
  have hb : ∀ x, 0 ≤ I.b x := dense_nonneg hd.2
  have hloc : localInstance I (init I) = I := rfl
  unfold CInv; rw [hloc]
  have x0 : Fin n := ⟨0, hn⟩
  have hma : 0 ≤ maxRank I.a := le_trans (ha x0) (le_maxRank _ _)
  have hmb : 0 ≤ maxRank I.b := le_trans (hb x0) (le_maxRank _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [init]
  · show (-1 : ℤ) ≤ _; omega
  · simp [init]
  · show (-1 : ℤ) ≤ _; omega
  · intro h; exfalso; change (-1 : ℤ) = _ at h; omega
  · symm; unfold ownA; apply edgeOf_none
    rintro x ⟨-, h1, -⟩; have := ha x; change I.a x ≤ -1 at h1; omega
  · symm; unfold ownB; apply edgeOf_none
    rintro x ⟨-, h1, -⟩; have := hb x; change I.b x ≤ -1 at h1; omega
  · intro e he; cases he
  · intro x _ h1; have := hb x; change I.b x < -1 at h1; omega
  · symm
    apply Finset.card_eq_zero.2
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [qset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have h4 : I.b (M x) = -1 := hx.1.2.2.2.1
    have := hb (M x); omega
  · symm
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [hset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have h4 : I.b x = -1 := hx.1.2.1
    have := hb x; omega
  · intro x _ _ h2; have := ha x; change I.a x ≤ -1 at h2; omega
  · intro x _ _ h2; have := hb x; change I.b x < -1 at h2; omega
  · simp [init]
theorem step_frame {I : Instance ℤ n} {M : Fin n → Fin n} {s : BatchState n}
    (hsol : IsSolution I M) (hnf : NormalForm I M) (hd : Dense I) (hinv : CInv I M s)
    (hcov : rc4Cov (localInstance I s) M s)
    (hlt : s.i < maxRank (localInstance I s).a) :
    BatchArc I s (cnext (localInstance I s) M s) ∧ CInv I M (cnext (localInstance I s) M s) ∧
      rc4Cov (localInstance I (cnext (localInstance I s) M s)) M (cnext (localInstance I s) M s) ∧
      s.i < (cnext (localInstance I s) M s).j := by
  have H : StepHyp (localInstance I s) M s :=
    ⟨loc_sol hsol s, loc_nf hnf s, loc_dense hd s, hinv, hlt⟩
  refine ⟨⟨rfl, step_abatch H hcov⟩, ?_, ?_, (step_bounds H).2.1⟩
  · unfold CInv
    rw [loc_arc I (t := cnext (localInstance I s) M s) rfl]
    exact step_inv H
  · rw [loc_arc I (t := cnext (localInstance I s) M s) rfl]
    exact rc6_step_cov H hcov
theorem reach_from {I : Instance ℤ n} {M : Fin n → Fin n}
    (hsol : IsSolution I M) (hnf : NormalForm I M) (hd : Dense I) :
    ∀ (k : ℕ) (s : BatchState n), (maxRank I.a + maxRank I.b - s.i - s.j).toNat ≤ k →
      CInv I M s → rc4Cov (localInstance I s) M s →
      ∃ s', Accepting I s' ∧ Relation.ReflTransGen (BatchArc I) s s' := by
  intro k
  induction k with
  | zero =>
    intro s hk hinv _
    have h1 := hinv.i_hi; have h2 := hinv.j_hi; have h3 := loc_sum I s
    have hi : s.i = maxRank (localInstance I s).a := by omega
    exact ⟨s, ⟨hi, hinv.top hi, accept_of_top hinv hi⟩, Relation.ReflTransGen.refl⟩
  | succ k ih =>
    intro s hk hinv hcov
    by_cases hlt : s.i < maxRank (localInstance I s).a
    · obtain ⟨harc, hinv', hcov', hgt⟩ := step_frame hsol hnf hd hinv hcov hlt
      have hti : (cnext (localInstance I s) M s).i = s.j := rfl
      obtain ⟨s', hacc, hreach⟩ := ih _ (by omega) hinv' hcov'
      exact ⟨s', hacc, Relation.ReflTransGen.head harc hreach⟩
    · have hi : s.i = maxRank (localInstance I s).a := le_antisymm hinv.i_hi (not_lt.1 hlt)
      exact ⟨s, ⟨hi, hinv.top hi, accept_of_top hinv hi⟩, Relation.ReflTransGen.refl⟩
end WSR.RC
namespace WSR
open TwoMasterRoommates.Capped
theorem reach_complete {n : ℕ} (hn : 0 < n) (heven : Even n) (I : Instance ℤ n) (hd : Dense I)
    (M : Fin n → Fin n) (hM : IsSolution I M) :
    ∃ s, Accepting I s ∧ Relation.ReflTransGen (BatchArc I) (init I) s := by
  obtain ⟨M', hM', -, -, -, hnf⟩ := lemma_B_2 I M hM
  exact RC.reach_from hM' hnf hd _ (init I) le_rfl (RC.init_inv hn hd M') (RC.rc6_init_cov hd M')
end WSR
open TwoMasterRoommates.Capped in
theorem solution {n : ℕ} (hn : 0 < n) (heven : Even n)
    (I : Instance ℤ n) (hd : Dense I) :
    (∃ M, IsSolution I M) ↔
      ∃ s, Accepting I s ∧ Relation.ReflTransGen (BatchArc I) (init I) s :=
  ⟨fun ⟨M, hM⟩ => WSR.reach_complete hn heven I hd M hM,
   fun ⟨s, ha, hr⟩ => WSR.reach_sound I hd s hr ha⟩
