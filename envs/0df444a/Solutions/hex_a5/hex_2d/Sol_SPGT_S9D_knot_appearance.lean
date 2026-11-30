-- Prove2me | solution 1 for SPGT.S9D.knot_appearance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:44:11.984528+00:00
-- url     : https://prove2.me/submissions/1c81cd65-ec01-4d9f-b578-f9e0721e99b1

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_fd.hex_d2.Def_SPGT_S9D

open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit SPGT

namespace SPGT.S9D.Aux

variable {V : Type*}

theorem ip_single (G : SimpleGraph V) (x : V) : IsInducedPath G [x] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_singleton] at hi hj
  have : i.val = 0 := by omega
  have : j.val = 0 := by omega
  simp [List.get_eq_getElem, *]

theorem ip_rev {G : SimpleGraph V} {P : List V} (h : IsInducedPath G P) :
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

theorem knotR_val (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ : V) :
    knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 0 1 = P₁ ∧ knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 1 0 = P₁.reverse ∧
    knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 2 3 = P₂ ∧ knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 3 2 = P₂.reverse ∧
    knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 0 2 = [x₁] ∧ knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 2 0 = [x₁] ∧
    knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 1 3 = [y₁] ∧ knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 3 1 = [y₁] ∧
    knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 0 3 = [x₂] ∧ knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 3 0 = [x₂] ∧
    knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 1 2 = [y₂] ∧ knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 2 1 = [y₂] := by
  simp [knotR]


structure KF (G : SimpleGraph V) (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ : V) : Prop where
  ip1 : IsInducedPath G P₁
  ip2 : IsInducedPath G P₂
  ha1 : P₁.head? = some a₁
  hb1 : P₁.getLast? = some b₁
  ha2 : P₂.head? = some a₂
  hb2 : P₂.getLast? = some b₂
  x1P1 : ∀ u ∈ P₁, (G.Adj u x₁ ↔ u = a₁)
  y1P1 : ∀ u ∈ P₁, (G.Adj u y₁ ↔ u = b₁)
  x2P1 : ∀ u ∈ P₁, (G.Adj u x₂ ↔ u = a₁)
  y2P1 : ∀ u ∈ P₁, (G.Adj u y₂ ↔ u = b₁)
  x1P2 : ∀ u ∈ P₂, (G.Adj u x₁ ↔ u = a₂)
  y1P2 : ∀ u ∈ P₂, (G.Adj u y₁ ↔ u = b₂)
  y2P2 : ∀ u ∈ P₂, (G.Adj u y₂ ↔ u = a₂)
  x2P2 : ∀ u ∈ P₂, (G.Adj u x₂ ↔ u = b₂)
  nx1y1 : ¬ G.Adj x₁ y₁
  nx2y2 : ¬ G.Adj x₂ y₂
  x1x2 : G.Adj x₁ x₂
  x1y2 : G.Adj x₁ y₂
  y1x2 : G.Adj y₁ x₂
  y1y2 : G.Adj y₁ y₂
  dx1y1 : x₁ ≠ y₁
  dx2y2 : x₂ ≠ y₂
  P12 : ∀ u ∈ P₁, ∀ v ∈ P₂, ¬ G.Adj u v
  dP1 : ∀ v ∈ P₁, v ∉ P₂ ∧ v ≠ x₁ ∧ v ≠ y₁ ∧ v ≠ x₂ ∧ v ≠ y₂
  dP2 : ∀ v ∈ P₂, v ≠ x₁ ∧ v ≠ y₁ ∧ v ≠ x₂ ∧ v ≠ y₂
  dQ : x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ y₁ ≠ x₂ ∧ y₁ ≠ y₂
  len1 : 2 ≤ P₁.length
  len2 : 2 ≤ P₂.length

theorem kf_of_knot {G : SimpleGraph V} {P₁ P₂ : List V} {x₁ y₁ x₂ y₂ : V}
    (hK : IsKnot G P₁ P₂ [x₁, y₁] [x₂, y₂]) :
    ∃ a₁ b₁ a₂ b₂, KF G P₁ P₂ x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := hK
  obtain ⟨a₁, ha1⟩ : ∃ a, P₁.head? = some a := by
    cases P₁ with | nil => exact absurd i1.1 (by simp) | cons a _ => exact ⟨a, rfl⟩
  obtain ⟨b₁, hb1⟩ : ∃ b, P₁.getLast? = some b := by
    cases h : P₁.getLast? with | none => simp at h; exact absurd h i1.1 | some b => exact ⟨b, rfl⟩
  obtain ⟨a₂, ha2⟩ : ∃ a, P₂.head? = some a := by
    cases P₂ with | nil => exact absurd i2.1 (by simp) | cons a _ => exact ⟨a, rfl⟩
  obtain ⟨b₂, hb2⟩ : ∃ b, P₂.getLast? = some b := by
    cases h : P₂.getLast? with | none => simp at h; exact absurd h i2.1 | some b => exact ⟨b, rfl⟩
  have q1 := k1 a₁ b₁ x₁ y₁ ha1 hb1 rfl rfl
  have q2 := k2 a₁ b₁ x₂ y₂ ha1 hb1 rfl rfl
  have q3 := k3 a₂ b₂ x₁ y₁ ha2 hb2 rfl rfl
  have q4 := k4 a₂ b₂ y₂ x₂ ha2 hb2 rfl rfl
  have hq1 := i3.2.2 ⟨0, by simp⟩ ⟨1, by simp⟩
  have hq2 := i4.2.2 ⟨0, by simp⟩ ⟨1, by simp⟩
  simp only [List.get_eq_getElem] at hq1 hq2
  simp at hq1 hq2
  have nd1 := i3.2.1; have nd2 := i4.2.1
  simp at nd1 nd2
  refine ⟨a₁, b₁, a₂, b₂, ⟨i1, i2, ha1, hb1, ha2, hb2, fun u hu => (q1.1 u hu).1,
    fun u hu => (q1.1 u hu).2, fun u hu => (q2.1 u hu).1, fun u hu => (q2.1 u hu).2,
    fun u hu => (q3.1 u hu).1, fun u hu => (q3.1 u hu).2, fun u hu => (q4.1 u hu).1,
    fun u hu => (q4.1 u hu).2, ?_, ?_, ?_, ?_, ?_, ?_, nd1, nd2, e1, ?_, ?_, ?_, l1, l2⟩⟩
  · intro h; exact hq1.2 h
  · intro h; exact hq2.2 h
  · exact e2 x₁ (by simp) x₂ (by simp)
  · exact e2 x₁ (by simp) y₂ (by simp)
  · exact e2 y₁ (by simp) x₂ (by simp)
  · exact e2 y₁ (by simp) y₂ (by simp)
  · intro v hv
    obtain ⟨h1, h2, h3⟩ := d1 v hv
    simp at h2 h3
    exact ⟨h1, h2.1, h2.2, h3.1, h3.2⟩
  · intro v hv
    obtain ⟨h2, h3⟩ := d2 v hv
    simp at h2 h3
    exact ⟨h2.1, h2.2, h3.1, h3.2⟩
  · have := d3 x₁ (by simp); have h' := d3 y₁ (by simp)
    simp at this h'
    exact ⟨this.1, this.2, h'.1, h'.2⟩


def cls (i j : Fin 4) : Fin 6 :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 0 else
  if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 1 else
  if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then 2 else
  if (i.val = 1 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 1) then 3 else
  if (i.val = 0 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 0) then 4 else 5

def blk (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ : V) (c : Fin 6) : List V :=
  if c.val = 0 then P₁ else if c.val = 1 then P₂ else if c.val = 2 then [x₁] else
  if c.val = 3 then [y₁] else if c.val = 4 then [x₂] else [y₂]

theorem mem_knotR (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ : V) (i j : Fin 4) (h : i ≠ j) (y : V) :
    y ∈ knotR P₁ P₂ [x₁, y₁] [x₂, y₂] i j ↔ y ∈ blk P₁ P₂ x₁ y₁ x₂ y₂ (cls i j) := by
  fin_cases i <;> fin_cases j <;> simp_all [knotR, blk, cls]

theorem cls_ne : ∀ u v w x : Fin 4, u ≠ v → w ≠ x → s(u, v) ≠ s(w, x) → cls u v ≠ cls w x := by
  decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
theorem cls_disj : ∀ u v w x : Fin 4, (u ≠ v ∧ u ≠ w ∧ u ≠ x ∧ v ≠ w ∧ v ≠ x ∧ w ≠ x) →
    (cls u v = 0 ∧ cls w x = 1) ∨ (cls u v = 1 ∧ cls w x = 0) ∨ (cls u v = 2 ∧ cls w x = 3) ∨
    (cls u v = 3 ∧ cls w x = 2) ∨ (cls u v = 4 ∧ cls w x = 5) ∨ (cls u v = 5 ∧ cls w x = 4) := by
  decide

theorem blk_disj {G : SimpleGraph V} {P₁ P₂ : List V} {x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ : V}
    (k : KF G P₁ P₂ x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂) (c d : Fin 6) (hcd : c ≠ d) (y : V)
    (h1 : y ∈ blk P₁ P₂ x₁ y₁ x₂ y₂ c) : y ∉ blk P₁ P₂ x₁ y₁ x₂ y₂ d := by
  have d1 := k.dP1; have d2 := k.dP2; have dq := k.dQ; have e1 := k.dx1y1; have e2 := k.dx2y2
  fin_cases c <;> fin_cases d <;> simp [blk] at h1 hcd ⊢ <;> first
    | exact (d1 y h1).1 | exact (d1 y h1).2.1 | exact (d1 y h1).2.2.1 | exact (d1 y h1).2.2.2.1
    | exact (d1 y h1).2.2.2.2
    | exact fun h => (d1 y h).1 h1
    | exact (d2 y h1).1 | exact (d2 y h1).2.1 | exact (d2 y h1).2.2.1 | exact (d2 y h1).2.2.2
    | (subst h1; intro h; exact (d1 _ h).2.1 rfl) | (subst h1; intro h; exact (d1 _ h).2.2.1 rfl)
    | (subst h1; intro h; exact (d1 _ h).2.2.2.1 rfl) | (subst h1; intro h; exact (d1 _ h).2.2.2.2 rfl)
    | (subst h1; intro h; exact (d2 _ h).1 rfl) | (subst h1; intro h; exact (d2 _ h).2.1 rfl)
    | (subst h1; intro h; exact (d2 _ h).2.2.1 rfl) | (subst h1; intro h; exact (d2 _ h).2.2.2 rfl)
    | exact fun h => e1 h.symm | exact fun h => e2 h.symm
    | exact fun h => dq.1 h.symm | exact fun h => dq.2.1 h.symm
    | exact fun h => dq.2.2.1 h.symm | exact fun h => dq.2.2.2 h.symm
    | exact fun h => dq.1 h | exact fun h => dq.2.1 h
    | exact fun h => dq.2.2.1 h | exact fun h => dq.2.2.2 h
    | (subst h1; intro h; subst h; simp_all)


theorem hd_of {G : SimpleGraph V} {o : Option V} {a y X : V} (ho : o = some a)
    (h : G.Adj y X ↔ y = a) : G.Adj y X ↔ o = some y := by
  rw [ho, h]; simp [eq_comm]

theorem eqv_of {G : SimpleGraph V} {a y X : V} (h : G.Adj y X ↔ y = a) : G.Adj y X ↔ a = y := by
  rw [h, eq_comm]

theorem knot_app {G : SimpleGraph V} {P₁ P₂ : List V} {x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ : V}
    (k : KF G P₁ P₂ x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂) (he1 : Even P₁.length) (he2 : Even P₂.length) :
    IsAppearance (⊤ : SimpleGraph (Fin 4)) G (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) := by
  obtain ⟨r01, r10, r23, r32, r02, r20, r13, r31, r03, r30, r12, r21⟩ := knotR_val P₁ P₂ x₁ y₁ x₂ y₂
  set R := knotR P₁ P₂ [x₁, y₁] [x₂, y₂] with hR
  have hb1 : P₁.reverse.head? = some b₁ := by rw [List.head?_reverse]; exact k.hb1
  have hb2 : P₂.reverse.head? = some b₂ := by rw [List.head?_reverse]; exact k.hb2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have : u ≠ v := huv
    fin_cases u <;> fin_cases v <;> simp_all <;>
      first | exact k.ip1 | exact k.ip2 | exact ip_rev k.ip1 | exact ip_rev k.ip2 | exact ip_single G _
  · intro u v w x huv hwx hne y hy
    rw [mem_knotR P₁ P₂ x₁ y₁ x₂ y₂ u v huv] at hy
    rw [mem_knotR P₁ P₂ x₁ y₁ x₂ y₂ w x hwx]
    exact blk_disj k _ _ (cls_ne u v w x huv hwx hne) y hy
  · intro u v w x huv hwx h1 h2 h3 h4 y hy z hz
    rw [mem_knotR P₁ P₂ x₁ y₁ x₂ y₂ u v huv] at hy
    rw [mem_knotR P₁ P₂ x₁ y₁ x₂ y₂ w x hwx] at hz
    rcases cls_disj u v w x ⟨huv, h1, h2, h3, h4, hwx⟩ with
      ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
      rw [c1] at hy <;> rw [c2] at hz <;> simp [blk] at hy hz
    · exact k.P12 y hy z hz
    · exact fun h => k.P12 z hz y hy h.symm
    · subst hy hz; exact k.nx1y1
    · subst hy hz; exact fun h => k.nx1y1 h.symm
    · subst hy hz; exact k.nx2y2
    · subst hy hz; exact fun h => k.nx2y2 h.symm
  · intro u v w huv huw hvw y hy z hz
    have hu1 : u ≠ v := huv
    have hu2 : u ≠ w := huw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
    all_goals first
      | first
          | exact hd_of k.ha1 (k.x1P1 _ ‹_›)
          | exact eqv_of (k.x1P1 _ ‹_›)
          | exact hd_of k.ha1 (k.y1P1 _ ‹_›)
          | exact eqv_of (k.y1P1 _ ‹_›)
          | exact hd_of k.ha1 (k.x2P1 _ ‹_›)
          | exact eqv_of (k.x2P1 _ ‹_›)
          | exact hd_of k.ha1 (k.y2P1 _ ‹_›)
          | exact eqv_of (k.y2P1 _ ‹_›)
          | exact hd_of k.ha2 (k.x1P2 _ ‹_›)
          | exact eqv_of (k.x1P2 _ ‹_›)
          | exact hd_of k.ha2 (k.y1P2 _ ‹_›)
          | exact eqv_of (k.y1P2 _ ‹_›)
          | exact hd_of k.ha2 (k.x2P2 _ ‹_›)
          | exact eqv_of (k.x2P2 _ ‹_›)
          | exact hd_of k.ha2 (k.y2P2 _ ‹_›)
          | exact eqv_of (k.y2P2 _ ‹_›)
          | exact k.x1x2
          | exact k.x1x2.symm
          | exact k.x1y2
          | exact k.x1y2.symm
          | exact k.y1x2
          | exact k.y1x2.symm
          | exact k.y1y2
          | exact k.y1y2.symm
      | (rw [SimpleGraph.adj_comm]; first
            | exact hd_of k.ha1 (k.x1P1 _ ‹_›)
            | exact eqv_of (k.x1P1 _ ‹_›)
            | exact hd_of k.ha1 (k.y1P1 _ ‹_›)
            | exact eqv_of (k.y1P1 _ ‹_›)
            | exact hd_of k.ha1 (k.x2P1 _ ‹_›)
            | exact eqv_of (k.x2P1 _ ‹_›)
            | exact hd_of k.ha1 (k.y2P1 _ ‹_›)
            | exact eqv_of (k.y2P1 _ ‹_›)
            | exact hd_of k.ha2 (k.x1P2 _ ‹_›)
            | exact eqv_of (k.x1P2 _ ‹_›)
            | exact hd_of k.ha2 (k.y1P2 _ ‹_›)
            | exact eqv_of (k.y1P2 _ ‹_›)
            | exact hd_of k.ha2 (k.x2P2 _ ‹_›)
            | exact eqv_of (k.x2P2 _ ‹_›)
            | exact hd_of k.ha2 (k.y2P2 _ ‹_›)
            | exact eqv_of (k.y2P2 _ ‹_›)
            | exact k.x1x2
            | exact k.x1x2.symm
            | exact k.x1y2
            | exact k.x1y2.symm
            | exact k.y1x2
            | exact k.y1x2.symm
            | exact k.y1y2
            | exact k.y1y2.symm)
  · refine ⟨![0, 0, 1, 1], ?_⟩
    intro u v huv
    have : u ≠ v := huv
    obtain ⟨m1, hm1⟩ := he1
    obtain ⟨m2, hm2⟩ := he2
    fin_cases u <;> fin_cases v <;> simp_all <;> push_cast <;> ring_nf <;>
      first | rfl | (rw [show (2 : ZMod 2) = 0 from rfl]; ring) | skip


theorem knot_degen (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ : V) :
    IsDegenerateApp (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) := by
  obtain ⟨r01, r10, r23, r32, r02, r20, r13, r31, r03, r30, r12, r21⟩ := knotR_val P₁ P₂ x₁ y₁ x₂ y₂
  refine Or.inl ⟨⟨SimpleGraph.Iso.refl⟩, 0, 2, 1, 3, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> simp [r02, r21, r13, r30]

theorem knot_verts (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ : V) :
    appVerts (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) =
      knotVerts P₁ P₂ [x₁, y₁] [x₂, y₂] := by
  obtain ⟨r01, r10, r23, r32, r02, r20, r13, r31, r03, r30, r12, r21⟩ := knotR_val P₁ P₂ x₁ y₁ x₂ y₂
  ext y
  simp only [appVerts, knotVerts, Set.mem_setOf_eq, SimpleGraph.top_adj, ne_eq]
  constructor
  · rintro ⟨u, v, huv, hy⟩
    fin_cases u <;> fin_cases v <;> simp_all
  · rintro (h | h | h | h)
    · exact ⟨0, 1, by decide, by rw [r01]; exact h⟩
    · exact ⟨2, 3, by decide, by rw [r23]; exact h⟩
    · simp at h
      rcases h with rfl | rfl
      · exact ⟨0, 2, by decide, by simp [r02]⟩
      · exact ⟨1, 3, by decide, by simp [r13]⟩
    · simp at h
      rcases h with rfl | rfl
      · exact ⟨0, 3, by decide, by simp [r03]⟩
      · exact ⟨1, 2, by decide, by simp [r12]⟩

theorem knot_N {P₁ P₂ : List V} {x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ : V}
    (ha1 : P₁.head? = some a₁) (hb1 : P₁.getLast? = some b₁)
    (ha2 : P₂.head? = some a₂) (hb2 : P₂.getLast? = some b₂) :
    appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 0 = {a₁, x₁, x₂} ∧
    appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 1 = {b₁, y₁, y₂} ∧
    appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 2 = {x₁, y₂, a₂} ∧
    appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 3 = {x₂, y₁, b₂} := by
  obtain ⟨r01, r10, r23, r32, r02, r20, r13, r31, r03, r30, r12, r21⟩ := knotR_val P₁ P₂ x₁ y₁ x₂ y₂
  have hb1' : P₁.reverse.head? = some b₁ := by rw [List.head?_reverse]; exact hb1
  have hb2' : P₂.reverse.head? = some b₂ := by rw [List.head?_reverse]; exact hb2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext y <;> simp only [appN, Set.mem_setOf_eq, SimpleGraph.top_adj, ne_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff] <;> constructor
  all_goals first
    | (rintro ⟨u, hu, h⟩; fin_cases u <;> simp_all <;> (try (rw [ha1] at h)) <;> (try (rw [ha2] at h)) <;>
        (try (rw [hb1'] at h)) <;> (try (rw [hb2'] at h)) <;> simp_all [eq_comm])
    | skip
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide, by rw [r01, ha1]⟩
    · exact ⟨2, by decide, by simp [r02]⟩
    · exact ⟨3, by decide, by simp [r03]⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, by rw [r10, hb1']⟩
    · exact ⟨3, by decide, by simp [r13]⟩
    · exact ⟨2, by decide, by simp [r12]⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, by simp [r20]⟩
    · exact ⟨1, by decide, by simp [r21]⟩
    · exact ⟨3, by decide, by rw [r23, ha2]⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, by simp [r30]⟩
    · exact ⟨1, by decide, by simp [r31]⟩
    · exact ⟨2, by decide, by rw [r32, hb2']⟩


end SPGT.S9D.Aux

open SPGT.S9D SPGT.S9D.Aux in
theorem solution {V : Type*} (G : SimpleGraph V) (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ : V)
    (hK : IsKnot G P₁ P₂ [x₁, y₁] [x₂, y₂]) (he₁ : Even P₁.length) (he₂ : Even P₂.length) :
    IsAppearance (⊤ : SimpleGraph (Fin 4)) G (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) ∧
    IsDegenerateApp (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) ∧
    appVerts (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) =
      knotVerts P₁ P₂ [x₁, y₁] [x₂, y₂] ∧
    ∀ a₁ b₁ a₂ b₂ : V, P₁.head? = some a₁ → P₁.getLast? = some b₁ →
      P₂.head? = some a₂ → P₂.getLast? = some b₂ →
      appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 0 = {a₁, x₁, x₂} ∧
      appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 1 = {b₁, y₁, y₂} ∧
      appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 2 = {x₁, y₂, a₂} ∧
      appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 3 = {x₂, y₁, b₂} := by
  obtain ⟨a₁, b₁, a₂, b₂, k⟩ := kf_of_knot hK
  exact ⟨knot_app k he₁ he₂, knot_degen P₁ P₂ x₁ y₁ x₂ y₂, knot_verts P₁ P₂ x₁ y₁ x₂ y₂,
    fun _ _ _ _ h1 h2 h3 h4 => knot_N h1 h2 h3 h4⟩
