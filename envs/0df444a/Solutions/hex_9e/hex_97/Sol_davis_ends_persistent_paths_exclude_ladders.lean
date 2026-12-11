-- Prove2me | solution 1 for davis_ends_persistent_paths_exclude_ladders
-- status  : ACCEPTED   (prove)
-- author  : @ashivkum
-- created : 2026-12-11T21:10:31.002214+00:00
-- url     : https://prove2.me/submissions/dfea361c-a741-4962-91f3-676694cd82a5

import Definitions.hex_10.hex_eb.Def_davis_ends_tower_data

open DavisEnds.Tower

namespace DavisEnds.FixedPoints

universe u v e

/-- Every element selected by the predicate fixes the indicated vertex. -/
def Fixes {G : Type u} {V : Type v}
    (act : G → V → V) (P : G → Prop) (x : V) : Prop :=
  ∀ g, P g → act g x = x

/-- An element commuting with every member of a family sends a common
fixed vertex to a common fixed vertex. -/
theorem fixes_translate {G : Type u} {V : Type v}
    (mul : G → G → G) (act : G → V → V)
    (actionLaw : ∀ g h x, act (mul g h) x = act g (act h x))
    {P : G → Prop} {x : V} (hx : Fixes act P x) (h : G)
    (comm : ∀ g, P g → mul g h = mul h g) :
    Fixes act P (act h x) := by
  intro g hg
  calc
    act g (act h x) = act (mul g h) x := (actionLaw g h x).symm
    _ = act (mul h g) x := congrArg (fun z => act z x) (comm g hg)
    _ = act h (act g x) := actionLaw h g x
    _ = act h x := congrArg (act h) (hx g hg)

/-- A path of families with unique fixed vertices, whose neighbors commute
element by element, is contained in a single vertex stabilizer. The path
has vertices numbered from zero to `n`, inclusive. -/
theorem path_fixes_one_vertex {G : Type u} {V : Type v}
    (mul : G → G → G) (act : G → V → V)
    (actionLaw : ∀ g h x, act (mul g h) x = act g (act h x))
    (P : Nat → G → Prop) (n : Nat)
    (fixed : ∀ i, i ≤ n →
      ∃ v, Fixes act (P i) v ∧ ∀ w, Fixes act (P i) w → w = v)
    (adj : ∀ i, i < n → ∀ g h, P i g → P (i+1) h → mul g h = mul h g) :
    ∃ v, ∀ i, i ≤ n → Fixes act (P i) v := by
  obtain ⟨x, hx, _⟩ := fixed 0 (Nat.zero_le n)
  refine ⟨x, ?_⟩
  intro i
  induction i with
  | zero => exact fun _ => hx
  | succ i ih =>
    intro hi
    have hle : i ≤ n := by omega
    have hlt : i < n := by omega
    have current := ih hle
    obtain ⟨z, _, unique⟩ := fixed i hle
    intro h hh
    have translated := fixes_translate mul act actionLaw current h
      (fun g hg => adj i hlt g h hg hh)
    exact (unique (act h x) translated).trans (unique x current).symm

end DavisEnds.FixedPoints

namespace DavisEnds.Tower

/-- Squares between two "down" maps follow from the two adjacent triangles. -/
theorem Ladder.natural_down {A B : System} (L : Ladder A B) {a n : Nat} (h : a ≤ n) :
    ∀ x, (L.down a).toFun ((B.bond _ _ (L.right.mono h)).toFun x) =
      (A.bond _ _ (L.left.mono h)).toFun ((L.down n).toFun x) := by
  induction h with
  | refl =>
    intro x
    rw [B.bond_id, A.bond_id]
  | @step n hn ih =>
    intro x
    rw [← B.bond_comp _ _ _ (L.right.mono hn) (L.right.mono (Nat.le_succ n)), ih]
    rw [← L.up_down n x, L.down_up]
    exact A.bond_comp _ _ _ _ _ _

/-- A finite path maps into one conjugate factor at a ladder stage. -/
theorem PathWitness.localize {A B : System} {G : GroupObj} {b i j k r : Nat}
    {hb : b ≤ i} {h : i ≤ j} (w : PathWitness A G b i j k hb h)
    (d : FactorData B G) (mid : Hom w.pathGroup (B.obj r))
    (visible : ∀ v, v ≤ k → ∃ g, mid.toFun ((w.vertex v).toFun g) ≠ (B.obj r).one) :
    ∃ z : d.Vertex r, ∀ p, ∃ q, (d.includeAt r z).toFun q = mid.toFun p := by
  let P : Nat → (B.obj r).Carrier → Prop :=
    fun v x => ∃ g, mid.toFun ((w.vertex v).toFun g) = x
  have fixed : ∀ v, v ≤ k → ∃ z, DavisEnds.FixedPoints.Fixes (d.act r) (P v) z ∧
      ∀ z', DavisEnds.FixedPoints.Fixes (d.act r) (P v) z' → z' = z := by
    intro v hv
    obtain ⟨z, fix, uniq⟩ := d.unique_fixed r (mid.comp (w.vertex v)) (visible v hv)
    refine ⟨z, ?_, ?_⟩
    · rintro _ ⟨g, rfl⟩
      exact fix g
    · intro z' hfix
      exact uniq z' (fun g => hfix _ ⟨g, rfl⟩)
  have comm : ∀ v, v < k → ∀ x y, P v x → P (v+1) y →
      (B.obj r).mul x y = (B.obj r).mul y x := by
    rintro v hv _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
    rw [← mid.map_mul, ← mid.map_mul, w.adjacent v hv]
  obtain ⟨z, fixes⟩ := DavisEnds.FixedPoints.path_fixes_one_vertex
    (B.obj r).mul (d.act r) (d.action_mul r) P k fixed comm
  refine ⟨z, ?_⟩
  apply w.generated (fun p => ∃ q, (d.includeAt r z).toFun q = mid.toFun p)
  · exact ⟨_, (d.includeAt r z).map_one.trans mid.map_one.symm⟩
  · rintro x y ⟨a, ha⟩ ⟨c, hc⟩
    exact ⟨_, ((d.includeAt r z).map_mul a c).trans
      (by rw [ha, hc, mid.map_mul])⟩
  · rintro x ⟨a, ha⟩
    exact ⟨_, ((d.includeAt r z).map_inv a).trans
      ((congrArg (B.obj r).inv ha).trans (mid.map_inv x).symm)⟩
  · intro v hv g
    exact d.lift_fixed r z _ (fixes v hv _ ⟨g, rfl⟩)

def prefixMax (cap : Nat → Nat) : Nat → Nat
  | 0 => cap 0
  | n+1 => max (prefixMax cap n) (cap (n+1))

theorem le_prefixMax (cap : Nat → Nat) (r h : Nat) (hle : h ≤ r) :
    cap h ≤ prefixMax cap r := by
  induction r with
  | zero =>
    have : h = 0 := by omega
    simp [this, prefixMax]
  | succ r ih =>
    by_cases heq : h = r+1
    · subst h
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

end DavisEnds.Tower

theorem solution (A B : System) (G : GroupObj) (paths : PersistentPaths A G)
    (data : FactorData B G) (cap : Nat → Nat) (bound : CapacityBound G data.factor cap) :
    ¬ Nonempty (Ladder A B) := by
  rintro ⟨L⟩
  obtain ⟨base, paths⟩ := paths
  obtain ⟨a, hbase⟩ := L.left.cofinal base
  let k := prefixMax cap (L.right.atIndex a)
  obtain ⟨threshold, realizePath⟩ := paths k
  obtain ⟨b, hthreshold⟩ := L.left.cofinal threshold
  let n := max a b
  have han : a ≤ n := Nat.le_max_left _ _
  have hbn : b ≤ n := Nat.le_max_right _ _
  have hbi := Nat.le_trans hbase (L.left.mono han)
  have hstep := L.left.mono (Nat.le_succ n)
  obtain ⟨w⟩ := realizePath _ _ hbi (Nat.le_trans hthreshold (L.left.mono hbn)) hstep
  let mid := (L.up n).comp w.realize
  have visible : ∀ v, v ≤ k → ∃ g, mid.toFun ((w.vertex v).toFun g) ≠
      (B.obj (L.right.atIndex n)).one := by
    intro v hv
    obtain ⟨g, survives⟩ := w.vertex_survives v hv
    refine ⟨g, ?_⟩
    intro dies
    apply survives
    rw [← L.down_up n]
    change (L.down n).toFun (mid.toFun ((w.vertex v).toFun g)) = _
    rw [dies, (L.down n).map_one]
  obtain ⟨z, liftPath⟩ := w.localize data mid visible
  -- The fixed anchor rules out every factor first appearing after the early stage.
  obtain ⟨g, anchor⟩ := w.anchor_survives
  let p := (w.vertex 0).toFun g
  obtain ⟨q, hq⟩ := liftPath p
  have early : data.label (L.right.atIndex n) z ≤ L.right.atIndex a := by
    apply Nat.le_of_not_gt
    intro late
    have killed := data.delete_late _ _ (L.right.mono han) z late q
    rw [hq] at killed
    have zeroAtEarly : (A.bond (L.left.atIndex a) (L.left.atIndex (n+1))
        (L.left.mono (Nat.le_trans han (Nat.le_succ n)))).toFun (w.realize.toFun p) =
          (A.obj (L.left.atIndex a)).one := by
      calc
        _ = (A.bond _ _ (L.left.mono han)).toFun ((L.down n).toFun (mid.toFun p)) := by
          dsimp [mid, Hom.comp]
          rw [L.down_up, A.bond_comp]
        _ = (L.down a).toFun ((B.bond _ _ (L.right.mono han)).toFun (mid.toFun p)) :=
          (L.natural_down han _).symm
        _ = _ := by rw [killed, (L.down a).map_one]
    apply anchor
    change (A.bond _ _ _).toFun (w.realize.toFun p) = _
    rw [← A.bond_comp base (L.left.atIndex a) (L.left.atIndex (n+1))
      hbase (L.left.mono (Nat.le_trans han (Nat.le_succ n))), zeroAtEarly,
      (A.bond base (L.left.atIndex a) hbase).map_one]
  -- This single factor supplies all coordinates independently.
  let readFactor := w.detect.comp ((L.down n).comp (data.includeAt _ z))
  have onto : ∀ y, ∃ x, readFactor.toFun x = y := by
    intro y
    obtain ⟨t, ht⟩ := w.coordinate_surj y
    obtain ⟨v, hv⟩ := liftPath t
    refine ⟨v, ?_⟩
    change w.detect.toFun ((L.down n).toFun ((data.includeAt _ z).toFun v)) = y
    rw [hv]
    change w.detect.toFun ((L.down n).toFun ((L.up n).toFun (w.realize.toFun t))) = y
    rwa [L.down_up]
  have atFactor := bound _ _ readFactor onto
  have atPrefix := le_prefixMax cap _ _ early
  have impossible : k+1 ≤ k := Nat.le_trans atFactor atPrefix
  omega
