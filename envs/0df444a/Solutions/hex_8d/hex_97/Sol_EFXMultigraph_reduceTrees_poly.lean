-- Prove2me | solution 1 for EFXMultigraph.reduceTrees_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:44:02.747136+00:00
-- url     : https://prove2.me/submissions/ee630a04-8d19-4495-9cf7-cebf76f95307

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib

set_option autoImplicit false

open Classical

namespace EFXMultigraph.PROGRT

open EFXMultigraph

variable {n m : ℕ}

/-! ### Valuation-parametric copies of the resent-graph predicates -/

def Rs (a : Fin n → Fin n → Finset (Fin m)) (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m)
    (u x : Fin n) : Prop :=
  u ≠ x ∧ w u (X u) < w u (a u x)

def IsResR (a : Fin n → Fin n → Finset (Fin m)) (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m)
    (x : Fin n) : Prop := ∃ u, Rs a w X u x

def TreeHR (a : Fin n → Fin n → Finset (Fin m)) (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m)
    (r : Fin n) : Prop :=
  ∃ x y z, Relation.ReflTransGen (Rs a w X) r x ∧ Rs a w X x y ∧ Rs a w X y z

def IsLeafR (a : Fin n → Fin n → Finset (Fin m)) (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m)
    (x : Fin n) : Prop := ∀ y, ¬ Rs a w X x y

def CritR (a : Fin n → Fin n → Finset (Fin m)) (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m)
    (r : Fin n) (k : ℕ) (p : ℕ → Fin n) : Prop :=
  3 ≤ k ∧ p 0 = r ∧ ¬ IsResR a w X r ∧
  (∀ t, t + 1 < k → Rs a w X (p t) (p (t + 1))) ∧
  ¬ IsLeafR a w X (p 1) ∧
  (∀ c, Rs a w X r c → ¬ IsLeafR a w X c → w r (a r c) ≤ w r (a r (p 1))) ∧
  (∀ t, 1 ≤ t → t + 1 < k → ∀ c, Rs a w X (p t) c →
    w (p t) (a (p t) c) ≤ w (p t) (a (p t) (p (t + 1)))) ∧
  IsLeafR a w X (p (k - 1))

def FreeR (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (i : Fin n)
    (B : Finset (Fin m)) : Prop :=
  (∃ j, j ≠ i ∧ (B = a i j ∨ B = b j i)) ∧ Disjoint B (allocated X)

def ChooseR (a b : Fin n → Fin n → Finset (Fin m)) (w : Fin n → Finset (Fin m) → ℝ)
    (X : Alloc n m) (i : Fin n) (B : Finset (Fin m)) : Prop :=
  ((∃ B', FreeR a b X i B') →
      FreeR a b X i B ∧ ∀ B', FreeR a b X i B' → w i B' ≤ w i B) ∧
  ((¬ ∃ B', FreeR a b X i B') → B = ∅)

def btAssign (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (k : ℕ) (p : ℕ → Fin n) :
    Alloc n m :=
  Function.update
    ((List.range (k - 1)).foldl (fun Z t => Function.update Z (p t) (a (p t) (p (t + 1)))) X)
    (p (k - 1)) ∅

def BTR (a b : Fin n → Fin n → Finset (Fin m)) (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m)
    (r : Fin n) (X' : Alloc n m) (j : Fin n) : Prop :=
  ∃ k p, CritR a w X r k p ∧
    ∃ B, ChooseR a b w (btAssign a X k p) (p (k - 1)) B ∧
      X' = Function.update (btAssign a X k p) (p (k - 1)) B ∧ j = p (k - 1)

/-! ### Agreement lemmas -/

/-- The queried pairs at allocation `X`. -/
def rtL (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).flatMap fun u =>
    (u, X u) :: (List.finRange n).flatMap fun x => [(u, a u x), (u, b x u)]

lemma rtL_length (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    (rtL a b X).length = n * (1 + n * 2) := by
  simp only [rtL, List.length_flatMap, List.length_cons, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_nil]
  ring

lemma mem_rtL_X (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (u : Fin n) :
    (u, X u) ∈ rtL a b X := by
  simp only [rtL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons]
  exact ⟨u, Or.inl rfl⟩

lemma mem_rtL_a (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (u x : Fin n) :
    (u, a u x) ∈ rtL a b X := by
  simp only [rtL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons]
  exact ⟨u, Or.inr ⟨x, by simp⟩⟩

lemma mem_rtL_b (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (u x : Fin n) :
    (u, b x u) ∈ rtL a b X := by
  simp only [rtL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons]
  exact ⟨u, Or.inr ⟨x, by simp⟩⟩

section Agree

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

local notation "W" => OracleProg.restrictTo (rtL U.a U.b X) I.v

lemma W_X (u : Fin n) : W u (X u) = I.v u (X u) :=
  OracleProg.restrictTo_of_mem (mem_rtL_X _ _ _ _)

lemma W_a (u x : Fin n) : W u (U.a u x) = I.v u (U.a u x) :=
  OracleProg.restrictTo_of_mem (mem_rtL_a _ _ _ _ _)

lemma W_b (u x : Fin n) : W u (U.b x u) = I.v u (U.b x u) :=
  OracleProg.restrictTo_of_mem (mem_rtL_b _ _ _ _ _)

lemma resents_eq : Resents U X = Rs U.a W X := by
  funext u x; simp only [Resents, Rs, W_X, W_a]

lemma treeH_iff (r : Fin n) : TreeHeightGtOne U X r ↔ TreeHR U.a W X r := by
  unfold TreeHeightGtOne TreeHR InTreeOf; rw [resents_eq]

lemma isRes_iff (r : Fin n) : IsResented U X r ↔ IsResR U.a W X r := by
  unfold IsResented IsResR; rw [resents_eq]

lemma crit_iff (r : Fin n) (k : ℕ) (p : ℕ → Fin n) :
    IsCriticalPath U X r k p ↔ CritR U.a W X r k p := by
  unfold IsCriticalPath CritR IsLeafAgent IsLeafR IsResented IsResR
  rw [resents_eq]; simp only [W_a]

lemma free_eq (Y : Alloc n m) (i : Fin n) (B : Finset (Fin m)) :
    FreeCandidate U Y i B ↔ FreeR U.a U.b Y i B := Iff.rfl

lemma choose_iff (Y : Alloc n m) (i : Fin n) (B : Finset (Fin m)) :
    IsChoose U Y i B ↔ ChooseR U.a U.b W Y i B := by
  have hv : ∀ B', FreeR U.a U.b Y i B' → W i B' = I.v i B' := by
    rintro B' ⟨⟨j, -, hB'⟩, -⟩
    rcases hB' with h | h <;> subst h
    · exact W_a U X i j
    · exact W_b U X i j
  unfold IsChoose ChooseR
  simp only [free_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hex => ?_, h2⟩
    obtain ⟨hB, hmax⟩ := h1 hex
    exact ⟨hB, fun B' hB' => by rw [hv B' hB', hv B hB]; exact hmax B' hB'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun hex => ?_, h2⟩
    obtain ⟨hB, hmax⟩ := h1 hex
    exact ⟨hB, fun B' hB' => by rw [← hv B' hB', ← hv B hB]; exact hmax B' hB'⟩

lemma btAssign_eq (k : ℕ) (p : ℕ → Fin n) : breakTreeAssign U X k p = btAssign U.a X k p := rfl

lemma bt_iff (r : Fin n) (X' : Alloc n m) (j : Fin n) :
    BreakTreeStep U X r X' j ↔ BTR U.a U.b W X r X' j := by
  unfold BreakTreeStep BTR
  simp only [crit_iff, choose_iff U X, btAssign_eq]

end Agree

/-! ### The program -/

/-- One iteration of the while loop of Reduce Trees. -/
noncomputable def rtStep (a b : Fin n → Fin n → Finset (Fin m)) (s : Alloc n m × Fin n) :
    OracleProg n m (Option (Alloc n m × Fin n)) :=
  OracleProg.bind (OracleProg.ask (rtL a b s.1)) fun w =>
    OracleProg.ret (if h : ∃ X' j, TreeHR a w s.1 s.2 ∧ BTR a b w s.1 s.2 X' j then
      some (Classical.choose h, Classical.choose (Classical.choose_spec h)) else none)

noncomputable def RTprog (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (h0 : Fin n) :
    OracleProg n m (Alloc n m) :=
  OracleProg.bind (OracleProg.loop (rtStep a b) (n + 1) (X, h0)) fun s => OracleProg.ret s.1

lemma rtStep_eval {I : MultigraphInstance n m} (U : UnitBundles I) (s : Alloc n m × Fin n) :
    (rtStep U.a U.b s).eval I.v =
      if h : ∃ X' j, TreeHR U.a (OracleProg.restrictTo (rtL U.a U.b s.1) I.v) s.1 s.2 ∧
          BTR U.a U.b (OracleProg.restrictTo (rtL U.a U.b s.1) I.v) s.1 s.2 X' j then
        some (Classical.choose h, Classical.choose (Classical.choose_spec h)) else none := by
  simp [rtStep]

lemma rtStep_queries {I : MultigraphInstance n m} (U : UnitBundles I) (s : Alloc n m × Fin n) :
    (rtStep U.a U.b s).queries I.v = n * (1 + n * 2) := by
  simp [rtStep, rtL_length]

theorem rt_spec {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (h0 : Fin n)
    (hbd : ∀ len Xs roots, ReduceTreesPrefix U X h0 len Xs roots → len ≤ n)
    (hprog : ∀ len Xs roots, ReduceTreesPrefix U X h0 len Xs roots →
      TreeHeightGtOne U (Xs len) (roots len) →
        ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j) :
    (∃ len, ReduceTreesRun U X h0 ((RTprog U.a U.b X h0).eval I.v) len) ∧
      (RTprog U.a U.b X h0).queries I.v ≤ (n + 1) * (n * (1 + n * 2)) := by
  let Inv : Alloc n m × Fin n → Prop := fun s =>
    ∃ len Xs roots, ReduceTreesPrefix U X h0 len Xs roots ∧ Xs len = s.1 ∧ roots len = s.2
  let R : Alloc n m × Fin n → Alloc n m × Fin n → Prop := fun s s' =>
    TreeHeightGtOne U s.1 s.2 ∧ BreakTreeStep U s.1 s.2 s'.1 s'.2
  let Done : Alloc n m × Fin n → Prop := fun s => ¬ TreeHeightGtOne U s.1 s.2
  -- extending a prefix by a chain
  have hext : ∀ len Xs roots, ReduceTreesPrefix U X h0 len Xs roots →
      ∀ (f : ℕ → Alloc n m × Fin n) (len' : ℕ), f 0 = (Xs len, roots len) →
        (∀ i < len', R (f i) (f (i + 1))) →
        ReduceTreesPrefix U X h0 (len + len')
          (fun i => if i ≤ len then Xs i else (f (i - len)).1)
          (fun i => if i ≤ len then roots i else (f (i - len)).2) := by
    intro len Xs roots hpre f len' hf0 hf
    obtain ⟨hX0, hr0, hst⟩ := hpre
    refine ⟨by simp [hX0], by simp [hr0], fun s hs => ?_⟩
    by_cases hsl : s < len
    · have := hst s hsl
      simp only [show s ≤ len from hsl.le, if_true, show s + 1 ≤ len from hsl, if_true]
      exact this
    · have hR := hf (s - len) (by omega)
      have e1 : (if s ≤ len then Xs s else (f (s - len)).1) = (f (s - len)).1 := by
        by_cases h : s ≤ len
        · have : s = len := by omega
          subst this; simp [hf0]
        · simp [h]
      have e2 : (if s ≤ len then roots s else (f (s - len)).2) = (f (s - len)).2 := by
        by_cases h : s ≤ len
        · have : s = len := by omega
          subst this; simp [hf0]
        · simp [h]
      have e3 : (if s + 1 ≤ len then Xs (s + 1) else (f (s + 1 - len)).1) = (f (s - len + 1)).1 := by
        rw [if_neg (by omega)]; congr 2; omega
      have e4 : (if s + 1 ≤ len then roots (s + 1) else (f (s + 1 - len)).2) =
          (f (s - len + 1)).2 := by
        rw [if_neg (by omega)]; congr 2; omega
      simp only [e1, e2, e3, e4]
      exact hR
  have hstep : ∀ s, Inv s → ∀ s', (rtStep U.a U.b s).eval I.v = some s' → R s s' ∧ Inv s' := by
    rintro s ⟨len, Xs, roots, hpre, hXs, hrs⟩ s' hs'
    rw [rtStep_eval] at hs'
    split_ifs at hs' with h
    · cases hs'
      have hsp := Classical.choose_spec (Classical.choose_spec h)
      have hR : R s (Classical.choose h, Classical.choose (Classical.choose_spec h)) :=
        ⟨(treeH_iff U _ _).2 hsp.1, (bt_iff U _ _ _ _).2 hsp.2⟩
      refine ⟨hR, ?_⟩
      refine ⟨len + 1, _, _, hext len Xs roots hpre
        (fun i => if i = 0 then s else (Classical.choose h, Classical.choose (Classical.choose_spec h)))
        1 (by simp [hXs, hrs]) (by intro i hi; have : i = 0 := by omega
                                   subst this; simpa using hR), ?_, ?_⟩ <;> simp
  have hdone : ∀ s, Inv s → (rtStep U.a U.b s).eval I.v = none → Done s := by
    rintro s ⟨len, Xs, roots, hpre, hXs, hrs⟩ hnone hT
    rw [rtStep_eval] at hnone
    split_ifs at hnone with h
    apply h
    have hT' : TreeHeightGtOne U (Xs len) (roots len) := by rw [hXs, hrs]; exact hT
    obtain ⟨X', j, hb⟩ := hprog len Xs roots hpre hT'
    rw [hXs, hrs] at hb
    exact ⟨X', j, (treeH_iff U s.1 s.2).1 hT, (bt_iff U s.1 s.2 X' j).1 hb⟩
  have hcost : ∀ s, Inv s → (rtStep U.a U.b s).queries I.v ≤ n * (1 + n * 2) :=
    fun s _ => (rtStep_queries U s).le
  have hInv0 : Inv (X, h0) := ⟨0, fun _ => X, fun _ => h0, ⟨rfl, rfl, fun s hs => absurd hs (by omega)⟩, rfl, rfl⟩
  have hb0 : ∀ (f : ℕ → Alloc n m × Fin n) (len : ℕ), f 0 = (X, h0) →
      (∀ i < len, R (f i) (f (i + 1))) → len < n + 1 := by
    intro f len hf0 hf
    have := hbd _ _ _ (hext 0 (fun _ => X) (fun _ => h0)
      ⟨rfl, rfl, fun s hs => absurd hs (by omega)⟩ f len (by simp [hf0]) hf)
    omega
  obtain ⟨hI, hD, -, hq⟩ := OracleProg.loop_spec I.v (rtStep U.a U.b) Inv Done R _ hstep hdone hcost
    (n + 1) (X, h0) hInv0 hb0
  obtain ⟨len, Xs, roots, hpre, hXs, hrs⟩ := hI
  refine ⟨⟨len, Xs, roots, hpre, ?_, ?_⟩, ?_⟩
  · rw [hXs, hrs]; exact hD
  · simp [RTprog, hXs]
  · simpa [RTprog] using hq

end EFXMultigraph.PROGRT

open EFXMultigraph EFXMultigraph.PROGRT in
theorem solution :
    ∃ (RT : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
        (Fin n → Fin n → Finset (Fin m)) → Alloc n m → Fin n → OracleProg n m (Alloc n m))
      (p : Polynomial ℕ),
      ∀ (n m : ℕ) (I : MultigraphInstance n m) (U : UnitBundles I) (X : Alloc n m) (h0 : Fin n),
        (∀ len Xs roots, ReduceTreesPrefix U X h0 len Xs roots → len ≤ n) →
        (∀ len Xs roots, ReduceTreesPrefix U X h0 len Xs roots →
          TreeHeightGtOne U (Xs len) (roots len) →
            ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j) →
        (∃ len, ReduceTreesRun U X h0 ((RT n m I.graph U.a U.b X h0).eval I.v) len) ∧
          (RT n m I.graph U.a U.b X h0).queries I.v ≤ p.eval (n + m) := by
  refine ⟨fun n m _ a b X h0 => RTprog a b X h0,
    (Polynomial.X + 1) * (Polynomial.X * (1 + Polynomial.X * 2)), ?_⟩
  intro n m I U X h0 hbd hprog
  obtain ⟨h1, h2⟩ := rt_spec U X h0 hbd hprog
  refine ⟨h1, le_trans h2 ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  gcongr <;> omega
