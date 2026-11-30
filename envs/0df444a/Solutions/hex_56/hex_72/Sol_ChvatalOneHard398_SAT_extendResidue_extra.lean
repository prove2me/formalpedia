-- Prove2me | solution 1 for ChvatalOneHard398.SAT.extendResidue_extra
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:26:00.129375+00:00
-- url     : https://prove2.me/submissions/67743b00-930c-4e53-a89a-4dc47e81bad4

import Mathlib
import Definitions.hex_0b.hex_51.Def_ChvatalOneHard398_SAT_Functional
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT
theorem forIn_range_id {σ : Type} (n : ℕ) (init : σ) (body : ℕ → σ → Id (ForInStep σ))
    (g : ℕ → σ → σ) (h : ∀ l s, body l s = pure (ForInStep.yield (g l s))) :
    forIn (List.range n) init body = (List.range n).foldl (fun s l => g l s) init := by
  rw [show body = fun l s => pure (ForInStep.yield (g l s)) from funext fun l => funext fun s => h l s]
  generalize List.range n = L
  induction L generalizing init with
  | nil => rfl
  | cons a L ih => simp only [List.forIn_cons, List.foldl_cons]; exact ih (g a init)
def carryAt (base zeroID l : ℕ) : ℕ := if l = 0 then zeroID else base + 10 * (l - 1) + 1
def digitGate (base : ℕ) (r : List ℕ) (u theta zeroID : ℕ) (subtract : Bool) (l : ℕ) : Gate :=
  ⟨[r.getD l zeroID, u, carryAt base zeroID l], 2, truthTable 3 (digitFunction subtract (Nat.testBit theta l))⟩
def arithGates (base : ℕ) (r : List ℕ) (u theta zeroID : ℕ) (subtract : Bool) (n : ℕ) : List Gate :=
  (List.range n).map (digitGate base r u theta zeroID subtract)
theorem dim_append (X : Functional) (G : List Gate) :
    ({X with gates := X.gates ++ G} : Functional).dim = X.dim + (G.map Gate.size).sum := by
  simp [Functional.dim, Nat.add_assoc]
theorem digitGate_size (base : ℕ) (r : List ℕ) (u theta zeroID : ℕ) (subtract : Bool) (l : ℕ) :
    (digitGate base r u theta zeroID subtract l).size = 10 := by
  simp [digitGate, Gate.size]
theorem arithGates_sizes (base : ℕ) (r : List ℕ) (u theta zeroID : ℕ) (subtract : Bool) (n : ℕ) :
    ((arithGates base r u theta zeroID subtract n).map Gate.size).sum = 10 * n := by
  simp [arithGates, digitGate_size, Function.comp_def, mul_comm]
theorem arith_fold (X : Functional) (r : List ℕ) (u theta zeroID : ℕ) (subtract : Bool) (n : ℕ) :
    (List.range n).foldl (fun (s : Functional × ℕ × List ℕ) l =>
      let z := pushGate s.1 [r.getD l zeroID, u, s.2.1] 2 (digitFunction subtract (theta.testBit l))
      (z.1, z.2[1]!, s.2.2 ++ [z.2[0]!])) (X, zeroID, []) =
    ({X with gates := X.gates ++ arithGates X.dim r u theta zeroID subtract n},
      carryAt X.dim zeroID n, (List.range n).map (fun l => X.dim + 10 * l)) := by
  induction n with
  | zero => simp [arithGates, carryAt]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, pushGate]
    have hd := dim_append X (arithGates X.dim r u theta zeroID subtract n)
    rw [arithGates_sizes] at hd
    simp only [arithGates] at hd
    simp only [hd, arithGates, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [digitGate, carryAt]
    · simp [hd, carryAt]
    · simp [hd]
theorem arithmetic_eq (X : Functional) (L : ℕ) (r : List ℕ) (u theta zeroID : ℕ)
    (subtract fixLast : Bool) :
    arithmetic X L r u theta zeroID subtract fixLast =
      ((if fixLast then fixOutput {X with gates := X.gates ++ arithGates X.dim r u theta zeroID subtract L}
          (carryAt X.dim zeroID L) false
        else {X with gates := X.gates ++ arithGates X.dim r u theta zeroID subtract L}),
       (List.range L).map (fun l => X.dim + 10 * l), carryAt X.dim zeroID L) := by
  unfold arithmetic
  simp only [Id.run]
  rw [forIn_range_id _ _ _ (fun l (s : Functional × ℕ × List ℕ) =>
      let z := pushGate s.1 [r.getD l zeroID, u, s.2.1] 2 (digitFunction subtract (theta.testBit l))
      (z.1, z.2[1]!, s.2.2 ++ [z.2[0]!])) (fun _ _ => rfl), arith_fold]
  cases fixLast <;> rfl
def tD (k L i : ℕ) : ℕ := k + 4 + i * (30 * L + 3)
def resAt (k L i : ℕ) : List ℕ :=
  if i = 0 then List.replicate L k else (List.range L).map (fun l => tD k L (i-1) + 20 * L + 3 + 10 * l)
def qGate (beta : ℕ) : Gate := ⟨[beta], 1, truthTable 1 (fun v => [!(v.getD 0 false)])⟩
def constGate (b : Bool) : Gate := ⟨[], 1, truthTable 0 (fun _ => [b])⟩
def tBlock (w : List ℕ) (K L i : ℕ) : List Gate :=
  let k := w.length
  arithGates (tD k L i) (resAt k L i) i (w[i]! % K) k false L ++
  arithGates (tD k L i + 10 * L) ((List.range L).map (fun l => tD k L i + 10 * l)) (k+2) K k true L ++
  [qGate (carryAt (tD k L i + 10 * L) k L)] ++
  arithGates (tD k L i + 20 * L + 3) ((List.range L).map (fun l => tD k L i + 10 * l))
    (tD k L i + 20 * L) K k true L
def tBlockFix (k L i : ℕ) : List (ℕ × Bool) :=
  [(carryAt (tD k L i) k L, false), (carryAt (tD k L i + 20 * L + 3) k L, false)]
def tBlockQ (w : List ℕ) (K L i : ℕ) : IntLinear :=
  [(i, ((w[i]! / K : ℕ) : ℤ)), (tD w.length L i + 20 * L, 1)]
def tState (w : List ℕ) (K L i : ℕ) : Functional × List ℕ × IntLinear :=
  (⟨w.length, [], [constGate false, constGate true] ++ (List.range i).flatMap (tBlock w K L),
     (List.range i).flatMap (tBlockFix w.length L)⟩,
   resAt w.length L i, (List.range i).flatMap (tBlockQ w K L))
theorem qGate_size (b : ℕ) : (qGate b).size = 3 := by simp [qGate, Gate.size]
theorem constGate_size (b : Bool) : (constGate b).size = 2 := by simp [constGate, Gate.size]
theorem tBlock_sizes (w : List ℕ) (K L i : ℕ) : ((tBlock w K L i).map Gate.size).sum = 30 * L + 3 := by
  simp only [tBlock, List.map_append, List.sum_append, arithGates_sizes, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, qGate_size]
  ring
theorem sum_flatMap' {α : Type} (L : List α) (f : α → List ℕ) :
    (L.flatMap f).sum = (L.map (fun a => (f a).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]
theorem tState_dim (w : List ℕ) (K L i : ℕ) : (tState w K L i).1.dim = tD w.length L i := by
  simp only [tState, Functional.dim, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, constGate_size, List.map_flatMap, sum_flatMap', tBlock_sizes]
  simp [tD]
  ring
def tStep (w : List ℕ) (K L : ℕ) (i : ℕ) (s : Functional × List ℕ × IntLinear) :
    Functional × List ℕ × IntLinear :=
  let add := arithmetic s.1 L s.2.1 i (w[i]! % K) w.length false true
  let cmp := arithmetic add.1 L add.2.1 (w.length+2) K w.length true false
  let q := pushGate cmp.1 [cmp.2.2] 1 (fun v => [!(v.getD 0 false)])
  let sub := arithmetic q.1 L add.2.1 q.2[0]! K w.length true true
  (sub.1, sub.2.1, s.2.2 ++ [(i, ((w[i]!/K : ℕ) : ℤ)), (q.2[0]!, 1)])
theorem fext {Y : Functional} {a : ℕ} {b : List (Finset ℕ)} {c : List Gate} {d : List (ℕ × Bool)}
    (h1 : Y.free = a) (h2 : Y.choices = b) (h3 : Y.gates = c) (h4 : Y.fixings = d) : Y = ⟨a, b, c, d⟩ := by
  cases Y; simp_all
section arith
variable (X : Functional) (L : ℕ) (r : List ℕ) (u theta zeroID : ℕ) (subtract fixLast : Bool)
theorem arith_free : (arithmetic X L r u theta zeroID subtract fixLast).1.free = X.free := by
  rw [arithmetic_eq]; cases fixLast <;> rfl
theorem arith_choices : (arithmetic X L r u theta zeroID subtract fixLast).1.choices = X.choices := by
  rw [arithmetic_eq]; cases fixLast <;> rfl
theorem arith_gates : (arithmetic X L r u theta zeroID subtract fixLast).1.gates =
    X.gates ++ arithGates X.dim r u theta zeroID subtract L := by
  rw [arithmetic_eq]; cases fixLast <;> rfl
theorem arith_fixings : (arithmetic X L r u theta zeroID subtract fixLast).1.fixings =
    X.fixings ++ (if fixLast then [(carryAt X.dim zeroID L, false)] else []) := by
  rw [arithmetic_eq]; cases fixLast <;> simp [fixOutput]
theorem arith_dim : (arithmetic X L r u theta zeroID subtract fixLast).1.dim = X.dim + 10 * L := by
  have : (arithmetic X L r u theta zeroID subtract fixLast).1.dim =
      ({X with gates := X.gates ++ arithGates X.dim r u theta zeroID subtract L} : Functional).dim := by
    rw [arithmetic_eq]; cases fixLast <;> rfl
  rw [this, dim_append, arithGates_sizes]
theorem arith_res : (arithmetic X L r u theta zeroID subtract fixLast).2.1 =
    (List.range L).map (fun l => X.dim + 10 * l) := by
  rw [arithmetic_eq]
theorem arith_carry : (arithmetic X L r u theta zeroID subtract fixLast).2.2 = carryAt X.dim zeroID L := by
  rw [arithmetic_eq]
end arith
section push
variable (X : Functional) (ins : List ℕ) (outs : ℕ) (f : List Bool → List Bool)
theorem push_free : (pushGate X ins outs f).1.free = X.free := rfl
theorem push_choices : (pushGate X ins outs f).1.choices = X.choices := rfl
theorem push_fixings : (pushGate X ins outs f).1.fixings = X.fixings := rfl
theorem push_gates : (pushGate X ins outs f).1.gates = X.gates ++ [⟨ins, outs, truthTable ins.length f⟩] := rfl
theorem push_dim : (pushGate X ins outs f).1.dim = X.dim + (outs + 2 ^ ins.length) := by
  simp [pushGate, Functional.dim, Gate.size, Nat.add_assoc]
theorem push_out : (pushGate X ins outs f).2 = (List.range outs).map (X.dim + ·) := rfl
end push
theorem tStep_eq (w : List ℕ) (K L i : ℕ) : tStep w K L i (tState w K L i) = tState w K L (i+1) := by
  have hd := tState_dim w K L i
  refine Prod.ext (fext ?_ ?_ ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only [tStep] <;>
  simp only [arith_free, arith_choices, arith_gates, arith_fixings, arith_dim, arith_res, arith_carry,
    push_free, push_choices, push_gates, push_fixings, push_dim, push_out, hd, if_true, if_false,
    Bool.false_eq_true]
  · rfl
  · rfl
  · simp [tState, tBlock, List.range_succ, qGate]
    simp only [show ∀ a : ℕ, a + 10 * L + 10 * L = a + 20 * L from fun a => by ring]
  · simp [tState, tBlockFix, List.range_succ]
    simp only [show ∀ a : ℕ, a + 10 * L + 10 * L = a + 20 * L from fun a => by ring]
  · simp [tState, resAt, tD]
    intros; ring
  · simp [tState, tBlockQ, List.range_succ]
    simp only [show ∀ a : ℕ, a + 10 * L + 10 * L = a + 20 * L from fun a => by ring]
theorem tFold (w : List ℕ) (K L n : ℕ) :
    (List.range n).foldl (fun s i => tStep w K L i s) (tState w K L 0) = tState w K L n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; exact tStep_eq w K L n
theorem residueTemplate_eq (w : List ℕ) (K : ℕ) :
    residueTemplate w K = ⟨(tState w K (residueBits K) w.length).1,
      (tState w K (residueBits K) w.length).2.1, (tState w K (residueBits K) w.length).2.2⟩ := by
  unfold residueTemplate
  simp only [Id.run]
  rw [forIn_range_id _ _ _ (tStep w K (residueBits K)) (fun _ _ => by
    simp [tStep, pushGate, Functional.dim]; rfl)]
  have h0 : ((pushGate (pushGate ⟨w.length, [], [], []⟩ [] 1 fun _ => [false]).1 [] 1 fun _ => [true]).1,
      List.replicate (residueBits K) (pushGate ⟨w.length, [], [], []⟩ [] 1 fun _ => [false]).2[0]!,
      ([] : IntLinear)) = tState w K (residueBits K) 0 := by
    simp [tState, pushGate, Functional.dim, resAt, constGate]
  rw [h0, tFold]; rfl
theorem renamed_sizes (G : List Gate) (f : ℕ → ℕ) :
    ((G.map fun g => {g with inputs := g.inputs.map f}).map Gate.size).sum = (G.map Gate.size).sum := by
  induction G with
  | nil => rfl
  | cons g G ih => simp only [List.map_cons, List.sum_cons, ih, Gate.size, List.length_map]
theorem template_dim (w : List ℕ) (K : ℕ) :
    w.length + (((residueTemplate w K).model.gates).map Gate.size).sum = tD w.length (residueBits K) w.length := by
  rw [residueTemplate_eq]
  exact tState_dim w K _ _
theorem extendResidue_dim (X0 : Functional) (u w : List ℕ) (K : ℕ) :
    (extendResidue X0 u w K).model.dim = X0.dim + (tD w.length (residueBits K) w.length - w.length) := by
  have h := template_dim w K
  simp only [extendResidue, Functional.dim, List.map_append, List.sum_append, renamed_sizes]
  omega
theorem extendResidue_extra' (X0 : Functional) (u weights : List ℕ) (K : ℕ)
    (hu : u.length = weights.length) (hlt : ∀ v ∈ u, v < X0.dim) :
    (∀ uz ∈ (extendResidue X0 u weights K).quotient,
        uz.1 < (extendResidue X0 u weights K).model.dim) ∧
    (extendResidue X0 u weights K).model.fixings.length = X0.fixings.length + 2 * weights.length ∧
    (extendResidue X0 u weights K).model.gates.length =
      X0.gates.length + 2 + weights.length * (3 * residueBits K + 1) := by
  have hdim := extendResidue_dim X0 u weights K
  refine ⟨?_, ?_, ?_⟩
  · intro uz huz
    rw [hdim]
    simp only [extendResidue, residueTemplate_eq, tState, List.mem_map, List.mem_flatMap,
      List.mem_range, tBlockQ, List.mem_cons, List.not_mem_nil, or_false] at huz
    obtain ⟨a, ⟨i, hi', hc⟩, rfl⟩ := huz
    rcases hc with rfl | rfl
    · simp only [hi', if_true]
      have : u.getD i 0 ∈ u := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have := hlt _ this
      omega
    · have h1 : ¬ (tD weights.length (residueBits K) i + 20 * residueBits K < weights.length) := by
        simp [tD]; omega
      simp only [h1, if_false]
      have : tD weights.length (residueBits K) i + 20 * residueBits K <
          tD weights.length (residueBits K) weights.length := by
        have : i + 1 ≤ weights.length := hi'
        simp only [tD]
        nlinarith
      omega
  · simp [extendResidue, residueTemplate_eq, tState, tBlockFix]
    ring
  · simp [extendResidue, residueTemplate_eq, tState, tBlock, arithGates]
    ring
end ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT
theorem solution (X0 : Functional) (u weights : List ℕ) (K : ℕ)
    (hu : u.length = weights.length) (hlt : ∀ v ∈ u, v < X0.dim) :
    (∀ uz ∈ (extendResidue X0 u weights K).quotient,
        uz.1 < (extendResidue X0 u weights K).model.dim) ∧
    (extendResidue X0 u weights K).model.fixings.length = X0.fixings.length + 2 * weights.length ∧
    (extendResidue X0 u weights K).model.gates.length =
      X0.gates.length + 2 + weights.length * (3 * residueBits K + 1) :=
  ChvatalOneHard398.SAT.L21.extendResidue_extra' X0 u weights K hu hlt
