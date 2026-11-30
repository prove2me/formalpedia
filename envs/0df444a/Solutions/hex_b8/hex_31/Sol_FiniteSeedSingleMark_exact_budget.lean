-- Prove2me | solution 1 for FiniteSeedSingleMark.exact_budget
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T17:54:28.098165+00:00
-- url     : https://prove2.me/submissions/58171d86-57bc-4822-b330-015d2eafe90e

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_b0.hex_5f.Def_T69P03FiniteSeed

namespace FiniteSeedSingleMark

/-- Double counting the seed-coordinate pairs queried: if every coordinate is
queried on at least `k` seeds, while every seed queries at most `q` distinct
coordinates, then the total incidence lower bound is bounded by the total
query capacity. This is the counting core of the necessity direction of
`exact_budget`; adaptivity does not affect the incidence count. -/
theorem query_incidence_lower_bound
    {Seed Coord : Type*} [Fintype Seed] [Fintype Coord]
    (queried : Seed → Coord → Prop) [∀ s c, Decidable (queried s c)]
    (q k : ℕ)
    (hcoord : ∀ c, k ≤ (Finset.univ.bipartiteBelow queried c).card)
    (hseed : ∀ s, (Finset.univ.bipartiteAbove queried s).card ≤ q) :
    Fintype.card Coord * k ≤ Fintype.card Seed * q := by
  have h := Finset.card_nsmul_le_card_nsmul'
    (r := queried) (s := (Finset.univ : Finset Seed))
    (t := (Finset.univ : Finset Coord)) (m := q) (n := k)
    (fun c hc => hcoord c) (fun s hs => hseed s)
  simpa [nsmul_eq_mul] using h

/-- Double counting restricted to an arbitrary finite set of seeds. -/
theorem query_incidence_lower_bound_on
    {Seed Coord : Type*} [DecidableEq Seed] [Fintype Coord]
    (seeds : Finset Seed) (queried : Seed → Coord → Prop)
    [∀ s c, Decidable (queried s c)] (q k : ℕ)
    (hcoord : ∀ c, k ≤ (seeds.bipartiteBelow queried c).card)
    (hseed : ∀ s ∈ seeds, (Finset.univ.bipartiteAbove queried s).card ≤ q) :
    Fintype.card Coord * k ≤ seeds.card * q := by
  have h := Finset.card_nsmul_le_card_nsmul'
    (r := queried) (s := seeds) (t := (Finset.univ : Finset Coord))
    (m := q) (n := k)
    (fun c hc => hcoord c) (fun s hs => hseed s hs)
  simpa [nsmul_eq_mul] using h

/- The transcript of an execution against the all-zero oracle. -/
def zeroTrace {M b : ℕ} (alg : Algorithm M b) (seed : Fin (2 ^ b)) :
    ℕ → List Bool → List (Fin M)
  | 0, _ => []
  | n + 1, history =>
      match alg.next seed history with
      | none => []
      | some i => i :: zeroTrace alg seed n (history ++ [false])

/-- If the answer on a singleton input differs from the all-zero answer,
the all-zero execution must have queried the marked coordinate. This is the
indistinguishability step needed before applying the incidence count. -/
theorem run_diff_implies_marked_in_zeroTrace
    {M b : ℕ} (alg : Algorithm M b) (seed : Fin (2 ^ b))
    (marked : Fin M) (budget : ℕ) (history : List Bool)
    (hdiff :
      run alg seed (markedOracle marked) budget history ≠
        run alg seed zeroOracle budget history) :
    marked ∈ zeroTrace alg seed budget history := by
  induction budget generalizing history with
  | zero =>
      simp [run] at hdiff
  | succ budget ih =>
      cases hnext : alg.next seed history with
      | none =>
          simp [run, hnext] at hdiff
      | some i =>
          by_cases hmark : i = marked
          · simp [zeroTrace, hnext, hmark]
          · have hrec :
                run alg seed (markedOracle marked) budget (history ++ [false]) ≠
                  run alg seed zeroOracle budget (history ++ [false]) := by
              simpa [run, hnext, markedOracle, zeroOracle, hmark] using hdiff
            have hmem := ih (history := history ++ [false]) hrec
            simpa [zeroTrace, hnext, Ne.symm hmark] using hmem
/-- Per marked coordinate, the false-negative and false-positive budgets force
at least `N - A - B` seeds outside the all-zero false-positive set to query
that coordinate. -/
theorem singleton_query_count_lower_bound
    {M b A B q : ℕ} (alg : Algorithm M b)
    (hfp : falsePositives alg q ≤ A)
    (hfn : ∀ marked : Fin M, falseNegatives alg q marked ≤ B)
    (marked : Fin M) :
    2 ^ b - A - B ≤
      ((Finset.univ : Finset (Fin (2 ^ b))).filter
        fun seed => run alg seed zeroOracle q [] = false ∧
          marked ∈ zeroTrace alg seed q []).card := by
  classical
  let accepted : Finset (Fin (2 ^ b)) :=
    Finset.univ.filter fun seed =>
      run alg seed (markedOracle marked) q [] = true
  let falsePositive : Finset (Fin (2 ^ b)) :=
    Finset.univ.filter fun seed =>
      run alg seed zeroOracle q [] = true
  have hpartition :
      accepted.card + falseNegatives alg q marked = 2 ^ b := by
    dsimp [accepted, falseNegatives]
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 ^ b))))
      (p := fun seed => run alg seed (markedOracle marked) q [] = true)
    simpa using h
  have hfnm := hfn marked
  have haccepted : 2 ^ b - B ≤ accepted.card := by
    omega
  have hfp : falsePositive.card ≤ A := by
    simpa [falsePositive, falsePositives] using hfp
  have hdiff :
      2 ^ b - A - B ≤ (accepted \ falsePositive).card := by
    calc
      2 ^ b - A - B ≤ accepted.card - falsePositive.card := by omega
      _ ≤ (accepted \ falsePositive).card :=
        Finset.le_card_sdiff falsePositive accepted
  have hsubset :
      accepted \ falsePositive ⊆
        (Finset.univ : Finset (Fin (2 ^ b))).filter
          fun seed => run alg seed zeroOracle q [] = false ∧
            marked ∈ zeroTrace alg seed q [] := by
    intro seed hseed
    have hseed' := Finset.mem_sdiff.mp hseed
    have haccept : run alg seed (markedOracle marked) q [] = true :=
      (Finset.mem_filter.mp hseed'.1).2
    have hnotfp : run alg seed zeroOracle q [] ≠ true := by
      intro hz
      exact hseed'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    have hzero : run alg seed zeroOracle q [] = false := by
      cases hz : run alg seed zeroOracle q [] <;> simp_all
    have hmark :
        run alg seed (markedOracle marked) q [] ≠
          run alg seed zeroOracle q [] := by
      simp [haccept, hzero]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hzero,
        run_diff_implies_marked_in_zeroTrace alg seed marked q [] hmark⟩
  exact hdiff.trans (Finset.card_le_card hsubset)

/-- If a set of exactly `A` seeds contains every all-zero false positive,
then each marked coordinate is queried on at least `N - A - B` of the other
seeds. -/
theorem singleton_query_count_outside_bad
    {M b A B q : ℕ} (alg : Algorithm M b)
    (hfn : ∀ marked : Fin M, falseNegatives alg q marked ≤ B)
    (marked : Fin M) (bad : Finset (Fin (2 ^ b)))
    (hfpSubset :
      (Finset.univ.filter fun seed =>
        run alg seed zeroOracle q [] = true) ⊆ bad)
    (hbadCard : bad.card = A) :
    2 ^ b - A - B ≤
      ((Finset.univ : Finset (Fin (2 ^ b))).filter
        fun seed => seed ∉ bad ∧ marked ∈ zeroTrace alg seed q []).card := by
  classical
  let accepted : Finset (Fin (2 ^ b)) :=
    Finset.univ.filter fun seed =>
      run alg seed (markedOracle marked) q [] = true
  have hpartition :
      accepted.card + falseNegatives alg q marked = 2 ^ b := by
    dsimp [accepted, falseNegatives]
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 ^ b))))
      (p := fun seed => run alg seed (markedOracle marked) q [] = true)
    simpa using h
  have hfnm := hfn marked
  have haccepted : 2 ^ b - B ≤ accepted.card := by omega
  have hdiff :
      2 ^ b - A - B ≤ (accepted \ bad).card := by
    calc
      2 ^ b - A - B ≤ accepted.card - bad.card := by omega
      _ ≤ (accepted \ bad).card := Finset.le_card_sdiff bad accepted
  have hsubset :
      accepted \ bad ⊆
        (Finset.univ : Finset (Fin (2 ^ b))).filter
          fun seed => seed ∉ bad ∧ marked ∈ zeroTrace alg seed q [] := by
    intro seed hseed
    have hs := Finset.mem_sdiff.mp hseed
    have haccept : run alg seed (markedOracle marked) q [] = true :=
      (Finset.mem_filter.mp hs.1).2
    have hzero : run alg seed zeroOracle q [] = false := by
      cases hz : run alg seed zeroOracle q [] with
      | false => rfl
      | true =>
          have hmem : seed ∈
              (Finset.univ.filter fun seed =>
                run alg seed zeroOracle q [] = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
          exact False.elim (hs.2 (hfpSubset hmem))
    have hmark :
        run alg seed (markedOracle marked) q [] ≠
          run alg seed zeroOracle q [] := by
      simp [haccept, hzero]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hs.2,
        run_diff_implies_marked_in_zeroTrace alg seed marked q [] hmark⟩
  exact hdiff.trans (Finset.card_le_card hsubset)
/-- The all-zero transcript contains at most one entry per query step. -/
theorem zeroTrace_length_le
    {M b : ℕ} (alg : Algorithm M b) (seed : Fin (2 ^ b))
    (budget : ℕ) (history : List Bool) :
    (zeroTrace alg seed budget history).length ≤ budget := by
  induction budget generalizing history with
  | zero =>
      simp [zeroTrace]
  | succ budget ih =>
      cases hnext : alg.next seed history with
      | none =>
          simp [zeroTrace, hnext]
      | some i =>
          have hlen := ih (history := history ++ [false])
          simp only [zeroTrace, hnext, List.length_cons]
          omega

/-- Necessary query-budget inequality for every feasible algorithm. This
combines singleton indistinguishability with the seed-coordinate incidence
counting lemma above. -/
theorem feasible_query_budget_lower_bound
    {M b A B q : ℕ} (alg : Algorithm M b)
    (hA : A ≤ 2 ^ b)
    (hfp : falsePositives alg q ≤ A)
    (hfn : ∀ marked : Fin M, falseNegatives alg q marked ≤ B) :
    M * (2 ^ b - A - B) ≤ (2 ^ b - A) * q := by
  classical
  let falsePositive : Finset (Fin (2 ^ b)) :=
    Finset.univ.filter fun seed =>
      run alg seed zeroOracle q [] = true
  have hfpCard : falsePositive.card ≤ A := by
    simpa [falsePositive, falsePositives] using hfp
  have hAcard : A ≤ (Finset.univ : Finset (Fin (2 ^ b))).card := by
    simpa using hA
  obtain ⟨bad, hfpSubset, hbadSubset, hbadCard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ falsePositive)
      hfpCard hAcard
  let goodSeeds : Finset (Fin (2 ^ b)) := Finset.univ \ bad
  let queried : Fin (2 ^ b) → Fin M → Prop :=
    fun seed marked => marked ∈ zeroTrace alg seed q []
  have hgoodCard : goodSeeds.card = 2 ^ b - A := by
    dsimp [goodSeeds]
    rw [Finset.card_sdiff_of_subset hbadSubset]
    simp [hbadCard]
  have hcoord (marked : Fin M) :
      2 ^ b - A - B ≤
        (goodSeeds.bipartiteBelow queried marked).card := by
    have heq :
        goodSeeds.bipartiteBelow queried marked =
          (Finset.univ : Finset (Fin (2 ^ b))).filter
            fun seed => seed ∉ bad ∧ marked ∈ zeroTrace alg seed q [] := by
      ext seed
      simp [Finset.bipartiteBelow, goodSeeds, queried, Finset.mem_sdiff]
    rw [heq]
    exact singleton_query_count_outside_bad alg hfn marked bad hfpSubset hbadCard
  have hseed (seed : Fin (2 ^ b)) :
      (Finset.univ.bipartiteAbove queried seed).card ≤ q := by
    have heq :
        (Finset.univ.bipartiteAbove queried seed) =
          (zeroTrace alg seed q []).toFinset := by
      ext marked
      simp [Finset.bipartiteAbove, queried]
    rw [heq]
    exact (zeroTrace alg seed q []).toFinset_card_le.trans
      (zeroTrace_length_le alg seed q [])
  have h := query_incidence_lower_bound_on goodSeeds queried q
    (2 ^ b - A - B) hcoord (fun seed _ => hseed seed)
  simpa [hgoodCard, Fintype.card_fin] using h

/-- The necessary direction of the published exact-budget statement. -/
theorem feasible_implies_claimedMinimum_le
    (M b A B q : ℕ) (hA : A ≤ 2 ^ b) (_hB : B ≤ 2 ^ b)
    (hfeasible : feasible M b A B q) :
    claimedMinimum M b A B ≤ q := by
  obtain ⟨alg, hfp, hfn⟩ := hfeasible
  by_cases hcase : 2 ^ b ≤ A + B
  · simp [claimedMinimum, hcase]
  · have hbudget :=
      feasible_query_budget_lower_bound alg hA hfp hfn
    have hden : 0 < 2 ^ b - A := by omega
    have hdiv :
        (M * (2 ^ b - A - B) + (2 ^ b - A) - 1) /
          (2 ^ b - A) ≤ q := by
      rw [Nat.div_le_iff_le_mul_add_pred hden]
      omega
    simpa [claimedMinimum, hcase] using hdiv

/-- Zero-query attainability in the branch where the two error budgets
overlap. -/
theorem feasible_of_overlapping_error_budgets
    (M b A B q : ℕ) (hA : A ≤ 2 ^ b) (hB : B ≤ 2 ^ b)
    (hoverlap : 2 ^ b ≤ A + B) :
    feasible M b A B q := by
  classical
  let N := 2 ^ b
  obtain ⟨positiveSeeds, _, hposUniv, hposCard⟩ :=
    Finset.exists_subsuperset_card_eq
      (s := (∅ : Finset (Fin N))) (t := Finset.univ) (n := N - B)
      (by simp) (by simp)
      (by simpa [N] using Nat.sub_le N B)
  let alg : Algorithm M b :=
    ⟨fun _ _ => none, fun seed _ => decide (seed ∈ positiveSeeds)⟩
  have hrun (seed : Fin N) (oracle : Fin M → Bool) (history : List Bool) :
      run alg seed oracle q history = decide (seed ∈ positiveSeeds) := by
    induction q with
    | zero => simp [run, alg]
    | succ q => simp [run, alg]
  refine ⟨alg, ?_, ?_⟩
  · have hEq :
        (Finset.univ.filter fun seed =>
          run alg seed zeroOracle q [] = true) = positiveSeeds := by
      ext seed
      simp [hrun, Finset.mem_univ]
    rw [falsePositives, hEq, hposCard]
    dsimp [N]
    omega
  · intro marked
    have hEq :
        (Finset.univ.filter fun seed =>
          run alg seed (markedOracle marked) q [] = false) =
            Finset.univ \ positiveSeeds := by
      ext seed
      simp [hrun, Finset.mem_sdiff]
    rw [falseNegatives, hEq]
    have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp [N]
    rw [Finset.card_sdiff_of_subset hposUniv, hposCard, hcard]
    omega

/-- A block of at most R consecutive integers has distinct residues modulo R. -/
private theorem consecutive_residues_injective (R K base : ℕ) (hKR : K ≤ R) :
    Function.Injective (fun t : Fin K => (base + t.val) % R) := by
  intro x y heq
  apply Fin.ext
  have h : Nat.ModEq R (base + x.val) (base + y.val) := heq
  have hc := Nat.ModEq.add_left_cancel' base h
  change x.val % R = y.val % R at hc
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt hKR),
    Nat.mod_eq_of_lt (lt_of_lt_of_le y.isLt hKR)] at hc
  exact hc

/-- The t-th query on a non-accepting seed visits successive positions of a
round-robin assignment of K copies of each coordinate to R seeds. -/
private def cyclicAlgorithm (M b A K R : ℕ) (hK : 0 < K) : Algorithm M b where
  next := fun seed history =>
    if seed.val < A ∨ true ∈ history then none
    else if h : seed.val - A + history.length * R < M * K then
      some ⟨(seed.val - A + history.length * R) / K,
        (Nat.div_lt_iff_lt_mul hK).2 (by nlinarith)⟩
    else none
  answer := fun seed history => decide (seed.val < A) || history.any id

/-- Once a positive oracle answer has appeared, the policy accepts. -/
private theorem cyclic_run_positive {M b A K R : ℕ} (hK : 0 < K)
    (seed : Fin (2 ^ b)) (oracle : Fin M → Bool) (budget : ℕ)
    (history : List Bool) (h : history.any id = true) :
    run (cyclicAlgorithm M b A K R hK) seed oracle budget history = true := by
  have hm : true ∈ history := by simpa using h
  cases budget with
  | zero => simp [run, cyclicAlgorithm, h]
  | succ budget => simp [run, cyclicAlgorithm, hm, h]

/-- On the all-zero oracle, the policy accepts exactly its first A seeds. -/
private theorem cyclic_run_zero {M b A K R : ℕ} (hK : 0 < K)
    (seed : Fin (2 ^ b)) (budget : ℕ) (history : List Bool) :
    run (cyclicAlgorithm M b A K R hK) seed zeroOracle budget history =
      (decide (seed.val < A) || history.any id) := by
  induction budget generalizing history with
  | zero => rfl
  | succ budget ih =>
      by_cases h : seed.val < A ∨ true ∈ history
      · simp [run, cyclicAlgorithm, h]
      · have hs : ¬ seed.val < A := by tauto
        have hm : true ∉ history := by tauto
        have hh : history.any id = false := by
          cases he : history.any id <;> simp_all
        by_cases hz : seed.val - A + history.length * R < M * K
        · simp [run, cyclicAlgorithm, hz, zeroOracle, hs, hm, hh]
          change run (cyclicAlgorithm M b A K R hK) seed zeroOracle budget
            (history ++ [false]) = false
          rw [ih]
          simp [hs, hh, List.any_append]
        · simp [run, cyclicAlgorithm, h, hz, hs, hm, hh]

/-- A marked coordinate is accepted when one of its round-robin positions
appears within the available query budget. -/
private theorem cyclic_run_hits {M b A K R : ℕ} (hK : 0 < K)
    (seed : Fin (2 ^ b)) (marked : Fin M) (budget : ℕ) (history : List Bool)
    (t : ℕ) (hs : A ≤ seed.val) (hh : true ∉ history)
    (ht : history.length ≤ t) (htq : t < history.length + budget)
    (hz : seed.val - A + t * R < M * K)
    (hj : (seed.val - A + t * R) / K = marked.val) :
    run (cyclicAlgorithm M b A K R hK) seed (markedOracle marked)
      budget history = true := by
  induction budget generalizing history with
  | zero => omega
  | succ budget ih =>
      have hfirst : seed.val - A + history.length * R < M * K := by
        have hm := Nat.mul_le_mul_right R ht
        omega
      let first : Fin M :=
        ⟨(seed.val - A + history.length * R) / K,
          (Nat.div_lt_iff_lt_mul hK).2 (by nlinarith)⟩
      have hnxt : (cyclicAlgorithm M b A K R hK).next seed history = some first := by
        simp [cyclicAlgorithm, not_lt.mpr hs, hh, hfirst, first]
      simp only [run, hnxt]
      by_cases heq : first = marked
      · have hpos : (history ++ [markedOracle marked first]).any id = true := by
          simp [markedOracle, heq, List.any_append]
        exact cyclic_run_positive hK seed (markedOracle marked) budget _ hpos
      · have hfalse : markedOracle marked first = false := by
          simp [markedOracle, heq]
        rw [hfalse]
        have hh' : true ∉ history ++ [false] := by simp [hh]
        have ht' : (history ++ [false]).length ≤ t := by
          simp only [List.length_append, List.length_singleton]
          by_contra hn
          have ht0 : t = history.length := by omega
          have hf : first = marked := by
            apply Fin.ext
            simpa [first, ht0] using hj
          exact heq hf
        apply ih (history ++ [false]) hh' ht'
        simp only [List.length_append, List.length_singleton]
        omega

/-- Map the K copies of a coordinate to K distinct non-accepting seeds. -/
private def assignedSeed {M b A K R : ℕ} (hR : 0 < R) (hN : A + R ≤ 2 ^ b)
    (marked : Fin M) (t : Fin K) : Fin (2 ^ b) :=
  ⟨A + (marked.val * K + t.val) % R, by
    have hm := Nat.mod_lt (marked.val * K + t.val) hR
    omega⟩

private theorem assignedSeed_injective {M b A K R : ℕ} (hR : 0 < R)
    (hN : A + R ≤ 2 ^ b) (hKR : K ≤ R) (marked : Fin M) :
    Function.Injective (assignedSeed (A := A) (K := K) hR hN marked) := by
  intro s t h
  have hv := congrArg Fin.val h
  dsimp [assignedSeed] at hv
  have hm : (marked.val * K + s.val) % R = (marked.val * K + t.val) % R := by
    omega
  exact consecutive_residues_injective R K (marked.val * K) hKR hm

private theorem cyclic_run_below_A {M b A K R : ℕ} (hK : 0 < K)
    (seed : Fin (2 ^ b)) (oracle : Fin M → Bool) (budget : ℕ)
    (hs : seed.val < A) :
    run (cyclicAlgorithm M b A K R hK) seed oracle budget [] = true := by
  cases budget <;> simp [run, cyclicAlgorithm, hs]

/-- Every assigned seed observes its marked coordinate within q queries. -/
private theorem cyclic_accept_assigned {M b A K R q : ℕ} (hK : 0 < K)
    (hR : 0 < R) (hN : A + R ≤ 2 ^ b) (hq : M * K ≤ q * R)
    (marked : Fin M) (t : Fin K) :
    run (cyclicAlgorithm M b A K R hK)
      (assignedSeed (A := A) hR hN marked t) (markedOracle marked) q [] = true := by
  let z := marked.val * K + t.val
  let s := assignedSeed (A := A) hR hN marked t
  have hz : z < M * K := by
    dsimp [z]
    have hm := marked.isLt
    have ht := t.isLt
    nlinarith
  have htime : z / R < q := (Nat.div_lt_iff_lt_mul hR).2 (lt_of_lt_of_le hz hq)
  have hs : A ≤ s.val := by dsimp [s, assignedSeed]; omega
  have hposition : s.val - A + (z / R) * R = z := by
    dsimp [s, assignedSeed, z]
    rw [Nat.add_sub_cancel_left]
    simpa [Nat.mul_comm] using Nat.mod_add_div (marked.val * K + t.val) R
  have hcoord : z / K = marked.val := by
    have hm := Nat.mul_add_div hK marked.val t.val
    rw [Nat.div_eq_of_lt t.isLt, Nat.add_zero] at hm
    simpa [z, Nat.mul_comm] using hm
  apply cyclic_run_hits hK s marked q [] (z / R) hs
  · simp
  · simp
  · simpa using htime
  · simpa [hposition] using hz
  · simpa [hposition] using hcoord

private theorem cyclic_false_positives_le {M b A K R q : ℕ} (hK : 0 < K) :
    falsePositives (cyclicAlgorithm M b A K R hK) q ≤ A := by
  classical
  let S : Finset (Fin (2 ^ b)) := Finset.univ.filter fun seed => seed.val < A
  let f : {seed // seed ∈ S} → Fin A := fun seed =>
    ⟨seed.val.val, by
      have hmem := seed.property
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Fin.ext
    have hv := congrArg (fun i : Fin A => i.val) h
    exact hv
  have hc : S.card ≤ A := by
    have h := Fintype.card_le_of_injective f hinj
    simpa using h
  have heq : falsePositives (cyclicAlgorithm M b A K R hK) q = S.card := by
    unfold falsePositives
    congr 1
    ext seed
    simp [S, cyclic_run_zero]
  rw [heq]
  exact hc

/-- Each marked coordinate has at least A+K accepting seeds: the A
unconditional seeds and its K distinct round-robin seeds. -/
private theorem cyclic_false_negatives_le {M b A K R q : ℕ} (hK : 0 < K)
    (hR : 0 < R) (hN : A + R ≤ 2 ^ b) (hKR : K ≤ R)
    (hq : M * K ≤ q * R) (marked : Fin M) :
    falseNegatives (cyclicAlgorithm M b A K R hK) q marked ≤ 2 ^ b - (A + K) := by
  classical
  let alg := cyclicAlgorithm M b A K R hK
  let P : Finset (Fin (2 ^ b)) :=
    Finset.univ.filter fun seed => run alg seed (markedOracle marked) q [] = true
  let f : Fin A → {seed // seed ∈ P} := fun i =>
    ⟨⟨i.val, by have := i.isLt; omega⟩, by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact cyclic_run_below_A hK _ (markedOracle marked) q i.isLt⟩
  let g : Fin K → {seed // seed ∈ P} := fun t =>
    ⟨assignedSeed (A := A) hR hN marked t, by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact cyclic_accept_assigned hK hR hN hq marked t⟩
  let embed : Fin A ⊕ Fin K → {seed // seed ∈ P} := Sum.elim f g
  have hinj : Function.Injective embed := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hv := congrArg (fun v : {seed // seed ∈ P} => v.val.val) h
        dsimp [embed, f] at hv
        exact congrArg Sum.inl (Fin.ext hv)
      | inr y =>
        have hv := congrArg (fun v : {seed // seed ∈ P} => v.val.val) h
        dsimp [embed, f, g, assignedSeed] at hv
        have hx := x.isLt
        omega
    | inr x =>
      cases y with
      | inl y =>
        have hv := congrArg (fun v : {seed // seed ∈ P} => v.val.val) h
        dsimp [embed, f, g, assignedSeed] at hv
        have hy := y.isLt
        omega
      | inr y =>
        have hv := congrArg (fun v : {seed // seed ∈ P} => v.val) h
        dsimp [embed, g] at hv
        have heq := assignedSeed_injective hR hN hKR marked hv
        exact congrArg Sum.inr heq
  have hpos : A + K ≤ P.card := by
    have h := Fintype.card_le_of_injective embed hinj
    simpa using h
  have hpartition : P.card + falseNegatives alg q marked = 2 ^ b := by
    dsimp [P, falseNegatives]
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 ^ b))))
      (p := fun seed => run alg seed (markedOracle marked) q [] = true)
    simpa using h
  change falseNegatives alg q marked ≤ 2 ^ b - (A + K)
  omega

/-- Construct a feasible policy in the non-overlapping budget regime. -/
theorem feasible_of_nonoverlapping_error_budgets
    (M b A B q : ℕ) (hA : A ≤ 2 ^ b) (_hB : B ≤ 2 ^ b)
    (hstrict : ¬ 2 ^ b ≤ A + B)
    (hmin : claimedMinimum M b A B ≤ q) :
    feasible M b A B q := by
  let N := 2 ^ b
  let R := N - A
  let K := N - A - B
  have hR : 0 < R := by dsimp [R, N]; omega
  have hK : 0 < K := by dsimp [K, N]; omega
  have hN : A + R ≤ 2 ^ b := by dsimp [R, N]; omega
  have hKR : K ≤ R := by dsimp [K, R]; omega
  have hdiv : (M * K + R - 1) / R ≤ q := by
    simpa [claimedMinimum, hstrict, K, R, N] using hmin
  have hcapacity : M * K ≤ q * R := by
    have h := (Nat.div_le_iff_le_mul_add_pred hR).1 hdiv
    have h' : M * K ≤ R * q := by omega
    simpa [Nat.mul_comm] using h'
  let alg := cyclicAlgorithm M b A K R hK
  refine ⟨alg, cyclic_false_positives_le hK, ?_⟩
  intro marked
  have hneg := cyclic_false_negatives_le hK hR hN hKR hcapacity marked
  have hBbound : 2 ^ b - (A + K) ≤ B := by dsimp [K, N]; omega
  exact le_trans hneg hBbound
end FiniteSeedSingleMark

theorem solution : FiniteSeedSingleMark.ExactBudgetStatement := by
  intro M b A B hA hB q
  constructor
  · exact FiniteSeedSingleMark.feasible_implies_claimedMinimum_le M b A B q hA hB
  · intro hmin
    by_cases hoverlap : 2 ^ b ≤ A + B
    · exact FiniteSeedSingleMark.feasible_of_overlapping_error_budgets M b A B q hA hB hoverlap
    · exact FiniteSeedSingleMark.feasible_of_nonoverlapping_error_budgets
        M b A B q hA hB hoverlap hmin

