-- Prove2me | solution 1 for NodeStableProj.Main.prog_release_run
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:47:40.733012+00:00
-- url     : https://prove2.me/submissions/72a72faa-8674-4b75-a0fe-c1a37a1be0e1

import Mathlib
import Theorems.hex_ee.hex_07.Thm_NodeStableProj_Main_prog_general_run
import Theorems.hex_4d.hex_ea.Thm_NodeStableProj_Main_prog_preamble_run

section
/-! A Hoare-style kit for the machine: `To P t k s Q` says that from `s` a state satisfying `Q`
is reached within `k` steps. -/

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {Q Q' : State → Prop} {k : ℕ} {s : State}
  {pc : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ} {M : ℤ → ℝ} {I : ℤ → ℤ} {cur : ℕ}

lemma To.done (h : Q s) : To P t k s Q := ⟨0, Nat.zero_le _, h⟩

lemma To.trans {k1 k2 : ℕ} (h : To P t k1 s Q) (h' : ∀ s', Q s' → To P t k2 s' Q')
    (hk : k1 + k2 ≤ k) : To P t k s Q' := by
  obtain ⟨n, hn, hq⟩ := h
  obtain ⟨m, hm, hq'⟩ := h' _ hq
  refine ⟨m + n, by omega, ?_⟩
  rw [Function.iterate_add_apply]; exact hq'

lemma To.mono {k' : ℕ} (h : To P t k s Q) (hk : k ≤ k') : To P t k' s Q := by
  obtain ⟨n, hn, hq⟩ := h; exact ⟨n, hn.trans hk, hq⟩

lemma To.step1 {s' : State} (hs : step P t s = s') (h : To P t k s' Q) : To P t (k + 1) s Q := by
  obtain ⟨n, hn, hq⟩ := h
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply, hs]; exact hq

lemma At.left {a b : List Instr} (h : At P pc (a ++ b)) : At P pc a := by
  intro i hi
  rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]

lemma At.right {a b : List Instr} (h : At P pc (a ++ b)) {pc' : ℕ} (e : pc' = pc + a.length) :
    At P pc' b := by
  intro i hi
  have := h (a.length + i) (by rw [List.length_append]; omega)
  rw [e, Nat.add_assoc, this, List.getElem_append_right (Nat.le_add_right _ _)]
  simp

lemma core_at {i : RAMInstr} (h : P[pc]? = some (.core i)) :
    (coreProgram P)[pc]? = some i := by
  simp [coreProgram, h]

section
variable {d a b q i : ℕ} {tg : ℕ}

lemma i_iload (h : P[pc]? = some (.iload d a))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (I (Pt a))) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_istore (h : P[pc]? = some (.istore a b))
    (H : To P t k (mk (pc + 1) R Pt M (Function.update I (Pt a) (Pt b)) cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_padd (h : P[pc]? = some (.padd d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a + Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_psub (h : P[pc]? = some (.psub d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a - Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_pset {c : ℤ} (h : P[pc]? = some (.core (.pset q c)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q c) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pjle_t (h : P[pc]? = some (.core (.pjle q i tg))) (hc : Pt q ≤ Pt i)
    (H : To P t k (mk tg R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_pjle_f (h : P[pc]? = some (.core (.pjle q i tg))) (hc : ¬ Pt q ≤ Pt i)
    (H : To P t k (mk (pc + 1) R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

end

end NodeStableProj.ReleaseProg
end

section
open MeasureTheory

namespace NodeStableProj.Dev.L36
open NodeStableProj.Main PrivLearn.Generic

lemma lexPairs_lt (V : Finset ℕ) (p : ℕ × ℕ) (hp : p ∈ lexPairs V) : p.1 < p.2 ∧ p.1 ∈ V ∧ p.2 ∈ V := by
  simp only [lexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort,
    decide_eq_true_eq] at hp
  obtain ⟨u, hu, v, ⟨hv, huv⟩, rfl⟩ := hp
  exact ⟨huv, hu, hv⟩

lemma lexPairs_nodup (V : Finset ℕ) : (lexPairs V).Nodup := by
  unfold lexPairs
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · apply List.Nodup.map (f := fun v : ℕ => (_, v)) (fun x y h => by simpa using h)
    exact (Finset.sort_nodup _ _).filter _
  · apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
    intro x _ y _ hxy
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro p ⟨v, _, rfl⟩ ⟨w, _, hw⟩
    have := congrArg Prod.fst hw
    simp only at this
    exact hxy this.symm

end NodeStableProj.Dev.L36
end

section
/-! Verification of the program: exact simulation of the abstract algorithm. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main SmaleNinth

/-- Fixed data of a run. -/
structure Par where
  n : ℕ
  D : ℕ
  Dh : ℕ
  ε : ℝ
  τ : ℝ
  B : ℤ
  hB : 0 ≤ B
  I0 : ℤ → ℤ

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {G : Par} {σ : AS}

end NodeStableProj.ReleaseProg
end

section
/-! The greedy fallback loop and the whole run of the program. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {G : Par} {σ : AS}

/-! ### The whole program -/

lemma i_halt (h : P[pc]? = some Instr.halt) {Q : State → Prop} {k : ℕ}
    (H : Q ⟨⟨pc + 1, R, Pt, M⟩, I, cur, true⟩) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  To.step1 (s' := ⟨⟨pc + 1, R, Pt, M⟩, I, cur, true⟩) (by simp [step, h]) (To.done H)

lemma at_self (P : Program) : At P 0 P := fun i h => by
  rw [Nat.zero_add]; exact List.getElem?_eq_getElem h

end NodeStableProj.ReleaseProg
end

section
/-! The output law: the tape-driven abstract algorithm against Algorithm 5. -/

set_option linter.unusedSimpArgs false

open MeasureTheory Set
open scoped ENNReal

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main PrivLearn.Generic

/-! ### The probability of a raised flag -/

instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-! ### Measurability -/

instance : MeasurableSpace (List (ℕ × ℕ)) := ⊤
instance : DiscreteMeasurableSpace (List (ℕ × ℕ)) := ⟨fun _ => trivial⟩

def AS.tup (σ : AS) := (σ.e, σ.c, σ.f, σ.s, σ.H, σ.a, σ.bad)

instance : MeasurableSpace AS := MeasurableSpace.comap AS.tup inferInstance

variable {α : Type*} [MeasurableSpace α]

/-! ### The noise-driven version of the abstract algorithm -/

variable (D Dh : ℕ) (τ ε : ℝ)

/-! ### Lazy sampling on both sides -/


/-! The noise side. -/

section
variable {V : Finset ℕ} {M : ℕ} (u0 : ↥V) (hM : 0 < M)

end

end NodeStableProj.ReleaseProg
end

section
/-! Lemma B.1 (sorted input): the program has the output law of Algorithm 5 and runs in linear
time. -/

set_option linter.unusedSimpArgs false

open MeasureTheory Set
open scoped ENNReal

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main PrivLearn.Generic

/-! ### The greedy fallback rule -/

lemma mem_lexPairs (V : Finset ℕ) (p : ℕ × ℕ) :
    p ∈ lexPairs V ↔ p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 := by
  constructor
  · intro h
    obtain ⟨a, b, c⟩ := NodeStableProj.Dev.L36.lexPairs_lt V p h
    exact ⟨b, c, a⟩
  · rintro ⟨a, b, c⟩
    unfold lexPairs
    rw [List.mem_flatMap]
    refine ⟨p.1, (Finset.mem_sort _).2 a, ?_⟩
    rw [List.mem_map]
    exact ⟨p.2, List.mem_filter.2 ⟨(Finset.mem_sort _).2 b, by simpa using c⟩, rfl⟩

lemma mem_lexEdges (G : Graph) (p : ℕ × ℕ) :
    p ∈ lexEdges G ↔ (p.1 ∈ G.V ∧ p.2 ∈ G.V ∧ p.1 < p.2) ∧ s(p.1, p.2) ∈ G.E := by
  unfold lexEdges
  rw [List.mem_filter, mem_lexPairs, decide_eq_true_eq]

lemma lexEdges_nodup (G : Graph) : (lexEdges G).Nodup :=
  (NodeStableProj.Dev.L36.lexPairs_nodup G.V).filter _

/-! ### Algorithm 5 against the noise-driven abstract algorithm -/

section corr
variable (D Dh : ℕ) (εt : ℝ) (V : Finset ℕ) (ν : ℕ → ℕ → ℝ × ℝ)

lemma br_H (u a : ℕ) (b : Bool) (σ : AS) : (br D Dh u a b σ).H = σ.H := by
  unfold br; split <;> rfl

variable (hε : 0 < εt)
include hε

end corr

end NodeStableProj.ReleaseProg
end

section
/-! Lemma B.1 on an arbitrary encoding: normalise and sort the edge list, then run the program for
the sorted input. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgG
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### The whole program -/

def normN (p : ℕ × ℕ) : ℕ × ℕ := (min p.1 p.2, max p.1 p.2)

lemma sym_normN (p : ℕ × ℕ) : s((normN p).1, (normN p).2) = s(p.1, p.2) := by
  unfold normN
  rcases le_total p.1 p.2 with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; exact Sym2.eq_swap

lemma facts (n : ℕ) (G : Graph) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hV : G.V = Finset.Icc 1 n) (h : IsEncoding G vs es) :
    vs.length = n ∧ (∀ p ∈ lexEdges G, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) ∧
      es.length = G.E.card ∧ (lexEdges G).length = es.length ∧
      (es.map normN).Perm (lexEdges G) := by
  obtain ⟨nd, hvs, nde, he⟩ := h
  have hcard : es.length = G.E.card := by
    rw [← he, List.toFinset_card_of_nodup nde, List.length_map]
  have hmap : (es.map normN).map (fun p => s(p.1, p.2)) = es.map (fun p => s(p.1, p.2)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun p _ => sym_normN p)
  have ndn : (es.map normN).Nodup := by
    refine List.Nodup.of_map (fun p => s(p.1, p.2)) ?_
    rw [hmap]; exact nde
  have hperm : (es.map normN).Perm (lexEdges G) := by
    rw [List.perm_ext_iff_of_nodup ndn (lexEdges_nodup G)]
    intro q
    rw [mem_lexEdges]
    constructor
    · intro hq
      have hqE : s(q.1, q.2) ∈ G.E := by
        rw [← he, List.mem_toFinset, ← hmap]
        exact List.mem_map.2 ⟨q, hq, rfl⟩
      have h1 := G.edge_subset _ hqE q.1 (Sym2.mem_mk_left _ _)
      have h2 := G.edge_subset _ hqE q.2 (Sym2.mem_mk_right _ _)
      have h3 := G.loopless _ hqE
      rw [Sym2.mk_isDiag_iff] at h3
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
      refine ⟨⟨h1, h2, lt_of_le_of_ne ?_ h3⟩, hqE⟩
      exact min_le_max
    · rintro ⟨⟨_, _, hlt⟩, hqE⟩
      rw [← he, List.mem_toFinset, ← hmap] at hqE
      obtain ⟨r, hr, e⟩ := List.mem_map.1 hqE
      have hr' : r.1 ≤ r.2 := by
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hr
        exact min_le_max
      have : r = q := by
        rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
        · exact Prod.ext a b
        · omega
      exact this ▸ hr
  refine ⟨?_, ?_, hcard, ?_, hperm⟩
  · rw [← List.toFinset_card_of_nodup nd, hvs, hV, Nat.card_Icc]; omega
  · intro p hp
    obtain ⟨⟨a, b, c⟩, _⟩ := (mem_lexEdges G p).1 hp
    rw [hV, Finset.mem_Icc] at a b
    omega
  · rw [← hperm.length_eq, List.length_map]

end NodeStableProj.ReleaseProgG
end

section
/-! The relabelling program: replace vertex labels by their ranks, run the program for the vertex
set `[n]` (relocated), translate the output back. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgE
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### Relocation -/

def shiftS (K : ℕ) (s : State) : State := { s with core := { s.core with pc := s.core.pc + K } }

lemma step_relo (A Q : Program) (K L : ℕ) (hQ : ∀ i op, A[i]? = some op →
      Q[i + K]? = some (relo K L op)) (t : ℕ → unitInterval) (s : State) (op : Instr)
    (hs : s.halted = false) (hop : A[s.core.pc]? = some op) (hne : op ≠ .halt) :
    step Q t (shiftS K s) = shiftS K (step A t s) ∧ (step A t s).halted = false := by
  have hq := hQ _ _ hop
  obtain ⟨⟨pc, R, Pt, M⟩, I, cur, h⟩ := s
  simp only at hs hop hq
  subst hs
  have e : pc + 1 + K = pc + K + 1 := by omega
  cases op with
  | halt => exact absurd rfl hne
  | core i =>
    have hc : (coreProgram A)[pc]? = some i := core_at hop
    cases i with
    | jle i tg =>
      have hc' : (coreProgram Q)[pc + K]? = some (.jle i (tg + K)) := core_at hq
      simp only [step, shiftS, hop, hq, relo, RAMStep, hc, hc', Bool.false_eq_true, if_false]
      by_cases h : R i ≤ 0 <;> simp [h, e]
    | pjle q i tg =>
      have hc' : (coreProgram Q)[pc + K]? = some (.pjle q i (tg + K)) := core_at hq
      simp only [step, shiftS, hop, hq, relo, RAMStep, hc, hc', Bool.false_eq_true, if_false]
      by_cases h : Pt q ≤ Pt i <;> simp [h, e]
    | _ =>
      have hc' := core_at (P := Q) (pc := pc + K) hq
      simp [step, shiftS, hop, hq, relo, RAMStep, hc, hc', e]
  | _ => simp [step, shiftS, hop, hq, relo, e]

lemma sim_relo (A Q : Program) (K L : ℕ) (hQ : ∀ i op, A[i]? = some op →
      Q[i + K]? = some (relo K L op)) (t : ℕ → unitInterval) (n : ℕ) :
    ∀ s : State, s.halted = false → ((step A t)^[n] s).halted = true →
      To Q t n (shiftS K s) (fun st => ∃ R, st = mk L R ((step A t)^[n] s).core.ptrs
        ((step A t)^[n] s).core.mem ((step A t)^[n] s).imem ((step A t)^[n] s).cursor) := by
  induction n with
  | zero => intro s h h'; rw [Function.iterate_zero_apply, h] at h'; simp at h'
  | succ n ih =>
    intro s hs hn
    cases hop : A[s.core.pc]? with
    | none =>
      have fix : step A t s = s := by
        unfold step; rw [if_neg (by simp [hs])]; simp only [hop]
      rw [Function.iterate_fixed fix, hs] at hn
      simp at hn
    | some op =>
      by_cases hh : op = .halt
      · subst hh
        have e1 : step A t s = ⟨{ s.core with pc := s.core.pc + 1 }, s.imem, s.cursor, true⟩ := by
          unfold step; rw [if_neg (by simp [hs])]; simp only [hop]
        have e2 : (step A t)^[n + 1] s
            = ⟨{ s.core with pc := s.core.pc + 1 }, s.imem, s.cursor, true⟩ := by
          rw [Function.iterate_succ_apply, e1]
          exact Function.iterate_fixed (by unfold step; rw [if_pos rfl]) n
        rw [e2]
        have hq := hQ _ _ hop
        refine To.mono (k := 0 + 1) ?_ (by omega)
        obtain ⟨⟨pc, R, Pt, M⟩, I, cur, h⟩ := s
        simp only at hs hq
        subst hs
        refine i_pjle_t (P := Q) (pc := pc + K) (q := 0) (i := 0) (tg := L) hq le_rfl
          (To.done ⟨R, rfl⟩)
      · obtain ⟨e, hf⟩ := step_relo A Q K L hQ t s op hs hop hh
        refine To.step1 e ?_
        rw [Function.iterate_succ_apply] at hn ⊢
        exact ih _ hf hn

/-! ### The translation of the output -/

lemma tr_spec (hP : At P pc (trB pc)) (a : ℤ) (n : ℕ) (N : ℕ) :
    ∀ (c : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), Pt 70 = 1 → Pt 72 = 3 → Pt 74 = c → Pt 75 = c + N →
      (3 + (n : ℤ)) < a → a ≤ c → (∀ j : ℕ, j < N → 1 ≤ I (c + j) ∧ I (c + j) ≤ n) →
      To P t (7 * N + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 7) R Pt' M I' cur ∧
        (∀ q, q ≠ 74 → q ≠ 76 → q ≠ 77 → Pt' q = Pt q) ∧
        (∀ j : ℕ, j < N → I' (c + j) = I (3 + I (c + j))) ∧
        (∀ z, z < c → I' z = I z)) := by
  induction N with
  | zero =>
    intro c Pt I _ _ h74 h75 _ _ _
    refine i_pjle_t (k := 0) (hP 0 (by simp [trB])) (by rw [h74, h75]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, fun _ _ _ _ => rfl, fun j hj => by omega, fun _ _ => rfl⟩
  | succ N ih =>
    intro c Pt I h70 h72 h74 h75 ha hac hb
    push_cast at h75
    have p0 : 1 ≤ I c ∧ I c ≤ n := by simpa using hb 0 (by omega)
    refine To.mono (k := (7 * N + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_pjle_f (hP 0 (by simp [trB])) (by rw [h74, h75]; omega) ?_
    refine i_iload (hP 1 (by simp [trB])) ?_
    refine i_padd (hP 2 (by simp [trB])) ?_
    refine i_iload (hP 3 (by simp [trB])) ?_
    refine i_istore (hP 4 (by simp [trB])) ?_
    refine i_padd (hP 5 (by simp [trB])) ?_
    refine i_pjle_t (hP 6 (by simp [trB])) le_rfl ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h70, h72, h74,
      add_comm (I c) 3]
    generalize hQ : Function.update (Function.update (Function.update
      (Function.update Pt 76 (I c)) 76 (3 + I c)) 77 (I (3 + I c))) 74 (c + 1) = Q
    have low : ∀ q, q ≠ 74 → q ≠ 76 → q ≠ 77 → Q q = Pt q := by
      intro q a b d
      rw [← hQ]
      simp only [Function.update_apply, a, b, d, if_false]
    have w74 : Q 74 = c + 1 := by rw [← hQ]; simp [Function.update_apply]
    generalize hI1 : Function.update I c (I (3 + I c)) = I1
    have k1 : ∀ z, z ≠ c → I1 z = I z := by
      intro z a; rw [← hI1, Function.update_of_ne a]
    have v0 : I1 c = I (3 + I c) := by rw [← hI1, Function.update_self]
    have e : ∀ j : ℕ, c + 1 + (j : ℤ) = c + ((j + 1 : ℕ) : ℤ) := fun j => by push_cast; ring
    have hb' : ∀ j : ℕ, j < N → 1 ≤ I1 (c + 1 + j) ∧ I1 (c + 1 + j) ≤ n := by
      intro j hj
      rw [k1 _ (by omega), e]
      exact hb _ (by omega)
    refine (ih (c + 1) Q I1 (by rw [low 70 (by omega) (by omega) (by omega)]; exact h70)
      (by rw [low 72 (by omega) (by omega) (by omega)]; exact h72) w74
      (by rw [low 75 (by omega) (by omega) (by omega), h75]; ring) ha (by omega) hb').trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q', I', rfl, k, a', keep⟩ := h
    refine ⟨Q', I', rfl, fun q a b d => by rw [k q a b d, low q a b d], fun j hj => ?_,
      fun z hz => by rw [keep z (by omega), k1 z (by omega)]⟩
    cases j with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      rw [keep c (by omega), v0]
    | succ j =>
      have h := a' j (by omega)
      have hp := hb (j + 1) hj
      rw [e, k1 (c + ((j + 1 : ℕ) : ℤ)) (by omega), k1 _ (by omega)] at h
      exact h

end NodeStableProj.ReleaseProgE
end

section
/-! The whole relabelling program and its run. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgE
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### The main program of `ProgG`, with the memory it preserves -/


theorem run_progG' : type_of% @NodeStableProj.Main.prog_general_run := @NodeStableProj.Main.prog_general_run

/-! ### The output list is a sublist of the edge list -/

def procE : AOp → Option (ℕ × ℕ)
  | .procA u v => some (u, v)
  | _ => none

lemma tstep_H (D Dh : ℕ) (τ ε : ℝ) (o : AOp) (x : ℝ) (σ : AS) :
    (tstep D Dh τ ε o x σ).H.Sublist (σ.H ++ (procE o).toList) := by
  cases o with
  | eta u => simp [tstep, setEta, procE]
  | skip u r => simp [tstep, gstep, br_H, procE]
  | procA u v =>
    simp only [tstep, gstep, br_H, procE, pre, Option.toList_some]
    split
    · exact List.Sublist.refl _
    · exact List.sublist_append_left _ _
  | procB v => simp [tstep, gstep, br_H, procE]

lemma trun_H (D Dh : ℕ) (τ ε : ℝ) (t : ℕ → unitInterval) (os : List AOp) :
    ∀ (i : ℕ) (σ : AS), (trun D Dh τ ε t os i σ).H.Sublist (σ.H ++ os.filterMap procE) := by
  induction os with
  | nil => intro i σ; simp [trun]
  | cons o os ih =>
    intro i σ
    refine (ih _ _).trans ?_
    have e : (o :: os).filterMap procE = (procE o).toList ++ os.filterMap procE := by
      cases h : procE o <;> simp [h]
    rw [e, ← List.append_assoc]
    exact (tstep_H D Dh τ ε o _ σ).append (List.Sublist.refl _)

lemma procE_edges (l : List (ℕ × ℕ)) : (l.flatMap edgeOps).filterMap procE = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih]
    rfl

lemma procE_aops (n : ℕ) (l : List (ℕ × ℕ)) : (aops n l).filterMap procE = l := by
  have h1 : ((List.range' 1 n).map AOp.eta).filterMap procE = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro o ho
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 ho
    rfl
  have h2 : ((List.range' 1 n).map fun u => AOp.skip u n).filterMap procE = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro o ho
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 ho
    rfl
  unfold aops
  rw [List.filterMap_append, List.filterMap_append, h1, h2, procE_edges]
  simp

lemma greedy_sub (Dh : ℕ) (l : List (ℕ × ℕ)) :
    ∀ g : (ℕ → ℕ) × List (ℕ × ℕ), (l.foldl (gstepG Dh) g).2.Sublist (g.2 ++ l) := by
  induction l with
  | nil => intro g; simp
  | cons p l ih =>
    intro g
    refine (ih _).trans ?_
    have h : (gstepG Dh g p).2.Sublist (g.2 ++ [p]) := by
      unfold gstepG
      split
      · exact List.Sublist.refl _
      · exact List.sublist_append_left _ _
    simpa using h.append (List.Sublist.refl l)

/-! ### The preprocessing -/

lemma cells_vert (D Dh n : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) (hvs : vs.length = n) (j : ℕ)
    (hj : j < vs.length) : I0f (cells D Dh n vs es) (4 + j) = (vs[j] : ℤ) := by
  unfold I0f
  rw [if_pos (by omega), show (4 + (j : ℤ)).toNat = j + 4 by omega]
  have e : cells D Dh n vs es = [(D : ℤ), (Dh : ℤ), (n : ℤ), (es.length : ℤ)] ++
      (vs.map (fun v : ℕ => (v : ℤ)) ++ es.flatMap (fun p => [(p.1 : ℤ), (p.2 : ℤ)])) := by
    simp [cells, ← List.map_eq_flatMap]
  rw [e, List.getD_append_right _ _ _ _ (by simp),
    show j + 4 - [(D : ℤ), (Dh : ℤ), (n : ℤ), (es.length : ℤ)].length = j by simp,
    List.getD_append _ _ _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj),
    List.getElem_map]

end NodeStableProj.ReleaseProgE
end

section
/-! The code of the release program of Theorem 3.5: size estimate by inversion, Fisher–Yates
injection into `[N]`, relabelled padded graph, noisy degree bound and privacy parameter, the
(relocated) general projection program, and the translation of the output. -/

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

/-! Pointers: 0 zero, 11 `D`, 12 `n`, 13 `m`, 14 `B`, 15 `2B`, 16 `k`, 17 `|k − B|`, 18 `N`,
19 scratch start `S`, 20 scratch edge start, 21 shuffle array, 22–30, 33–36 temporaries,
31/32 the constants 1/2.  Reals: 0 zero, 1 `ε`, 2 `δ`, 3 `ε/2`, 4 total weight, 5 partial sum,
6 scaled draw, 7 temporary/draw, 8 weight, 9–13 temporaries. -/

set_option maxRecDepth 20000 in
lemma preP_length : preP.length = 238 := rfl

lemma relProg_relo (i : ℕ) (op : Instr) (h : progG[i]? = some op) :
    relProg[i + 238]? = some (relo 238 LP op) := by
  have hi : i < progG.length := (List.getElem?_eq_some_iff.1 h).1
  unfold relProg
  rw [List.getElem?_append_right (by rw [preP_length]; omega), preP_length,
    Nat.add_sub_cancel, List.getElem?_append_left (by rw [List.length_map]; exact hi),
    List.getElem?_map, h]
  rfl

lemma relProg_pre : At relProg 0 preP :=
  At.left (b := progG.map (relo 238 LP) ++ epiB LP) (at_self relProg)

lemma relProg_epi : At relProg LP (epiB LP) := by
  have h := At.right (pc' := 238) (a := preP) (at_self relProg) (by rw [preP_length])
  exact At.right (pc' := LP) h (by rw [List.length_map]; rfl)

end NodeStableProj.ReleaseProg5
end

section
/-! The whole preamble of the release program. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

/-! ### The whole preamble -/

theorem pre_all : type_of% @NodeStableProj.Main.prog_preamble_run := @NodeStableProj.Main.prog_preamble_run

end NodeStableProj.ReleaseProg5
end

section
/-! The whole run of the release program, on every tape. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

/-! ### Shifting the tape cursor -/

def shiftC (c : ℕ) (s : State) : State := { s with cursor := s.cursor + c }

lemma step_shiftC (P : Program) (t : ℕ → unitInterval) (c : ℕ) (s : State) :
    step P t (shiftC c s) = shiftC c (step P (fun i => t (c + i)) s) := by
  obtain ⟨⟨pc, R, Pt, M⟩, I, cur, h⟩ := s
  cases h
  swap
  · simp [step, shiftC]
  cases hop : P[pc]? with
  | none => simp [step, shiftC, hop]
  | some op =>
    cases op with
    | core i =>
      simp [step, shiftC, hop]
    | draw d =>
      simp only [step, shiftC, hop, Bool.false_eq_true, if_false]
      rw [Nat.add_comm c cur]
      simp [Nat.add_right_comm]
    | _ => simp [step, shiftC, hop]

lemma iter_shiftC (P : Program) (t : ℕ → unitInterval) (c n : ℕ) (s : State) :
    (step P t)^[n] (shiftC c s) = shiftC c ((step P (fun i => t (c + i)))^[n] s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, step_shiftC, ih, Function.iterate_succ_apply]

lemma To_shiftC {P : Program} {t : ℕ → unitInterval} {c k : ℕ} {s : State} {Q : State → Prop}
    (h : To P (fun i => t (c + i)) k s Q) :
    To P t k (shiftC c s) (fun st => ∃ st', Q st' ∧ st = shiftC c st') := by
  obtain ⟨n, hn, hq⟩ := h
  exact ⟨n, hn, _, hq, iter_shiftC P t c n s⟩

/-! ### The epilogue -/

lemma epi_spec {P : Program} {t : ℕ → unitInterval} {L cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
    {M : ℤ → ℝ} {I : ℤ → ℤ} (hP : At P L (epiB L)) (N k Dh : ℕ) (a : ℤ) (h1 : Pt 1 = a)
    (hk : I a = k) (hD : I 1 = Dh) (ha : 3 + (N : ℤ) < a)
    (hb : ∀ j : ℕ, j < 2 * k → 1 ≤ I (a + 1 + j) ∧ I (a + 1 + j) ≤ N) :
    To P t (14 * k + 14) (mk L R Pt M I cur) (fun st => st.halted = true ∧
      st.core.ptrs 1 = a - 1 ∧ st.imem (a - 1) = Dh ∧ st.imem a = k ∧
      ∀ j : ℕ, j < 2 * k → st.imem (a + 1 + j) = I (3 + I (a + 1 + j))) := by
  have p1 : At P L [ c_ (.pset 70 1), c_ (.pset 71 2), c_ (.pset 72 3), .iload 73 1, .padd 74 1 70,
      .padd 75 73 73, .padd 75 75 74 ] := At.left hP
  have r := At.right (pc' := L + 7) hP rfl
  have p2 : At P (L + 7) (trB (L + 7)) := At.left r
  have p3 : At P (L + 14) [ .iload 76 70, .psub 1 1 70, .istore 1 76, .halt ] :=
    At.right (pc' := L + 14) r (by simp [trB])
  refine To.mono (k := ((7 * (2 * k) + 1) + 4) + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine i_pset (p1 0 (by simp)) ?_
  refine i_pset (p1 1 (by simp)) ?_
  refine i_pset (p1 2 (by simp)) ?_
  refine i_iload (p1 3 (by simp)) ?_
  refine i_padd (p1 4 (by simp)) ?_
  refine i_padd (p1 5 (by simp)) ?_
  refine i_padd (p1 6 (by simp)) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h1, hk]
  generalize hQ : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update Pt 70 1) 71 2) 72 3) 73 (k : ℤ))
    74 (a + 1)) 75 ((k : ℤ) + k)) 75 ((k : ℤ) + k + (a + 1)) = Q
  have q1 : Q 1 = a := by rw [← hQ]; simp [Function.update_apply, h1]
  have q70 : Q 70 = 1 := by rw [← hQ]; simp [Function.update_apply]
  have q72 : Q 72 = 3 := by rw [← hQ]; simp [Function.update_apply]
  have q74 : Q 74 = a + 1 := by rw [← hQ]; simp [Function.update_apply]
  have q75 : Q 75 = a + 1 + ((2 * k : ℕ) : ℤ) := by
    rw [← hQ]; simp [Function.update_apply]; ring
  refine (tr_spec p2 a N (2 * k) (a + 1) Q I q70 q72 q74 q75 ha (by omega) hb).trans (k2 := 4)
    (fun st h => ?_) le_rfl
  obtain ⟨Q', I', rfl, kk, av, keep⟩ := h
  have a70 : Q' 70 = 1 := by rw [kk 70 (by decide) (by decide) (by decide), q70]
  have a1 : Q' 1 = a := by rw [kk 1 (by decide) (by decide) (by decide), q1]
  have b1 : I' 1 = Dh := by rw [keep 1 (by omega), hD]
  refine i_iload (p3 0 (by simp)) ?_
  refine i_psub (p3 1 (by simp)) ?_
  refine i_istore (p3 2 (by simp)) ?_
  refine i_halt (p3 3 (by simp)) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, a70, a1, b1]
  refine ⟨trivial, trivial, trivial, ?_, fun j hj => ?_⟩
  · have n1 : a ≠ a - 1 := by omega
    rw [if_neg n1, keep a (by omega), hk]
  · have n1 : a + 1 + (j : ℤ) ≠ a - 1 := by omega
    rw [if_neg n1, av j hj]

/-! ### The whole run -/

lemma run_rel (D : ℕ) (ε δ : ℝ) (vs : List ℕ) (es : List (ℕ × ℕ)) (hD : 1 ≤ D) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hnd : vs.Nodup) (hes : ∀ x ∈ natflat es, x ∈ vs)
    (t : ℕ → unitInterval) (B N : ℕ) (hB : B = sizeB (ε / 2) (δ / 2))
    (hN : N = max 1 (vs.length + sampK (ε / 2) B (t 0))) (G' : Graph)
    (hV : G'.V = Finset.Icc 1 N) (vs0 : List ℕ)
    (henc : IsEncoding G' vs0 (es.map (Prod.map (psiT t vs N) (psiT t vs N)))) (ρ : ℕ → ℕ)
    (hρ : ∀ j (h : j < vs.length), ρ (qv t N j + 1) = vs[j]) :
    To relProg t (27 * (2 * B + 1) + 39 * vs.length + 40 * es.length + 8 * N + 200 +
        (72 * N + 266 * es.length + 47 * es.length * Nat.clog 2 es.length + 81) +
        (14 * es.length + 14))
      (releaseInit D ε δ vs es)
      (fun st => st.halted = true ∧ decodeRelease st =
        ((outE (dHat D ε δ N) (lexEdges G')
          (trun D (dHat D ε δ N) (((D : ℝ) + (dHat D ε δ N : ℕ)) / 2) (epsT D ε δ N)
            (fun i => t (1 + vs.length + i)) (aops N (lexEdges G')) 0 AS.init)).image
          (Sym2.map ρ), dHat D ε δ N)) := by
  set n := vs.length with hn
  set m := es.length with hm
  set ψ := psiT t vs N with hψ
  set es' := es.map (Prod.map ψ ψ) with hes'
  have hm' : es'.length = m := by rw [hes', List.length_map]
  set Dh := dHat D ε δ N with hDh
  set εt := epsT D ε δ N with hεt
  set t' : ℕ → unitInterval := fun i => t (1 + n + i) with ht'
  obtain ⟨_, hl, _, hlen, _⟩ := facts N G' vs0 es' hV henc
  set l := lexEdges G' with hldef
  have hlm : l.length = m := by rw [hlen, hm']
  refine (pre_all relProg_pre D ε δ vs es hD hε hδ hδ1 hnd hes B N hB hN).trans
    (k2 := (72 * N + 266 * m + 47 * m * Nat.clog 2 m + 81) + (14 * m + 14))
    (fun st h => ?_) (by rw [← hn, ← hm]; omega)
  obtain ⟨I1, rfl, hO⟩ := h
  obtain ⟨tbl, htl, hA, htg⟩ := hO.ex
  rw [← hn]
  rw [← hψ, ← hes', ← hDh] at hA
  have hrun := run_progG' D Dh N εt G' tbl es' hV vs0 henc htl I1 hA t'
  rw [hm', ← hldef] at hrun
  set σ := trun D Dh (((D : ℝ) + Dh) / 2) εt t' (aops N l) 0 AS.init with hσ
  obtain ⟨k, hk, I', hI', hpost⟩ := hrun
  set s0 := mk 0 (fun _ => 0) (fun _ => 0) (M0f εt) I1 0 with hs0
  have hsim := sim_relo progG relProg 238 LP relProg_relo t' k s0 rfl hpost.1
  have hsh := To_shiftC (t := t) (c := 1 + n) hsim
  have es0 : shiftC (1 + n) (shiftS 238 s0)
      = mk 238 (fun _ => 0) (fun _ => 0) (M0f εt) I1 (1 + n) := by
    rw [hs0]; simp [shiftS, shiftC, mk]
  rw [es0] at hsh
  refine (hsh.mono hk).trans (k2 := 14 * m + 14) (fun st h => ?_) le_rfl
  obtain ⟨st', ⟨R, rfl⟩, rfl⟩ := h
  obtain ⟨_, hp1, hinp, H, hHlen, hHout, hHE, hHor⟩ := hpost
  have hHl : H.Sublist l := by
    rcases hHor with h | h
    · rw [h, hσ]
      have := trun_H D Dh (((D : ℝ) + Dh) / 2) εt t' (aops N l) 0 AS.init
      rwa [procE_aops] at this
    · rw [h]
      exact greedy_sub Dh l (fun _ => 0, [])
  have hHm : H.length ≤ m := hlm ▸ hHl.length_le
  have hHb : ∀ i (h : i < H.length), (1 ≤ (H[i]).1 ∧ (H[i]).1 ≤ N) ∧
      (1 ≤ (H[i]).2 ∧ (H[i]).2 ≤ N) := by
    intro i hi
    have := hl _ (hHl.subset (List.getElem_mem hi))
    omega
  set a : ℤ := 4 + N + 2 * l.length with ha
  set Im := ((step progG t')^[k] s0).imem with hIm
  set cu := ((step progG t')^[k] s0).cursor + (1 + n) with hcu
  show To relProg t (14 * m + 14) (mk LP R ((step progG t')^[k] s0).core.ptrs
      ((step progG t')^[k] s0).core.mem Im cu) _
  have hcell : ∀ j : ℕ, j < 2 * H.length → 1 ≤ Im (a + 1 + j) ∧ Im (a + 1 + j) ≤ N := by
    intro j hj
    obtain ⟨i, hi, h2⟩ : ∃ i : ℕ, i < H.length ∧ (j = 2 * i ∨ j = 2 * i + 1) :=
      ⟨j / 2, by omega, by omega⟩
    have o := hHout i hi
    have b := hHb i hi
    rcases h2 with rfl | rfl
    · have e : a + 1 + ((2 * i : ℕ) : ℤ) = a + 1 + 2 * i := by push_cast; ring
      rw [e, o.1]; omega
    · have e : a + 1 + ((2 * i + 1 : ℕ) : ℤ) = a + 2 + 2 * i := by push_cast; ring
      rw [e, o.2]; omega
  have haN : 3 + (N : ℤ) < a := by omega
  have hImD : Im 1 = Dh := by
    rw [hinp 1 (by omega) (by omega), hI' 1 (by omega), hA 1 (by omega)]
    simp [I0f, cells]
  refine (epi_spec (t := t) relProg_epi N H.length Dh a hp1 hHlen hImD haN hcell).mono
    (by omega) |>.trans (k2 := 0) (fun st h => To.done ?_) le_rfl
  obtain ⟨hh, q1, qD, qa, qc⟩ := h
  refine ⟨hh, ?_⟩
  have hvert : ∀ r : ℕ, 1 ≤ r → r ≤ N → (∃ j, ∃ h : j < vs.length, r = qv t N j + 1) →
      Im (3 + r) = (ρ r : ℤ) := by
    rintro r h1 h2 ⟨j, hj, rfl⟩
    have hq : qv t N j < tbl.length := by omega
    have e : (3 : ℤ) + ((qv t N j + 1 : ℕ) : ℤ) = 4 + qv t N j := by push_cast; ring
    rw [e, hinp _ (by omega) (by omega), hI' _ (by omega), hA _ (by omega),
      cells_vert D Dh N tbl es' htl _ hq, hρ j hj, ← htg j hj, List.getD_eq_getElem _ _ hq]
  have himg : ∀ p ∈ H, (∃ j, ∃ h : j < vs.length, p.1 = qv t N j + 1) ∧
      (∃ j, ∃ h : j < vs.length, p.2 = qv t N j + 1) := by
    intro p hp
    have hpl := (mem_lexEdges G' p).1 (hHl.subset hp)
    have hpE : s(p.1, p.2) ∈ G'.E := hpl.2
    obtain ⟨_, _, _, henc4⟩ := henc
    rw [← henc4, List.mem_toFinset, List.mem_map] at hpE
    obtain ⟨p', hp', e⟩ := hpE
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp'
    have key : ∀ x ∈ natflat es, ∃ j, ∃ h : j < vs.length, ψ x = qv t N j + 1 := by
      intro x hx
      exact ⟨vs.idxOf x, List.idxOf_lt_length_iff.2 (hes x hx), rfl⟩
    have m1 : p0.1 ∈ natflat es := List.mem_flatMap.2 ⟨p0, hp0, by simp⟩
    have m2 : p0.2 ∈ natflat es := List.mem_flatMap.2 ⟨p0, hp0, by simp⟩
    simp only [Prod.map_fst, Prod.map_snd] at e
    rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1 ▸ key _ m1, e2 ▸ key _ m2⟩
    · exact ⟨e2 ▸ key _ m2, e1 ▸ key _ m1⟩
  have key : ∀ i (h : i < H.length), st.imem (a + 1 + 2 * i) = (ρ (H[i]).1 : ℤ) ∧
      st.imem (a + 2 + 2 * i) = (ρ (H[i]).2 : ℤ) := by
    intro i hi
    have o := hHout i hi
    have b := hHb i hi
    have im := himg _ (List.getElem_mem hi)
    have c1 := qc (2 * i) (by omega)
    have c2 := qc (2 * i + 1) (by omega)
    have e1 : a + 1 + ((2 * i : ℕ) : ℤ) = a + 1 + 2 * i := by push_cast; ring
    have e2 : a + 1 + ((2 * i + 1 : ℕ) : ℤ) = a + 2 + 2 * i := by push_cast; ring
    rw [e1, o.1, hvert _ b.1.1 b.1.2 im.1] at c1
    rw [e2, o.2, hvert _ b.2.1 b.2.2 im.2] at c2
    exact ⟨c1, c2⟩
  show (decodeEdges st.imem (st.core.ptrs 1 + 1), (st.imem (st.core.ptrs 1)).toNat) = _
  rw [q1, show a - 1 + 1 = a by ring, qD, Int.toNat_natCast, ← hHE]
  refine Prod.ext ?_ rfl
  show decodeEdges st.imem a = _
  unfold decodeEdges toE
  rw [qa, Int.toNat_natCast]
  have e : (List.range H.length).map (fun i : ℕ =>
        s((st.imem (a + 1 + 2 * i)).toNat, (st.imem (a + 2 + 2 * i)).toNat))
      = (H.map fun p => s(p.1, p.2)).map (Sym2.map ρ) := by
    refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
    have hi : i < H.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, (key i hi).1, (key i hi).2,
      Int.toNat_natCast, Sym2.map_mk]
  have e' : (H.map fun p => s(p.1, p.2)).toFinset.image (Sym2.map ρ)
      = ((H.map fun p => s(p.1, p.2)).map (Sym2.map ρ)).toFinset := by
    ext x; simp
  rw [e', ← e]
  congr 1
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map]
  rfl

end NodeStableProj.ReleaseProg5
end

section
/-! The laws of the random choices read from the tape: the head of the tape, inversion sampling
and the Fisher–Yates indices. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main MeasureTheory
open scoped ENNReal unitInterval

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

end NodeStableProj.ReleaseProg5
end

theorem solution : type_of% @NodeStableProj.ReleaseProg5.run_rel := @NodeStableProj.ReleaseProg5.run_rel
