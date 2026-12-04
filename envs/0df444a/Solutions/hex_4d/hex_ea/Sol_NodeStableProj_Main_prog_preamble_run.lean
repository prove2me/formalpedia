-- Prove2me | solution 1 for NodeStableProj.Main.prog_preamble_run
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:40:59.666385+00:00
-- url     : https://prove2.me/submissions/004a262e-3eb6-4b1b-8347-febaccd34615

import Mathlib
import Theorems.hex_5e.hex_6a.Thm_NodeStableProj_Main_prog_size_stage
import Theorems.hex_32.hex_07.Thm_NodeStableProj_Main_prog_graph_stage
import Theorems.hex_e3.hex_14.Thm_NodeStableProj_Main_prog_param_stage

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

lemma At.left {a b : List Instr} (h : At P pc (a ++ b)) : At P pc a := by
  intro i hi
  rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]

lemma At.right {a b : List Instr} (h : At P pc (a ++ b)) {pc' : ℕ} (e : pc' = pc + a.length) :
    At P pc' b := by
  intro i hi
  have := h (a.length + i) (by rw [List.length_append]; omega)
  rw [e, Nat.add_assoc, this, List.getElem_append_right (Nat.le_add_right _ _)]
  simp

section
variable {d a b q i : ℕ} {tg : ℕ}

end

end NodeStableProj.ReleaseProg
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

/-! ### The initial state -/

lemma flat_length (l : List (ℕ × ℕ)) :
    (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [List.flatMap_cons, ih]; ring

lemma cells_tail (D Dh n : ℕ) (vs : List ℕ) (l : List (ℕ × ℕ)) (hvs : vs.length = n) (k : ℕ) :
    (cells D Dh n vs l).getD (4 + n + k) 0
      = (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).getD k 0 := by
  unfold cells
  rw [← List.append_assoc, ← List.append_assoc, List.getD_append_right]
  · congr 1; simp [hvs]; omega
  · simp [hvs]; omega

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
/-! The whole relabelling program and its run. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgE
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### The preprocessing -/

lemma natflat_length (es : List (ℕ × ℕ)) : (natflat es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons p l ih => simp only [natflat, List.flatMap_cons] at ih ⊢; simp [ih]; ring

lemma flat_eq (es : List (ℕ × ℕ)) :
    (es.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]) = (natflat es).map (fun v : ℕ => (v : ℤ)) := by
  unfold natflat
  rw [List.map_flatMap]
  rfl

lemma natflat_map (f : ℕ → ℕ) (es : List (ℕ × ℕ)) :
    natflat (es.map (Prod.map f f)) = (natflat es).map f := by
  unfold natflat
  rw [List.flatMap_map, List.map_flatMap]
  rfl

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

lemma cells_edge (D Dh n : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) (hvs : vs.length = n) (j : ℕ)
    (hj : j < (natflat es).length) :
    I0f (cells D Dh n vs es) (4 + n + j) = ((natflat es)[j] : ℤ) := by
  unfold I0f
  rw [if_pos (by omega), show (4 + (n : ℤ) + j).toNat = 4 + n + j by omega,
    cells_tail D Dh n vs es hvs, flat_eq, List.getD_eq_getElem _ _ (by simpa using hj),
    List.getElem_map]

lemma cells_end (D Dh n : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) (hvs : vs.length = n) :
    I0f (cells D Dh n vs es) (4 + n + 2 * es.length) = 0 := by
  unfold I0f
  rw [if_pos (by omega),
    show (4 + (n : ℤ) + 2 * es.length).toNat = 4 + n + 2 * es.length by omega,
    cells_tail D Dh n vs es hvs, List.getD_eq_default _ _ (by rw [flat_length])]

end NodeStableProj.ReleaseProgE
end

section
/-! The abstract random choices of the release program: inversion sampling of the truncated
discrete Laplace law and the Fisher–Yates shuffle. -/

namespace NodeStableProj.ReleaseProg5

/-! ### Fisher–Yates -/

lemma fyIdx_lt (m : ℕ) (u : ℝ) (hm : 0 < m) : fyIdx m u < m := by
  unfold fyIdx
  omega

lemma fyArr_lt (N : ℕ) (c : ℕ → ℕ) (i : ℕ) (hc : ∀ j < i, j + c j < N) (x : ℕ)
    (hx : x < N) : fyArr c i x < N := by
  induction i generalizing x with
  | zero => exact hx
  | succ i ih =>
    have h := hc i (by omega)
    refine ih (fun j hj => hc j (by omega)) _ ?_
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega

end NodeStableProj.ReleaseProg5
end

section
/-! Specifications of the blocks of the release program's preamble. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

/-! ### The Fisher–Yates loop -/

lemma chc_lt (t : ℕ → unitInterval) (N j : ℕ) (hj : j < N) : j + chc t N j < N := by
  have := fyIdx_lt (N - j) (t (1 + j)) (by omega)
  unfold chc
  omega

lemma qv_eq (t : ℕ → unitInterval) (N j : ℕ) : qv t N j = fyArr (chc t N) j (j + chc t N j) := by
  unfold qv
  show fyArr (chc t N) j (Equiv.swap j (j + chc t N j) j) = _
  rw [Equiv.swap_apply_left]

lemma qv_lt (t : ℕ → unitInterval) (N j : ℕ) (hj : j < N) : qv t N j < N := by
  rw [qv_eq]
  exact fyArr_lt N _ j (fun i hi => chc_lt t N i (by omega)) _ (chc_lt t N j hj)

end NodeStableProj.ReleaseProg5
end

section
/-! Shared facts for the preamble of the release program. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

/-! ### The input -/

lemma in_neg (L : List ℤ) (z : ℤ) (hz : z < 0) : I0f L z = 0 := by
  unfold I0f; rw [if_neg (by omega)]

/-! ### Positions of the blocks -/

lemma preP_parts (hP : At P 0 preP) : Parts P := by
  unfold preP at hP
  have a0 := At.left hP
  have r1 := At.right (pc' := 7) hP rfl
  have a1 := At.left r1
  have r2 := At.right (pc' := 20) r1 rfl
  have a2 := At.left r2
  have r3 := At.right (pc' := 22) r2 rfl
  have a3 := At.left r3
  have r4 := At.right (pc' := 35) r3 rfl
  have a4 := At.left r4
  have r5 := At.right (pc' := 39) r4 rfl
  have a5 := At.left r5
  have r6 := At.right (pc' := 53) r5 rfl
  have a6 := At.left r6
  have r7 := At.right (pc' := 57) r6 rfl
  have a7 := At.left r7
  have r8 := At.right (pc' := 66) r7 rfl
  have a8 := At.left r8
  have r9 := At.right (pc' := 72) r8 rfl
  have a9 := At.left r9
  have r10 := At.right (pc' := 76) r9 rfl
  have a10 := At.left r10
  have r11 := At.right (pc' := 84) r10 rfl
  have a11 := At.left r11
  have r12 := At.right (pc' := 85) r11 rfl
  have a12 := At.left r12
  have r13 := At.right (pc' := 111) r12 rfl
  have a13 := At.left r13
  have r14 := At.right (pc' := 113) r13 rfl
  have a14 := At.left r14
  have r15 := At.right (pc' := 121) r14 rfl
  have a15 := At.left r15
  have r16 := At.right (pc' := 125) r15 rfl
  have a16 := At.left r16
  have r17 := At.right (pc' := 131) r16 rfl
  have a17 := At.left r17
  have r18 := At.right (pc' := 133) r17 rfl
  have a18 := At.left r18
  have r19 := At.right (pc' := 140) r18 rfl
  have a19 := At.left r19
  have r20 := At.right (pc' := 149) r19 rfl
  have a20 := At.left r20
  have r21 := At.right (pc' := 179) r20 rfl
  have a21 := At.left r21
  have r22 := At.right (pc' := 189) r21 rfl
  unfold resetAllB at r22
  have a22 := At.left r22
  have a23 := At.right (pc' := 202) r22 rfl
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23⟩

end NodeStableProj.ReleaseProg5
end

section
/-! Preamble, first part: the size estimate. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

theorem size_part : type_of% @NodeStableProj.Main.prog_size_stage := @NodeStableProj.Main.prog_size_stage

end NodeStableProj.ReleaseProg5
end

section
/-! Preamble: scratch copy, shuffle array and Fisher-Yates. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

theorem relab_part : type_of% @NodeStableProj.Main.prog_graph_stage := @NodeStableProj.Main.prog_graph_stage

end NodeStableProj.ReleaseProg5
end

section
/-! Preamble: the noisy degree bound and the privacy parameter. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

theorem param_part : type_of% @NodeStableProj.Main.prog_param_stage := @NodeStableProj.Main.prog_param_stage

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

lemma pre_all (hP : At P 0 preP) (D : ℕ) (ε δ : ℝ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hD : 1 ≤ D) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) (hnd : vs.Nodup)
    (hes : ∀ x ∈ natflat es, x ∈ vs) (B N : ℕ) (hB : B = sizeB (ε / 2) (δ / 2))
    (hN : N = max 1 (vs.length + sampK (ε / 2) B (t 0))) :
    To P t (27 * (2 * B + 1) + 39 * vs.length + 40 * es.length + 8 * N + 200)
      (releaseInit D ε δ vs es)
      (fun st => ∃ I1, st = mk 238 (fun _ => 0) (fun _ => 0) (M0f (epsT D ε δ N)) I1
        (1 + vs.length) ∧ PreOut t D (dHat D ε δ N) N vs es I1) := by
  have PP := preP_parts hP
  set n := vs.length with hn
  set m := es.length with hm
  have hnN : n ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  refine (size_part PP D ε δ vs es hε hδ hδ1 B n m N hn.symm hm.symm hB hN).trans
    (k2 := (39 * n + 40 * m + 8 * N + 40) + 100) (fun st h => ?_) (by omega)
  obtain ⟨R, Pt, rfl, g1, g⟩ := h
  refine (relab_part PP D vs es hnd hes n m N hn.symm hm.symm hnN R Pt g).trans
    (k2 := 100) (fun st h => ?_) le_rfl
  obtain ⟨R', Pt', I', rfl, fr, g', cells'⟩ := h
  have g1' : Rg ε δ R' := by
    refine ⟨?_, ?_, ?_, fun r hr => ?_⟩
    · rw [fr 1 (by decide) (by decide), g1.r1]
    · rw [fr 2 (by decide) (by decide), g1.r2]
    · rw [fr 3 (by decide) (by decide), g1.r3]
    · have ne : ∀ y ∈ regsR, r ≠ y := fun y hy e => hr (by rw [e]; exact hy)
      rw [fr r (ne 7 (by decide)) (ne 9 (by decide)), g1.out r hr]
  refine (param_part PP D n m N hD hN1 ε δ hε hδ hδ1 R' g1' Pt' g' I').trans (k2 := 0)
    (fun st h => To.done ?_) le_rfl
  obtain ⟨I'', rfl, hI⟩ := h
  refine ⟨I'', rfl, ?_⟩
  set Dh := dHat D ε δ N with hDh
  set ψ := psiT t vs N with hψ
  set es' := es.map (Prod.map ψ ψ) with hes'
  have hm' : es'.length = m := by rw [hes', List.length_map]
  set tbl : List ℕ := (List.range N).map (fun x : ℕ => (I' (4 + x)).toNat) with htbl
  have tl : tbl.length = N := by rw [htbl, List.length_map, List.length_range]
  have tg : ∀ x (h : x < tbl.length), tbl[x] = (I' (4 + x)).toNat := by
    intro x hx; simp [htbl]
  have low : ∀ z : ℤ, z ≠ 4 + N + 2 * m → z ≠ 1 → z ≠ 2 → z ≠ 3 → I'' z = I' z := by
    intro z a b c d
    rw [hI, Function.update_of_ne b, Function.update_of_ne d, Function.update_of_ne c,
      Function.update_of_ne a]
  have hlast : I'' (4 + N + 2 * m) = 0 := by
    rw [hI, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  refine ⟨⟨tbl, tl, ?_, ?_⟩⟩
  swap
  · intro j hj
    have hq : qv t N j < N := qv_lt t N j (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), tg _ (by omega)]
    have h := (cells' (4 + (qv t N j : ℤ)) (by omega)).2.2.1 _ hq rfl
    rw [h.2 j hj rfl, Int.toNat_natCast]
  intro z hz
  rw [← hψ, ← hes', hm'] at hz
  rw [← hψ, ← hes']
  have head : ∀ k : ℕ, k < 4 → I0f (cells D Dh N tbl es') k
      = [(D : ℤ), (Dh : ℤ), (N : ℤ), (m : ℤ)].getD k 0 := by
    intro k hk
    unfold I0f
    rw [if_pos (by omega), Int.toNat_natCast]
    have : cells D Dh N tbl es' = [(D : ℤ), (Dh : ℤ), (N : ℤ), (m : ℤ)] ++
        (tbl.map (fun v : ℕ => (v : ℤ)) ++ es'.flatMap (fun p => [(p.1 : ℤ), (p.2 : ℤ)])) := by
      simp [cells, ← List.map_eq_flatMap, hm']
    rw [this, List.getD_append _ _ _ _ (by simpa using hk)]
  rcases lt_or_ge z 0 with hneg | h0
  · rw [low z (by omega) (by omega) (by omega) (by omega),
      (cells' z (by omega)).1 hneg, in_neg _ _ hneg]
  rcases lt_or_ge z 4 with h4 | h4
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = k := ⟨z.toNat, by omega⟩
    have hk : k < 4 := by omega
    rw [head k hk]
    interval_cases k
    · rw [low _ (by omega) (by omega) (by omega) (by omega),
        (cells' _ (by omega)).2.1 (by simp)]
      rfl
    · rw [hI]; simp
    · rw [hI, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp
    · rw [hI, Function.update_of_ne (by omega)]; simp
  rcases lt_or_ge z (4 + N) with hv | hv
  · obtain ⟨x, hx, rfl⟩ : ∃ x : ℕ, x < N ∧ z = 4 + x := ⟨(z - 4).toNat, by omega, by omega⟩
    rw [low _ (by omega) (by omega) (by omega) (by omega),
      cells_vert D Dh N tbl es' tl x (by omega), tg x (by omega)]
    have h := ((cells' (4 + (x : ℤ)) (by omega)).2.2.1 x hx rfl).1
    rw [Int.toNat_of_nonneg h]
  rcases lt_or_eq_of_le hz with he | he
  · obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j < 2 * m ∧ z = 4 + N + j :=
      ⟨(z - 4 - N).toNat, by omega, by omega⟩
    have hj1 : j < (natflat es).length := by rw [natflat_length, ← hm]; exact hj
    have hj2 : j < (natflat es').length := by rw [natflat_length, hm']; exact hj
    rw [low _ (by omega) (by omega) (by omega) (by omega),
      (cells' _ (by omega)).2.2.2 j hj1 rfl, cells_edge D Dh N tbl es' tl j hj2]
    have e1 : (natflat es')[j] = ψ ((natflat es)[j]) := by
      simp only [hes', natflat_map, List.getElem_map]
    rw [e1]
  · subst he
    have e := cells_end D Dh N tbl es' tl
    rw [hm'] at e
    rw [hlast, e]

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

theorem solution : type_of% @NodeStableProj.ReleaseProg5.pre_all := @NodeStableProj.ReleaseProg5.pre_all
