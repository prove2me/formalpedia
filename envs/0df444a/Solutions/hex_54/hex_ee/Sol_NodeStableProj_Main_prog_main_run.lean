-- Prove2me | solution 1 for NodeStableProj.Main.prog_main_run
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:50:39.834612+00:00
-- url     : https://prove2.me/submissions/d331c7ec-463e-497e-90a7-d7f2a7307152

import Mathlib
import Definitions.hex_20.hex_54.Def_NodeStableProj_Main_ReleaseProgCore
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

lemma i_pmul (h : P[pc]? = some (.pmul d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a * Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_toReal (h : P[pc]? = some (.toReal d q))
    (H : To P t k (mk (pc + 1) (Function.update R d (Pt q : ℝ)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_exp (h : P[pc]? = some (.exp d a))
    (H : To P t k (mk (pc + 1) (Function.update R d (Real.exp (R a))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_log (h : P[pc]? = some (.log d a))
    (H : To P t k (mk (pc + 1) (Function.update R d (Real.log (R a))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_draw (h : P[pc]? = some (.draw d))
    (H : To P t k (mk (pc + 1) (Function.update R d (t cur)) Pt M I (cur + 1)) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_const {v : ℝ} (h : P[pc]? = some (.core (.const d v)))
    (H : To P t k (mk (pc + 1) (Function.update R d v) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_add (h : P[pc]? = some (.core (.add d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a + R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_sub (h : P[pc]? = some (.core (.sub d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a - R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_mul (h : P[pc]? = some (.core (.mul d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a * R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_div (h : P[pc]? = some (.core (.div d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a / R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_load (h : P[pc]? = some (.core (.load d q)))
    (H : To P t k (mk (pc + 1) (Function.update R d (M (Pt q))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_store (h : P[pc]? = some (.core (.store q i)))
    (H : To P t k (mk (pc + 1) R Pt (Function.update M (Pt q) (R i)) I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pset {c : ℤ} (h : P[pc]? = some (.core (.pset q c)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q c) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pcopy (h : P[pc]? = some (.core (.pcopy q i)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q (Pt i)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pinc (h : P[pc]? = some (.core (.pinc q)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q (Pt q + 1)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_jle_t (h : P[pc]? = some (.core (.jle i tg))) (hc : R i ≤ 0)
    (H : To P t k (mk tg R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_jle_f (h : P[pc]? = some (.core (.jle i tg))) (hc : ¬ R i ≤ 0)
    (H : To P t k (mk (pc + 1) R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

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

structure Consts (G : Par) (R : ℕ → ℝ) (Pt : ℕ → ℤ) : Prop where
  r0 : R 0 = 0
  r2 : R 2 = 1
  r3 : R 3 = 1 / 2
  r4 : R 4 = G.τ
  r5 : R 5 = G.ε / 4
  r6 : R 6 = 2 / G.ε
  p0 : Pt 0 = 0
  p1 : Pt 1 = G.B
  p2 : Pt 2 = G.D
  p3 : Pt 3 = G.Dh
  p4 : Pt 4 = G.n
  p6 : Pt 6 = 1
  p7 : Pt 7 = 2
  p8 : Pt 8 = 4
  p9 : Pt 9 = 3
  p29 : Pt 29 = (G.n : ℤ) + 1

/-- The registers that hold the constants agree. -/
lemma Consts.congr {G : Par} {R R' : ℕ → ℝ} {Pt Pt' : ℕ → ℤ} (h : Consts G R Pt)
    (hR : ∀ r, r ≤ 6 → R' r = R r) (hP : ∀ r, r ≤ 9 ∨ r = 29 → Pt' r = Pt r) :
    Consts G R' Pt' := by
  constructor
  · rw [hR 0 (by omega)]; exact h.r0
  · rw [hR 2 (by omega)]; exact h.r2
  · rw [hR 3 (by omega)]; exact h.r3
  · rw [hR 4 (by omega)]; exact h.r4
  · rw [hR 5 (by omega)]; exact h.r5
  · rw [hR 6 (by omega)]; exact h.r6
  · rw [hP 0 (by omega)]; exact h.p0
  · rw [hP 1 (by omega)]; exact h.p1
  · rw [hP 2 (by omega)]; exact h.p2
  · rw [hP 3 (by omega)]; exact h.p3
  · rw [hP 4 (by omega)]; exact h.p4
  · rw [hP 6 (by omega)]; exact h.p6
  · rw [hP 7 (by omega)]; exact h.p7
  · rw [hP 8 (by omega)]; exact h.p8
  · rw [hP 9 (by omega)]; exact h.p9
  · rw [hP 29 (by omega)]; exact h.p29

/-- The output list `H` is laid out at the output base, input cells are unchanged. -/
structure OutOK (G : Par) (H : List (ℕ × ℕ)) (Pt : ℕ → ℤ) (I : ℤ → ℤ) : Prop where
  p26 : Pt 26 = G.B + 1 + 2 * H.length
  p27 : Pt 27 = H.length
  len : I G.B = H.length
  out : ∀ i (h : i < H.length),
    I (G.B + 1 + 2 * i) = (H[i]).1 ∧ I (G.B + 2 + 2 * i) = (H[i]).2
  inp : ∀ z, 0 ≤ z → z < G.B → I z = G.I0 z

lemma OutOK.congr {G : Par} {H : List (ℕ × ℕ)} {Pt Pt' : ℕ → ℤ} {I I' : ℤ → ℤ}
    (h : OutOK G H Pt I) (h26 : Pt' 26 = Pt 26) (h27 : Pt' 27 = Pt 27)
    (hI : ∀ z, 0 ≤ z → I' z = I z) : OutOK G H Pt' I' := by
  have hB := G.hB
  refine ⟨h26.trans h.p26, h27.trans h.p27, ?_, fun i hi => ?_, fun z hz hz' => ?_⟩
  · rw [hI _ hB]; exact h.len
  · rw [hI _ (by omega), hI _ (by omega)]; exact h.out i hi
  · rw [hI _ hz]; exact h.inp z hz hz'

structure Sim (G : Par) (σ : AS) (R : ℕ → ℝ) (Pt : ℕ → ℤ) (M : ℤ → ℝ) (I : ℤ → ℤ) :
    Prop where
  con : Consts G R Pt
  p14 : Pt 14 = if σ.bad then 1 else 0
  p15 : Pt 15 = if σ.a then 1 else 0
  me : ∀ u, 1 ≤ u → u ≤ G.n → M (u : ℤ) = σ.e u
  mc : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ)) = σ.c u
  mf : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ) + 1) = if σ.f u then 1 else 0
  ms : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ) + 2) = σ.s u
  md : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ) + 3) = 0
  out : OutOK G σ.H Pt I

/-- The loop registers are preserved. -/
def Keep (Pt Pt' : ℕ → ℤ) : Prop := ∀ r, 22 ≤ r → r ≤ 25 → Pt' r = Pt r

lemma Keep.trans {a b c : ℕ → ℤ} (h : Keep a b) (h' : Keep b c) : Keep a c :=
  fun r h1 h2 => (h' r h1 h2).trans (h r h1 h2)

/-- The conclusion of an operation block: control at `pc'`, cursor `cur'`, state `σ'`. -/
def Post (G : Par) (σ' : AS) (pc' cur' : ℕ) (Pt : ℕ → ℤ) (st : State) : Prop :=
  ∃ R' Pt' M' I', st = mk pc' R' Pt' M' I' cur' ∧ Sim G σ' R' Pt' M' I' ∧ Keep Pt Pt'

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {G : Par} {σ : AS}

/-- `p`-computation part of `gblock`. -/
lemma gblock_p (hP : At P pc (gblock pc)) (h0 : R 0 = 0) (h2 : R 2 = 1) (h3 : R 3 = 1 / 2)
    (c' : ℕ) (η : ℝ) (τ ε : ℝ) (h4 : R 4 = τ) (h5 : R 5 = ε / 4) (hM : M (Pt 10) = η)
    (h8 : R 8 = c') (k : ℕ) (Q : State → Prop)
    (H : ∀ R' : ℕ → ℝ, (∀ r, r ≤ 7 → R' r = R r) → R' 13 = p0val τ ε η c' →
      To P t k (mk (pc + 22) R' Pt M I cur) Q) :
    To P t (k + 13) (mk (pc + 9) R Pt M I cur) Q := by
  refine i_load (hP 9 (by simp [gblock])) ?_
  refine i_add (hP 10 (by simp [gblock])) ?_
  refine i_sub (hP 11 (by simp [gblock])) ?_
  refine i_mul (hP 12 (by simp [gblock])) ?_
  refine i_sub (hP 13 (by simp [gblock])) ?_
  by_cases hs : 0 ≤ τ + η - c'
  · refine i_jle_t (hP 14 (by simp [gblock])) ?_ ?_
    · simp [Function.update_apply, h0, h4, h8, hM]; linarith
    refine To.mono (k := k + 3) ?_ (by omega)
    refine i_sub (hP 19 (by simp [gblock])) ?_
    refine i_exp (hP 20 (by simp [gblock])) ?_
    refine i_mul (hP 21 (by simp [gblock])) ?_
    refine H _ ?_ ?_
    · intro r hr
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · unfold p0val
      rw [if_pos hs]
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h0, h3, h4, h5, h8, hM]
      rw [mul_one_div, zero_sub]
  · refine i_jle_f (hP 14 (by simp [gblock])) ?_ ?_
    · simp [Function.update_apply, h0, h4, h8, hM]
      push Not at hs; linarith
    refine To.mono (k := k + 4) ?_ (by omega)
    refine i_exp (hP 15 (by simp [gblock])) ?_
    refine i_mul (hP 16 (by simp [gblock])) ?_
    refine i_sub (hP 17 (by simp [gblock])) ?_
    refine i_pjle_t (hP 18 (by simp [gblock])) le_rfl ?_
    refine H _ ?_ ?_
    · intro r hr
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · unfold p0val
      rw [if_neg hs]
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h2, h3, h4, h5, h8, hM]
      rw [mul_one_div]

lemma sim_vertex (hS : Sim G σ R Pt M I) (u : ℕ) (hu : 1 ≤ u) (c' s' : ℕ) (f' bad' : Bool)
    {R' : ℕ → ℝ} {Pt' : ℕ → ℤ} {I' : ℤ → ℤ}
    (hR : ∀ r, r ≤ 6 → R' r = R r)
    (hP : ∀ r, r ≤ 9 ∨ r = 29 ∨ r = 15 ∨ r = 26 ∨ r = 27 → Pt' r = Pt r)
    (h14 : Pt' 14 = if bad' then 1 else 0)
    (hI : ∀ z : ℤ, I' z = if z = -4 * (u : ℤ) then (c' : ℤ)
        else if z = -4 * (u : ℤ) + 1 then (if f' then 1 else 0)
        else if z = -4 * (u : ℤ) + 2 then (s' : ℤ) else I z) :
    Sim G (AS.mk σ.e (Function.update σ.c u c') (Function.update σ.f u f')
      (Function.update σ.s u s') σ.H σ.a bad') R' Pt' M I' := by
  refine ⟨hS.con.congr hR (fun r hr => hP r (by omega)), h14, ?_, hS.me, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP 15 (by omega)]; exact hS.p15
  · intro w hw hwn
    by_cases h : w = u
    · subst h
      rw [hI, if_pos rfl]; simp
    · rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega), hS.mc w hw hwn]
      simp [h]
  · intro w hw hwn
    by_cases h : w = u
    · subst h
      rw [hI, if_neg (by omega), if_pos rfl]; simp
    · rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega), hS.mf w hw hwn]
      simp [h]
  · intro w hw hwn
    by_cases h : w = u
    · subst h
      rw [hI, if_neg (by omega), if_neg (by omega), if_pos rfl]; simp
    · rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega), hS.ms w hw hwn]
      simp [h]
  · intro w hw hwn
    rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact hS.md w hw hwn
  · refine hS.out.congr (hP 26 (by omega)) (hP 27 (by omega)) (fun z hz => ?_)
    rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma gblock_spec (hP : At P pc (gblock pc)) (hS : Sim G σ R Pt M I) (u a L s' : ℕ)
    (hu : 1 ≤ u) (hun : u ≤ G.n) (h10 : Pt 10 = u) (h11 : Pt 11 = a) (h12 : Pt 12 = L)
    (h13 : Pt 13 = s') :
    To P t 39 (mk pc R Pt M I cur)
      (Post G (gstep G.D G.Dh G.τ G.ε u a L s' (t cur) σ) (pc + 39) (cur + 1) Pt) := by
  have hc := hS.con
  refine i_pmul (hP 0 (by simp [gblock])) ?_
  refine i_psub (hP 1 (by simp [gblock])) ?_
  refine i_padd (hP 2 (by simp [gblock])) ?_
  refine i_padd (hP 3 (by simp [gblock])) ?_
  refine i_istore (hP 4 (by simp [gblock])) ?_
  refine i_draw (hP 5 (by simp [gblock])) ?_
  refine i_iload (hP 6 (by simp [gblock])) ?_
  refine i_padd (hP 7 (by simp [gblock])) ?_
  refine i_toReal (hP 8 (by simp [gblock])) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0, hc.p6, hc.p7,
    hc.p8, h10, h11, h13]
  have e0 : (0 : ℤ) - 4 * (u : ℤ) = -4 * (u : ℤ) := by ring
  rw [e0]
  have ec : (if (-4 * (u : ℤ)) = -4 * (u : ℤ) + 2 then (s' : ℤ) else I (-4 * (u : ℤ)))
      = σ.c u := by
    rw [if_neg (by omega), hS.mc u hu hun]
  rw [ec, show ((σ.c u : ℤ) + (a : ℤ)) = ((σ.c u + a : ℕ) : ℤ) by push_cast; ring]
  generalize hc' : σ.c u + a = c'
  refine gblock_p (k := 17) hP ?_ ?_ ?_ c' (σ.e u) G.τ G.ε ?_ ?_ ?_ ?_ _ ?_
  · simp [Function.update_apply, hc.r0]
  · simp [Function.update_apply, hc.r2]
  · simp [Function.update_apply, hc.r3]
  · simp [Function.update_apply, hc.r4]
  · simp [Function.update_apply, hc.r5]
  · simp only [Function.update_apply, Nat.reduceEqDiff, if_false, h10]
    exact hS.me u hu hun
  · simp
  intro R1 hR1 h13p
  have r12 : R1 2 = 1 := by rw [hR1 2 (by omega)]; simp [Function.update_apply, hc.r2]
  have r17 : R1 7 = (t cur : ℝ) := by rw [hR1 7 (by omega)]; simp [Function.update_apply]
  have r1c : ∀ r, r ≤ 6 → R1 r = R r := by
    intro r hr
    rw [hR1 r (by omega)]
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
  refine i_sub (hP 22 (by simp [gblock])) ?_
  refine i_log (hP 23 (by simp [gblock])) ?_
  refine i_toReal (hP 24 (by simp [gblock])) ?_
  refine i_mul (hP 25 (by simp [gblock])) ?_
  refine i_exp (hP 26 (by simp [gblock])) ?_
  refine i_sub (hP 27 (by simp [gblock])) ?_
  refine i_iload (hP 28 (by simp [gblock])) ?_
  generalize hR2 : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update R1 11 (R1 2 - R1 13)) 11 _) 14 _) 11 _) 11 _) 15 _ = R2
  have r2q : R2 15 = qval (p0val G.τ G.ε (σ.e u) c') L := by
    rw [← hR2]
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, r12, h13p, h12,
      hc.p0, hc.p6, hc.p7, hc.p8, qval, Int.cast_natCast]
  have r27 : R2 7 = (t cur : ℝ) := by
    rw [← hR2]; simp [Function.update_apply, r17]
  have r2c : ∀ r, r ≤ 6 → R2 r = R r := by
    intro r hr
    rw [← hR2]
    simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
    exact r1c r hr
  have ef : (if (-4 * (u : ℤ) + 1) = -4 * (u : ℤ) + 2 then (s' : ℤ) else I (-4 * (u : ℤ) + 1))
      = if σ.f u then 1 else 0 := by
    rw [if_neg (by omega), hS.mf u hu hun]
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, ef]
  have hg : gstep G.D G.Dh G.τ G.ε u a L s' (t cur) σ
      = br G.D G.Dh u a (decide ((t cur : ℝ) ≤ qval (p0val G.τ G.ε (σ.e u) c') L))
        { σ with s := Function.update σ.s u s' } := by
    unfold gstep; rw [hc']
  rw [hg]
  by_cases hf : σ.f u = true
  · refine i_pjle_t (hP 29 (by simp [gblock])) ?_ (To.done ?_)
    · simp [Function.update_apply, hc.p6, hf]
    refine ⟨_, _, _, _, rfl, ?_, ?_⟩
    · have hbr : br G.D G.Dh u a (decide ((t cur : ℝ) ≤ qval (p0val G.τ G.ε (σ.e u) c') L))
          { σ with s := Function.update σ.s u s' }
          = AS.mk σ.e (Function.update σ.c u (σ.c u)) (Function.update σ.f u true)
              (Function.update σ.s u s') σ.H σ.a σ.bad := by
        unfold br
        rw [if_pos (show ({ σ with s := Function.update σ.s u s' } : AS).f u = true from hf),
          ← hf, Function.update_eq_self, Function.update_eq_self]
      rw [hbr]
      refine sim_vertex hS u hu _ _ _ _ r2c ?_ ?_ ?_
      · intro r hr
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_false]
        exact hS.p14
      · intro z
        simp only [Function.update_apply]
        by_cases h2 : z = -4 * (u : ℤ) + 2
        · subst h2
          rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
        rw [if_neg h2]
        by_cases h0 : z = -4 * (u : ℤ)
        · subst h0; rw [if_pos rfl, hS.mc u hu hun]
        rw [if_neg h0]
        by_cases h1 : z = -4 * (u : ℤ) + 1
        · subst h1; rw [if_pos rfl, hS.mf u hu hun, hf]; simp
        rw [if_neg h1]
    · intro r h1 h2
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
  have hf' : σ.f u = false := by simpa using hf
  refine i_pjle_f (hP 29 (by simp [gblock])) ?_ ?_
  · simp [Function.update_apply, hc.p6, hf']
  refine i_istore (hP 30 (by simp [gblock])) ?_
  refine i_sub (hP 31 (by simp [gblock])) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
  have hbr : ∀ b : Bool, br G.D G.Dh u a b { σ with s := Function.update σ.s u s' }
      = AS.mk σ.e (Function.update σ.c u c') (Function.update σ.f u b)
          (Function.update σ.s u s') σ.H σ.a
          (σ.bad || (b && decide (c' < G.D)) || (!b && decide (G.Dh ≤ c'))) := by
    intro b
    unfold br
    rw [if_neg (show ¬ ({ σ with s := Function.update σ.s u s' } : AS).f u = true from hf)]
    simp only [hc']
  rw [hbr]
  have hIfin : ∀ (fl : ℤ) (z : ℤ),
      Function.update (Function.update (Function.update I (-4 * (u : ℤ) + 2) (s' : ℤ))
        (-4 * (u : ℤ)) (c' : ℤ)) (-4 * (u : ℤ) + 1) fl z
      = if z = -4 * (u : ℤ) then (c' : ℤ) else if z = -4 * (u : ℤ) + 1 then fl
        else if z = -4 * (u : ℤ) + 2 then (s' : ℤ) else I z := by
    intro fl z
    simp only [Function.update_apply]
    by_cases h1 : z = -4 * (u : ℤ) + 1
    · subst h1
      rw [if_pos rfl, if_neg (show ¬ (-4 * (u : ℤ) + 1 = -4 * (u : ℤ)) by omega), if_pos rfl]
    rw [if_neg h1]
    by_cases h0 : z = -4 * (u : ℤ)
    · rw [if_pos h0, if_pos h0]
    rw [if_neg h0, if_neg h0, if_neg h1]
  have hsub : (R2 7 - R2 15 ≤ 0) ↔ ((t cur : ℝ) ≤ qval (p0val G.τ G.ε (σ.e u) c') L) := by
    rw [r27, r2q, sub_nonpos]
  have r3c : ∀ x : ℝ, ∀ r, r ≤ 6 → Function.update R2 16 x r = R r := by
    intro x r hr
    rw [Function.update_of_ne (by omega)]; exact r2c r hr
  by_cases hx : (t cur : ℝ) ≤ qval (p0val G.τ G.ε (σ.e u) c') L
  · rw [decide_eq_true hx]
    refine i_jle_t (hP 32 (by simp [gblock])) ?_ ?_
    · rw [Function.update_self]; exact hsub.2 hx
    refine i_istore (hP 36 (by simp [gblock])) ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p6]
    by_cases hD : G.D ≤ c'
    · refine i_pjle_t (hP 37 (by simp [gblock])) ?_ (To.done ?_)
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p2]
        exact_mod_cast hD
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · refine sim_vertex hS u hu _ _ _ _ (r3c _) ?_ ?_ (hIfin 1)
        · intro r hr
          simp only [Function.update_apply]
          repeat rw [if_neg (by omega)]
        · simp only [Function.update_apply, Nat.reduceEqDiff, if_false]
          rw [hS.p14]
          simp [show ¬ c' < G.D by omega]
      · intro r h1 h2
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
    · refine i_pjle_f (hP 37 (by simp [gblock])) ?_ ?_
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p2]
        exact_mod_cast hD
      refine i_pset (hP 38 (by simp [gblock])) (To.done ?_)
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · refine sim_vertex hS u hu _ _ _ _ (r3c _) ?_ ?_ (hIfin 1)
        · intro r hr
          simp only [Function.update_apply]
          repeat rw [if_neg (by omega)]
        · rw [Function.update_self]
          simp [show c' < G.D by omega]
      · intro r h1 h2
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
  · rw [decide_eq_false hx]
    refine i_jle_f (hP 32 (by simp [gblock])) ?_ ?_
    · rw [Function.update_self]; exact fun h => hx (hsub.1 h)
    refine i_istore (hP 33 (by simp [gblock])) ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0]
    by_cases hD : G.Dh ≤ c'
    · refine i_pjle_t (hP 34 (by simp [gblock])) ?_ ?_
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p3]
        exact_mod_cast hD
      refine i_pset (hP 38 (by simp [gblock])) (To.done ?_)
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · refine sim_vertex hS u hu _ _ _ _ (r3c _) ?_ ?_ (hIfin 0)
        · intro r hr
          simp only [Function.update_apply]
          repeat rw [if_neg (by omega)]
        · rw [Function.update_self]
          simp [hD]
      · intro r h1 h2
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
    · refine i_pjle_f (hP 34 (by simp [gblock])) ?_ ?_
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p3]
        exact_mod_cast hD
      refine i_pjle_t (hP 35 (by simp [gblock])) le_rfl (To.done ?_)
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · refine sim_vertex hS u hu _ _ _ _ (r3c _) ?_ ?_ (hIfin 0)
        · intro r hr
          simp only [Function.update_apply]
          repeat rw [if_neg (by omega)]
        · simp only [Function.update_apply, Nat.reduceEqDiff, if_false]
          rw [hS.p14]
          simp [hD]
      · intro r h1 h2
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]

end NodeStableProj.ReleaseProg
end

section
/-! The blocks and loops of the program. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {G : Par} {σ : AS}

lemma Sim.ptr (hS : Sim G σ R Pt M I) {Pt' : ℕ → ℤ}
    (h : ∀ r, r ≤ 9 ∨ r = 14 ∨ r = 15 ∨ r = 26 ∨ r = 27 ∨ r = 29 → Pt' r = Pt r) :
    Sim G σ R Pt' M I := by
  refine ⟨hS.con.congr (fun _ _ => rfl) (fun r hr => h r (by omega)), ?_, ?_, hS.me, hS.mc,
    hS.mf, hS.ms, hS.md, hS.out.congr (h 26 (by omega)) (h 27 (by omega)) (fun _ _ => rfl)⟩
  · rw [h 14 (by omega)]; exact hS.p14
  · rw [h 15 (by omega)]; exact hS.p15

lemma Post.weaken {σ' : AS} {pc' cur' : ℕ} {Pt0 Pt1 : ℕ → ℤ} {st : State}
    (h : Post G σ' pc' cur' Pt1 st) (hk : Keep Pt0 Pt1) : Post G σ' pc' cur' Pt0 st := by
  obtain ⟨R', Pt', M', I', e, hS, hk'⟩ := h
  exact ⟨R', Pt', M', I', e, hS, hk.trans hk'⟩

/-! ### Operation blocks -/

lemma skip_spec (hP : At P pc (skipB pc)) (hS : Sim G σ R Pt M I) (u r : ℕ)
    (hu : 1 ≤ u) (hun : u ≤ G.n) (h10 : Pt 10 = u) (h13 : Pt 13 = r) :
    To P t 47 (mk pc R Pt M I cur)
      (Post G (tstep G.D G.Dh G.τ G.ε (.skip u r) (t cur) σ) (pc + 47) (cur + 1) Pt) := by
  have hc := hS.con
  unfold skipB at hP
  have hA := hP.left
  have hB : At P (pc + 8) (gblock (pc + 8)) := hP.right rfl
  refine i_pmul (hA 0 (by simp)) ?_
  refine i_psub (hA 1 (by simp)) ?_
  refine i_padd (hA 2 (by simp)) ?_
  refine i_iload (hA 3 (by simp)) ?_
  refine i_pset (hA 4 (by simp)) ?_
  refine i_pset (hA 5 (by simp)) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0, hc.p7, hc.p8,
    h10]
  have e0 : (0 : ℤ) - 4 * (u : ℤ) + 2 = -4 * (u : ℤ) + 2 := by ring
  rw [e0, hS.ms u hu hun]
  have key : ∀ Pt1 : ℕ → ℤ, (∀ q, q ≠ 21 → q ≠ 18 → q ≠ 28 → q ≠ 12 → q ≠ 11 → Pt1 q = Pt q) →
      Pt1 11 = ((0 : ℕ) : ℤ) → Pt1 12 = ((r - σ.s u : ℕ) : ℤ) →
      To P t 39 (mk (pc + 8) R Pt1 M I cur)
        (Post G (tstep G.D G.Dh G.τ G.ε (.skip u r) (t cur) σ) (pc + 47) (cur + 1) Pt) := by
    intro Pt1 h1 h11 h12
    have hS1 : Sim G σ R Pt1 M I :=
      hS.ptr (fun q hq => h1 q (by omega) (by omega) (by omega) (by omega) (by omega))
    have := gblock_spec (t := t) (cur := cur) hB hS1 u 0 (r - σ.s u) r hu hun
      (by rw [h1 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h10) h11 h12
      (by rw [h1 13 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h13)
    refine this.trans (k2 := 0) (fun st h => To.done ?_) (by omega)
    exact h.weaken (fun q h2 h3 => h1 q (by omega) (by omega) (by omega) (by omega) (by omega))
  by_cases h : r ≤ σ.s u
  · refine To.mono (k := 39 + 1) (i_pjle_t (hA 6 (by simp)) ?_ ?_) (by omega)
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h13]
      exact_mod_cast h
    refine key _ ?_ ?_ ?_
    · intro q h1 h2 h3 h4 h5
      simp only [Function.update_apply, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    · simp [Function.update_apply]
    · simp [Function.update_apply, Nat.sub_eq_zero_of_le h]
  · refine To.mono (k := 39 + 1 + 1) (i_pjle_f (hA 6 (by simp)) ?_ ?_) (by omega)
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h13]
      exact_mod_cast h
    refine i_psub (hA 7 (by simp)) ?_
    refine key _ ?_ ?_ ?_
    · intro q h1 h2 h3 h4 h5
      simp only [Function.update_apply, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    · simp [Function.update_apply]
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h13]
      omega

lemma proc_spec (hP : At P pc (procBk pc)) (hS : Sim G σ R Pt M I) (u : ℕ)
    (hu : 1 ≤ u) (hun : u ≤ G.n) (h10 : Pt 10 = u) :
    To P t 46 (mk pc R Pt M I cur)
      (Post G (tstep G.D G.Dh G.τ G.ε (.procB u) (t cur) σ) (pc + 46) (cur + 1) Pt) := by
  have hc := hS.con
  unfold procBk at hP
  have hA := hP.left
  have hB : At P (pc + 7) (gblock (pc + 7)) := hP.right rfl
  refine i_pmul (hA 0 (by simp)) ?_
  refine i_psub (hA 1 (by simp)) ?_
  refine i_padd (hA 2 (by simp)) ?_
  refine i_iload (hA 3 (by simp)) ?_
  refine i_pinc (hA 4 (by simp)) ?_
  refine i_pset (hA 5 (by simp)) ?_
  refine i_pcopy (hA 6 (by simp)) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0, hc.p7, hc.p8,
    h10]
  have e0 : (0 : ℤ) - 4 * (u : ℤ) + 2 = -4 * (u : ℤ) + 2 := by ring
  rw [e0, hS.ms u hu hun]
  generalize hPt1 : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update Pt 21 _) 18 _) 18 _) 13 _) 13 _) 12 _)
    11 _ = Pt1
  have h1 : ∀ q, q ≠ 21 → q ≠ 18 → q ≠ 13 → q ≠ 12 → q ≠ 11 → Pt1 q = Pt q := by
    intro q h1 h2 h3 h4 h5
    rw [← hPt1]
    simp only [Function.update_apply, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  have hS1 : Sim G σ R Pt1 M I :=
    hS.ptr (fun q hq => h1 q (by omega) (by omega) (by omega) (by omega) (by omega))
  have := gblock_spec (t := t) (cur := cur) hB hS1 u (aval σ) 1 (σ.s u + 1) hu hun
    (by rw [h1 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h10)
    (by rw [← hPt1]
        simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
        rw [hS.p15]; unfold aval; split <;> simp)
    (by rw [← hPt1]; simp [Function.update_apply])
    (by rw [← hPt1]; simp [Function.update_apply])
  refine this.trans (k2 := 0) (fun st h => To.done ?_) (by omega)
  exact h.weaken (fun q h2 h3 => h1 q (by omega) (by omega) (by omega) (by omega) (by omega))

lemma sim_eta (hS : Sim G σ R Pt M I) (i : ℕ) (hi : 1 ≤ i) (val : ℝ)
    {R' : ℕ → ℝ} {Pt' : ℕ → ℤ} (hR : ∀ r, r ≤ 6 → R' r = R r)
    (hP : ∀ r, r ≤ 9 ∨ r = 14 ∨ r = 15 ∨ r = 26 ∨ r = 27 ∨ r = 29 → Pt' r = Pt r) :
    Sim G (setEta i val σ) R' Pt' (Function.update M (i : ℤ) val)
      (Function.update I (-4 * (i : ℤ) + 2) 1) := by
  refine ⟨hS.con.congr hR (fun r hr => hP r (by omega)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP 14 (by omega)]; exact hS.p14
  · rw [hP 15 (by omega)]; exact hS.p15
  · intro u hu hun
    show Function.update M (i : ℤ) val (u : ℤ) = Function.update σ.e i val u
    by_cases h : u = i
    · subst h; simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne h]; exact hS.me u hu hun
  · intro u hu hun
    rw [Function.update_of_ne (by omega)]; exact hS.mc u hu hun
  · intro u hu hun
    rw [Function.update_of_ne (by omega)]; exact hS.mf u hu hun
  · intro u hu hun
    show _ = ((Function.update σ.s i 1 u : ℕ) : ℤ)
    by_cases h : u = i
    · subst h; simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne h]; exact hS.ms u hu hun
  · intro u hu hun
    rw [Function.update_of_ne (by omega)]; exact hS.md u hu hun
  · refine hS.out.congr (hP 26 (by omega)) (hP 27 (by omega)) (fun z hz => ?_)
    rw [Function.update_of_ne (by omega)]

lemma eta_spec (hP : At P pc (etaB pc)) (hS : Sim G σ R Pt M I) (i : ℕ)
    (hi : 1 ≤ i) (h22 : Pt 22 = i) :
    To P t 17 (mk pc R Pt M I cur)
      (Post G (tstep G.D G.Dh G.τ G.ε (.eta i) (t cur) σ) (pc + 17) (cur + 1) Pt) := by
  have hc := hS.con
  have key : ∀ R1 : ℕ → ℝ, (∀ r, r ≤ 6 → R1 r = R r) → R1 11 = lapInv (2 / G.ε) (t cur) →
      To P t 5 (mk (pc + 12) R1 Pt M I (cur + 1))
        (Post G (tstep G.D G.Dh G.τ G.ε (.eta i) (t cur) σ) (pc + 17) (cur + 1) Pt) := by
    intro R1 h1 h11
    refine i_store (hP 12 (by simp [etaB])) ?_
    refine i_pmul (hP 13 (by simp [etaB])) ?_
    refine i_psub (hP 14 (by simp [etaB])) ?_
    refine i_padd (hP 15 (by simp [etaB])) ?_
    refine i_istore (hP 16 (by simp [etaB])) (To.done ?_)
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
    refine ⟨_, _, _, _, rfl, ?_, ?_⟩
    · have e0 : Pt 0 - Pt 8 * Pt 22 + Pt 7 = -4 * (i : ℤ) + 2 := by
        rw [hc.p0, hc.p7, hc.p8, h22]; ring
      rw [e0, hc.p6, h22, h11]
      refine sim_eta hS i hi _ h1 (fun q hq => ?_)
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · intro q h2 h3
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
  refine i_draw (hP 0 (by simp [etaB])) ?_
  refine i_sub (hP 1 (by simp [etaB])) ?_
  have hlap : lapInv (2 / G.ε) (t cur) = if ((t cur : ℝ)) < 1 / 2 then
      2 / G.ε * Real.log (2 * (t cur : ℝ))
      else -(2 / G.ε * Real.log (2 * (1 - (t cur : ℝ)))) := rfl
  by_cases h : (t cur : ℝ) < 1 / 2
  · refine i_jle_f (hP 2 (by simp [etaB])) ?_ ?_
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.r3]
      linarith
    refine To.mono (k := 5 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_add (hP 3 (by simp [etaB])) ?_
    refine i_log (hP 4 (by simp [etaB])) ?_
    refine i_mul (hP 5 (by simp [etaB])) ?_
    refine i_pjle_t (hP 6 (by simp [etaB])) le_rfl ?_
    refine key _ (fun r hr => ?_) ?_
    · simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · rw [hlap, if_pos h]
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.r6]
      rw [two_mul (t cur : ℝ)]
  · refine i_jle_t (hP 2 (by simp [etaB])) ?_ ?_
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.r3]
      linarith [not_lt.1 h]
    refine To.mono (k := 5 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_sub (hP 7 (by simp [etaB])) ?_
    refine i_add (hP 8 (by simp [etaB])) ?_
    refine i_log (hP 9 (by simp [etaB])) ?_
    refine i_mul (hP 10 (by simp [etaB])) ?_
    refine i_sub (hP 11 (by simp [etaB])) ?_
    refine key _ (fun r hr => ?_) ?_
    · simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · rw [hlap, if_neg h]
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.r0, hc.r2, hc.r6,
        zero_sub]
      rw [two_mul (1 - (t cur : ℝ))]

/-! ### Appending to the output -/

lemma outOK_append {G : Par} {H : List (ℕ × ℕ)} {Pt Pt' : ℕ → ℤ} {I : ℤ → ℤ}
    (h : OutOK G H Pt I) (u v : ℕ) (h26 : Pt' 26 = Pt 26 + 2) (h27 : Pt' 27 = Pt 27 + 1) :
    OutOK G (H ++ [(u, v)]) Pt' (Function.update (Function.update (Function.update I
      (Pt 26) (u : ℤ)) (Pt 26 + 1) (v : ℤ)) G.B (Pt 27 + 1)) := by
  have hB := G.hB
  have e26 := h.p26
  have e27 := h.p27
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h26, e26]; simp; ring
  · rw [h27, e27]; simp
  · rw [Function.update_self, e27]; simp
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [Function.update_of_ne (show G.B + 1 + 2 * (i : ℤ) ≠ G.B by omega),
      Function.update_of_ne (show G.B + 2 + 2 * (i : ℤ) ≠ G.B by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
    · rw [List.getElem_append_left hi']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h.out i hi'
    · subst hi'
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      constructor
      · rw [Function.update_of_ne (by omega),
          show G.B + 1 + 2 * (H.length : ℤ) = Pt 26 by omega, Function.update_self]
      · rw [show G.B + 2 + 2 * (H.length : ℤ) = Pt 26 + 1 by omega, Function.update_self]
  · intro z hz hzB
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact h.inp z hz hzB

lemma append_cells {G : Par} {H : List (ℕ × ℕ)} {Pt : ℕ → ℤ} {I : ℤ → ℤ}
    (h : OutOK G H Pt I) (a b c : ℤ) (z : ℤ) (hz : z < 0) :
    Function.update (Function.update (Function.update I (Pt 26) a) (Pt 26 + 1) b) G.B c z
      = I z := by
  have hB := G.hB
  have := h.p26
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

lemma add_spec (hP : At P pc (addBk pc)) (hS : Sim G σ R Pt M I) (u v : ℕ)
    (hu : 1 ≤ u) (hun : u ≤ G.n) (hv : 1 ≤ v) (hvn : v ≤ G.n)
    (h24 : Pt 24 = u) (h25 : Pt 25 = v) :
    To P t 18 (mk pc R Pt M I cur) (Post G (pre u v σ) (pc + 18) cur Pt) := by
  have hc := hS.con
  have eu : (0 : ℤ) - 4 * (u : ℤ) + 1 = -4 * (u : ℤ) + 1 := by ring
  have ev : (0 : ℤ) - 4 * (v : ℤ) + 1 = -4 * (v : ℤ) + 1 := by ring
  refine i_pmul (hP 0 (by simp [addBk])) ?_
  refine i_psub (hP 1 (by simp [addBk])) ?_
  refine i_padd (hP 2 (by simp [addBk])) ?_
  refine i_iload (hP 3 (by simp [addBk])) ?_
  refine i_pmul (hP 4 (by simp [addBk])) ?_
  refine i_psub (hP 5 (by simp [addBk])) ?_
  refine i_padd (hP 6 (by simp [addBk])) ?_
  refine i_iload (hP 7 (by simp [addBk])) ?_
  refine i_pset (hP 8 (by simp [addBk])) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0, hc.p6, hc.p8,
    h24, h25]
  rw [eu, ev, hS.mf u hu hun, hS.mf v hv hvn]
  generalize hPt1 : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update Pt
    21 _) 16 _) 17 _) 20 _) 21 _) 16 _) 17 _) 19 _) 15 _ = Pt1
  have h1 : ∀ q, q ≠ 21 → q ≠ 16 → q ≠ 17 → q ≠ 20 → q ≠ 19 → q ≠ 15 → Pt1 q = Pt q := by
    intro q a1 a2 a3 a4 a5 a6
    rw [← hPt1]
    simp only [Function.update_apply, if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5,
      if_neg a6]
  have h20 : Pt1 20 = if σ.f u then 1 else 0 := by
    rw [← hPt1]; simp [Function.update_apply]
  have h19 : Pt1 19 = if σ.f v then 1 else 0 := by
    rw [← hPt1]; simp [Function.update_apply]
  have h15 : Pt1 15 = 0 := by rw [← hPt1]; simp
  have h6 : Pt1 6 = 1 := by
    rw [h1 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hc.p6
  have no : ∀ pcc : ℕ, pcc = pc + 18 → (!σ.f u && !σ.f v) = false →
      Post G (pre u v σ) (pc + 18) cur Pt (mk pcc R Pt1 M I cur) := by
    intro pcc e hf
    subst e
    refine ⟨_, _, _, _, rfl, ?_, ?_⟩
    · have : pre u v σ = AS.mk σ.e σ.c σ.f σ.s σ.H false σ.bad := by
        unfold pre; rw [hf]; rfl
      rw [this]
      refine ⟨hS.con.congr (fun _ _ => rfl) (fun r hr => h1 r (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)), ?_, ?_, hS.me, hS.mc, hS.mf, hS.ms, hS.md, ?_⟩
      · rw [h1 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hS.p14
      · simpa using h15
      · exact hS.out.congr
          (h1 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (h1 27 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (fun _ _ => rfl)
    · intro q a1 a2
      exact h1 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hfu : σ.f u = true
  · refine i_pjle_t (hP 9 (by simp [addBk])) ?_ (To.done (no _ rfl (by simp [hfu])))
    rw [h6, h20, if_pos hfu]
  refine i_pjle_f (hP 9 (by simp [addBk])) ?_ ?_
  · rw [h6, h20, if_neg hfu]; omega
  by_cases hfv : σ.f v = true
  · refine i_pjle_t (hP 10 (by simp [addBk])) ?_ (To.done (no _ rfl (by simp [hfv])))
    rw [h6, h19, if_pos hfv]
  refine i_pjle_f (hP 10 (by simp [addBk])) ?_ ?_
  · rw [h6, h19, if_neg hfv]; omega
  have hf : (!σ.f u && !σ.f v) = true := by
    simp only [Bool.not_eq_true] at hfu hfv; simp [hfu, hfv]
  have k1 : ∀ q, q ≠ 21 → q ≠ 16 → q ≠ 17 → q ≠ 20 → q ≠ 19 → q ≠ 15 → Pt1 q = Pt q := h1
  have p24 : Pt1 24 = u := by
    rw [k1 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h24
  have p25 : Pt1 25 = v := by
    rw [k1 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h25
  have p26 : Pt1 26 = Pt 26 :=
    k1 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have p27 : Pt1 27 = Pt 27 :=
    k1 27 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have p7 : Pt1 7 = 2 := by
    rw [k1 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hc.p7
  have p1 : Pt1 1 = G.B := by
    rw [k1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hc.p1
  refine i_pset (hP 11 (by simp [addBk])) ?_
  refine i_istore (hP 12 (by simp [addBk])) ?_
  refine i_padd (hP 13 (by simp [addBk])) ?_
  refine i_istore (hP 14 (by simp [addBk])) ?_
  refine i_padd (hP 15 (by simp [addBk])) ?_
  refine i_pinc (hP 16 (by simp [addBk])) ?_
  refine i_istore (hP 17 (by simp [addBk])) (To.done ?_)
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, p24, p25, p26, p27,
    h6, p7, p1]
  refine ⟨_, _, _, _, rfl, ?_, ?_⟩
  · have : pre u v σ = AS.mk σ.e σ.c σ.f σ.s (σ.H ++ [(u, v)]) true σ.bad := by
      unfold pre; rw [hf]; rfl
    rw [this]
    have fr : ∀ q, q ≤ 9 ∨ q = 14 ∨ q = 29 →
        Function.update (Function.update (Function.update (Function.update Pt1 15 1) 28
          (Pt 26 + 1)) 26 (Pt 26 + 2)) 27 (Pt 27 + 1) q = Pt q := by
      intro q hq
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
      exact k1 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨hS.con.congr (fun _ _ => rfl) (fun r hr => fr r (by omega)), ?_, ?_, hS.me, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [fr 14 (by omega)]; exact hS.p14
    · simp [Function.update_apply]
    · intro w hw hwn
      rw [append_cells hS.out _ _ _ _ (by omega)]; exact hS.mc w hw hwn
    · intro w hw hwn
      rw [append_cells hS.out _ _ _ _ (by omega)]; exact hS.mf w hw hwn
    · intro w hw hwn
      rw [append_cells hS.out _ _ _ _ (by omega)]; exact hS.ms w hw hwn
    · intro w hw hwn
      rw [append_cells hS.out _ _ _ _ (by omega)]; exact hS.md w hw hwn
    · refine outOK_append hS.out u v ?_ ?_
      · simp [Function.update_apply]
      · simp [Function.update_apply]
  · intro q a1 a2
    simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
    exact k1 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### Loops -/

def LoopPost (G : Par) (σ' : AS) (pc' cur' : ℕ) (st : State) : Prop :=
  ∃ R' Pt' M' I', st = mk pc' R' Pt' M' I' cur' ∧ Sim G σ' R' Pt' M' I'

lemma trun_append (D Dh : ℕ) (τ ε : ℝ) (t : ℕ → unitInterval) (a b : List AOp) (i : ℕ)
    (σ : AS) :
    trun D Dh τ ε t (a ++ b) i σ =
      trun D Dh τ ε t b (i + a.length) (trun D Dh τ ε t a i σ) := by
  induction a generalizing i σ with
  | nil => rfl
  | cons o a ih =>
    simp only [List.cons_append, trun, List.length_cons]
    rw [ih]; congr 1; omega

lemma etaLoop_spec (hP : At P pc (etaLoop pc)) (k : ℕ) :
    ∀ (i : ℕ), 1 ≤ i → i + k = G.n + 1 → ∀ (σ : AS) R Pt M I cur,
      Sim G σ R Pt M I → Pt 22 = i →
      To P t (20 * k + 1) (mk pc R Pt M I cur)
        (LoopPost G (trun G.D G.Dh G.τ G.ε t ((List.range' i k).map AOp.eta) cur σ) (pc + 20)
          (cur + k)) := by
  unfold etaLoop at hP
  have hA := hP.left
  have hR : At P (pc + 1) (etaB (pc + 1) ++ [c_ (.pinc 22), c_ (.pjle 0 0 pc)]) :=
    hP.right rfl
  have hBd := hR.left
  have hT : At P (pc + 18) [c_ (.pinc 22), c_ (.pjle 0 0 pc)] := hR.right rfl
  induction k with
  | zero =>
    intro i _ hik σ R Pt M I cur hS h22
    refine i_pjle_t (hA 0 (by simp)) ?_ (To.done ⟨_, _, _, _, rfl, hS⟩)
    rw [hS.con.p29, h22]; omega
  | succ k ih =>
    intro i hi hik σ R Pt M I cur hS h22
    refine To.mono (k := (17 + (20 * k + 1 + 1 + 1)) + 1) (i_pjle_f (hA 0 (by simp)) ?_ ?_)
      (by omega)
    · rw [hS.con.p29, h22]; omega
    refine (eta_spec hBd hS i hi h22).trans (fun st h => ?_) le_rfl
    obtain ⟨R1, Pt1, M1, I1, rfl, hS1, hk⟩ := h
    refine i_pinc (hT 0 (by simp)) ?_
    refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
    have h22' : Function.update Pt1 22 (Pt1 22 + 1) 22 = ((i + 1 : ℕ) : ℤ) := by
      rw [Function.update_self, hk 22 le_rfl (by omega), h22]; simp
    have := ih (i + 1) (by omega) (by omega) _ R1 (Function.update Pt1 22 (Pt1 22 + 1)) M1 I1
      (cur + 1) (hS1.ptr (fun r hr => Function.update_of_ne (by omega) _ _)) h22'
    rw [show cur + (k + 1) = cur + 1 + k by omega]
    exact this

lemma finLoop_spec (hP : At P pc (finLoop pc)) (k : ℕ) :
    ∀ (i : ℕ), 1 ≤ i → i + k = G.n + 1 → ∀ (σ : AS) R Pt M I cur,
      Sim G σ R Pt M I → Pt 22 = i →
      To P t (52 * k + 1) (mk pc R Pt M I cur)
        (LoopPost G (trun G.D G.Dh G.τ G.ε t
          ((List.range' i k).map fun u => AOp.skip u G.n) cur σ) (pc + 52) (cur + k)) := by
  unfold finLoop at hP
  have hA := hP.left
  have hR : At P (pc + 1) (finBody (pc + 1) ++ [c_ (.pinc 22), c_ (.pjle 0 0 pc)]) :=
    hP.right rfl
  have hBd := hR.left
  unfold finBody at hBd
  have hB0 := hBd.left
  have hB1 : At P (pc + 3) (skipB (pc + 3)) := hBd.right rfl
  have hT : At P (pc + 50) [c_ (.pinc 22), c_ (.pjle 0 0 pc)] := hR.right rfl
  induction k with
  | zero =>
    intro i _ hik σ R Pt M I cur hS h22
    refine i_pjle_t (hA 0 (by simp)) ?_ (To.done ⟨_, _, _, _, rfl, hS⟩)
    rw [hS.con.p29, h22]; omega
  | succ k ih =>
    intro i hi hik σ R Pt M I cur hS h22
    refine To.mono (k := (47 + (52 * k + 1 + 1 + 1)) + 1 + 1 + 1)
      (i_pjle_f (hA 0 (by simp)) ?_ ?_) (by omega)
    · rw [hS.con.p29, h22]; omega
    refine i_pcopy (hB0 0 (by simp)) ?_
    refine i_pcopy (hB0 1 (by simp)) ?_
    generalize hPt0 : Function.update (Function.update Pt 10 (Pt 22)) 13 _ = Pt0
    have h0 : ∀ q, q ≠ 10 → q ≠ 13 → Pt0 q = Pt q := by
      intro q a b; rw [← hPt0, Function.update_of_ne b, Function.update_of_ne a]
    have hS0 : Sim G σ R Pt0 M I := hS.ptr (fun r hr => h0 r (by omega) (by omega))
    have h10 : Pt0 10 = i := by
      rw [← hPt0]; simp [Function.update_apply, h22]
    have h13 : Pt0 13 = G.n := by
      rw [← hPt0]; simp [Function.update_apply, hS.con.p4]
    refine (skip_spec hB1 hS0 i G.n hi (by omega) h10 h13).trans (fun st h => ?_) le_rfl
    obtain ⟨R1, Pt1, M1, I1, rfl, hS1, hk⟩ := h
    refine i_pinc (hT 0 (by simp)) ?_
    refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
    have h22' : Function.update Pt1 22 (Pt1 22 + 1) 22 = ((i + 1 : ℕ) : ℤ) := by
      rw [Function.update_self, hk 22 le_rfl (by omega), h0 22 (by omega) (by omega), h22]
      simp
    have := ih (i + 1) (by omega) (by omega) _ R1 (Function.update Pt1 22 (Pt1 22 + 1)) M1 I1
      (cur + 1) (hS1.ptr (fun r hr => Function.update_of_ne (by omega) _ _)) h22'
    rw [show cur + (k + 1) = cur + 1 + k by omega]
    exact this

lemma edgeBody_spec (hP : At P pc (edgeBody pc)) (hS : Sim G σ R Pt M I) (u v : ℕ)
    (hu : 1 ≤ u) (huv : u < v) (hvn : v ≤ G.n)
    (hIu : I (Pt 23) = u) (hIv : I (Pt 23 + 1) = v) :
    To P t 213 (mk pc R Pt M I cur) (fun st => ∃ R' Pt' M' I',
      st = mk (pc + 213) R' Pt' M' I' (cur + 4) ∧
      Sim G (trun G.D G.Dh G.τ G.ε t (edgeOps (u, v)) cur σ) R' Pt' M' I' ∧
      Pt' 23 = Pt 23) := by
  have hc := hS.con
  unfold edgeBody at hP
  have h0 := hP.left
  have r1 := hP.right (pc' := pc + 5) rfl
  have h1 := r1.left
  have r2 := r1.right (pc' := pc + 52) rfl
  have h2 := r2.left
  have r3 := r2.right (pc' := pc + 54) rfl
  have h3 := r3.left
  have r4 := r3.right (pc' := pc + 101) rfl
  have h4 := r4.left
  have r5 := r4.right (pc' := pc + 119) rfl
  have h5 := r5.left
  have r6 := r5.right (pc' := pc + 120) rfl
  have h6 := r6.left
  have r7 := r6.right (pc' := pc + 166) rfl
  have h7 := r7.left
  have h8 : At P (pc + 167) (procBk (pc + 167)) := r7.right rfl
  clear r1 r2 r3 r4 r5 r6 r7 hP
  have hun : u ≤ G.n := by omega
  have hv : 1 ≤ v := by omega
  refine i_iload (h0 0 (by simp)) ?_
  refine i_padd (h0 1 (by simp)) ?_
  refine i_iload (h0 2 (by simp)) ?_
  refine i_pcopy (h0 3 (by simp)) ?_
  refine i_psub (h0 4 (by simp)) ?_
  generalize hPt1 : Function.update (Function.update (Function.update (Function.update
    (Function.update Pt 24 _) 28 _) 25 _) 10 _) 13 _ = Pt1
  have f1 : ∀ q, q ≠ 24 → q ≠ 28 → q ≠ 25 → q ≠ 10 → q ≠ 13 → Pt1 q = Pt q := by
    intro q a1 a2 a3 a4 a5
    rw [← hPt1]
    simp only [Function.update_apply, if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5]
  have e24 : Pt1 24 = u := by
    rw [← hPt1]; simp [Function.update_apply, hIu]
  have e25 : Pt1 25 = v := by
    rw [← hPt1]; simp [Function.update_apply, hc.p6, hIv]
  have e10 : Pt1 10 = u := by
    rw [← hPt1]; simp [Function.update_apply, hIu]
  have e13 : Pt1 13 = ((v - 1 : ℕ) : ℤ) := by
    rw [← hPt1]; simp [Function.update_apply, hc.p6, hIv]; omega
  have e23 : Pt1 23 = Pt 23 :=
    f1 23 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hS1 : Sim G σ R Pt1 M I :=
    hS.ptr (fun r hr => f1 r (by omega) (by omega) (by omega) (by omega) (by omega))
  refine (skip_spec (cur := cur) h1 hS1 u (v - 1) hu hun e10 e13).trans (k2 := 161)
    (fun st h => ?_) (by omega)
  obtain ⟨R2, Pt2, M2, I2, rfl, hS2, hk2⟩ := h
  refine i_pcopy (h2 0 (by simp)) ?_
  refine i_pcopy (h2 1 (by simp)) ?_
  generalize hPt3 : Function.update (Function.update Pt2 10 (Pt2 25)) 13 _ = Pt3
  have f3 : ∀ q, q ≠ 10 → q ≠ 13 → Pt3 q = Pt2 q := by
    intro q a b; rw [← hPt3, Function.update_of_ne b, Function.update_of_ne a]
  have g10 : Pt3 10 = v := by
    rw [← hPt3]
    simp [Function.update_apply, hk2 25 (by omega) (by omega), e25]
  have g13 : Pt3 13 = u := by
    rw [← hPt3]
    simp [Function.update_apply, hk2 24 (by omega) (by omega), e24]
  have hS3 := hS2.ptr (Pt' := Pt3) (fun r hr => f3 r (by omega) (by omega))
  refine (skip_spec h3 hS3 v u hv hvn g10 g13).trans (k2 := 112) (fun st h => ?_) (by omega)
  obtain ⟨R4, Pt4, M4, I4, rfl, hS4, hk4⟩ := h
  have k4 : ∀ q, 22 ≤ q → q ≤ 25 → Pt4 q = Pt1 q := by
    intro q a b
    rw [hk4 q a b, f3 q (by omega) (by omega), hk2 q a b]
  refine (add_spec h4 hS4 u v hu hun hv hvn (by rw [k4 24 (by omega) (by omega), e24])
    (by rw [k4 25 (by omega) (by omega), e25])).trans (k2 := 94) (fun st h => ?_) (by omega)
  obtain ⟨R5, Pt5, M5, I5, rfl, hS5, hk5⟩ := h
  refine i_pcopy (h5 0 (by simp)) ?_
  have k5 : ∀ q, 22 ≤ q → q ≤ 25 → Pt5 q = Pt1 q := fun q a b => by rw [hk5 q a b, k4 q a b]
  have hS6 := hS5.ptr (Pt' := Function.update Pt5 10 (Pt5 24))
    (fun r hr => Function.update_of_ne (by omega) _ _)
  refine (proc_spec h6 hS6 u hu hun (by
    rw [Function.update_self, k5 24 (by omega) (by omega), e24])).trans (k2 := 47)
    (fun st h => ?_) (by omega)
  obtain ⟨R7, Pt7, M7, I7, rfl, hS7, hk7⟩ := h
  have k7 : ∀ q, 22 ≤ q → q ≤ 25 → Pt7 q = Pt1 q := fun q a b => by
    rw [hk7 q a b, Function.update_of_ne (by omega), k5 q a b]
  refine i_pcopy (h7 0 (by simp)) ?_
  have hS8 := hS7.ptr (Pt' := Function.update Pt7 10 (Pt7 25))
    (fun r hr => Function.update_of_ne (by omega) _ _)
  refine (proc_spec h8 hS8 v hv hvn (by
    rw [Function.update_self, k7 25 (by omega) (by omega), e25])).trans (k2 := 0)
    (fun st h => To.done ?_) (by omega)
  obtain ⟨R9, Pt9, M9, I9, rfl, hS9, hk9⟩ := h
  refine ⟨R9, Pt9, M9, I9, rfl, hS9, ?_⟩
  rw [hk9 23 (by omega) (by omega), Function.update_of_ne (by omega),
    k7 23 (by omega) (by omega), e23]

lemma gblock_length (pc : ℕ) : (gblock pc).length = 39 := rfl
lemma skipB_length (pc : ℕ) : (skipB pc).length = 47 := by
  unfold skipB; rw [List.length_append, gblock_length]; rfl
lemma procBk_length (pc : ℕ) : (procBk pc).length = 46 := by
  unfold procBk; rw [List.length_append, gblock_length]; rfl
lemma addBk_length (pc : ℕ) : (addBk pc).length = 18 := rfl
lemma edgeBody_length (pc : ℕ) : (edgeBody pc).length = 213 := by
  unfold edgeBody
  simp only [List.length_append, skipB_length, procBk_length, addBk_length, List.length_cons,
    List.length_nil]

/-- The edge list `l` is stored in the input from cell `4 + n`. -/
structure Edges (G : Par) (l : List (ℕ × ℕ)) : Prop where
  hB : G.B = 4 + G.n + 2 * l.length
  inp : ∀ j (h : j < l.length),
    G.I0 (4 + G.n + 2 * j) = (l[j]).1 ∧ G.I0 (4 + G.n + 2 * j + 1) = (l[j]).2
  ok : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ G.n

lemma read_edge {G : Par} {l : List (ℕ × ℕ)} (hE : Edges G l) {H : List (ℕ × ℕ)}
    {Pt : ℕ → ℤ} {I : ℤ → ℤ} (h : OutOK G H Pt I) (j : ℕ) (hj : j < l.length) :
    I (4 + G.n + 2 * j) = (l[j]).1 ∧ I (4 + G.n + 2 * j + 1) = (l[j]).2 := by
  have hB := hE.hB
  rw [h.inp _ (by omega) (by omega), h.inp _ (by omega) (by omega)]
  exact hE.inp j hj

lemma edgeLoop_spec {l : List (ℕ × ℕ)} (hE : Edges G l) (hP : At P pc (edgeLoop pc))
    (suf : List (ℕ × ℕ)) :
    ∀ (done : List (ℕ × ℕ)), l = done ++ suf → ∀ (σ : AS) R Pt M I cur,
      Sim G σ R Pt M I → Pt 23 = 4 + G.n + 2 * done.length →
      To P t (216 * suf.length + 1) (mk pc R Pt M I cur)
        (LoopPost G (trun G.D G.Dh G.τ G.ε t (suf.flatMap edgeOps) cur σ) (pc + 216)
          (cur + 4 * suf.length)) := by
  unfold edgeLoop at hP
  have hA := hP.left
  have hR : At P (pc + 1) (edgeBody (pc + 1) ++ [.padd 23 23 7, c_ (.pjle 0 0 pc)]) :=
    hP.right rfl
  have hBd := hR.left
  have hT : At P (pc + 214) [.padd 23 23 7, c_ (.pjle 0 0 pc)] :=
    hR.right (by rw [edgeBody_length])
  induction suf with
  | nil =>
    intro done hl σ R Pt M I cur hS h23
    refine i_pjle_t (hA 0 (by simp)) ?_ (To.done ⟨_, _, _, _, rfl, hS⟩)
    have hB := hE.hB
    rw [hl, List.append_nil] at hB
    rw [hS.con.p1, h23, hB]
  | cons p suf ih =>
    intro done hl σ R Pt M I cur hS h23
    have hlen : l.length = done.length + suf.length + 1 := by
      rw [hl, List.length_append, List.length_cons]; omega
    have hj : done.length < l.length := by omega
    have hp : l[done.length] = p := by
      simp only [hl]
      rw [List.getElem_append_right le_rfl]
      simp
    refine To.mono (k := (213 + (216 * suf.length + 1 + 1 + 1)) + 1)
      (i_pjle_f (hA 0 (by simp)) ?_ ?_) (by rw [List.length_cons]; omega)
    · have hB := hE.hB
      rw [hS.con.p1, h23, hB]; omega
    obtain ⟨ok1, ok2, ok3⟩ := hE.ok p (by rw [hl]; simp)
    obtain ⟨r1, r2⟩ := read_edge hE hS.out done.length hj
    rw [hp] at r1 r2
    refine (edgeBody_spec (cur := cur) hBd hS p.1 p.2 ok1 ok2 ok3 (by rw [h23]; exact r1)
      (by rw [h23]; exact r2)).trans (fun st h => ?_) le_rfl
    obtain ⟨R1, Pt1, M1, I1, rfl, hS1, h23'⟩ := h
    refine i_padd (hT 0 (by simp)) ?_
    refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
    have h23'' : Function.update Pt1 23 (Pt1 23 + Pt1 7) 23
        = 4 + (G.n : ℤ) + 2 * ((done ++ [p]).length : ℕ) := by
      rw [Function.update_self, h23', h23, hS1.con.p7, List.length_append,
        List.length_singleton]
      push_cast; ring
    have := ih (done ++ [p]) (by rw [hl]; simp) _ R1
      (Function.update Pt1 23 (Pt1 23 + Pt1 7)) M1 I1 (cur + 4)
      (hS1.ptr (fun r hr => Function.update_of_ne (by omega) _ _)) h23''
    rw [show cur + 4 * (p :: suf).length = cur + 4 + 4 * suf.length by
      rw [List.length_cons]; omega, List.flatMap_cons, trun_append]
    exact this

end NodeStableProj.ReleaseProg
end

section
/-! The greedy fallback loop and the whole run of the program. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {G : Par} {σ : AS}

structure GSim (G : Par) (g : (ℕ → ℕ) × List (ℕ × ℕ)) (R : ℕ → ℝ) (Pt : ℕ → ℤ)
    (I : ℤ → ℤ) : Prop where
  con : Consts G R Pt
  deg : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ) + 3) = g.1 u
  out : OutOK G g.2 Pt I

lemma greedyBody_spec (hP : At P pc (greedyBody pc)) (g : (ℕ → ℕ) × List (ℕ × ℕ))
    (hS : GSim G g R Pt I) (u v : ℕ)
    (hu : 1 ≤ u) (huv : u < v) (hvn : v ≤ G.n)
    (hIu : I (Pt 23) = u) (hIv : I (Pt 23 + 1) = v) :
    To P t 21 (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
      st = mk (pc + 21) R Pt' M I' cur ∧ GSim G (gstepG G.Dh g (u, v)) R Pt' I' ∧
      Pt' 23 = Pt 23) := by
  have hc := hS.con
  have hun : u ≤ G.n := by omega
  have hv : 1 ≤ v := by omega
  refine i_iload (hP 0 (by simp [greedyBody])) ?_
  refine i_padd (hP 1 (by simp [greedyBody])) ?_
  refine i_iload (hP 2 (by simp [greedyBody])) ?_
  refine i_pmul (hP 3 (by simp [greedyBody])) ?_
  refine i_psub (hP 4 (by simp [greedyBody])) ?_
  refine i_iload (hP 5 (by simp [greedyBody])) ?_
  refine i_pmul (hP 6 (by simp [greedyBody])) ?_
  refine i_psub (hP 7 (by simp [greedyBody])) ?_
  refine i_iload (hP 8 (by simp [greedyBody])) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p6, hc.p8, hc.p9,
    hIu, hIv]
  have eu : (3 : ℤ) - 4 * (u : ℤ) = -4 * (u : ℤ) + 3 := by ring
  have ev : (3 : ℤ) - 4 * (v : ℤ) = -4 * (v : ℤ) + 3 := by ring
  rw [eu, ev, hS.deg u hu hun, hS.deg v hv hvn]
  generalize hPt1 : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update Pt
    24 _) 28 _) 25 _) 21 _) 16 _) 20 _) 21 _) 17 _) 19 _ = Pt1
  have f1 : ∀ q, q ≠ 24 → q ≠ 28 → q ≠ 25 → q ≠ 21 → q ≠ 16 → q ≠ 20 → q ≠ 17 → q ≠ 19 →
      Pt1 q = Pt q := by
    intro q a1 a2 a3 a4 a5 a6 a7 a8
    rw [← hPt1]
    simp only [Function.update_apply, if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5,
      if_neg a6, if_neg a7, if_neg a8]
  have F : ∀ q, q ≤ 15 ∨ q = 22 ∨ q = 23 ∨ q = 26 ∨ q = 27 ∨ q = 29 → Pt1 q = Pt q := by
    intro q hq
    exact f1 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have e24 : Pt1 24 = u := by rw [← hPt1]; simp [Function.update_apply]
  have e25 : Pt1 25 = v := by rw [← hPt1]; simp [Function.update_apply]
  have e20 : Pt1 20 = g.1 u := by rw [← hPt1]; simp [Function.update_apply]
  have e19 : Pt1 19 = g.1 v := by rw [← hPt1]; simp [Function.update_apply]
  have e16 : Pt1 16 = -4 * (u : ℤ) + 3 := by rw [← hPt1]; simp [Function.update_apply]
  have e17 : Pt1 17 = -4 * (v : ℤ) + 3 := by rw [← hPt1]; simp [Function.update_apply]
  have e3 : Pt1 3 = G.Dh := by rw [F 3 (by omega)]; exact hc.p3
  have no : ∀ pcc : ℕ, pcc = pc + 21 → ¬ (g.1 u < G.Dh ∧ g.1 v < G.Dh) →
      ∃ Pt' I', mk pcc R Pt1 M I cur = mk (pc + 21) R Pt' M I' cur ∧
        GSim G (gstepG G.Dh g (u, v)) R Pt' I' ∧ Pt' 23 = Pt 23 := by
    intro pcc e h
    subst e
    refine ⟨_, _, rfl, ?_, F 23 (by omega)⟩
    have : gstepG G.Dh g (u, v) = g := if_neg h
    rw [this]
    exact ⟨hc.congr (fun _ _ => rfl) (fun r hr => F r (by omega)), hS.deg,
      hS.out.congr (F 26 (by omega)) (F 27 (by omega)) (fun _ _ => rfl)⟩
  by_cases h1 : G.Dh ≤ g.1 u
  · refine i_pjle_t (hP 9 (by simp [greedyBody])) ?_ (To.done (no _ rfl (by omega)))
    rw [e3, e20]; exact_mod_cast h1
  refine i_pjle_f (hP 9 (by simp [greedyBody])) ?_ ?_
  · rw [e3, e20]; exact_mod_cast h1
  by_cases h2 : G.Dh ≤ g.1 v
  · refine i_pjle_t (hP 10 (by simp [greedyBody])) ?_ (To.done (no _ rfl (by omega)))
    rw [e3, e19]; exact_mod_cast h2
  refine i_pjle_f (hP 10 (by simp [greedyBody])) ?_ ?_
  · rw [e3, e19]; exact_mod_cast h2
  have p26 : Pt1 26 = Pt 26 := F 26 (by omega)
  have p27 : Pt1 27 = Pt 27 := F 27 (by omega)
  have p7 : Pt1 7 = 2 := by rw [F 7 (by omega)]; exact hc.p7
  have p6 : Pt1 6 = 1 := by rw [F 6 (by omega)]; exact hc.p6
  have p1 : Pt1 1 = G.B := by rw [F 1 (by omega)]; exact hc.p1
  refine i_istore (hP 11 (by simp [greedyBody])) ?_
  refine i_padd (hP 12 (by simp [greedyBody])) ?_
  refine i_istore (hP 13 (by simp [greedyBody])) ?_
  refine i_padd (hP 14 (by simp [greedyBody])) ?_
  refine i_pinc (hP 15 (by simp [greedyBody])) ?_
  refine i_istore (hP 16 (by simp [greedyBody])) ?_
  refine i_pinc (hP 17 (by simp [greedyBody])) ?_
  refine i_istore (hP 18 (by simp [greedyBody])) ?_
  refine i_pinc (hP 19 (by simp [greedyBody])) ?_
  refine i_istore (hP 20 (by simp [greedyBody])) (To.done ?_)
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, e24, e25, e20, e19,
    e16, e17, p26, p27, p7, p6, p1]
  refine ⟨_, _, rfl, ?_, ?_⟩
  swap
  · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
    exact F 23 (by omega)
  have hg : gstepG G.Dh g (u, v) = (Function.update (Function.update g.1 u (g.1 u + 1)) v
      (g.1 v + 1), g.2 ++ [(u, v)]) := if_pos (by simp only; omega)
  rw [hg]
  refine ⟨hc.congr (fun _ _ => rfl) (fun r hr => ?_), ?_, ?_⟩
  · simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
    exact F r (by omega)
  · intro w hw hwn
    show _ = ((Function.update (Function.update g.1 u (g.1 u + 1)) v (g.1 v + 1) w : ℕ) : ℤ)
    by_cases hwv : w = v
    · subst hwv; rw [Function.update_self, Function.update_self]; simp
    rw [Function.update_of_ne (show -4 * (w : ℤ) + 3 ≠ -4 * (v : ℤ) + 3 by omega),
      Function.update_of_ne hwv]
    by_cases hwu : w = u
    · subst hwu; rw [Function.update_self, Function.update_self]; simp
    rw [Function.update_of_ne (show -4 * (w : ℤ) + 3 ≠ -4 * (u : ℤ) + 3 by omega),
      Function.update_of_ne hwu, append_cells hS.out _ _ _ _ (by omega)]
    exact hS.deg w hw hwn
  · have hout : OutOK G (g.2 ++ [(u, v)]) (Function.update (Function.update (Function.update
        (Function.update (Function.update Pt1 28 (Pt 26 + 1)) 26 (Pt 26 + 2)) 27 (Pt 27 + 1))
          20 ((g.1 u : ℤ) + 1)) 19 ((g.1 v : ℤ) + 1))
        (Function.update (Function.update (Function.update I (Pt 26) (u : ℤ)) (Pt 26 + 1)
          (v : ℤ)) G.B (Pt 27 + 1)) :=
      outOK_append hS.out u v (by simp [Function.update_apply]) (by simp [Function.update_apply])
    refine hout.congr rfl rfl (fun z hz => ?_)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

def GPost (G : Par) (g : (ℕ → ℕ) × List (ℕ × ℕ)) (pc' cur' : ℕ) (st : State) : Prop :=
  ∃ R' Pt' M' I', st = mk pc' R' Pt' M' I' cur' ∧ GSim G g R' Pt' I'

lemma greedyLoop_spec {l : List (ℕ × ℕ)} (hE : Edges G l) (hP : At P pc (greedyLoop pc))
    (suf : List (ℕ × ℕ)) :
    ∀ (done : List (ℕ × ℕ)), l = done ++ suf → ∀ g R Pt (M : ℤ → ℝ) I cur,
      GSim G g R Pt I → Pt 23 = 4 + G.n + 2 * done.length →
      To P t (24 * suf.length + 1) (mk pc R Pt M I cur)
        (GPost G (suf.foldl (gstepG G.Dh) g) (pc + 24) cur) := by
  unfold greedyLoop at hP
  have hA := hP.left
  have hR : At P (pc + 1) (greedyBody (pc + 1) ++ [.padd 23 23 7, c_ (.pjle 0 0 pc)]) :=
    hP.right rfl
  have hBd := hR.left
  have hT : At P (pc + 22) [.padd 23 23 7, c_ (.pjle 0 0 pc)] := hR.right rfl
  induction suf with
  | nil =>
    intro done hl g R Pt M I cur hS h23
    refine i_pjle_t (hA 0 (by simp)) ?_ (To.done ⟨_, _, _, _, rfl, hS⟩)
    have hB := hE.hB
    rw [hl, List.append_nil] at hB
    rw [hS.con.p1, h23, hB]
  | cons p suf ih =>
    intro done hl g R Pt M I cur hS h23
    have hlen : l.length = done.length + suf.length + 1 := by
      rw [hl, List.length_append, List.length_cons]; omega
    have hj : done.length < l.length := by omega
    have hp : l[done.length] = p := by
      simp only [hl]
      rw [List.getElem_append_right le_rfl]
      simp
    refine To.mono (k := (21 + (24 * suf.length + 1 + 1 + 1)) + 1)
      (i_pjle_f (hA 0 (by simp)) ?_ ?_) (by rw [List.length_cons]; omega)
    · have hB := hE.hB
      rw [hS.con.p1, h23, hB]; omega
    obtain ⟨ok1, ok2, ok3⟩ := hE.ok p (by rw [hl]; simp)
    obtain ⟨r1, r2⟩ := read_edge hE hS.out done.length hj
    rw [hp] at r1 r2
    refine (greedyBody_spec (cur := cur) (M := M) hBd g hS p.1 p.2 ok1 ok2 ok3
      (by rw [h23]; exact r1) (by rw [h23]; exact r2)).trans (fun st h => ?_) le_rfl
    obtain ⟨Pt1, I1, rfl, hS1, h23'⟩ := h
    refine i_padd (hT 0 (by simp)) ?_
    refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
    have h23'' : Function.update Pt1 23 (Pt1 23 + Pt1 7) 23
        = 4 + (G.n : ℤ) + 2 * ((done ++ [p]).length : ℕ) := by
      rw [Function.update_self, h23', h23, hS1.con.p7, List.length_append,
        List.length_singleton]
      push_cast; ring
    have hS2 : GSim G (gstepG G.Dh g p) R (Function.update Pt1 23 (Pt1 23 + Pt1 7)) I1 :=
      ⟨hS1.con.congr (fun _ _ => rfl) (fun r hr => Function.update_of_ne (by omega) _ _),
        hS1.deg, hS1.out.congr (Function.update_of_ne (by omega) _ _)
          (Function.update_of_ne (by omega) _ _) (fun _ _ => rfl)⟩
    exact ih (done ++ [p]) (by rw [hl]; simp) _ R _ M I1 cur hS2 h23''

/-! ### The whole program -/

lemma i_halt (h : P[pc]? = some Instr.halt) {Q : State → Prop} {k : ℕ}
    (H : Q ⟨⟨pc + 1, R, Pt, M⟩, I, cur, true⟩) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  To.step1 (s' := ⟨⟨pc + 1, R, Pt, M⟩, I, cur, true⟩) (by simp [step, h]) (To.done H)

lemma prologue_length : prologue.length = 24 := rfl
lemma etaLoop_length (pc : ℕ) : (etaLoop pc).length = 20 := rfl
lemma edgeLoop_length (pc : ℕ) : (edgeLoop pc).length = 216 := by
  unfold edgeLoop
  simp only [List.length_append, edgeBody_length, List.length_cons, List.length_nil]
lemma finLoop_length (pc : ℕ) : (finLoop pc).length = 52 := by
  unfold finLoop finBody
  simp only [List.length_append, skipB_length, List.length_cons, List.length_nil]
lemma greedyLoop_length (pc : ℕ) : (greedyLoop pc).length = 24 := rfl

/-! ### The initial state -/

lemma flat_get (l : List (ℕ × ℕ)) : ∀ j (h : j < l.length),
    (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).getD (2 * j) 0 = (l[j]).1 ∧
    (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).getD (2 * j + 1) 0 = (l[j]).2 := by
  induction l with
  | nil => intro j h; simp at h
  | cons p l ih =>
    intro j h
    cases j with
    | zero => simp
    | succ j =>
      have := ih j (by simpa using h)
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      simpa [List.flatMap_cons] using this

lemma flat_length (l : List (ℕ × ℕ)) :
    (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [List.flatMap_cons, ih]; ring

noncomputable def mkPar (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ) (l : List (ℕ × ℕ)) : Par :=
  { n := n, D := D, Dh := Dh, ε := ε, τ := ((D : ℝ) + Dh) / 2,
    B := 4 + n + 2 * l.length, hB := by omega, I0 := I0f (cells D Dh n vs l) }

lemma cells_tail (D Dh n : ℕ) (vs : List ℕ) (l : List (ℕ × ℕ)) (hvs : vs.length = n) (k : ℕ) :
    (cells D Dh n vs l).getD (4 + n + k) 0
      = (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).getD k 0 := by
  unfold cells
  rw [← List.append_assoc, ← List.append_assoc, List.getD_append_right]
  · congr 1; simp [hvs]; omega
  · simp [hvs]; omega

lemma mkEdges (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ) (l : List (ℕ × ℕ)) (hvs : vs.length = n)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) : Edges (mkPar D Dh n ε vs l) l := by
  refine ⟨rfl, fun j hj => ?_, hl⟩
  show I0f _ (4 + (n : ℤ) + 2 * j) = _ ∧ I0f _ (4 + (n : ℤ) + 2 * j + 1) = _
  unfold I0f
  rw [if_pos (by omega), if_pos (by omega),
    show (4 + (n : ℤ) + 2 * j).toNat = 4 + n + 2 * j by omega,
    show (4 + (n : ℤ) + 2 * j + 1).toNat = 4 + n + (2 * j + 1) by omega,
    cells_tail D Dh n vs l hvs, cells_tail D Dh n vs l hvs]
  exact flat_get l j hj

lemma flatMap_edgeOps_length (l : List (ℕ × ℕ)) :
    (l.flatMap edgeOps).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [List.flatMap_cons, ih, edgeOps]; ring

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
/-! Lemma B.1 on an arbitrary encoding: normalise and sort the edge list, then run the program for
the sorted input. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgG
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### The main program at an offset -/

lemma main_parts (K : ℕ) (hP : At P K (mainB K)) :
    At P K prologue ∧ At P (K + 24) (etaLoop (K + 24)) ∧ At P (K + 44) [.padd 23 8 4] ∧
    At P (K + 45) (edgeLoop (K + 45)) ∧ At P (K + 261) [c_ (.pset 22 1)] ∧
    At P (K + 262) (finLoop (K + 262)) ∧
    At P (K + 314) [c_ (.pjle 14 0 (K + 343)), c_ (.pset 27 0), .istore 1 27, .padd 26 1 6,
      .padd 23 8 4] ∧ At P (K + 319) (greedyLoop (K + 319)) ∧ At P (K + 343) [.halt] := by
  unfold mainB at hP
  have a1 := At.left hP
  have b1 := At.right (pc' := K + 24) hP (by rw [prologue_length])
  have a2 := At.left b1
  have b2 := At.right (pc' := K + 44) b1 (by have := etaLoop_length (K + 24); omega)
  have a3 := At.left b2
  have b3 := At.right (pc' := K + 45) b2 (by rw [List.length_singleton])
  have a4 := At.left b3
  have b4 := At.right (pc' := K + 261) b3 (by have := edgeLoop_length (K + 45); omega)
  have a5 := At.left b4
  have b5 := At.right (pc' := K + 262) b4 (by rw [List.length_singleton])
  have a6 := At.left b5
  have b6 := At.right (pc' := K + 314) b5 (by have := finLoop_length (K + 262); omega)
  have a7 := At.left b6
  have b7 := At.right (pc' := K + 319) b6 (by simp only [List.length_cons, List.length_nil])
  have a8 := At.left b7
  have b8 := At.right (pc' := K + 343) b7 (by have := greedyLoop_length (K + 319); omega)
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, b8⟩

noncomputable def mkPar' (D Dh n m : ℕ) (ε : ℝ) (I : ℤ → ℤ) : Par :=
  { n := n, D := D, Dh := Dh, ε := ε, τ := ((D : ℝ) + Dh) / 2,
    B := 4 + n + 2 * m, hB := by omega, I0 := I }

lemma mkEdges' (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ) (l : List (ℕ × ℕ)) (I : ℤ → ℤ)
    (hI : Agree D Dh n vs l I) (hvs : vs.length = n)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) : Edges (mkPar' D Dh n l.length ε I) l := by
  have E := mkEdges D Dh n ε vs l hvs hl
  refine ⟨rfl, fun j hj => ?_, hl⟩
  have e := E.inp j hj
  have gn : (mkPar D Dh n ε vs l).n = n := rfl
  have gI : (mkPar D Dh n ε vs l).I0 = I0f (cells D Dh n vs l) := rfl
  rw [gn, gI] at e
  show I (4 + (n : ℤ) + 2 * j) = _ ∧ I (4 + (n : ℤ) + 2 * j + 1) = _
  rw [hI _ (by omega), hI _ (by omega)]
  exact e

lemma prologue_spec' {K : ℕ} (hP : At P K prologue) (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ)
    (l : List (ℕ × ℕ)) (hvs : vs.length = n) (I : ℤ → ℤ) (hI : Agree D Dh n vs l I) :
    To P t 24 (mk K (fun _ => 0) (fun _ => 0) (M0f ε) I 0)
      (fun st => ∃ R Pt, st = mk (K + 24) R Pt (M0f ε) I 0 ∧
        Sim (mkPar' D Dh n l.length ε I) AS.init R Pt (M0f ε) I ∧ Pt 22 = 1) := by
  have c0 : I 0 = D := by rw [hI 0 (by omega)]; simp [I0f, cells]
  have c1 : I 1 = Dh := by rw [hI 1 (by omega)]; simp [I0f, cells]
  have c2 : I 2 = n := by rw [hI 2 (by omega)]; simp [I0f, cells]
  have c3 : I 3 = l.length := by rw [hI 3 (by omega)]; simp [I0f, cells]
  have neg : ∀ z : ℤ, z < 0 → I z = 0 := by
    intro z hz
    rw [hI z (by omega)]; unfold I0f; rw [if_neg (by omega)]
  have m0 : M0f ε 0 = ε := by simp [M0f]
  refine i_pset (hP 0 (by simp [prologue])) ?_
  refine i_pset (hP 1 (by simp [prologue])) ?_
  refine i_pset (hP 2 (by simp [prologue])) ?_
  refine i_pset (hP 3 (by simp [prologue])) ?_
  refine i_iload (hP 4 (by simp [prologue])) ?_
  refine i_iload (hP 5 (by simp [prologue])) ?_
  refine i_iload (hP 6 (by simp [prologue])) ?_
  refine i_iload (hP 7 (by simp [prologue])) ?_
  refine i_load (hP 8 (by simp [prologue])) ?_
  refine i_const (hP 9 (by simp [prologue])) ?_
  refine i_const (hP 10 (by simp [prologue])) ?_
  refine i_padd (hP 11 (by simp [prologue])) ?_
  refine i_toReal (hP 12 (by simp [prologue])) ?_
  refine i_mul (hP 13 (by simp [prologue])) ?_
  refine i_const (hP 14 (by simp [prologue])) ?_
  refine i_div (hP 15 (by simp [prologue])) ?_
  refine i_const (hP 16 (by simp [prologue])) ?_
  refine i_div (hP 17 (by simp [prologue])) ?_
  refine i_padd (hP 18 (by simp [prologue])) ?_
  refine i_padd (hP 19 (by simp [prologue])) ?_
  refine i_padd (hP 20 (by simp [prologue])) ?_
  refine i_padd (hP 21 (by simp [prologue])) ?_
  refine i_padd (hP 22 (by simp [prologue])) ?_
  refine i_pset (hP 23 (by simp [prologue])) (To.done ?_)
  refine ⟨_, _, rfl, ?_, ?_⟩
  swap
  · simp [Function.update_apply]
  have hB : (4 : ℤ) + n + l.length + l.length = 4 + n + 2 * l.length := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;>
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, c0, c1, c2, c3, m0,
        mkPar']
    · push_cast; ring
    · exact hB
  · simp [Function.update_apply, AS.init]
  · simp [Function.update_apply, AS.init]
  · intro u hu _
    show M0f ε u = 0
    unfold M0f
    rw [if_pos (by omega), Int.toNat_natCast, List.getD_eq_default _ _ (by simpa using hu)]
  · intro u hu _
    show I _ = ((0 : ℕ) : ℤ)
    rw [neg _ (by omega)]; rfl
  · intro u hu _
    show I _ = (if false = true then 1 else 0)
    rw [neg _ (by omega)]; rfl
  · intro u hu _
    show I _ = ((0 : ℕ) : ℤ)
    rw [neg _ (by omega)]; rfl
  · intro u hu _
    exact neg _ (by omega)
  · have hI' : I (4 + n + 2 * l.length) = 0 := by
      rw [hI _ le_rfl]
      unfold I0f
      rw [if_pos (by omega),
        show (4 + (n : ℤ) + 2 * l.length).toNat = 4 + n + 2 * l.length by omega,
        cells_tail D Dh n vs l hvs, List.getD_eq_default _ _ (by rw [flat_length])]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, c0, c1, c2, c3,
        mkPar', AS.init, List.length_nil]
      push_cast; ring
    · simp [Function.update_apply, AS.init]
    · exact hI'
    · intro i hi; simp [AS.init] at hi
    · intro z _ _; rfl

end NodeStableProj.ReleaseProgG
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

lemma main_run' {K : ℕ} (hPm : At P K (mainB K)) (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ)
    (l : List (ℕ × ℕ)) (hvs : vs.length = n)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) (I : ℤ → ℤ) (hI : Agree D Dh n vs l I) :
    To P t (72 * n + 240 * l.length + 40) (mk K (fun _ => 0) (fun _ => 0) (M0f ε) I 0)
      (fun st => MPost' Dh n l I
        (trun D Dh (((D : ℝ) + Dh) / 2) ε t (aops n l) 0 AS.init) st) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := main_parts K hPm
  set G := mkPar' D Dh n l.length ε I with hG
  have hE : Edges G l := mkEdges' D Dh n ε vs l I hI hvs hl
  have gn : G.n = n := rfl
  have gD : G.D = D := rfl
  have gDh : G.Dh = Dh := rfl
  have gτ : G.τ = ((D : ℝ) + Dh) / 2 := rfl
  have gε : G.ε = ε := rfl
  set σ1 := trun D Dh (((D : ℝ) + Dh) / 2) ε t ((List.range' 1 n).map AOp.eta) 0 AS.init with h1
  set σ2 := trun D Dh (((D : ℝ) + Dh) / 2) ε t (l.flatMap edgeOps) n σ1 with h2
  set σ3 := trun D Dh (((D : ℝ) + Dh) / 2) ε t
    ((List.range' 1 n).map fun u => AOp.skip u n) (n + 4 * l.length) σ2 with h3
  have hall : trun D Dh (((D : ℝ) + Dh) / 2) ε t (aops n l) 0 AS.init = σ3 := by
    have hlen := flatMap_edgeOps_length l
    unfold aops
    rw [trun_append, trun_append, h3, h2, h1]
    simp only [List.length_map, List.length_range', hlen, Nat.zero_add]
  rw [hall]
  refine (prologue_spec' p1 D Dh n ε vs l hvs I hI).trans
    (k2 := 72 * n + 240 * l.length + 16) (fun st h => ?_) (by omega)
  obtain ⟨R, Pt, rfl, hS, h22⟩ := h
  refine (etaLoop_spec p2 n 1 le_rfl (by rw [gn]; omega) _ R Pt _ _ 0 hS h22).trans
    (k2 := 52 * n + 240 * l.length + 15) (fun st h => ?_) (by omega)
  obtain ⟨R1, Pt1, M1, I1, rfl, hS1⟩ := h
  rw [Nat.zero_add]
  rw [gD, gDh, gτ, gε, ← h1] at hS1
  refine To.mono (k := (52 * n + 240 * l.length + 14) + 1) ?_ le_rfl
  refine i_padd (p3 0 (by simp)) ?_
  have hS1' : Sim G σ1 R1 (Function.update Pt1 23 (Pt1 8 + Pt1 4)) M1 I1 :=
    hS1.ptr (fun r hr => Function.update_of_ne (by omega) _ _)
  have h23 : Function.update Pt1 23 (Pt1 8 + Pt1 4) 23
      = 4 + G.n + 2 * ([] : List (ℕ × ℕ)).length := by
    rw [Function.update_self, hS1.con.p8, hS1.con.p4]; simp [hG]
  refine (edgeLoop_spec hE p4 l [] rfl _ R1 _ M1 I1 n hS1' h23).trans
    (k2 := 52 * n + 24 * l.length + 13) (fun st h => ?_) (by omega)
  obtain ⟨R2, Pt2, M2, I2, rfl, hS2⟩ := h
  rw [gD, gDh, gτ, gε, ← h2] at hS2
  refine To.mono (k := (52 * n + 24 * l.length + 12) + 1) ?_ le_rfl
  refine i_pset (p5 0 (by simp)) ?_
  have hS2' : Sim G σ2 R2 (Function.update Pt2 22 1) M2 I2 :=
    hS2.ptr (fun r hr => Function.update_of_ne (by omega) _ _)
  refine (finLoop_spec p6 n 1 le_rfl (by rw [gn]; omega) _ R2 _ M2 I2 (n + 4 * l.length) hS2'
    (by simp)).trans (k2 := 24 * l.length + 11) (fun st h => ?_) (by omega)
  obtain ⟨R3, Pt3, M3, I3, rfl, hS3⟩ := h
  rw [gD, gDh, gτ, gε, gn, ← h3] at hS3
  have fin : ∀ (R : ℕ → ℝ) (Pt : ℕ → ℤ) (M : ℤ → ℝ) (I : ℤ → ℤ) (cur : ℕ)
      (H : List (ℕ × ℕ)), Consts G R Pt → OutOK G H Pt I → toE H = outE Dh l σ3 →
      (H = σ3.H ∨ H = (greedy Dh l).2) →
      To P t 1 (mk (K + 343) R Pt M I cur) (fun st => MPost' Dh n l G.I0 σ3 st) := by
    intro R Pt M I cur H hc ho he hor
    exact i_halt (p9 0 (by simp)) ⟨rfl, hc.p1, ho.inp, H, ho.len, ho.out, he, hor⟩
  by_cases hbad : σ3.bad = true
  swap
  · have hb : σ3.bad = false := by simpa using hbad
    refine To.mono (k := 1 + 1) ?_ (by omega)
    refine i_pjle_t (p7 0 (by simp)) ?_ ?_
    · rw [hS3.p14, hS3.con.p0, hb]; simp
    exact fin _ _ _ _ _ σ3.H hS3.con hS3.out (by unfold outE; rw [if_neg hbad]) (Or.inl rfl)
  refine To.mono (k := (24 * l.length + 1 + 1) + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine i_pjle_f (p7 0 (by simp)) ?_ ?_
  · rw [hS3.p14, hS3.con.p0, if_pos hbad]; omega
  refine i_pset (p7 1 (by simp)) ?_
  refine i_istore (p7 2 (by simp)) ?_
  refine i_padd (p7 3 (by simp)) ?_
  refine i_padd (p7 4 (by simp)) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hS3.con.p1,
    hS3.con.p4, hS3.con.p6, hS3.con.p8]
  generalize hPt4 : Function.update (Function.update (Function.update Pt3 27 0) 26 (G.B + 1))
    23 (4 + (G.n : ℤ)) = Pt4
  have f4 : ∀ q, q ≠ 27 → q ≠ 26 → q ≠ 23 → Pt4 q = Pt3 q := by
    intro q a b c
    rw [← hPt4, Function.update_of_ne c, Function.update_of_ne b, Function.update_of_ne a]
  have hg : GSim G (fun _ => 0, []) R3 Pt4 (Function.update I3 G.B 0) := by
    refine ⟨hS3.con.congr (fun _ _ => rfl) (fun r hr => f4 r (by omega) (by omega) (by omega)),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu hun
      have := G.hB
      rw [Function.update_of_ne (by omega)]
      exact hS3.md u hu hun
    · rw [← hPt4]; simp [Function.update_apply]
    · rw [← hPt4]; simp [Function.update_apply]
    · simp
    · intro i hi; simp at hi
    · intro z hz hzB
      rw [Function.update_of_ne (by omega)]
      exact hS3.out.inp z hz hzB
  refine (greedyLoop_spec hE p8 l [] rfl _ R3 Pt4 M3 _ _ hg
    (by rw [← hPt4]; simp)).trans (k2 := 1) (fun st h => ?_) le_rfl
  obtain ⟨R5, Pt5, M5, I5, rfl, hS5⟩ := h
  refine fin _ _ _ _ _ _ hS5.con hS5.out ?_ (Or.inr rfl)
  unfold outE greedy
  rw [if_pos hbad]
  rfl


end NodeStableProj.ReleaseProgE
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

theorem solution : type_of% @NodeStableProj.ReleaseProgE.main_run' := @NodeStableProj.ReleaseProgE.main_run'
