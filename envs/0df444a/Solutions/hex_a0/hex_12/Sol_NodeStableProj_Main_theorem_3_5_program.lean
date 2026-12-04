-- Prove2me | solution 1 for NodeStableProj.Main.theorem_3_5_program
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:56:34.424967+00:00
-- url     : https://prove2.me/submissions/06e26a6a-9ed0-4252-afc1-acea012a4a41

import Mathlib
import Theorems.hex_af.hex_e8.Thm_NodeStableProj_Main_lemma_B_1
import Theorems.hex_e6.hex_36.Thm_NodeStableProj_Main_prog_law_eq
import Theorems.hex_90.hex_9f.Thm_NodeStableProj_Main_prog_release_run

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

section
variable {d a b q i : ℕ} {tg : ℕ}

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
open MeasureTheory

/-! Lazy evaluation of a sequence of operations each reading a fresh coordinate of a product
space. -/

namespace NodeStableProj.Dev.B1law

variable {ι κ X β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace X] [MeasurableSpace β]

variable (μ : κ → Measure X) [∀ j, IsProbabilityMeasure (μ j)]

structure Op (ι κ X β : Type*) where
  i : ι × κ
  F : (ι → κ → X) → β → X → β

def run (ops : List (Op ι κ X β)) (b : β) (ω : ι → κ → X) : β :=
  ops.foldl (fun b o => o.F ω b (ω o.i.1 o.i.2)) b

def OpMeas (o : Op ι κ X β) : Prop :=
  Measurable (fun p : ((ι → κ → X) × β) × X => o.F p.1.1 p.1.2 p.2)

lemma run_meas (ops : List (Op ι κ X β)) (hm : ∀ o ∈ ops, OpMeas o) (A : (ι → κ → X) → β)
    (hA : Measurable A) : Measurable (fun ω => run ops (A ω) ω) := by
  induction ops generalizing A with
  | nil => exact hA
  | cons o os ih =>
    have ho := hm o List.mem_cons_self
    exact ih (fun o' ho' => hm o' (List.mem_cons_of_mem _ ho'))
      (fun ω => o.F ω (A ω) (ω o.i.1 o.i.2))
      (ho.comp ((measurable_id.prodMk hA).prodMk
        ((measurable_pi_apply _).comp (measurable_pi_apply _))))

end NodeStableProj.Dev.B1law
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

lemma measurable_lapInv (b : ℝ) : Measurable (fun u : unitInterval => lapInv b u) := by
  unfold lapInv
  refine Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const) ?_ ?_
  · exact (Real.measurable_log.comp (measurable_subtype_coe.const_mul 2)).const_mul b
  · exact ((Real.measurable_log.comp
      ((measurable_subtype_coe.const_sub 1).const_mul 2)).const_mul b).neg

/-! ### Measurability -/

instance : MeasurableSpace (List (ℕ × ℕ)) := ⊤
instance : DiscreteMeasurableSpace (List (ℕ × ℕ)) := ⟨fun _ => trivial⟩

def AS.tup (σ : AS) := (σ.e, σ.c, σ.f, σ.s, σ.H, σ.a, σ.bad)

instance : MeasurableSpace AS := MeasurableSpace.comap AS.tup inferInstance

lemma meas_tup : Measurable AS.tup := comap_measurable _

variable {α : Type*} [MeasurableSpace α]

lemma m_e : Measurable (fun σ : AS => σ.e) := measurable_fst.comp meas_tup
lemma m_c : Measurable (fun σ : AS => σ.c) := measurable_fst.comp (measurable_snd.comp meas_tup)
lemma m_f : Measurable (fun σ : AS => σ.f) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp meas_tup))
lemma m_s : Measurable (fun σ : AS => σ.s) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp meas_tup)))
lemma m_H : Measurable (fun σ : AS => σ.H) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp meas_tup))))
lemma m_a : Measurable (fun σ : AS => σ.a) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp meas_tup)))))
lemma m_bad : Measurable (fun σ : AS => σ.bad) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp meas_tup)))))

lemma m_mk {e : α → ℕ → ℝ} {c : α → ℕ → ℕ} {f : α → ℕ → Bool} {s : α → ℕ → ℕ}
    {H : α → List (ℕ × ℕ)} {a b : α → Bool} (he : Measurable e) (hc : Measurable c)
    (hf : Measurable f) (hs : Measurable s) (hH : Measurable H) (ha : Measurable a)
    (hb : Measurable b) :
    Measurable (fun x => AS.mk (e x) (c x) (f x) (s x) (H x) (a x) (b x)) :=
  measurable_comap_iff.2 (he.prodMk (hc.prodMk (hf.prodMk (hs.prodMk (hH.prodMk
    (ha.prodMk hb))))))

lemma m_update {γ : Type*} [MeasurableSpace γ] {g : α → ℕ → γ} {x : α → γ} (u : ℕ)
    (hg : Measurable g) (hx : Measurable x) :
    Measurable (fun a => Function.update (g a) u (x a)) := by
  refine measurable_pi_iff.2 fun w => ?_
  by_cases h : w = u
  · subst h; simpa using hx
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply w).comp hg

/-- Any function of two countable discrete quantities is measurable. -/
lemma m_two {β γ δ : Type*} [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [Countable β] [Countable γ] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (op : β → γ → δ) {a : α → β} {b : α → γ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => op (a x) (b x)) :=
  (measurable_of_countable (fun p : β × γ => op p.1 p.2)).comp (ha.prodMk hb)

lemma m_br (D Dh u : ℕ) {a : α → ℕ} {b : α → Bool} {g : α → AS} (ha : Measurable a)
    (hb : Measurable b) (hg : Measurable g) :
    Measurable (fun x => br D Dh u (a x) (b x) (g x)) := by
  have hc : Measurable (fun x => (g x).c u + a x) :=
    m_two (· + ·) ((measurable_pi_apply u).comp (m_c.comp hg)) ha
  have hf : Measurable (fun x => (g x).f u) := (measurable_pi_apply u).comp (m_f.comp hg)
  unfold br
  refine Measurable.ite (hf (measurableSet_singleton true)) hg ?_
  refine m_mk (m_e.comp hg) (m_update u (m_c.comp hg) hc) (m_update u (m_f.comp hg) hb)
    (m_s.comp hg) (m_H.comp hg) (m_a.comp hg) ?_
  exact m_two or (m_two or (m_bad.comp hg)
    (m_two (fun (b : Bool) (c : ℕ) => b && decide (c < D)) hb hc))
    (m_two (fun (b : Bool) (c : ℕ) => !b && decide (Dh ≤ c)) hb hc)

lemma m_setS (u : ℕ) {r : α → ℕ} {g : α → AS} (hr : Measurable r) (hg : Measurable g) :
    Measurable (fun x => ({ g x with s := Function.update (g x).s u (r x) } : AS)) :=
  m_mk (m_e.comp hg) (m_c.comp hg) (m_f.comp hg) (m_update u (m_s.comp hg) hr) (m_H.comp hg)
    (m_a.comp hg) (m_bad.comp hg)

lemma m_setEta (u : ℕ) {y : α → ℝ} {g : α → AS} (hy : Measurable y) (hg : Measurable g) :
    Measurable (fun x => setEta u (y x) (g x)) :=
  m_mk (m_update u (m_e.comp hg) hy) (m_c.comp hg) (m_f.comp hg)
    (m_update u (m_s.comp hg) measurable_const) (m_H.comp hg) (m_a.comp hg) (m_bad.comp hg)

lemma m_pre (u v : ℕ) {g : α → AS} (hg : Measurable g) :
    Measurable (fun x => pre u v (g x)) := by
  have h : Measurable (fun x => !(g x).f u && !(g x).f v) :=
    m_two (fun a b => !a && !b) ((measurable_pi_apply u).comp (m_f.comp hg))
      ((measurable_pi_apply v).comp (m_f.comp hg))
  refine m_mk (m_e.comp hg) (m_c.comp hg) (m_f.comp hg) (m_s.comp hg) ?_ h (m_bad.comp hg)
  exact m_two (fun (b : Bool) (H : List (ℕ × ℕ)) => if b then H ++ [(u, v)] else H) h
    (m_H.comp hg)

lemma m_aval {g : α → AS} (hg : Measurable g) : Measurable (fun x => aval (g x)) :=
  (measurable_of_countable (fun b : Bool => if b then 1 else 0)).comp (m_a.comp hg)

lemma m_p0 (τ ε : ℝ) {η : α → ℝ} {c : α → ℕ} (hη : Measurable η) (hc : Measurable c) :
    Measurable (fun x => p0val τ ε (η x) (c x)) := by
  have hc' : Measurable (fun x => ((c x : ℕ) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hc
  have ht : Measurable (fun x => τ + η x - (c x : ℝ)) := (hη.const_add τ).sub hc'
  unfold p0val
  refine Measurable.ite (measurableSet_le measurable_const ht) ?_ ?_
  · exact (Real.measurable_exp.comp (ht.mul_const _).neg).div_const _
  · exact ((Real.measurable_exp.comp (ht.mul_const _)).div_const _).const_sub _

/-! ### The noise-driven version of the abstract algorithm -/

variable (D Dh : ℕ) (τ ε : ℝ)

lemma m_tstep (o : AOp) :
    Measurable (fun p : AS × unitInterval => tstep D Dh τ ε o p.2 p.1) := by
  have hx : Measurable (fun p : AS × unitInterval => (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have hg : Measurable (fun p : AS × unitInterval => p.1) := measurable_fst
  have key : ∀ (u : ℕ) (a L s' : AS × unitInterval → ℕ) (g : AS × unitInterval → AS),
      Measurable a → Measurable L → Measurable s' → Measurable g →
      Measurable (fun p => gstep D Dh τ ε u (a p) (L p) (s' p) (p.2 : ℝ) (g p)) := by
    intro u a L s' g ha hL hs hg
    have hc : Measurable (fun p => (g p).c u + a p) :=
      m_two (· + ·) ((measurable_pi_apply u).comp (m_c.comp hg)) ha
    have hp := m_p0 τ ε ((measurable_pi_apply u).comp (m_e.comp hg)) hc
    have hq : Measurable (fun p => qval (p0val τ ε ((g p).e u) ((g p).c u + a p)) (L p)) := by
      unfold qval
      have hL' : Measurable (fun p => ((L p : ℕ) : ℝ)) :=
        (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hL
      exact (Real.measurable_exp.comp (hL'.mul (Real.measurable_log.comp
        (hp.const_sub 1)))).const_sub 1
    unfold gstep
    refine m_br D Dh u ha ?_ (m_setS u hs hg)
    refine measurable_to_bool ?_
    have : (fun p => decide ((p.2 : ℝ) ≤ qval (p0val τ ε ((g p).e u) ((g p).c u + a p)) (L p)))
        ⁻¹' {true}
        = {p | (p.2 : ℝ) ≤ qval (p0val τ ε ((g p).e u) ((g p).c u + a p)) (L p)} := by
      ext; simp
    rw [this]; exact measurableSet_le hx hq
  have hs : ∀ u, Measurable (fun p : AS × unitInterval => p.1.s u) :=
    fun u => (measurable_pi_apply u).comp (m_s.comp hg)
  cases o with
  | eta u => exact m_setEta u ((measurable_lapInv _).comp measurable_snd) hg
  | skip u r =>
    exact key u _ _ _ _ measurable_const
      ((measurable_of_countable (fun n : ℕ => r - n)).comp (hs u)) measurable_const hg
  | procA u v =>
    exact key u _ _ _ _ (m_aval (m_pre u v hg)) measurable_const
      ((measurable_of_countable (fun n : ℕ => n + 1)).comp (hs u)) (m_pre u v hg)
  | procB v =>
    exact key v _ _ _ _ (m_aval hg) measurable_const
      ((measurable_of_countable (fun n : ℕ => n + 1)).comp (hs v)) hg

/-! ### Lazy sampling on both sides -/

open NodeStableProj.Dev.B1law in
noncomputable def tops (N : ℕ) : (os : List AOp) → (j : ℕ) → j + os.length = N →
    List (Op Unit (Fin N) unitInterval AS)
  | [], _, _ => []
  | o :: os, j, h =>
      ⟨((), ⟨j, by rw [List.length_cons] at h; omega⟩),
        fun _ σ x => tstep D Dh τ ε o x σ⟩ ::
        tops N os (j + 1) (by rw [List.length_cons] at h; omega)

open NodeStableProj.Dev.B1law

lemma tops_run (N : ℕ) (t : ℕ → unitInterval) (os : List AOp) :
    ∀ j h σ, run (tops D Dh τ ε N os j h) σ (fun _ i => t i) = trun D Dh τ ε t os j σ := by
  induction os with
  | nil => intros; rfl
  | cons o os ih => intro j h σ; exact ih _ _ _

lemma tops_mem (N : ℕ) (os : List AOp) :
    ∀ j h, ∀ z ∈ tops D Dh τ ε N os j h, j ≤ (z.i.2 : ℕ) ∧ ∃ o, z.F = fun _ σ
      (x : unitInterval) => tstep D Dh τ ε o x σ := by
  induction os with
  | nil => intro j h z hz; simp [tops] at hz
  | cons o os ih =>
    intro j h z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨le_rfl, o, rfl⟩
    · obtain ⟨a, b⟩ := ih _ _ z hz
      exact ⟨by omega, b⟩

lemma tape_map (N : ℕ) :
    MeasurePreserving (fun (t : ℕ → unitInterval) (_ : Unit) (i : Fin N) => t i) tapeLaw
      (Measure.pi fun _ : Unit => Measure.pi fun _ : Fin N => (volume : Measure unitInterval)) := by
  have h1 : MeasurePreserving (fun (t : ℕ → unitInterval) (i : Fin N) => t i) tapeLaw
      (Measure.pi fun _ : Fin N => (volume : Measure unitInterval)) := by
    have hm : Measurable (fun (t : ℕ → unitInterval) (i : Fin N) => t i) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    let s' : ℕ → Set unitInterval := fun n => if h : n < N then s ⟨n, h⟩ else univ
    have e : (fun (t : ℕ → unitInterval) (i : Fin N) => t i) ⁻¹' Set.univ.pi s
        = Set.pi (Finset.range N : Set ℕ) s' := by
      ext t
      simp only [Set.mem_preimage, Set.mem_pi, mem_univ, true_implies, Finset.coe_range,
        mem_Iio, s']
      constructor
      · intro h n hn; rw [dif_pos hn]; exact h ⟨n, hn⟩
      · intro h i; have := h i i.2; rwa [dif_pos i.2] at this
    rw [e]
    unfold tapeLaw
    rw [Measure.infinitePi_pi]
    · rw [Finset.prod_range]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [s']
    · intro n hn
      simp only [s', dif_pos (Finset.mem_range.1 hn)]
      exact hs _
  exact (MeasurePreserving.symm _ (measurePreserving_funUnique
    (Measure.pi fun _ : Fin N => (volume : Measure unitInterval)) Unit)).comp h1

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
open NodeStableProj.Main PrivLearn.Generic NodeStableProj.Dev.B1law

/-! ### The greedy fallback rule -/

lemma toE_append (l : List (ℕ × ℕ)) (u v : ℕ) :
    toE (l ++ [(u, v)]) = insert s(u, v) (toE l) := by
  unfold toE
  rw [List.map_append, List.toFinset_append, List.map_singleton, List.toFinset_cons,
    List.toFinset_nil, Finset.union_comm]
  rfl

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

lemma card_filter_insert (H : Finset (Sym2 ℕ)) (e : Sym2 ℕ) (u : ℕ) (he : e ∉ H) :
    ((insert e H).filter (fun x => u ∈ x)).card =
      (H.filter (fun x => u ∈ x)).card + (if u ∈ e then 1 else 0) := by
  rw [Finset.filter_insert]
  by_cases hu : u ∈ e
  · rw [if_pos hu, if_pos hu, Finset.card_insert_of_notMem (by simp [he])]
  · rw [if_neg hu, if_neg hu]; simp

structure GI (Dh : ℕ) (done : List (ℕ × ℕ)) (g : (ℕ → ℕ) × List (ℕ × ℕ)) : Prop where
  sub : ∀ p ∈ g.2, p ∈ done
  deg : ∀ w, g.1 w = ((toE g.2).filter (fun e => w ∈ e)).card
  le : ∀ w, g.1 w ≤ Dh
  full : ∀ p ∈ done, p ∉ g.2 → Dh ≤ g.1 p.1 ∨ Dh ≤ g.1 p.2

lemma GI_step (Dh : ℕ) (done : List (ℕ × ℕ)) (g : (ℕ → ℕ) × List (ℕ × ℕ)) (p : ℕ × ℕ)
    (h : GI Dh done g) (hp : p ∉ done) (hlt : p.1 < p.2) (hdone : ∀ q ∈ done, q.1 < q.2) :
    GI Dh (done ++ [p]) (gstepG Dh g p) := by
  unfold gstepG
  by_cases hc : g.1 p.1 < Dh ∧ g.1 p.2 < Dh
  swap
  · rw [if_neg hc]
    refine ⟨fun q hq => List.mem_append_left _ (h.sub q hq), h.deg, h.le, fun q hq hn => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact h.full q hq hn
    · rw [List.mem_singleton] at hq
      subst hq; omega
  rw [if_pos hc]
  have hne : p.1 ≠ p.2 := hlt.ne
  have hfresh : s(p.1, p.2) ∉ toE g.2 := by
    intro hm
    simp only [toE, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨q, hq, e⟩ := hm
    have hqd := h.sub q hq
    rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
    · exact hp (by rwa [show p = q from Prod.ext a.symm b.symm])
    · have := hdone q hqd; omega
  have hmono : ∀ w, g.1 w ≤ Function.update (Function.update g.1 p.1 (g.1 p.1 + 1)) p.2
      (g.1 p.2 + 1) w := by
    intro w
    by_cases h2 : w = p.2
    · subst h2; rw [Function.update_self]; omega
    rw [Function.update_of_ne h2]
    by_cases h1 : w = p.1
    · subst h1; rw [Function.update_self]; omega
    rw [Function.update_of_ne h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ (h.sub q hq)
    · exact List.mem_append_right _ hq
  · intro w
    show Function.update (Function.update g.1 p.1 (g.1 p.1 + 1)) p.2 (g.1 p.2 + 1) w = _
    rw [show toE (g.2 ++ [p]) = insert s(p.1, p.2) (toE g.2) from toE_append _ _ _,
      card_filter_insert _ _ _ hfresh, ← h.deg w]
    by_cases h2 : w = p.2
    · subst h2; rw [Function.update_self, if_pos (Sym2.mem_mk_right _ _)]
    rw [Function.update_of_ne h2]
    by_cases h1 : w = p.1
    · subst h1; rw [Function.update_self, if_pos (Sym2.mem_mk_left _ _)]
    rw [Function.update_of_ne h1, if_neg (by rw [Sym2.mem_iff]; tauto), add_zero]
  · intro w
    show Function.update (Function.update g.1 p.1 (g.1 p.1 + 1)) p.2 (g.1 p.2 + 1) w ≤ Dh
    by_cases h2 : w = p.2
    · subst h2; rw [Function.update_self]; omega
    rw [Function.update_of_ne h2]
    by_cases h1 : w = p.1
    · subst h1; rw [Function.update_self]; omega
    rw [Function.update_of_ne h1]; exact h.le w
  · intro q hq hn
    simp only [List.mem_append, List.mem_singleton, not_or] at hq hn
    rcases hq with hq | hq
    · rcases h.full q hq hn.1 with a | a
      · exact Or.inl (a.trans (hmono _))
      · exact Or.inr (a.trans (hmono _))
    · exact absurd hq hn.2

lemma GI_fold (Dh : ℕ) (suf : List (ℕ × ℕ)) :
    ∀ done g, GI Dh done g → (done ++ suf).Nodup → (∀ q ∈ done ++ suf, q.1 < q.2) →
      GI Dh (done ++ suf) (suf.foldl (gstepG Dh) g) := by
  induction suf with
  | nil => intro done g h _ _; simpa using h
  | cons p suf ih =>
    intro done g h nd hlt
    have e : done ++ p :: suf = (done ++ [p]) ++ suf := by simp
    rw [e] at nd hlt ⊢
    refine ih _ _ (GI_step Dh done g p h ?_ (hlt p (by simp)) (fun q hq => hlt q (by simp [hq])))
      nd hlt
    intro hp
    have := (List.nodup_append.1 (List.nodup_append.1 nd).1).2.2 p hp p (by simp)
    exact this rfl

lemma greedy_GI (Dh : ℕ) (G : Graph) : GI Dh (lexEdges G) (greedy Dh (lexEdges G)) := by
  have h0 : GI Dh [] ((fun _ => 0), []) :=
    ⟨by simp, by simp [toE], by simp, by simp⟩
  have := GI_fold Dh (lexEdges G) [] _ h0 (by simpa using lexEdges_nodup G)
    (fun q hq => ((mem_lexEdges G q).1 (by simpa using hq)).1.2.2)
  simpa [greedy] using this

lemma toE_sub (G : Graph) (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, p ∈ lexEdges G) :
    ∀ e ∈ toE l, e ∈ G.E := by
  intro e he
  simp only [toE, List.mem_toFinset, List.mem_map] at he
  obtain ⟨q, hq, rfl⟩ := he
  exact ((mem_lexEdges G q).1 (h q hq)).2

lemma we_E (G : Graph) (F : Finset (Sym2 ℕ)) (h : ∀ e ∈ F, e ∈ G.E) : (G.withEdges F).E = F :=
  Finset.filter_true_of_mem h

lemma Fg_rule (Dh : ℕ) : IsFallbackRule Dh (Fg Dh) := by
  intro G
  have hI := greedy_GI Dh G
  have hE : (Fg Dh G).E = toE (greedy Dh (lexEdges G)).2 := we_E _ _ (toE_sub G _ hI.sub)
  have hdeg : ∀ w, (Fg Dh G).deg w = (greedy Dh (lexEdges G)).1 w := by
    intro w; unfold Graph.deg; rw [hE, hI.deg w]
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · rw [hE]; exact fun e he => toE_sub G _ hI.sub e he
  · intro u _
    rw [hdeg]; exact_mod_cast hI.le u
  · intro e he hne
    rw [hE] at hne
    have key : ∀ a b : ℕ, a < b → s(a, b) = e → ∃ x ∈ e, (Dh : ℝ) < ((Fg Dh G).deg x : ℝ) + 1 := by
      intro a b hab hab'
      have hq : (a, b) ∈ lexEdges G := by
        rw [mem_lexEdges]
        refine ⟨⟨?_, ?_, hab⟩, by rw [hab']; exact he⟩
        · exact G.edge_subset e he a (by rw [← hab']; exact Sym2.mem_mk_left _ _)
        · exact G.edge_subset e he b (by rw [← hab']; exact Sym2.mem_mk_right _ _)
      have hn : (a, b) ∉ (greedy Dh (lexEdges G)).2 := by
        intro h
        apply hne
        simp only [toE, List.mem_toFinset, List.mem_map]
        exact ⟨(a, b), h, hab'⟩
      rcases hI.full _ hq hn with h | h
      · refine ⟨a, by rw [← hab']; exact Sym2.mem_mk_left _ _, ?_⟩
        rw [hdeg]
        have : (Dh : ℝ) ≤ ((greedy Dh (lexEdges G)).1 a : ℝ) := by exact_mod_cast h
        linarith
      · refine ⟨b, by rw [← hab']; exact Sym2.mem_mk_right _ _, ?_⟩
        rw [hdeg]
        have : (Dh : ℝ) ≤ ((greedy Dh (lexEdges G)).1 b : ℝ) := by exact_mod_cast h
        linarith
    have hl := G.loopless e he
    induction e with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hl
      rcases lt_or_gt_of_ne hl with h | h
      · exact key a b h rfl
      · exact key b a h Sym2.eq_swap

/-! ### Algorithm 5 against the noise-driven abstract algorithm -/

section corr
variable (D Dh : ℕ) (εt : ℝ) (V : Finset ℕ) (ν : ℕ → ℕ → ℝ × ℝ)

lemma br_H (u a : ℕ) (b : Bool) (σ : AS) : (br D Dh u a b σ).H = σ.H := by
  unfold br; split <;> rfl

variable (hε : 0 < εt)
include hε

end corr

/-! ### The two laws -/

lemma meas_outO (Dh : ℕ) (l : List (ℕ × ℕ)) : Measurable (outO Dh l) := by
  have : Measurable (fun p : List (ℕ × ℕ) × Bool =>
      (show EdgeOutput from some (if p.2 then toE (greedy Dh l).2 else toE p.1))) :=
    measurable_of_countable _
  exact this.comp (m_H.prodMk m_bad)

theorem law_eq : type_of% @NodeStableProj.Main.prog_law_eq := @NodeStableProj.Main.prog_law_eq

/-! ### The theorem -/

def okI : Instr → Prop
  | .core (.const _ value) => ∃ q : ℚ, value = (q : ℝ)
  | .core .accept => False
  | .core .reject => False
  | _ => True

def Ok (l : List Instr) : Prop := ∀ op ∈ l, okI op

lemma Ok_nil : Ok [] := fun _ h => absurd h List.not_mem_nil
lemma Ok_cons {a : Instr} {l : List Instr} (h : okI a) (h' : Ok l) : Ok (a :: l) :=
  List.forall_mem_cons.2 ⟨h, h'⟩
lemma Ok_append {a b : List Instr} (h : Ok a) (h' : Ok b) : Ok (a ++ b) :=
  List.forall_mem_append.2 ⟨h, h'⟩

lemma Ok_gblock (pc : ℕ) : Ok (gblock pc) := by
  unfold gblock
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_skipB (pc : ℕ) : Ok (skipB pc) := by
  unfold skipB
  refine Ok_append ?_ (Ok_gblock _)
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_procBk (pc : ℕ) : Ok (procBk pc) := by
  unfold procBk
  refine Ok_append ?_ (Ok_gblock _)
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_etaB (pc : ℕ) : Ok (etaB pc) := by
  unfold etaB
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_addBk (pc : ℕ) : Ok (addBk pc) := by
  unfold addBk
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_greedyBody (pc : ℕ) : Ok (greedyBody pc) := by
  unfold greedyBody
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_one {a : Instr} (h : okI a) : Ok [a] := Ok_cons h Ok_nil

lemma Ok_two {a b : Instr} (h : okI a) (h' : okI b) : Ok [a, b] := Ok_cons h (Ok_one h')

lemma Ok_prologue : Ok prologue := by
  unfold prologue
  refine Ok_cons trivial (Ok_cons trivial (Ok_cons trivial (Ok_cons trivial (Ok_cons trivial
    (Ok_cons trivial (Ok_cons trivial (Ok_cons trivial (Ok_cons trivial
    (Ok_cons ⟨1, by simp⟩ (Ok_cons ⟨1 / 2, by simp⟩ (Ok_cons trivial (Ok_cons trivial
    (Ok_cons trivial (Ok_cons ⟨4, by simp⟩ (Ok_cons trivial (Ok_cons ⟨2, by simp⟩ ?_))))))))))))))))
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma final_of (P : Program) (s0 : State) (tape : ℕ → unitInterval) (m : ℕ)
    (h : (NodeStableProj.Main.run P tape s0 m).halted = true) :
    finalState P s0 tape = some (NodeStableProj.Main.run P tape s0 m) := by
  classical
  have hex : ∃ t, (NodeStableProj.Main.run P tape s0 t).halted = true := ⟨m, h⟩
  unfold finalState
  rw [dif_pos hex]
  congr 1
  have hstut : ∀ a b, (NodeStableProj.Main.run P tape s0 a).halted = true →
      NodeStableProj.Main.run P tape s0 (b + a) = NodeStableProj.Main.run P tape s0 a := by
    intro a b ha
    unfold NodeStableProj.Main.run at ha ⊢
    rw [Function.iterate_add_apply]
    have fix : ∀ st : State, st.halted = true → step P tape st = st := by
      intro st hst; unfold step; rw [if_pos hst]
    exact Function.iterate_fixed (fix _ ha) b
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≤ m := Nat.find_le h
  have := hstut _ (m - Nat.find hex) h1
  rw [Nat.sub_add_cancel h2] at this
  exact this.symm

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

lemma admissible_progG : Admissible progG := by
  have key : Ok progG := by
    unfold progG
    refine Ok_append ?_ ?_
    · unfold preB head normB sortB mergeB cmpB takeB copyB resetB used
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)
    · unfold mainB
      refine Ok_append Ok_prologue (Ok_append ?_ (Ok_append (Ok_one trivial)
        (Ok_append ?_ (Ok_append (Ok_one trivial) (Ok_append ?_ (Ok_append ?_
        (Ok_append ?_ (Ok_one trivial))))))))
      · unfold etaLoop
        exact Ok_append (Ok_one trivial) (Ok_append (Ok_etaB _) (Ok_two trivial trivial))
      · unfold edgeLoop edgeBody
        refine Ok_append (Ok_one trivial) (Ok_append (Ok_append ?_ (Ok_append (Ok_skipB _)
          (Ok_append (Ok_two trivial trivial) (Ok_append (Ok_skipB _) (Ok_append (Ok_addBk _)
          (Ok_append (Ok_one trivial) (Ok_append (Ok_procBk _)
          (Ok_append (Ok_one trivial) (Ok_procBk _))))))))) (Ok_two trivial trivial))
        repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)
      · unfold finLoop finBody
        exact Ok_append (Ok_one trivial) (Ok_append (Ok_append (Ok_two trivial trivial)
          (Ok_skipB _)) (Ok_two trivial trivial))
      · repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)
      · unfold greedyLoop
        exact Ok_append (Ok_one trivial) (Ok_append (Ok_greedyBody _) (Ok_two trivial trivial))
  intro op hop
  have h := key op hop
  cases op with
  | core i =>
    cases i with
    | const d v => exact h
    | accept => exact h
    | reject => exact h
    | _ => trivial
  | _ => trivial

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

end NodeStableProj.ReleaseProgE
end

section
/-! The abstract random choices of the release program: inversion sampling of the truncated
discrete Laplace law and the Fisher–Yates shuffle. -/

namespace NodeStableProj.ReleaseProg5

/-! ### Inversion sampling -/

lemma sampK_spec (εs : ℝ) (B : ℕ) (U : ℝ) : sampP εs B U (sampK εs B U) := by
  classical
  exact Nat.find_spec (p := sampP εs B U) ⟨2 * B, Or.inr rfl⟩

lemma sampK_le (εs : ℝ) (B : ℕ) (U : ℝ) : sampK εs B U ≤ 2 * B := by
  classical
  exact Nat.find_le (h := ⟨2 * B, Or.inr rfl⟩) (Or.inr rfl)

lemma sampK_eq (εs : ℝ) (B : ℕ) (U : ℝ) (k : ℕ) (h : sampP εs B U k)
    (h' : ∀ j < k, ¬ sampP εs B U j) : sampK εs B U = k := by
  classical
  unfold sampK
  rw [Nat.find_eq_iff]
  exact ⟨h, h'⟩

/-! ### Fisher–Yates -/

lemma fyIdx_lt (m : ℕ) (u : ℝ) (hm : 0 < m) : fyIdx m u < m := by
  unfold fyIdx
  omega

lemma fyIdx_cast (m : ℕ) (u : ℝ) (hm : 0 < m) (hu : 0 ≤ u) :
    (fyIdx m u : ℤ) = min ⌊u * (m : ℝ)⌋ ((m : ℤ) - 1) := by
  unfold fyIdx
  have h : 0 ≤ ⌊u * (m : ℝ)⌋ := Int.floor_nonneg.2 (mul_nonneg hu (Nat.cast_nonneg _))
  omega

lemma fyArr_inj (c : ℕ → ℕ) (i : ℕ) : Function.Injective (fyArr c i) := by
  induction i with
  | zero => intro a b h; exact h
  | succ i ih =>
    intro a b h
    exact (Equiv.swap i (i + c i)).injective (ih h)

lemma fyArr_lt (N : ℕ) (c : ℕ → ℕ) (i : ℕ) (hc : ∀ j < i, j + c j < N) (x : ℕ)
    (hx : x < N) : fyArr c i x < N := by
  induction i generalizing x with
  | zero => exact hx
  | succ i ih =>
    have h := hc i (by omega)
    refine ih (fun j hj => hc j (by omega)) _ ?_
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- Later swaps do not move the entry at an earlier position. -/
lemma fyArr_stable (c : ℕ → ℕ) (i n : ℕ) (h : i + 1 ≤ n) : fyArr c n i = fyArr c (i + 1) i := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have e : Equiv.swap n (n + c n) i = i := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    show fyArr c n (Equiv.swap n (n + c n) i) = _
    rw [e, ih]

lemma fyArr_final (c : ℕ → ℕ) (i n : ℕ) (h : i < n) : fyArr c n i = fyArr c i (i + c i) := by
  rw [fyArr_stable c i n h]
  show fyArr c i (Equiv.swap i (i + c i) i) = _
  rw [Equiv.swap_apply_left]

lemma fyArr_congr (c c' : ℕ → ℕ) (i : ℕ) (h : ∀ j < i, c j = c' j) : fyArr c i = fyArr c' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext x
    show fyArr c i _ = fyArr c' i _
    rw [ih (fun j hj => h j (by omega)), h i (by omega)]

/-- The first `n` entries after `n` swaps determine the choices. -/
lemma fyArr_choices_inj (c c' : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, fyArr c n i = fyArr c' n i) :
    ∀ i < n, c i = c' i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have e := h i hi
    rw [fyArr_final c i n hi, fyArr_final c' i n hi,
      fyArr_congr c' c i (fun j hj => (ih j hj (by omega)).symm)] at e
    have := fyArr_inj c i e
    omega

end NodeStableProj.ReleaseProg5
end

section
/-! The whole run of the release program, on every tape. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

/-! ### The whole run -/

theorem run_rel : type_of% @NodeStableProj.Main.prog_release_run := @NodeStableProj.Main.prog_release_run

lemma rc0 : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
lemma rc1 : ∃ q : ℚ, (1 : ℝ) = q := ⟨1, by simp⟩
lemma rc2 : ∃ q : ℚ, (2 : ℝ) = q := ⟨2, by simp⟩
lemma rc4 : ∃ q : ℚ, (4 : ℝ) = q := ⟨4, by simp⟩
lemma rc6 : ∃ q : ℚ, (6 : ℝ) = q := ⟨6, by simp⟩
lemma rch : ∃ q : ℚ, (1 / 2 : ℝ) = q := ⟨1 / 2, by simp⟩
lemma rc9 : ∃ q : ℚ, (9216 : ℝ) = q := ⟨9216, by simp⟩

lemma admissible_relProg : Admissible relProg := by
  have key : Ok relProg := by
    unfold relProg
    refine Ok_append ?_ (Ok_append ?_ ?_)
    · unfold preP initB sizeBB sumB weightB drawLoopB nB scratchB mvB idxB arrB fyB preRewB
        rewB preMvB preClrB clrB cellsB dhB epB resetAllB resetRB regsR resetB ptrU
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      repeat' (first
        | exact Ok_nil
        | refine Ok_cons trivial ?_
        | refine Ok_cons rc0 ?_
        | refine Ok_cons rc1 ?_
        | refine Ok_cons rc2 ?_
        | refine Ok_cons rc4 ?_
        | refine Ok_cons rc6 ?_
        | refine Ok_cons rch ?_
        | refine Ok_cons rc9 ?_)
    · intro op hop
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hop
      have h := admissible_progG o ho
      cases o with
      | core i =>
        cases i with
        | const d v => exact h
        | accept => exact h
        | reject => exact h
        | _ => trivial
      | _ => trivial
    · unfold epiB trB
      simp only [List.cons_append, List.nil_append]
      repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)
  intro op hop
  have h := key op hop
  cases op with
  | core i =>
    cases i with
    | const d v => exact h
    | accept => exact h
    | reject => exact h
    | _ => trivial
  | _ => trivial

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

/-! ### The head of the tape -/

def consT (p : unitInterval × (ℕ → unitInterval)) : ℕ → unitInterval
  | 0 => p.1
  | i + 1 => p.2 i

lemma measurable_consT : Measurable consT := by
  refine measurable_pi_lambda _ fun i => ?_
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

lemma map_consT : ((volume : Measure unitInterval).prod tapeLaw).map consT = tapeLaw := by
  unfold tapeLaw
  refine Measure.eq_infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
    (fun s u hu => ?_)
  rw [Measure.map_apply measurable_consT (MeasurableSet.pi s.countable_toSet fun i _ => hu i)]
  set s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn with hs'
  set a : Set unitInterval := if 0 ∈ s then u 0 else Set.univ with ha
  have e : consT ⁻¹' (Set.pi s u) = a ×ˢ Set.pi s' (fun i => u (i + 1)) := by
    ext ⟨x, f⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, hs',
      Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun i hi => h (i + 1) hi⟩
      rw [ha]
      split
      · next h0 => exact h 0 h0
      · trivial
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero =>
        rw [ha, if_pos hi] at h0
        exact h0
      | succ i => exact h i hi
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => hu (i + 1))]
  have e1 : s = s.filter (· = 0) ∪ s'.image Nat.succ := by
    ext i
    cases i with
    | zero => simp
    | succ i => simp [hs']
  have d : Disjoint (s.filter (· = 0)) (s'.image Nat.succ) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi'
    exact Nat.succ_ne_zero j (Finset.mem_filter.1 hi).2
  conv_rhs => rw [e1]
  rw [Finset.prod_union d, Finset.prod_image Nat.succ_injective.injOn]
  congr 1
  rw [Finset.filter_eq', ha]
  split
  · simp
  · simp

lemma lintegral_head (F : (ℕ → unitInterval) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ t, F t ∂tapeLaw = ∫⁻ x : unitInterval, ∫⁻ t, F (consT (x, t)) ∂tapeLaw := by
  conv_lhs => rw [← map_consT]
  rw [lintegral_map hF measurable_consT]
  exact lintegral_prod _ (hF.comp measurable_consT).aemeasurable

/-! ### Finitely valued random choices -/

lemma lintegral_finval {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℕ)
    (hf : Measurable f) (s : Finset ℕ) (hs : ∀ x, f x ∈ s) (g : ℕ → ℝ≥0∞) :
    ∫⁻ x, g (f x) ∂μ = ∑ r ∈ s, g r * μ (f ⁻¹' {r}) := by
  have e : (fun x => g (f x)) = fun x => ∑ r ∈ s, (f ⁻¹' {r}).indicator (fun _ => g r) x := by
    funext x
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro r _ hr
      rw [Set.indicator_of_notMem]
      exact fun h => hr (by simpa using h.symm)
    · exact fun h => absurd (hs x) h
  rw [e, lintegral_finset_sum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [lintegral_indicator_const (hf (measurableSet_singleton r))]
  · exact fun r _ => measurable_const.indicator (hf (measurableSet_singleton r))

/-! ### The Fisher–Yates index -/

lemma measurable_fyIdx (m : ℕ) : Measurable (fun x : unitInterval => fyIdx m x) := by
  unfold fyIdx
  have h : Measurable (fun x : unitInterval => ⌊(x : ℝ) * (m : ℝ)⌋) :=
    Int.measurable_floor.comp (measurable_subtype_coe.mul_const _)
  exact (measurable_of_countable (fun z : ℤ => (min z ((m : ℤ) - 1)).toNat)).comp h

lemma vol_fyIdx (m r : ℕ) (hm : 0 < m) (hr : r < m) :
    volume ((fun x : unitInterval => fyIdx m x) ⁻¹' {r}) = ((m : ℝ≥0∞))⁻¹ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have inv : ((m : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 / m) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hm', ENNReal.ofReal_natCast]
  have mem1 : (r : ℝ) / m ∈ unitInterval := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hm']
    exact_mod_cast hr.le
  have key : ∀ x : unitInterval, (fyIdx m x : ℤ) = min ⌊(x : ℝ) * m⌋ ((m : ℤ) - 1) :=
    fun x => fyIdx_cast m _ hm x.2.1
  have fl : ∀ (x : unitInterval) (k : ℕ), (k : ℤ) ≤ ⌊(x : ℝ) * m⌋ ↔ (k : ℝ) / m ≤ x := by
    intro x k
    rw [Int.le_floor, div_le_iff₀ hm']
    simp
  by_cases h : r + 1 < m
  · have mem2 : ((r : ℝ) + 1) / m ∈ unitInterval := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hm']
      exact_mod_cast h.le
    have e : (fun x : unitInterval => fyIdx m x) ⁻¹' {r}
        = Set.Ico (⟨_, mem1⟩ : unitInterval) ⟨_, mem2⟩ := by
      ext x
      have k := key x
      have a := fl x r
      have b := fl x (r + 1)
      push_cast at b
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, ← Subtype.coe_le_coe,
        ← Subtype.coe_lt_coe]
      rw [← a, ← not_le, ← b]
      omega
    rw [e, unitInterval.volume_Ico, inv]
    congr 1
    show ((r : ℝ) + 1) / m - r / m = 1 / m
    ring
  · have e : (fun x : unitInterval => fyIdx m x) ⁻¹' {r}
        = Set.Ici (⟨_, mem1⟩ : unitInterval) := by
      ext x
      have k := key x
      have a := fl x r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici, ← Subtype.coe_le_coe]
      rw [← a]
      omega
    rw [e, unitInterval.volume_Ici, inv]
    congr 1
    show 1 - (r : ℝ) / m = 1 / m
    have : (m : ℝ) = r + 1 := by
      have : m = r + 1 := by omega
      exact_mod_cast this
    rw [eq_div_iff hm'.ne', sub_mul, one_mul, div_mul_cancel₀ _ hm'.ne', this]
    ring

lemma lintegral_fyIdx (m : ℕ) (hm : 0 < m) (g : ℕ → ℝ≥0∞) :
    ∫⁻ x : unitInterval, g (fyIdx m x) = ∑ r ∈ Finset.range m, ((m : ℝ≥0∞))⁻¹ * g r := by
  rw [lintegral_finval volume (fun x : unitInterval => fyIdx m x) (measurable_fyIdx m)
    (Finset.range m) (fun x => Finset.mem_range.2 (fyIdx_lt m x hm)) g]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [vol_fyIdx m r hm (Finset.mem_range.1 hr), mul_comm]

/-! ### All the Fisher–Yates indices -/

lemma measurable_shift (n : ℕ) : Measurable (fun (t : ℕ → unitInterval) (j : ℕ) => t (n + j)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma measurable_choose (n : ℕ) (m : ℕ → ℕ) (F : (Fin n → ℕ) → (ℕ → unitInterval) → ℝ≥0∞)
    (hF : ∀ c, Measurable (F c)) :
    Measurable (fun t : ℕ → unitInterval =>
      F (fun i => fyIdx (m i) (t i)) (fun j => t (n + j))) := by
  have h : Measurable (fun p : (Fin n → ℕ) × (ℕ → unitInterval) => F p.1 p.2) :=
    measurable_from_prod_countable_right (fun c => hF c)
  have a : Measurable (fun (t : ℕ → unitInterval) (i : Fin n) => fyIdx (m i) (t i)) :=
    measurable_pi_lambda _ fun i => (measurable_fyIdx (m i)).comp (measurable_pi_apply _)
  exact h.comp (a.prodMk (measurable_shift n))

lemma lintegral_choices (n : ℕ) : ∀ (m : ℕ → ℕ), (∀ i < n, 0 < m i) →
    ∀ (F : (Fin n → ℕ) → (ℕ → unitInterval) → ℝ≥0∞), (∀ c, Measurable (F c)) →
    ∫⁻ t, F (fun i => fyIdx (m i) (t i)) (fun j => t (n + j)) ∂tapeLaw
      = ∑ c ∈ Fintype.piFinset (fun i : Fin n => Finset.range (m i)),
          (∏ i : Fin n, ((m i : ℝ≥0∞))⁻¹) * ∫⁻ t, F c t ∂tapeLaw := by
  induction n with
  | zero =>
    intro m _ F _
    have e : Fintype.piFinset (fun i : Fin 0 => Finset.range (m i)) = {fun i => i.elim0} := by
      ext c
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [e, Finset.sum_singleton, Finset.prod_of_isEmpty, one_mul]
    refine lintegral_congr fun t => ?_
    congr 1
    · exact funext fun i => i.elim0
    · exact funext fun j => by rw [Nat.zero_add]
  | succ n ih =>
    intro m hm F hF
    have hm0 : 0 < m 0 := hm 0 (by omega)
    set m' : ℕ → ℕ := fun i => m (i + 1) with hm'
    have hm1 : ∀ i < n, 0 < m' i := fun i hi => hm (i + 1) (by omega)
    set g : ℕ → ℝ≥0∞ := fun r => ∑ c ∈ Fintype.piFinset (fun i : Fin n => Finset.range (m' i)),
      (∏ i : Fin n, ((m' i : ℝ≥0∞))⁻¹) * ∫⁻ t, F (Fin.cons r c) t ∂tapeLaw with hg
    rw [lintegral_head _ (measurable_choose (n + 1) m F hF)]
    have step : ∀ x : unitInterval,
        ∫⁻ t, F (fun i => fyIdx (m i) (consT (x, t) i)) (fun j => consT (x, t) (n + 1 + j))
          ∂tapeLaw = g (fyIdx (m 0) x) := by
      intro x
      have e : ∀ t : ℕ → unitInterval,
          F (fun i => fyIdx (m i) (consT (x, t) i)) (fun j => consT (x, t) (n + 1 + j))
            = F (Fin.cons (fyIdx (m 0) x) (fun i : Fin n => fyIdx (m' i) (t i)))
              (fun j => t (n + j)) := by
        intro t
        congr 1
        · funext i
          refine Fin.cases ?_ (fun i => ?_) i
          · simp [consT]
          · simp [consT, hm']
        · funext j
          rw [show n + 1 + j = (n + j) + 1 by omega]
          rfl
      simp only [e]
      exact ih m' hm1 (fun c => F (Fin.cons (fyIdx (m 0) x) c)) (fun c => hF _)
    simp only [step]
    rw [lintegral_fyIdx (m 0) hm0 g]
    have prodE : (∏ i : Fin (n + 1), ((m i : ℝ≥0∞))⁻¹)
        = ((m 0 : ℝ≥0∞))⁻¹ * ∏ i : Fin n, ((m' i : ℝ≥0∞))⁻¹ := by
      rw [Fin.prod_univ_succ]
      rfl
    have hsum : ∑ c ∈ Fintype.piFinset (fun i : Fin (n + 1) => Finset.range (m i)),
          (∏ i : Fin (n + 1), ((m i : ℝ≥0∞))⁻¹) * ∫⁻ t, F c t ∂tapeLaw
        = ∑ p ∈ Finset.range (m 0) ×ˢ
            Fintype.piFinset (fun i : Fin n => Finset.range (m' i)),
          (∏ i : Fin (n + 1), ((m i : ℝ≥0∞))⁻¹) * ∫⁻ t, F (Fin.cons p.1 p.2) t ∂tapeLaw := by
      symm
      refine Finset.sum_bij' (fun p _ => Fin.cons p.1 p.2) (fun c _ => (c 0, Fin.tail c))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_product] at hp
        rw [Fintype.mem_piFinset]
        intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hp.1
        · rw [Fin.cons_succ]
          exact (Fintype.mem_piFinset.1 hp.2) i
      · intro c hc
        rw [Fintype.mem_piFinset] at hc
        rw [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨by simpa using hc 0, fun i => hc i.succ⟩
      · intro p _
        simp
      · intro c _
        exact Fin.cons_self_tail c
      · intro p _
        rfl
    rw [hsum, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [prodE, mul_assoc]

/-! ### Inversion sampling -/

lemma wt_pos (εs : ℝ) (B j : ℕ) : 0 < wt εs B j := Real.exp_pos _

lemma cum_mono (εs : ℝ) (B : ℕ) : Monotone (cum εs B) := by
  intro a b h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun i _ _ => (wt_pos _ _ _).le)

lemma cum_succ (εs : ℝ) (B k : ℕ) : cum εs B (k + 1) = cum εs B k + wt εs B (k + 1) := by
  unfold cum; rw [Finset.sum_range_succ]

lemma cum_zero (εs : ℝ) (B : ℕ) : cum εs B 0 = wt εs B 0 := by
  simp [cum]

lemma cum_pos (εs : ℝ) (B k : ℕ) : 0 < cum εs B k :=
  Finset.sum_pos (fun _ _ => wt_pos _ _ _) ⟨0, by simp⟩

lemma measurable_sampK (εs : ℝ) (B : ℕ) :
    Measurable (fun x : unitInterval => sampK εs B x) := by
  classical
  have h : ∀ k, MeasurableSet {x : unitInterval | sampP εs B x k} := by
    intro k
    unfold sampP
    refine MeasurableSet.union (s₁ := {x : unitInterval | (x : ℝ) * cum εs B (2 * B)
      ≤ cum εs B k}) ?_ (MeasurableSet.const _)
    exact measurableSet_le (measurable_subtype_coe.mul_const _) measurable_const
  unfold sampK
  exact measurable_find _ h

lemma vol_sampK (εs : ℝ) (B k : ℕ) (hk : k ≤ 2 * B) :
    volume ((fun x : unitInterval => sampK εs B x) ⁻¹' {k})
      = ENNReal.ofReal (wt εs B k / cum εs B (2 * B)) := by
  set W := cum εs B (2 * B) with hW
  have W0 : 0 < W := cum_pos _ _ _
  have mem : ∀ j ≤ 2 * B, cum εs B j / W ∈ unitInterval := by
    intro j hj
    refine ⟨div_nonneg (cum_pos _ _ _).le W0.le, ?_⟩
    rw [div_le_one W0]
    exact cum_mono _ _ hj
  have upper : ∀ x : unitInterval, (x : ℝ) * W ≤ cum εs B (2 * B) := by
    intro x
    rw [← hW]
    exact mul_le_of_le_one_left W0.le x.2.2
  have pk : ∀ x : unitInterval, sampP εs B x k ↔ (x : ℝ) ≤ cum εs B k / W := by
    intro x
    unfold sampP
    rw [← hW, le_div_iff₀ W0]
    refine ⟨fun h => ?_, Or.inl⟩
    rcases h with h | h
    · exact h
    · rw [h]; exact upper x
  have iff : ∀ x : unitInterval, sampK εs B x = k ↔
      sampP εs B x k ∧ ∀ j < k, ¬ sampP εs B x j := by
    intro x
    constructor
    · intro h
      subst h
      refine ⟨sampK_spec _ _ _, fun j hj => ?_⟩
      classical
      unfold sampK at hj
      exact Nat.find_min _ hj
    · rintro ⟨h, h'⟩
      exact sampK_eq _ _ _ _ h h'
  cases k with
  | zero =>
    have e : (fun x : unitInterval => sampK εs B x) ⁻¹' {0}
        = Set.Iic (⟨_, mem 0 hk⟩ : unitInterval) := by
      ext x
      rw [Set.mem_preimage, Set.mem_singleton_iff, iff, pk, Set.mem_Iic, ← Subtype.coe_le_coe]
      exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => by omega⟩⟩
    rw [e, unitInterval.volume_Iic, ← cum_zero]
  | succ k =>
    have e : (fun x : unitInterval => sampK εs B x) ⁻¹' {k + 1}
        = Set.Ioc (⟨_, mem k (by omega)⟩ : unitInterval) ⟨_, mem (k + 1) hk⟩ := by
      ext x
      rw [Set.mem_preimage, Set.mem_singleton_iff, iff, pk, Set.mem_Ioc, ← Subtype.coe_le_coe,
        ← Subtype.coe_lt_coe, and_comm]
      refine and_congr_left fun _ => ?_
      show _ ↔ cum εs B k / W < (x : ℝ)
      rw [div_lt_iff₀ W0]
      constructor
      · intro h
        have := h k (by omega)
        unfold sampP at this
        rw [← hW] at this
        exact lt_of_not_ge fun c => this (Or.inl c)
      · intro h j hj
        unfold sampP
        rw [← hW]
        rintro (c | c)
        · have := cum_mono εs B (show j ≤ k by omega)
          linarith
        · omega
    rw [e, unitInterval.volume_Ioc]
    congr 1
    show cum εs B (k + 1) / W - cum εs B k / W = wt εs B (k + 1) / W
    rw [cum_succ]
    ring

lemma lintegral_sampK (εs : ℝ) (B : ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ x : unitInterval, g (sampK εs B x)
      = ∑ k ∈ Finset.range (2 * B + 1),
          ENNReal.ofReal (wt εs B k / cum εs B (2 * B)) * g k := by
  rw [lintegral_finval volume (fun x : unitInterval => sampK εs B x) (measurable_sampK εs B)
    (Finset.range (2 * B + 1))
    (fun x => Finset.mem_range.2 (Nat.lt_succ_of_le (sampK_le _ _ _))) g]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [vol_sampK εs B k (by rw [Finset.mem_range] at hk; omega), mul_comm]

end NodeStableProj.ReleaseProg5
end

section
/-! Lemma 3.3 item 2: the relabelling program has the output law of Algorithm 1 on every encoded
graph, and runs in `O(m log m)` steps. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgE
open NodeStableProj.Main SmaleNinth MeasureTheory PrivLearn.Generic
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG

/-! ### Relabelling Algorithm 1 -/

section
variable (G G' : Graph) (φ : ℕ → ℕ)

end

/-! ### Measurability of the tape side -/

lemma meas_trun (D Dh : ℕ) (τ εt : ℝ) (os : List AOp) :
    Measurable (fun t => trun D Dh τ εt t os 0 AS.init) := by
  have hm : ∀ z ∈ tops D Dh τ εt os.length os 0 (by omega), NodeStableProj.Dev.B1law.OpMeas z := by
    intro z hz
    obtain ⟨_, o, e⟩ := tops_mem D Dh τ εt os.length os 0 (by omega) z hz
    unfold NodeStableProj.Dev.B1law.OpMeas
    rw [e]
    exact (m_tstep D Dh τ εt o).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have := (NodeStableProj.Dev.B1law.run_meas _ hm (fun _ => AS.init) measurable_const).comp
    (tape_map os.length).measurable
  have e : (fun t => trun D Dh τ εt t os 0 AS.init)
      = (fun ω => NodeStableProj.Dev.B1law.run (tops D Dh τ εt os.length os 0 (by omega))
          AS.init ω) ∘ (fun (t : ℕ → unitInterval) (_ : Unit) (i : Fin os.length) => t i) := by
    funext t
    exact (tops_run D Dh τ εt os.length t os 0 (by omega) AS.init).symm
  rw [e]; exact this

/-! ### The running time -/

lemma clog_le_log (k : ℕ) (hk : 2 ≤ k) : (Nat.clog 2 k : ℝ) ≤ 3 * Real.log k := by
  set c := Nat.clog 2 k with hc
  have hc1 : 1 ≤ c := Nat.clog_pos (by omega) hk
  have hlt : 2 ^ (c - 1) < k := Nat.pow_pred_clog_lt_self (by omega) (by omega)
  have h2 : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have h3 : ((c : ℝ) - 1) * Real.log 2 ≤ Real.log k := by
    have : ((2 : ℝ) ^ (c - 1)) ≤ k := by exact_mod_cast hlt.le
    have := Real.log_le_log (by positivity) this
    rw [Real.log_pow, Nat.cast_sub hc1, Nat.cast_one] at this
    exact this
  have l2 := Real.log_two_gt_d9
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have : (c : ℝ) * 0.69 ≤ c * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith) c0
  linarith

end NodeStableProj.ReleaseProgE
end

section
/-! Theorem 3.5, the program: its output law is the idealized release law, and it runs in
`O(m log(n/δ))` steps. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release MeasureTheory SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE
open scoped ENNReal

/-! ### The injection given by the choices -/

def ext {n : ℕ} (c : Fin n → ℕ) : ℕ → ℕ := fun i => if h : i < n then c ⟨i, h⟩ else 0

def qc {n : ℕ} (c : Fin n → ℕ) (j : ℕ) : ℕ := fyArr (ext c) (j + 1) j

def Valid (n N : ℕ) (c : Fin n → ℕ) : Prop := ∀ i : Fin n, c i < N - i

lemma ext_lt {n N : ℕ} {c : Fin n → ℕ} (hv : Valid n N c) (hnN : n ≤ N) (i : ℕ) (hi : i < N) :
    i + ext c i < N := by
  unfold ext
  split
  · next h =>
    have : c ⟨i, h⟩ < N - i := hv ⟨i, h⟩
    omega
  · omega

lemma qc_lt {n N : ℕ} {c : Fin n → ℕ} (hv : Valid n N c) (hnN : n ≤ N) (j : ℕ) (hj : j < n) :
    qc c j < N := by
  unfold qc
  exact fyArr_lt N _ _ (fun i hi => ext_lt hv hnN i (by omega)) _ (by omega)

lemma qc_inj {n : ℕ} (c : Fin n → ℕ) (i j : ℕ) (h : qc c i = qc c j) : i = j := by
  have e1 : ∀ a m, a < m → fyArr (ext c) m a = qc c a := fun a m h => fyArr_stable _ a m h
  exact fyArr_inj (ext c) (max i j + 1)
    (show fyArr (ext c) (max i j + 1) i = fyArr (ext c) (max i j + 1) j by
      rw [e1 i _ (by omega), e1 j _ (by omega), h])

section
variable (V : Finset ℕ) (vs : List ℕ) (hnd : vs.Nodup) (hvs : vs.toFinset = V)
include hnd hvs

lemma idx_lt (v : ℕ) (hv : v ∈ V) : vs.idxOf v < vs.length := by
  rw [List.idxOf_lt_length_iff, ← List.mem_toFinset, hvs]; exact hv

lemma len_card : vs.length = V.card := by
  rw [← hvs, List.toFinset_card_of_nodup hnd]

def piOf {N : ℕ} (c : Fin vs.length → ℕ) (hv : Valid vs.length N c) (hnN : vs.length ≤ N) :
    ↥V ↪ Fin N where
  toFun v := ⟨qc c (vs.idxOf v.1), qc_lt hv hnN _ (idx_lt V vs hnd hvs v.1 v.2)⟩
  inj' := by
    intro a b h
    have h' := qc_inj c _ _ (Fin.mk.inj h)
    have ha := idx_lt V vs hnd hvs a.1 a.2
    have hb := idx_lt V vs hnd hvs b.1 b.2
    have e : vs[vs.idxOf a.1] = vs[vs.idxOf b.1] := by simp only [h']
    rw [List.getElem_idxOf, List.getElem_idxOf] at e
    exact Subtype.ext e

end

/-! ### The output of a run -/

/-- The release value computed from the output of the projection on the padded graph. -/
def gf (G : Graph) {N : ℕ} (π : ↥G.V ↪ Fin N) (Dh : ℕ) (o : EdgeOutput) : ReleaseOutput :=
  (Option.map (fun E : Finset (Sym2 ℕ) =>
    (G.E.filter (fun e => Sym2.map (lab π) e ∈ E), Dh)) o : Option (Finset (Sym2 ℕ) × ℕ))

noncomputable def outPad (D : ℕ) (ε δ : ℝ) (G : Graph) {N : ℕ} (π : ↥G.V ↪ Fin N)
    (t : ℕ → unitInterval) : EdgeOutput :=
  outO (dHat D ε δ N) (lexEdges (padGraph G π))
    (trun D (dHat D ε δ N) (((D : ℝ) + (dHat D ε δ N : ℕ)) / 2) (epsT D ε δ N) t
      (aops N (lexEdges (padGraph G π))) 0 AS.init)

open Classical in
noncomputable def Phi (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ) (hnd : vs.Nodup)
    (hvs : vs.toFinset = G.V) (k : ℕ) (c : Fin vs.length → ℕ) (t : ℕ → unitInterval) :
    ReleaseOutput :=
  if h : Valid vs.length (max 1 (vs.length + k)) c ∧ vs.length ≤ max 1 (vs.length + k) then
    gf G (piOf G.V vs hnd hvs c h.1 h.2)
      (dHat D ε δ (max 1 (vs.length + k)))
      (outPad D ε δ G (piOf G.V vs hnd hvs c h.1 h.2) t)
  else (none : Option (Finset (Sym2 ℕ) × ℕ))

lemma Phi_pos (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ) (hnd : vs.Nodup)
    (hvs : vs.toFinset = G.V) (k : ℕ) (c : Fin vs.length → ℕ) (t : ℕ → unitInterval)
    (h : Valid vs.length (max 1 (vs.length + k)) c ∧ vs.length ≤ max 1 (vs.length + k)) :
    Phi D ε δ G vs hnd hvs k c t = gf G (piOf G.V vs hnd hvs c h.1 h.2)
      (dHat D ε δ (max 1 (vs.length + k)))
      (outPad D ε δ G (piOf G.V vs hnd hvs c h.1 h.2) t) := by
  unfold Phi
  exact dif_pos h

/-! ### The run on a tape -/

lemma main_run5 (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ) (es : List (ℕ × ℕ)) (hD : 1 ≤ D)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) (henc : IsEncoding G vs es) (hnd : vs.Nodup)
    (hvs : vs.toFinset = G.V) (t : ℕ → unitInterval) (B N : ℕ)
    (hB : B = sizeB (ε / 2) (δ / 2))
    (hN : N = max 1 (vs.length + sampK (ε / 2) B (t 0))) :
    To relProg t (27 * (2 * B + 1) + 39 * vs.length + 40 * es.length + 8 * N + 200 +
        (72 * N + 266 * es.length + 47 * es.length * Nat.clog 2 es.length + 81) +
        (14 * es.length + 14))
      (releaseInit D ε δ vs es)
      (fun st => st.halted = true ∧
        (show ReleaseOutput from some (decodeRelease st)) =
          Phi D ε δ G vs hnd hvs (sampK (ε / 2) B (t 0))
            (fun i => fyIdx (max 1 (vs.length + sampK (ε / 2) B (t 0)) - i) (t (1 + i)))
            (fun j => t (1 + vs.length + j))) := by
  obtain ⟨_, _, ende, efs⟩ := henc
  have hnN : vs.length ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  set c : Fin vs.length → ℕ := fun i => fyIdx (N - i) (t (1 + i)) with hc
  have hval : Valid vs.length N c := by
    intro i
    have := i.2
    exact fyIdx_lt _ _ (by omega)
  have hq : ∀ j < vs.length, qv t N j = qc c j := by
    intro j hj
    unfold qv qc
    rw [fyArr_congr (chc t N) (ext c) (j + 1) (fun i hi => ?_)]
    unfold ext
    rw [dif_pos (show i < vs.length by omega)]
    rfl
  set π := piOf G.V vs hnd hvs c hval hnN with hπ
  have labv : ∀ v ∈ G.V, lab π v = qc c (vs.idxOf v) + 1 := by
    intro v hv
    unfold lab
    rw [dif_pos hv]
    rfl
  have hes : ∀ x ∈ natflat es, x ∈ vs := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    have hpE : s(p.1, p.2) ∈ G.E := by
      rw [← efs, List.mem_toFinset]
      exact List.mem_map.2 ⟨p, hp, rfl⟩
    rw [← List.mem_toFinset, hvs]
    refine G.edge_subset _ hpE x ?_
    rw [Sym2.mem_iff]
    simpa using hx
  have memV : ∀ x ∈ natflat es, x ∈ G.V := by
    intro x hx
    rw [← hvs, List.mem_toFinset]
    exact hes x hx
  have psi : es.map (Prod.map (psiT t vs N) (psiT t vs N))
      = es.map (Prod.map (lab π) (lab π)) := by
    refine List.map_congr_left (fun p hp => ?_)
    have key : ∀ x ∈ natflat es, psiT t vs N x = lab π x := by
      intro x hx
      have hi := idx_lt G.V vs hnd hvs x (memV x hx)
      rw [labv x (memV x hx)]
      unfold psiT
      rw [hq _ hi]
    have m1 : p.1 ∈ natflat es := List.mem_flatMap.2 ⟨p, hp, by simp⟩
    have m2 : p.2 ∈ natflat es := List.mem_flatMap.2 ⟨p, hp, by simp⟩
    exact Prod.ext (key _ m1) (key _ m2)
  set G' := padGraph G π with hG'
  have G'V : G'.V = Finset.Icc 1 N := rfl
  have G'E : G'.E = G.E.image (Sym2.map (lab π)) := rfl
  have labinj : ∀ a ∈ G.V, ∀ b ∈ G.V, lab π a = lab π b → a = b := by
    intro a ha b hb h
    rw [labv a ha, labv b hb] at h
    have h' := qc_inj c _ _ (Nat.succ_injective h)
    have e : vs[vs.idxOf a]'(idx_lt G.V vs hnd hvs a ha)
        = vs[vs.idxOf b]'(idx_lt G.V vs hnd hvs b hb) := by simp only [h']
    rwa [List.getElem_idxOf, List.getElem_idxOf] at e
  have mapinj : ∀ x ∈ G.E, ∀ y ∈ G.E, Sym2.map (lab π) x = Sym2.map (lab π) y → x = y := by
    intro x hx y hy h
    have sub : ∀ z ∈ G.E, ∀ w ∈ G.E, Sym2.map (lab π) z = Sym2.map (lab π) w →
        ∀ a ∈ z, a ∈ w := by
      intro z hz w hw e a ha
      have : lab π a ∈ Sym2.map (lab π) w := e ▸ Sym2.mem_map.2 ⟨a, ha, rfl⟩
      obtain ⟨b, hb, h⟩ := Sym2.mem_map.1 this
      rwa [← labinj b (G.edge_subset w hw b hb) a (G.edge_subset z hz a ha) h]
    induction x using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := fun e => G.loopless _ hx (Sym2.mk_isDiag_iff.2 e)
      have h1 : a ∈ y := sub _ hx y hy h a (Sym2.mem_mk_left a b)
      have h2 : b ∈ y := sub _ hx y hy h b (Sym2.mem_mk_right a b)
      exact ((Sym2.mem_and_mem_iff hab).1 ⟨h1, h2⟩).symm
  have esm : (es.map (Prod.map (lab π) (lab π))).map (fun p => s(p.1, p.2))
      = (es.map (fun p => s(p.1, p.2))).map (Sym2.map (lab π)) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left (fun p _ => (Sym2.map_mk (lab π) p.1 p.2).symm)
  have henc' : IsEncoding G' (List.range' 1 N)
      (es.map (Prod.map (psiT t vs N) (psiT t vs N))) := by
    rw [psi]
    refine ⟨List.nodup_range', ?_, ?_, ?_⟩
    · ext a
      rw [List.mem_toFinset, List.mem_range'_1, G'V, Finset.mem_Icc]
      omega
    · rw [esm]
      refine List.Nodup.map_on (fun x hx y hy h => ?_) ende
      have hx' : x ∈ G.E := by rw [← efs]; exact List.mem_toFinset.2 hx
      have hy' : y ∈ G.E := by rw [← efs]; exact List.mem_toFinset.2 hy
      exact mapinj x hx' y hy' h
    · rw [esm, G'E, ← efs]
      ext x
      simp only [List.mem_toFinset, Finset.mem_image, List.mem_map]
  set ρ : ℕ → ℕ := fun r => vs.getD (((List.range vs.length).find? (fun j => qc c j + 1 = r)).getD 0) 0
    with hρdef
  have hρ' : ∀ j (h : j < vs.length), ρ (qc c j + 1) = vs[j] := by
    intro j hj
    have : (List.range vs.length).find? (fun i => qc c i + 1 = qc c j + 1) = some j := by
      rw [List.find?_range_eq_some]
      refine ⟨by simp, List.mem_range.2 hj, fun i hi => ?_⟩
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      intro h
      have := qc_inj c _ _ (Nat.succ_injective h)
      omega
    simp only [hρdef]
    rw [this, Option.getD_some, List.getD_eq_getElem _ _ hj]
  have hρ : ∀ j (h : j < vs.length), ρ (qv t N j + 1) = vs[j] := fun j hj => by
    rw [hq j hj]; exact hρ' j hj
  have ρlab : ∀ v ∈ G.V, ρ (lab π v) = v := by
    intro v hv
    rw [labv v hv, hρ' _ (idx_lt G.V vs hnd hvs v hv), List.getElem_idxOf]
  refine (run_rel D ε δ vs es hD hε hδ hδ1 hnd hes t B N hB hN G' G'V _ henc' ρ hρ).mono
    le_rfl |>.trans (k2 := 0) (fun st h => To.done ⟨h.1, ?_⟩) le_rfl
  rw [h.2]
  have hcond : Valid vs.length (max 1 (vs.length + sampK (ε / 2) B (t 0)))
        (fun i => fyIdx (max 1 (vs.length + sampK (ε / 2) B (t 0)) - i) (t (1 + i)))
      ∧ vs.length ≤ max 1 (vs.length + sampK (ε / 2) B (t 0)) := by
    rw [← hN]; exact ⟨hval, hnN⟩
  have key : ∀ (M : ℕ) (hM : M = N)
      (h1 : Valid vs.length M (fun i => fyIdx (M - i) (t (1 + i)))) (h2 : vs.length ≤ M),
      gf G (piOf G.V vs hnd hvs _ h1 h2) (dHat D ε δ M)
        (outPad D ε δ G (piOf G.V vs hnd hvs _ h1 h2) (fun j => t (1 + vs.length + j)))
      = (show ReleaseOutput from some
        ((outE (dHat D ε δ N) (lexEdges G')
          (trun D (dHat D ε δ N) (((D : ℝ) + (dHat D ε δ N : ℕ)) / 2) (epsT D ε δ N)
            (fun i => t (1 + vs.length + i)) (aops N (lexEdges G')) 0 AS.init)).image
          (Sym2.map ρ), dHat D ε δ N)) := by
    intro M hM h1 h2
    subst hM
    change gf G π (dHat D ε δ M) (outPad D ε δ G π (fun j => t (1 + vs.length + j))) = _
    unfold gf outPad outO
    rw [← hG']
    set σ := trun D (dHat D ε δ M) (((D : ℝ) + (dHat D ε δ M : ℕ)) / 2) (epsT D ε δ M)
      (fun i => t (1 + vs.length + i)) (aops M (lexEdges G')) 0 AS.init with hσ
    have sub : outE (dHat D ε δ M) (lexEdges G') σ ⊆ G'.E := by
      have hsl : ∀ H : List (ℕ × ℕ), H.Sublist (lexEdges G') → toE H ⊆ G'.E := by
        intro H hH e he
        unfold toE at he
        rw [List.mem_toFinset, List.mem_map] at he
        obtain ⟨p, hp, rfl⟩ := he
        exact ((mem_lexEdges G' p).1 (hH.subset hp)).2
      unfold outE
      split
      · exact hsl _ (greedy_sub _ _ (fun _ => 0, []))
      · refine hsl _ ?_
        have := trun_H D (dHat D ε δ M) (((D : ℝ) + (dHat D ε δ M : ℕ)) / 2) (epsT D ε δ M)
          (fun i => t (1 + vs.length + i)) (aops M (lexEdges G')) 0 AS.init
        rwa [procE_aops] at this
    show some _ = some _
    refine congrArg some (Prod.ext ?_ rfl)
    show G.E.filter (fun e => Sym2.map (lab π) e ∈ outE (dHat D ε δ M) (lexEdges G') σ) = _
    have back : ∀ e ∈ G.E, Sym2.map ρ (Sym2.map (lab π) e) = e := by
      intro e he
      rw [Sym2.map_map]
      exact (Sym2.map_congr (g := fun x => x)
        (fun x hx => ρlab x (G.edge_subset e he x hx))).trans (congrFun Sym2.map_id' e)
    ext e
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨he, h⟩
      exact ⟨_, h, back e he⟩
    · rintro ⟨f, hf, rfl⟩
      have := sub hf
      rw [G'E, Finset.mem_image] at this
      obtain ⟨e, he, rfl⟩ := this
      rw [back e he]
      exact ⟨he, hf⟩
  rw [Phi_pos D ε δ G vs hnd hvs _ _ _ hcond]
  exact (key _ hN.symm hcond.1 hcond.2).symm

/-! ### Measurability -/

lemma meas_outPad (D : ℕ) (ε δ : ℝ) (G : Graph) {N : ℕ} (π : ↥G.V ↪ Fin N) :
    Measurable (outPad D ε δ G π) :=
  (meas_outO _ _).comp (meas_trun _ _ _ _ _)

lemma meas_gf (G : Graph) {N : ℕ} (π : ↥G.V ↪ Fin N) (Dh : ℕ) : Measurable (gf G π Dh) :=
  fun _ _ => trivial

lemma meas_Phi (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ) (hnd : vs.Nodup)
    (hvs : vs.toFinset = G.V) (k : ℕ) (c : Fin vs.length → ℕ) :
    Measurable (Phi D ε δ G vs hnd hvs k c) := by
  by_cases h : Valid vs.length (max 1 (vs.length + k)) c ∧ vs.length ≤ max 1 (vs.length + k)
  · have e : Phi D ε δ G vs hnd hvs k c = fun t => gf G (piOf G.V vs hnd hvs c h.1 h.2)
        (dHat D ε δ (max 1 (vs.length + k)))
        (outPad D ε δ G (piOf G.V vs hnd hvs c h.1 h.2) t) := by
      funext t
      exact dif_pos h
    rw [e]
    exact (meas_gf _ _ _).comp (meas_outPad _ _ _ _ _)
  · have e : Phi D ε δ G vs hnd hvs k c
        = fun _ => (none : Option (Finset (Sym2 ℕ) × ℕ)) := by
      funext t
      exact dif_neg h
    rw [e]
    exact measurable_const

/-! ### The law of the projection on the padded graph -/

lemma law_pad (D : ℕ) (ε δ : ℝ) (G : Graph) {N : ℕ} (π : ↥G.V ↪ Fin N) (hD : 1 ≤ D)
    (hDh : D < dHat D ε δ N) (hεt : 0 < epsT D ε δ N) :
    tapeLaw.map (outPad D ε δ G π) =
      (alg1Law D (dHat D ε δ N) (epsT D ε δ N) (Fg (dHat D ε δ N)) (padGraph G π)).map
        edgeOutput := by
  have hV : (padGraph G π).V = Finset.Icc 1 N := rfl
  rw [← NodeStableProj.Main.lemma_B_1.1 N (padGraph G π) D _ _ (Fg (dHat D ε δ N)) hV hD hDh hεt
    (Fg_rule _)]
  exact law_eq D _ N _ hεt (padGraph G π) hV

lemma params_pos (D : ℕ) (ε δ : ℝ) (hD : 1 ≤ D) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (N : ℕ) (hN : 1 ≤ N) : D < dHat D ε δ N ∧ 0 < epsT D ε δ N := by
  have hL6 : 0 < Real.log (6 / δ) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hδ]; linarith
  have hlam : 0 < lamN ε δ N := by
    unfold lamN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : 1 < 18 * (N : ℝ) / δ := by rw [lt_div_iff₀ hδ]; linarith
    have h1 := Real.log_pos this
    have h2 : 0 < √(Real.log (6 / δ)) := Real.sqrt_pos.2 hL6
    positivity
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : D < dHat D ε δ N := by
    unfold dHat
    have : 0 < 9216 * (lamN ε δ N * √(D : ℝ) + lamN ε δ N ^ 2) := by
      have := Real.sqrt_pos.2 hD0
      positivity
    have := Nat.ceil_pos.2 this
    omega
  refine ⟨h1, ?_⟩
  unfold epsT
  have : (0 : ℝ) < dHat D ε δ N := by
    have : 0 < dHat D ε δ N := by omega
    exact_mod_cast this
  have := Real.sqrt_pos.2 (mul_pos this hL6)
  positivity

/-! ### Averaging over the choices is averaging over the injections -/

lemma sum_choices (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ) (hnd : vs.Nodup)
    (hvs : vs.toFinset = G.V) (k : ℕ) (A : Set ReleaseOutput) :
    ∑ c ∈ Fintype.piFinset (fun i : Fin vs.length =>
          Finset.range (max 1 (vs.length + k) - i)),
        (∏ i : Fin vs.length, (((max 1 (vs.length + k) - i : ℕ) : ℝ≥0∞))⁻¹)
          * ∫⁻ t, A.indicator 1 (Phi D ε δ G vs hnd hvs k c t) ∂tapeLaw
      = ∑ π : ↥G.V ↪ Fin (max 1 (vs.length + k)),
          ((Fintype.card (↥G.V ↪ Fin (max 1 (vs.length + k))) : ℝ≥0∞))⁻¹
            * ∫⁻ t, A.indicator 1 (gf G π (dHat D ε δ (max 1 (vs.length + k)))
              (outPad D ε δ G π t)) ∂tapeLaw := by
  set N := max 1 (vs.length + k) with hN
  have hnN : vs.length ≤ N := by omega
  set S := Fintype.piFinset (fun i : Fin vs.length => Finset.range (N - i)) with hS
  have val : ∀ c ∈ S, Valid vs.length N c := by
    intro c hc i
    rw [hS, Fintype.mem_piFinset] at hc
    exact Finset.mem_range.1 (hc i)
  let e : ↥S → (↥G.V ↪ Fin N) := fun c => piOf G.V vs hnd hvs c.1 (val c.1 c.2) hnN
  have einj : Function.Injective e := by
    intro a b h
    have key : ∀ i < vs.length, fyArr (ext a.1) vs.length i = fyArr (ext b.1) vs.length i := by
      intro i hi
      have hmem : vs[i] ∈ G.V := by
        rw [← hvs, List.mem_toFinset]; exact List.getElem_mem _
      have := congrArg (fun f : ↥G.V ↪ Fin N => (f ⟨vs[i], hmem⟩).val) h
      have idx : vs.idxOf vs[i] = i := hnd.idxOf_getElem i hi
      change qc a.1 (vs.idxOf vs[i]) = qc b.1 (vs.idxOf vs[i]) at this
      rw [idx] at this
      rw [fyArr_stable _ i vs.length hi, fyArr_stable _ i vs.length hi]
      exact this
    have := fyArr_choices_inj (ext a.1) (ext b.1) vs.length key
    refine Subtype.ext (funext fun i => ?_)
    have h := this i.1 i.2
    simpa [ext, i.2] using h
  have cardS : Fintype.card ↥S = N.descFactorial vs.length := by
    rw [Fintype.card_coe, hS, Fintype.card_piFinset, Nat.descFactorial_eq_prod_range,
      ← Fin.prod_univ_eq_prod_range]
    simp
  have cardE : Fintype.card (↥G.V ↪ Fin N) = N.descFactorial vs.length := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
      len_card G.V vs hnd hvs]
  have bij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).2 ⟨einj, by rw [cardS, cardE]⟩
  have weight : (∏ i : Fin vs.length, (((N - i : ℕ) : ℝ≥0∞))⁻¹)
      = ((Fintype.card (↥G.V ↪ Fin N) : ℝ≥0∞))⁻¹ := by
    rw [cardE, Nat.descFactorial_eq_prod_range, ← Fin.prod_univ_eq_prod_range, Nat.cast_prod,
      ENNReal.prod_inv_distrib]
    intro i _ j _ _
    exact Or.inr (ENNReal.natCast_ne_top _)
  rw [weight, ← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.ofBijective e bij) _ _ (fun c => ?_)
  congr 1
  refine lintegral_congr (fun t => ?_)
  congr 1
  rw [Phi_pos D ε δ G vs hnd hvs k c.1 t ⟨val c.1 c.2, hnN⟩]
  rfl

/-! ### The law -/

lemma law5 (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ) (es : List (ℕ × ℕ)) (hD : 1 ≤ D)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) (henc : IsEncoding G vs es) :
    releaseProgramLaw relProg D ε δ vs es
      = idealRelease (fun Dh => Fg Dh) D ε δ G := by
  have hnd : vs.Nodup := henc.1
  have hvs : vs.toFinset = G.V := henc.2.1
  have hcard : G.V.card = vs.length := (len_card G.V vs hnd hvs).symm
  set n := vs.length with hn
  set B := sizeB (ε / 2) (δ / 2) with hB
  obtain ⟨f, hf⟩ : ∃ f : (ℕ → unitInterval) → ReleaseOutput, f = fun t =>
    Phi D ε δ G vs hnd hvs (sampK (ε / 2) B (t 0))
      (fun i => fyIdx (max 1 (vs.length + sampK (ε / 2) B (t 0)) - i) (t (1 + i)))
      (fun j => t (1 + vs.length + j)) := ⟨_, rfl⟩
  have P1 : releaseProgramLaw relProg D ε δ vs es = tapeLaw.map f := by
    unfold releaseProgramLaw
    congr 1
    funext tape
    obtain ⟨m, _, hh, hd⟩ := main_run5 D ε δ G vs es hD hε hδ hδ1 henc hnd hvs tape B _ hB rfl
    rw [final_of relProg (releaseInit D ε δ vs es) tape m hh, hf]
    exact hd
  -- the choices given the size
  obtain ⟨inner, hinner⟩ : ∃ g : ℕ → (ℕ → unitInterval) → ReleaseOutput, g = fun k t =>
      Phi D ε δ G vs hnd hvs k
        (fun i => fyIdx (max 1 (vs.length + k) - i) (t i)) (fun j => t (vs.length + j)) :=
    ⟨_, rfl⟩
  have minner : ∀ k, Measurable (inner k) := by
    intro k
    have h : Measurable (fun p : (Fin vs.length → ℕ) × (ℕ → unitInterval) =>
        Phi D ε δ G vs hnd hvs k p.1 p.2) :=
      measurable_from_prod_countable_right (fun c => meas_Phi D ε δ G vs hnd hvs k c)
    have a : Measurable (fun (t : ℕ → unitInterval) (i : Fin vs.length) =>
        fyIdx (max 1 (vs.length + k) - i) (t i)) :=
      measurable_pi_lambda _ fun i => (measurable_fyIdx _).comp (measurable_pi_apply _)
    rw [hinner]
    exact h.comp (a.prodMk (measurable_shift vs.length))
  have fe : ∀ (x : unitInterval) (t : ℕ → unitInterval),
      f (consT (x, t)) = inner (sampK (ε / 2) B x) t := by
    intro x t
    have a : ∀ i : ℕ, consT (x, t) (1 + i) = t i := by
      intro i; rw [Nat.add_comm]; rfl
    have b : ∀ j : ℕ, consT (x, t) (1 + vs.length + j) = t (vs.length + j) := by
      intro j
      rw [Nat.add_assoc, a]
    have z : consT (x, t) 0 = x := rfl
    simp only [hf, hinner, a, b, z]
  have fm : Measurable f := by
    have h1 : Measurable (fun p : ℕ × (ℕ → unitInterval) =>
        inner p.1 (fun i => p.2 (1 + i))) :=
      measurable_from_prod_countable_right (fun k => (minner k).comp (measurable_shift 1))
    have h2 : Measurable (fun t : ℕ → unitInterval => (sampK (ε / 2) B (t 0), t)) :=
      ((measurable_sampK _ _).comp (measurable_pi_apply 0)).prodMk measurable_id
    have e : f = (fun p : ℕ × (ℕ → unitInterval) => inner p.1 (fun i => p.2 (1 + i)))
        ∘ (fun t : ℕ → unitInterval => (sampK (ε / 2) B (t 0), t)) := by
      funext t
      simp only [hf, hinner, Function.comp_apply, Nat.add_assoc]
    rw [e]
    exact h1.comp h2
  rw [P1]
  refine Measure.ext (fun A _ => ?_)
  have hA : MeasurableSet A := trivial
  have ind : Measurable (A.indicator (1 : ReleaseOutput → ℝ≥0∞)) := fun _ _ => trivial
  -- the program side
  have L : (tapeLaw.map f) A = ∑ k ∈ Finset.range (2 * B + 1),
      ENNReal.ofReal (wt (ε / 2) B k / cum (ε / 2) B (2 * B)) *
        ∑ π : ↥G.V ↪ Fin (max 1 (n + k)),
          ((Fintype.card (↥G.V ↪ Fin (max 1 (n + k))) : ℝ≥0∞))⁻¹
            * ∫⁻ t, A.indicator 1 (gf G π (dHat D ε δ (max 1 (n + k)))
              (outPad D ε δ G π t)) ∂tapeLaw := by
    rw [← lintegral_indicator_one hA, lintegral_map ind fm,
      lintegral_head (fun t => A.indicator 1 (f t)) (ind.comp fm)]
    have step : ∀ x : unitInterval,
        ∫⁻ t, A.indicator 1 (f (consT (x, t))) ∂tapeLaw
          = (fun k => ∫⁻ t, A.indicator 1 (inner k t) ∂tapeLaw) (sampK (ε / 2) B x) := by
      intro x
      exact lintegral_congr (fun t => by rw [fe])
    simp only [step]
    rw [lintegral_sampK (ε / 2) B (fun k => ∫⁻ t, A.indicator 1 (inner k t) ∂tapeLaw)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    have h := lintegral_choices vs.length (fun i => max 1 (vs.length + k) - i)
      (fun i hi => by omega) (fun c t => A.indicator 1 (Phi D ε δ G vs hnd hvs k c t))
      (fun c => ind.comp (meas_Phi D ε δ G vs hnd hvs k c))
    rw [show (∫⁻ t, A.indicator 1 (inner k t) ∂tapeLaw)
        = ∫⁻ t, A.indicator 1 (Phi D ε δ G vs hnd hvs k
          (fun i => fyIdx (max 1 (vs.length + k) - i) (t i)) (fun j => t (vs.length + j)))
          ∂tapeLaw by rw [hinner], h]
    exact sum_choices D ε δ G vs hnd hvs k A
  -- the ideal side
  have cond : ∀ N : ℕ, 1 ≤ N → condRelease (fun Dh => Fg Dh) D ε δ G N A
      = ∑ π : ↥G.V ↪ Fin N, ((Fintype.card (↥G.V ↪ Fin N) : ℝ≥0∞))⁻¹
          * ∫⁻ t, A.indicator 1 (gf G π (dHat D ε δ N) (outPad D ε δ G π t)) ∂tapeLaw := by
    intro N hN1
    obtain ⟨p1, p2⟩ := params_pos D ε δ hD hε hδ hδ1 N hN1
    unfold condRelease
    rw [Measure.finset_sum_apply]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [Measure.smul_apply, smul_eq_mul]
    congr 1
    have e : (fun H => releaseVal (pull G π H) (dHat D ε δ N))
        = gf G π (dHat D ε δ N) ∘ edgeOutput := by
      funext H
      rfl
    have eo : Measurable edgeOutput := fun _ _ => trivial
    rw [e, ← Measure.map_map (meas_gf _ _ _) eo, ← law_pad D ε δ G π hD p1 p2,
      Measure.map_map (meas_gf _ _ _) (meas_outPad _ _ _ _ _), ← lintegral_indicator_one hA,
      lintegral_map ind ((meas_gf _ _ _).comp (meas_outPad _ _ _ _ _))]
    rfl
  have R : idealRelease (fun Dh => Fg Dh) D ε δ G A = ∑ k ∈ Finset.range (2 * B + 1),
      ENNReal.ofReal (wt (ε / 2) B k / cum (ε / 2) B (2 * B)) *
        condRelease (fun Dh => Fg Dh) D ε δ G (max 1 (n + k)) A := by
    unfold idealRelease
    rw [Measure.bind_apply hA (measurable_of_countable _).aemeasurable]
    unfold sizeEstimateLaw truncDiscreteLaplace
    rw [← hB, lintegral_map (measurable_of_countable _) (measurable_of_countable _),
      lintegral_finset_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    symm
    refine Finset.sum_bij' (fun k _ => (k : ℤ) - B) (fun z _ => (z + B).toNat)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro z hz
      rw [Finset.mem_Icc] at hz
      rw [Finset.mem_range]
      omega
    · intro k _
      omega
    · intro z hz
      rw [Finset.mem_Icc] at hz
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      have e1 : (max 1 ((G.V.card : ℤ) + B + ((k : ℤ) - B))).toNat = max 1 (n + k) := by
        rw [hcard]; omega
      have w : ∀ j : ℕ, Real.exp (-(ε / 2) * |((((j : ℤ) - B : ℤ)) : ℝ)|)
          = wt (ε / 2) B j := by
        intro j
        unfold wt
        push_cast
        rw [neg_mul]
      have s : ∑ z ∈ Finset.Icc (-(B : ℤ)) B, Real.exp (-(ε / 2) * |(z : ℝ)|)
          = cum (ε / 2) B (2 * B) := by
        unfold cum
        symm
        refine Finset.sum_bij' (fun k _ => (k : ℤ) - B) (fun z _ => (z + B).toNat)
          ?_ ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Icc]
          omega
        · intro z hz
          rw [Finset.mem_Icc] at hz
          rw [Finset.mem_range]
          omega
        · intro k _
          omega
        · intro z hz
          rw [Finset.mem_Icc] at hz
          omega
        · intro k _
          exact (w k).symm
      rw [e1, w, s]
  rw [L, R]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [cond _ (le_max_left _ _)]

/-! ### The running time -/

lemma time5 (c c' : ℝ) (hc : 0 < c) (hc' : 0 < c') : ∃ C : ℝ, ∀ (ε δ : ℝ) (n m B N T : ℕ),
    0 < ε → 0 < δ → δ ≤ 1 / 2 → c / n ≤ ε → 2 ≤ n → 2 ≤ m → (n : ℝ) ≤ c' * m → m ≤ n * n →
    B = sizeB (ε / 2) (δ / 2) → N ≤ n + 2 * B + 1 →
    T ≤ 27 * (2 * B + 1) + 39 * n + 40 * m + 8 * N + 200 +
        (72 * N + 266 * m + 47 * m * Nat.clog 2 m + 81) + (14 * m + 14) →
    (T : ℝ) ≤ C * m * Real.log (n / δ) := by
  refine ⟨214 * (6 * c' / c) + 214 + 119 * c' + 320 + 282 + 402,
    fun ε δ n m B N T hε hδ hδ2 hcε hn hm hnm hmn hB hN hT => ?_⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set L := Real.log (n / δ) with hL
  have l2 := Real.log_two_gt_d9
  have h4 : (4 : ℝ) ≤ n / δ := by rw [le_div_iff₀ hδ]; linarith
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have L4 : 2 * Real.log 2 ≤ L := by
    rw [← e4]; exact Real.log_le_log (by norm_num) h4
  have L1 : 1 ≤ L := by linarith
  have l8 : Real.log (4 / (δ / 2)) ≤ 3 * L := by
    have e : 4 / (δ / 2) = 8 * (1 / δ) := by field_simp; ring
    rw [e, Real.log_mul (by norm_num) (by positivity),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    have : Real.log (1 / δ) ≤ L :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
    push_cast
    linarith
  have l80 : 0 ≤ Real.log (4 / (δ / 2)) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ (by positivity)]; linarith
  have inv : 1 / (ε / 2) ≤ 2 * n / c := by
    have h1 : c ≤ ε * n := (div_le_iff₀ (by linarith)).1 hcε
    rw [div_le_div_iff₀ (by positivity) hc]
    nlinarith
  have hBR : (B : ℝ) ≤ 6 * n * L / c + 1 := by
    have x0 : 0 ≤ 1 / (ε / 2) * Real.log (4 / (δ / 2)) :=
      mul_nonneg (by positivity) l80
    have h1 : (B : ℝ) ≤ 1 / (ε / 2) * Real.log (4 / (δ / 2)) + 1 := by
      rw [hB]; unfold sizeB
      exact (Nat.ceil_lt_add_one x0).le
    have h2 : 1 / (ε / 2) * Real.log (4 / (δ / 2)) ≤ 2 * n / c * (3 * L) :=
      mul_le_mul inv l8 l80 (by positivity)
    have e : 2 * (n : ℝ) / c * (3 * L) = 6 * n * L / c := by ring
    linarith
  have lm : (Nat.clog 2 m : ℝ) ≤ 6 * L := by
    have h1 := clog_le_log m hm
    have h2 : Real.log m ≤ 2 * L := by
      have a : Real.log m ≤ Real.log ((n : ℝ) * n) :=
        Real.log_le_log (by linarith) (by exact_mod_cast hmn)
      rw [Real.log_mul (by positivity) (by positivity)] at a
      have b : Real.log n ≤ L := by
        refine Real.log_le_log (by linarith) ?_
        rw [le_div_iff₀ hδ]
        have : (n : ℝ) * δ ≤ n * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      linarith
    linarith
  have hT' : (T : ℝ) ≤ 214 * B + 119 * n + 320 * m + 47 * (m * Nat.clog 2 m) + 402 := by
    have h : T ≤ 214 * B + 119 * n + 320 * m + 47 * (m * Nat.clog 2 m) + 402 := by
      have e : 47 * m * Nat.clog 2 m = 47 * (m * Nat.clog 2 m) := Nat.mul_assoc _ _ _
      omega
    exact_mod_cast h
  have m0 : (0 : ℝ) ≤ m := by linarith
  set Y : ℝ := (m : ℝ) * L with hY
  have mY : (m : ℝ) ≤ Y := by
    have := mul_le_mul_of_nonneg_left L1 m0
    rw [hY]; linarith
  have Y1 : 1 ≤ Y := by linarith
  have nY : (n : ℝ) ≤ c' * Y := le_trans hnm (mul_le_mul_of_nonneg_left mY hc'.le)
  have nL : (n : ℝ) * L ≤ c' * Y := by
    have := mul_le_mul_of_nonneg_right hnm (show 0 ≤ L by linarith)
    rw [hY]; linarith
  have BY : (B : ℝ) ≤ 6 * c' / c * Y + Y := by
    have : 6 * (n : ℝ) * L / c ≤ 6 * c' / c * Y := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hc.le
    linarith
  have mcl : (m : ℝ) * Nat.clog 2 m ≤ 6 * Y := by
    have := mul_le_mul_of_nonneg_left lm m0
    rw [hY]; linarith
  have e : (214 * (6 * c' / c) + 214 + 119 * c' + 320 + 282 + 402) * m * L
      = 214 * (6 * c' / c * Y) + 214 * Y + 119 * (c' * Y) + 320 * Y + 282 * Y + 402 * Y := by
    rw [hY]; ring
  rw [e]
  linarith

/-! ### The theorem -/

theorem chk_theorem_3_5_program :
    ∃ P : Program, Admissible P ∧
    (∃ F : ℕ → Graph → Graph, (∀ Dh : ℕ, IsFallbackRule (Dh : ℝ) (F Dh)) ∧
      ∀ (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ) (es : List (ℕ × ℕ)),
        1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → IsEncoding G vs es →
        releaseProgramLaw P D ε δ vs es = idealRelease F D ε δ G) ∧
    (∀ c c' : ℝ, 0 < c → 0 < c' → ∃ C : ℝ, ∀ (D : ℕ) (ε δ : ℝ) (G : Graph) (vs : List ℕ)
      (es : List (ℕ × ℕ)),
      1 ≤ D → 0 < ε → ε < 1 → 0 < δ → δ < 1 → IsEncoding G vs es →
      2 ≤ G.V.card → 2 ≤ G.E.card → (G.V.card : ℝ) ≤ c' * G.E.card →
      δ ≤ 1 / 2 → c / G.V.card ≤ ε →
      HaltsWithin P (releaseInit D ε δ vs es)
        (C * G.E.card * Real.log (G.V.card / δ))) := by
  refine ⟨relProg, admissible_relProg, ⟨fun Dh => Fg Dh, fun Dh => Fg_rule Dh, ?_⟩, ?_⟩
  · intro D ε δ G vs es hD hε _ hδ hδ1 henc
    exact law5 D ε δ G vs es hD hε hδ hδ1 henc
  · intro c c' hc hc'
    obtain ⟨C, hC⟩ := time5 c c' hc hc'
    refine ⟨C, fun D ε δ G vs es hD hε _ hδ hδ1 henc hn hm hnm hδ2 hcε tape => ?_⟩
    have hnd : vs.Nodup := henc.1
    have hvs : vs.toFinset = G.V := henc.2.1
    have hvl : vs.length = G.V.card := len_card G.V vs hnd hvs
    have hel : es.length = G.E.card := by
      rw [← henc.2.2.2, List.toFinset_card_of_nodup henc.2.2.1, List.length_map]
    have hmn : G.E.card ≤ G.V.card * G.V.card := by
      have sub : G.E ⊆ G.V.sym2 := fun e he =>
        Finset.mem_sym2_iff.2 (fun x hx => G.edge_subset e he x hx)
      have h := Finset.card_le_card sub
      rw [Finset.card_sym2, Nat.choose_two_right] at h
      refine h.trans (Nat.div_le_of_le_mul ?_)
      have : G.V.card + 1 - 1 = G.V.card := by omega
      rw [this]
      have : G.V.card + 1 ≤ 2 * G.V.card := by omega
      calc (G.V.card + 1) * G.V.card ≤ (2 * G.V.card) * G.V.card := Nat.mul_le_mul_right _ this
        _ = 2 * (G.V.card * G.V.card) := by ring
    obtain ⟨k, hk, hh, _⟩ := main_run5 D ε δ G vs es hD hε hδ hδ1 henc hnd hvs tape _ _ rfl rfl
    refine ⟨k, ?_, hh⟩
    rw [hvl, hel] at hk
    have hs := sampK_le (ε / 2) (sizeB (ε / 2) (δ / 2)) (tape 0)
    exact hC ε δ G.V.card G.E.card _ _ k hε hδ hδ2 hcε hn hm hnm hmn rfl (by omega) hk

end NodeStableProj.ReleaseProg5
end

theorem solution : type_of% @NodeStableProj.ReleaseProg5.chk_theorem_3_5_program := @NodeStableProj.ReleaseProg5.chk_theorem_3_5_program
