-- Prove2me | solution 1 for NodeStableProj.Main.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:29:10.217212+00:00
-- url     : https://prove2.me/submissions/25be5ff3-9727-4efa-a4de-0b18cd222702

import Mathlib
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection
import Definitions.hex_a7.hex_25.Def_NodeStableProj_Main_FastForward
import Theorems.hex_c8.hex_03.Thm_NodeStableProj_Main_lemma_B_1_sorted_program
import Theorems.hex_0c.hex_61.Thm_NodeStableProj_Main_lemma_B_1_general_program

section
open MeasureTheory Set

namespace NodeStableProj.Dev.Lap
open PrivLearn.Generic

lemma lap_Ici (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Ici t) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  unfold laplace
  rw [withDensity_apply _ measurableSet_Ici]
  have e : ∀ x ∈ Ici t, ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b)) =
      ENNReal.ofReal (Real.exp ((-(1/b)) * x) / (2 * b)) := by
    intro x hx
    rw [abs_of_nonneg (ht.trans hx)]; ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ici e]
  have hneg : -(1/b) < 0 := by rw [neg_lt_zero]; positivity
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, integral_exp_mul_Ioi hneg]
    congr 1
    have : (-(1/b)) * t = -t / b := by ring
    rw [this]
    field_simp
  · exact (integrableOn_exp_mul_Ioi hneg t).div_const _
  · exact Filter.Eventually.of_forall fun x => by positivity

lemma lap_Iic (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Iic (-t)) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  rw [← lap_Ici b t hb ht]
  unfold laplace
  rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Ici]
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun x => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b))) (Ici t)
  simp only [abs_neg] at this
  rw [← this]
  congr 2
  ext x; simp

lemma lap_prob (b : ℝ) (hb : 0 < b) : IsProbabilityMeasure (laplace b) := by
  constructor
  have h1 : (Iio (0:ℝ)) ∪ Ici 0 = univ := Iio_union_Ici
  rw [← h1, measure_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici]
  have h2 : laplace b (Iio 0) = laplace b (Iic (-0)) := by
    rw [neg_zero]
    have : NullSingletonClass (laplace b) := by unfold laplace; infer_instance
    exact measure_congr Iio_ae_eq_Iic
  rw [h2, lap_Iic b 0 hb le_rfl, lap_Ici b 0 hb le_rfl, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  simp
  norm_num

end NodeStableProj.Dev.Lap
end

section
open MeasureTheory

/-! Lazy evaluation of a sequence of operations each reading a fresh coordinate of a product
space. -/

namespace NodeStableProj.Dev.B1law

lemma res1 {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι)
    (g : (∀ i, X i) → ENNReal) (hg : Measurable g) :
    ∫⁻ ω, g ω ∂Measure.pi μ = ∫⁻ ω, ∫⁻ x, g (Function.update ω i x) ∂μ i ∂Measure.pi μ := by
  have mp : MeasurePreserving (fun p : X i × (∀ i, X i) => Function.update p.2 i p.1)
      ((μ i).prod (Measure.pi μ)) (Measure.pi μ) := by
    have hm : Measurable (fun p : X i × (∀ i, X i) => Function.update p.2 i p.1) := by
      refine measurable_pi_iff.2 fun j => ?_
      by_cases h : j = i
      · subst h; simp only [Function.update_self]; exact measurable_fst
      · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have e : (fun p : X i × (∀ i, X i) => Function.update p.2 i p.1) ⁻¹' Set.univ.pi s
        = s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        refine ⟨by simpa using h i, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; simp
        · simpa [Function.update_of_ne hj] using h j
      · intro h j
        by_cases hj : j = i
        · subst hj; simpa using h.1
        · simpa [Function.update_of_ne hj] using h.2 j
    rw [e, Measure.prod_prod, Measure.pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => μ j (s j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => μ j (Function.update s i Set.univ j))
        (Finset.mem_univ i)]
    simp only [Function.update_self, measure_univ, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  calc ∫⁻ ω, g ω ∂Measure.pi μ
      = ∫⁻ p, g (Function.update p.2 i p.1) ∂((μ i).prod (Measure.pi μ)) :=
        (mp.lintegral_comp hg).symm
    _ = ∫⁻ ω, ∫⁻ x, g (Function.update ω i x) ∂μ i ∂Measure.pi μ :=
        lintegral_prod_symm' _ (hg.comp mp.measurable)

variable {ι κ X β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace X] [MeasurableSpace β]

def upd (ω : ι → κ → X) (i : ι × κ) (x : X) : ι → κ → X :=
  Function.update ω i.1 (Function.update (ω i.1) i.2 x)

lemma measurable_upd (i : ι × κ) :
    Measurable (fun p : (ι → κ → X) × X => upd p.1 i p.2) := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  unfold upd
  by_cases h : a = i.1
  · subst h
    simp only [Function.update_self]
    by_cases hb : b = i.2
    · subst hb; simp only [Function.update_self]; exact measurable_snd
    · simp only [Function.update_of_ne hb]
      exact (measurable_pi_apply b).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply b).comp ((measurable_pi_apply _).comp measurable_fst)

variable (μ : κ → Measure X) [∀ j, IsProbabilityMeasure (μ j)]

noncomputable abbrev P : Measure (ι → κ → X) := Measure.pi fun _ : ι => Measure.pi μ

lemma res2 (i : ι × κ) (g : (ι → κ → X) → ENNReal) (hg : Measurable g) :
    ∫⁻ ω, g ω ∂P μ = ∫⁻ ω, ∫⁻ x, g (upd ω i x) ∂μ i.2 ∂P (ι := ι) μ := by
  have hG : Measurable (fun ω : ι → κ → X => ∫⁻ x, g (upd ω i x) ∂μ i.2) :=
    Measurable.lintegral_prod_right' (f := fun p : (ι → κ → X) × X => g (upd p.1 i p.2))
      (hg.comp (measurable_upd i))
  have hupd : Measurable (fun p : (ι → κ → X) × (κ → X) => Function.update p.1 i.1 p.2) := by
    refine measurable_pi_iff.2 fun a => ?_
    by_cases h : a = i.1
    · subst h; simp only [Function.update_self]; exact measurable_snd
    · simp only [Function.update_of_ne h]; exact (measurable_pi_apply a).comp measurable_fst
  unfold P
  rw [res1 (fun _ : ι => Measure.pi μ) i.1 g hg,
    res1 (fun _ : ι => Measure.pi μ) i.1 _ hG]
  refine lintegral_congr fun ω => ?_
  have hg1 : Measurable (fun w : κ → X => g (Function.update ω i.1 w)) :=
    hg.comp (hupd.comp (measurable_const.prodMk measurable_id))
  rw [res1 μ i.2 _ hg1]
  refine lintegral_congr fun w => lintegral_congr fun x => ?_
  simp [upd]

structure Op (ι κ X β : Type*) where
  i : ι × κ
  F : (ι → κ → X) → β → X → β

def run (ops : List (Op ι κ X β)) (b : β) (ω : ι → κ → X) : β :=
  ops.foldl (fun b o => o.F ω b (ω o.i.1 o.i.2)) b

noncomputable def K : List (Op ι κ X β) → ((ι → κ → X) → β → ENNReal) →
    (ι → κ → X) → β → ENNReal
  | [], h, ω, b => h ω b
  | o :: os, h, ω, b => ∫⁻ x, K os h ω (o.F ω b x) ∂μ o.i.2

def Ind {γ : Type*} (i : ι × κ) (g : (ι → κ → X) → γ) : Prop := ∀ ω x, g (upd ω i x) = g ω

def OpMeas (o : Op ι κ X β) : Prop :=
  Measurable (fun p : ((ι → κ → X) × β) × X => o.F p.1.1 p.1.2 p.2)

lemma K_meas (ops : List (Op ι κ X β)) (hm : ∀ o ∈ ops, OpMeas o)
    (h : (ι → κ → X) → β → ENNReal) (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (K μ ops h)) := by
  induction ops with
  | nil => exact hh
  | cons o os ih =>
    have ih' := ih (fun o' ho' => hm o' (List.mem_cons_of_mem _ ho'))
    have ho := hm o List.mem_cons_self
    have : Measurable (fun p : ((ι → κ → X) × β) × X =>
        K μ os h p.1.1 (o.F p.1.1 p.1.2 p.2)) :=
      ih'.comp ((measurable_fst.comp measurable_fst).prodMk ho)
    exact Measurable.lintegral_prod_right' (ν := μ o.i.2) this

lemma K_ind (i : ι × κ) (ops : List (Op ι κ X β)) (h : (ι → κ → X) → β → ENNReal)
    (hh : Ind i h) (hF : ∀ o ∈ ops, Ind i o.F) : Ind i (K μ ops h) := by
  induction ops with
  | nil => exact hh
  | cons o os ih =>
    have ih' := ih (fun o' ho' => hF o' (List.mem_cons_of_mem _ ho'))
    intro ω x
    funext b
    show ∫⁻ y, K μ os h (upd ω i x) (o.F (upd ω i x) b y) ∂μ o.i.2
      = ∫⁻ y, K μ os h ω (o.F ω b y) ∂μ o.i.2
    rw [ih' ω x, hF o List.mem_cons_self ω x]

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

lemma upd_ne (ω : ι → κ → X) (i j : ι × κ) (h : j ≠ i) (x : X) :
    upd ω i x j.1 j.2 = ω j.1 j.2 := by
  unfold upd
  by_cases h1 : j.1 = i.1
  · have h2 : j.2 ≠ i.2 := fun h2 => h (Prod.ext h1 h2)
    rw [h1, Function.update_self, Function.update_of_ne h2]
  · rw [Function.update_of_ne h1]

lemma lazy (ops : List (Op ι κ X β)) (hm : ∀ o ∈ ops, OpMeas o)
    (h : (ι → κ → X) → β → ENNReal) (hh : Measurable (Function.uncurry h))
    (A : (ι → κ → X) → β) (hA : Measurable A)
    (nd : (ops.map Op.i).Nodup)
    (hF : ∀ o ∈ ops, ∀ o' ∈ ops, Ind o.i o'.F)
    (hhI : ∀ o ∈ ops, Ind o.i h)
    (hAI : ∀ o ∈ ops, Ind o.i A) :
    ∫⁻ ω, h ω (run ops (A ω) ω) ∂P μ = ∫⁻ ω, K μ ops h ω (A ω) ∂P (ι := ι) μ := by
  induction ops generalizing A with
  | nil => rfl
  | cons o os ih =>
    have ho := hm o List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at nd
    have hm' : ∀ o' ∈ os, OpMeas o' := fun o' ho' => hm o' (List.mem_cons_of_mem _ ho')
    let A' : (ι → κ → X) → β := fun ω => o.F ω (A ω) (ω o.i.1 o.i.2)
    have hA' : Measurable A' := ho.comp ((measurable_id.prodMk hA).prodMk
      ((measurable_pi_apply _).comp (measurable_pi_apply _)))
    have hA'I : ∀ o' ∈ os, Ind o'.i A' := by
      intro o' ho' ω x
      have hne : o.i ≠ o'.i := fun e => nd.1 (e ▸ List.mem_map_of_mem ho')
      show o.F (upd ω o'.i x) (A (upd ω o'.i x)) (upd ω o'.i x o.i.1 o.i.2) = _
      rw [hF o' (List.mem_cons_of_mem _ ho') o List.mem_cons_self ω x,
        hAI o' (List.mem_cons_of_mem _ ho') ω x, upd_ne ω o'.i o.i hne]
    have e1 := ih hm' A' hA' nd.2
      (fun a ha b hb => hF a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha => hhI a (List.mem_cons_of_mem _ ha)) hA'I
    refine e1.trans ?_
    have hKm := K_meas μ os hm' h hh
    have hg : Measurable (fun ω => K μ os h ω (A' ω)) := hKm.comp (measurable_id.prodMk hA')
    rw [res2 μ o.i _ hg]
    refine lintegral_congr fun ω => lintegral_congr fun x => ?_
    have hK : Ind o.i (K μ os h) := K_ind μ o.i os h (hhI o List.mem_cons_self)
      (fun o' ho' => hF o List.mem_cons_self o' (List.mem_cons_of_mem _ ho'))
    show K μ os h (upd ω o.i x) (o.F (upd ω o.i x) (A (upd ω o.i x))
      (upd ω o.i x o.i.1 o.i.2)) = K μ os h ω (o.F ω (A ω) x)
    have e2 : upd ω o.i x o.i.1 o.i.2 = x := by simp [upd]
    rw [hK ω x, hF o List.mem_cons_self o List.mem_cons_self ω x,
      hAI o List.mem_cons_self ω x, e2]

end NodeStableProj.Dev.B1law
end

section
/-! The abstract (kernel-valued) semantics of Algorithms 1 and 5, given the threshold noises,
and their equality. -/

open MeasureTheory

namespace NodeStableProj.Dev.B1law
open NodeStableProj.Main PrivLearn.Generic

/-- Abstract state: counters, flags, `H`, `bad`. -/
structure St where
  c : ℕ → ℝ
  f : ℕ → Bool
  H : Finset (Sym2 ℕ)
  bad : Bool

section
variable (D Dh : ℕ) (εt : ℝ)

noncomputable def tau : ℝ := ((D : ℝ) + Dh) / 2

noncomputable def pr (η : ℕ → ℝ) (u : ℕ) (c : ℝ) : ENNReal :=
  laplace (4 / εt) {x | tau D Dh + η u < c + x}

/-- Deterministic effect of an operation on detector `u` with raise outcome `b`. -/
noncomputable def br (u : ℕ) (a : ℝ) (b : Bool) (σ : St) : St :=
  if σ.f u then σ else
    { c := Function.update σ.c u (σ.c u + a)
      f := Function.update σ.f u b
      H := σ.H
      bad := σ.bad || (b && decide (σ.c u + a < D)) || (!b && decide ((Dh : ℝ) ≤ σ.c u + a)) }

noncomputable def B (u : ℕ) (a : ℝ) (q : ℝ → ENNReal) (φ : St → ENNReal) (σ : St) : ENNReal :=
  if σ.f u then φ σ
  else q (σ.c u) * φ (br D Dh u a true σ) + (1 - q (σ.c u)) * φ (br D Dh u a false σ)

noncomputable def T (η : ℕ → ℝ) (u : ℕ) (a : ℝ) (φ : St → ENNReal) : St → ENNReal :=
  B D Dh u a (fun c => pr D Dh εt η u (c + a)) φ

noncomputable def Sk (η : ℕ → ℝ) (u L : ℕ) (φ : St → ENNReal) (σ : St) : ENNReal :=
  if L = 0 then φ σ else B D Dh u 0 (fun c => 1 - (1 - pr D Dh εt η u c) ^ L) φ σ

def addH (b : Bool) (u v : ℕ) (σ : St) : St :=
  { σ with H := if b then insert s(u, v) σ.H else σ.H }

/-- One pair step; `e` says whether `{u,v}` is an edge. -/
noncomputable def S (η : ℕ → ℝ) (e : Bool) (u v : ℕ) (φ : St → ENNReal) (σ : St) : ENNReal :=
  let add : Bool := e && !σ.f u && !σ.f v
  let a : ℝ := if add then 1 else 0
  T D Dh εt η u a (T D Dh εt η v a φ) (addH add u v σ)

noncomputable def V1 (η : ℕ → ℝ) (E : Finset (Sym2 ℕ)) (l : List (ℕ × ℕ))
    (φ : St → ENNReal) : St → ENNReal :=
  l.foldr (fun p ψ => S D Dh εt η (decide (s(p.1, p.2) ∈ E)) p.1 p.2 ψ) φ

noncomputable def Pend (η : ℕ → ℝ) (m : ℕ → ℕ) (vs : List ℕ) (φ : St → ENNReal) :
    St → ENNReal :=
  vs.foldr (fun u ψ => Sk D Dh εt η u (m u) ψ) φ

noncomputable def V5 (η : ℕ → ℝ) (E : Finset (Sym2 ℕ)) (vs : List ℕ) (n : ℕ)
    (φ : St → ENNReal) : (ℕ → ℕ) → List (ℕ × ℕ) → St → ENNReal
  | s, [] => Pend D Dh εt η (fun u => n - s u) vs φ
  | s, p :: l =>
    if s(p.1, p.2) ∈ E then
      Sk D Dh εt η p.1 (piPos p.1 p.2 - s p.1)
        (Sk D Dh εt η p.2 (piPos p.2 p.1 - s p.2)
          (S D Dh εt η true p.1 p.2
            (V5 η E vs n φ (Function.update (Function.update s p.1 (piPos p.1 p.2 + 1)) p.2
              (piPos p.2 p.1 + 1)) l)))
    else V5 η E vs n φ s l

/-- Invariant: an unflagged detector at or above `D̂` has already made the check fire. -/
def Inv (σ : St) : Prop := ∀ u, σ.f u = false → (Dh : ℝ) ≤ σ.c u → σ.bad = true

def EqI (φ ψ : St → ENNReal) : Prop := ∀ σ, Inv Dh σ → φ σ = ψ σ

lemma br_pos (u : ℕ) (a : ℝ) (b : Bool) (σ : St) (h : σ.f u = true) :
    br D Dh u a b σ = σ := if_pos h

lemma br_neg (u : ℕ) (a : ℝ) (b : Bool) (σ : St) (h : ¬ σ.f u = true) :
    br D Dh u a b σ = ⟨Function.update σ.c u (σ.c u + a), Function.update σ.f u b, σ.H,
      σ.bad || (b && decide (σ.c u + a < D)) || (!b && decide ((Dh : ℝ) ≤ σ.c u + a))⟩ :=
  if_neg h

lemma br_inv (u : ℕ) (a : ℝ) (b : Bool) (σ : St) (h : Inv Dh σ) : Inv Dh (br D Dh u a b σ) := by
  unfold br
  split
  · exact h
  intro w hw hc
  by_cases hwu : w = u
  · subst hwu
    simp only [Function.update_self] at hw hc ⊢
    subst hw
    simp [hc]
  · simp only [Function.update_of_ne hwu] at hw hc ⊢
    simp [h w hw hc]

lemma addH_inv (b : Bool) (u v : ℕ) (σ : St) (h : Inv Dh σ) : Inv Dh (addH b u v σ) := h

lemma B_congr (u : ℕ) (a : ℝ) (q : ℝ → ENNReal) {φ ψ : St → ENNReal} (h : EqI Dh φ ψ) :
    EqI Dh (B D Dh u a q φ) (B D Dh u a q ψ) := by
  intro σ hσ
  unfold B
  rw [h σ hσ, h _ (br_inv D Dh u a true σ hσ), h _ (br_inv D Dh u a false σ hσ)]

lemma T_congr (η : ℕ → ℝ) (u : ℕ) (a : ℝ) {φ ψ : St → ENNReal} (h : EqI Dh φ ψ) :
    EqI Dh (T D Dh εt η u a φ) (T D Dh εt η u a ψ) := B_congr D Dh u a _ h

lemma Sk_congr (η : ℕ → ℝ) (u L : ℕ) {φ ψ : St → ENNReal} (h : EqI Dh φ ψ) :
    EqI Dh (Sk D Dh εt η u L φ) (Sk D Dh εt η u L ψ) := by
  intro σ hσ
  unfold Sk
  split
  · exact h σ hσ
  · exact B_congr D Dh u 0 _ h σ hσ

lemma S_congr (η : ℕ → ℝ) (e : Bool) (u v : ℕ) {φ ψ : St → ENNReal} (h : EqI Dh φ ψ) :
    EqI Dh (S D Dh εt η e u v φ) (S D Dh εt η e u v ψ) := by
  intro σ hσ
  unfold S
  exact T_congr D Dh εt η u _ (T_congr D Dh εt η v _ h) _ (addH_inv Dh _ u v σ hσ)

lemma br_f_ne (u w : ℕ) (a : ℝ) (b : Bool) (σ : St) (h : w ≠ u) :
    (br D Dh u a b σ).f w = σ.f w := by
  unfold br; split
  · rfl
  · exact Function.update_of_ne h _ _

lemma br_c_ne (u w : ℕ) (a : ℝ) (b : Bool) (σ : St) (h : w ≠ u) :
    (br D Dh u a b σ).c w = σ.c w := by
  unfold br; split
  · rfl
  · exact Function.update_of_ne h _ _

lemma br_comm (u w : ℕ) (a a' : ℝ) (b b' : Bool) (σ : St) (h : u ≠ w) :
    br D Dh u a b (br D Dh w a' b' σ) = br D Dh w a' b' (br D Dh u a b σ) := by
  have hf1 := br_f_ne D Dh w u a' b' σ h
  have hc1 := br_c_ne D Dh w u a' b' σ h
  have hf2 := br_f_ne D Dh u w a b σ h.symm
  have hc2 := br_c_ne D Dh u w a b σ h.symm
  by_cases hu : σ.f u = true
  · rw [br_pos D Dh u a b σ hu, br_pos D Dh u a b _ (hf1.trans hu)]
  by_cases hw : σ.f w = true
  · rw [br_pos D Dh w a' b' σ hw, br_pos D Dh w a' b' _ (hf2.trans hw)]
  have eu := br_neg D Dh u a b σ hu
  have ew := br_neg D Dh w a' b' σ hw
  have e1 := br_neg D Dh u a b _ (show ¬ (br D Dh w a' b' σ).f u = true by rw [hf1]; exact hu)
  have e2 := br_neg D Dh w a' b' _ (show ¬ (br D Dh u a b σ).f w = true by rw [hf2]; exact hw)
  rw [hc1] at e1
  rw [hc2] at e2
  rw [e1, e2, eu, ew]
  simp only [St.mk.injEq, true_and]
  refine ⟨Function.update_comm h.symm _ _ _, Function.update_comm h.symm _ _ _, ?_⟩
  simp only [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

lemma B_comm (u w : ℕ) (a a' : ℝ) (q q' : ℝ → ENNReal) (h : u ≠ w) (φ : St → ENNReal) :
    B D Dh u a q (B D Dh w a' q' φ) = B D Dh w a' q' (B D Dh u a q φ) := by
  funext σ
  have hw : ∀ b, (br D Dh u a b σ).f w = σ.f w ∧ (br D Dh u a b σ).c w = σ.c w :=
    fun b => ⟨br_f_ne D Dh u w a b σ h.symm, br_c_ne D Dh u w a b σ h.symm⟩
  have hu : ∀ b, (br D Dh w a' b σ).f u = σ.f u ∧ (br D Dh w a' b σ).c u = σ.c u :=
    fun b => ⟨br_f_ne D Dh w u a' b σ h, br_c_ne D Dh w u a' b σ h⟩
  unfold B
  simp only [(hw _).1, (hw _).2, (hu _).1, (hu _).2]
  by_cases h1 : σ.f u = true <;> by_cases h2 : σ.f w = true <;>
    simp only [h1, h2, if_true, if_false, Bool.false_eq_true]
  simp only [br_comm D Dh u w a a' _ _ σ h]
  ring

lemma Sk_B_comm (η : ℕ → ℝ) (u w L : ℕ) (a' : ℝ) (q' : ℝ → ENNReal) (h : u ≠ w)
    (φ : St → ENNReal) :
    Sk D Dh εt η u L (B D Dh w a' q' φ) = B D Dh w a' q' (Sk D Dh εt η u L φ) := by
  by_cases hL : L = 0
  · have : ∀ ψ, Sk D Dh εt η u L ψ = ψ := fun ψ => by funext σ; simp [Sk, hL]
    rw [this, this]
  · have : ∀ ψ, Sk D Dh εt η u L ψ = B D Dh u 0 (fun c => 1 - (1 - pr D Dh εt η u c) ^ L) ψ :=
      fun ψ => by funext σ; simp [Sk, hL]
    rw [this, this]
    exact B_comm D Dh u w 0 a' _ _ h φ

lemma Sk_T_comm (η : ℕ → ℝ) (u w L : ℕ) (a : ℝ) (h : u ≠ w) (φ : St → ENNReal) :
    Sk D Dh εt η u L (T D Dh εt η w a φ) = T D Dh εt η w a (Sk D Dh εt η u L φ) :=
  Sk_B_comm D Dh εt η u w L a _ h φ

lemma Sk_Sk_comm (η : ℕ → ℝ) (u w L M : ℕ) (h : u ≠ w) (φ : St → ENNReal) :
    Sk D Dh εt η u L (Sk D Dh εt η w M φ) = Sk D Dh εt η w M (Sk D Dh εt η u L φ) := by
  by_cases hM : M = 0
  · have : ∀ ψ, Sk D Dh εt η w M ψ = ψ := fun ψ => by funext σ; simp [Sk, hM]
    rw [this, this]
  · have : ∀ ψ, Sk D Dh εt η w M ψ = B D Dh w 0 (fun c => 1 - (1 - pr D Dh εt η w c) ^ M) ψ :=
      fun ψ => by funext σ; simp [Sk, hM]
    rw [this, this]
    exact Sk_B_comm D Dh εt η u w L 0 _ h φ

lemma pr_le_one (hε : 0 < εt) (η : ℕ → ℝ) (u : ℕ) (c : ℝ) : pr D Dh εt η u c ≤ 1 := by
  have := NodeStableProj.Dev.Lap.lap_prob (4 / εt) (by positivity)
  exact prob_le_one

lemma ennreal_comp (p x y : ENNReal) (hp : p ≤ 1) (L : ℕ) :
    (1 - (1 - p) ^ L) * x + (1 - (1 - (1 - p) ^ L)) * (p * x + (1 - p) * y) =
      (1 - (1 - p) ^ (L + 1)) * x + (1 - (1 - (1 - p) ^ (L + 1))) * y := by
  set r := 1 - p with hr
  have hr1 : r ≤ 1 := tsub_le_self
  have hrp : r + p = 1 := tsub_add_cancel_of_le hp
  have h1 : ∀ n : ℕ, r ^ n ≤ 1 := fun n => pow_le_one₀ zero_le hr1
  have e1 : ∀ n : ℕ, 1 - (1 - r ^ n) = r ^ n := fun n =>
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (h1 n)
  have e2 : 1 - r ^ (L + 1) = (1 - r ^ L) + r ^ L * p := by
    refine (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (h1 _)) ?_).symm
    rw [add_assoc, pow_succ, ← mul_add, add_comm p r, hrp, mul_one, tsub_add_cancel_of_le (h1 L)]
  rw [e1, e1, e2, pow_succ]
  ring

/-- Composition: one more silent call after a skip of length `L`. -/
lemma Sk_T0 (hε : 0 < εt) (η : ℕ → ℝ) (u L : ℕ) (φ : St → ENNReal) :
    EqI Dh (Sk D Dh εt η u L (T D Dh εt η u 0 φ)) (Sk D Dh εt η u (L + 1) φ) := by
  intro σ hσ
  have hp1 := pr_le_one D Dh εt hε η u (σ.c u)
  have eS : ∀ ψ : St → ENNReal, Sk D Dh εt η u (L + 1) ψ σ =
      B D Dh u 0 (fun c => 1 - (1 - pr D Dh εt η u c) ^ (L + 1)) ψ σ := fun ψ => by
    simp [Sk]
  by_cases hf : σ.f u = true
  · have h1 : ∀ (M : ℕ) (ψ : St → ENNReal), Sk D Dh εt η u M ψ σ = ψ σ := fun M ψ => by
      unfold Sk B; simp [hf]
    rw [h1, h1]
    unfold T B; simp [hf]
  by_cases hL : L = 0
  · subst hL
    rw [eS]
    unfold Sk T B
    simp only [if_true, if_neg hf, add_zero, zero_add, pow_one]
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hp1]
  rw [eS]
  have hff : σ.f u = false := by simpa using hf
  have ft : (br D Dh u 0 true σ).f u = true := by
    rw [br_neg D Dh u 0 true σ hf]; simp
  have ff : (br D Dh u 0 false σ).f u = false := by
    rw [br_neg D Dh u 0 false σ hf]; simp
  have ff' : ¬ (br D Dh u 0 false σ).f u = true := by rw [ff]; simp
  have fc : (br D Dh u 0 false σ).c u = σ.c u := by
    rw [br_neg D Dh u 0 false σ hf]; simp
  have bff : br D Dh u 0 false (br D Dh u 0 false σ) = br D Dh u 0 false σ := by
    rw [br_neg D Dh u 0 false _ ff', fc, br_neg D Dh u 0 false σ hf]
    simp [Bool.or_assoc]
  have bft : br D Dh u 0 true (br D Dh u 0 false σ) = br D Dh u 0 true σ := by
    rw [br_neg D Dh u 0 true _ ff', fc, br_neg D Dh u 0 false σ hf,
      br_neg D Dh u 0 true σ hf]
    simp only [St.mk.injEq, Function.update_idem, add_zero, Function.update_self, true_and]
    by_cases hc : (Dh : ℝ) ≤ σ.c u
    · simp [hσ u hff hc]
    · simp [hc]
  have t1 : T D Dh εt η u 0 φ (br D Dh u 0 true σ) = φ (br D Dh u 0 true σ) := by
    unfold T B; rw [if_pos ft]
  have t0 : T D Dh εt η u 0 φ (br D Dh u 0 false σ) =
      pr D Dh εt η u (σ.c u) * φ (br D Dh u 0 true σ) +
      (1 - pr D Dh εt η u (σ.c u)) * φ (br D Dh u 0 false σ) := by
    unfold T B
    rw [if_neg ff', bff, bft, fc]
    simp only [add_zero]
  unfold Sk B
  rw [if_neg hL, if_neg hf, if_neg hf, t1, t0]
  exact ennreal_comp _ _ _ hp1 L

/- `Pend` manipulations. -/

lemma Pend_update_of_not_mem (η : ℕ → ℝ) (m : ℕ → ℕ) (u k : ℕ) (vs : List ℕ) (h : u ∉ vs)
    (φ : St → ENNReal) :
    Pend D Dh εt η (Function.update m u k) vs φ = Pend D Dh εt η m vs φ := by
  induction vs with
  | nil => rfl
  | cons w vs ih =>
    rw [List.mem_cons, not_or] at h
    show Sk D Dh εt η w (Function.update m u k w) (Pend D Dh εt η (Function.update m u k) vs φ)
      = Sk D Dh εt η w (m w) (Pend D Dh εt η m vs φ)
    rw [Function.update_of_ne (Ne.symm h.1), ih h.2]

lemma Pend_extract (η : ℕ → ℝ) (m : ℕ → ℕ) (u : ℕ) (vs : List ℕ) (hu : u ∈ vs)
    (nd : vs.Nodup) (φ : St → ENNReal) :
    Pend D Dh εt η m vs φ =
      Sk D Dh εt η u (m u) (Pend D Dh εt η (Function.update m u 0) vs φ) := by
  induction vs with
  | nil => simp at hu
  | cons w vs ih =>
    rw [List.nodup_cons] at nd
    show Sk D Dh εt η w (m w) (Pend D Dh εt η m vs φ) = Sk D Dh εt η u (m u)
      (Sk D Dh εt η w (Function.update m u 0 w) (Pend D Dh εt η (Function.update m u 0) vs φ))
    by_cases h : w = u
    · subst h
      have : ∀ ψ, Sk D Dh εt η w 0 ψ = ψ := fun ψ => by funext σ; simp [Sk]
      rw [Function.update_self, this, Pend_update_of_not_mem D Dh εt η m w 0 vs nd.1]
    · have hu' : u ∈ vs := by
        rcases List.mem_cons.1 hu with e | e
        · exact absurd e.symm h
        · exact e
      rw [Function.update_of_ne h, ih hu' nd.2, Sk_Sk_comm D Dh εt η w u _ _ h]

lemma Pend_T0 (hε : 0 < εt) (η : ℕ → ℝ) (m : ℕ → ℕ) (u : ℕ) (vs : List ℕ) (hu : u ∈ vs)
    (nd : vs.Nodup) (φ : St → ENNReal) :
    EqI Dh (Pend D Dh εt η m vs (T D Dh εt η u 0 φ))
      (Pend D Dh εt η (Function.update m u (m u + 1)) vs φ) := by
  induction vs with
  | nil => simp at hu
  | cons w vs ih =>
    rw [List.nodup_cons] at nd
    by_cases h : w = u
    · subst h
      have e : Pend D Dh εt η m vs (T D Dh εt η w 0 φ) =
          T D Dh εt η w 0 (Pend D Dh εt η m vs φ) := by
        have : ∀ vs : List ℕ, w ∉ vs → Pend D Dh εt η m vs (T D Dh εt η w 0 φ) =
            T D Dh εt η w 0 (Pend D Dh εt η m vs φ) := by
          intro vs
          induction vs with
          | nil => intro _; rfl
          | cons z zs ih2 =>
            intro hz
            rw [List.mem_cons, not_or] at hz
            show Sk D Dh εt η z (m z) (Pend D Dh εt η m zs (T D Dh εt η w 0 φ)) =
              T D Dh εt η w 0 (Sk D Dh εt η z (m z) (Pend D Dh εt η m zs φ))
            rw [ih2 hz.2, Sk_T_comm D Dh εt η z w _ _ (Ne.symm hz.1)]
        exact this vs nd.1
      intro σ hσ
      show Sk D Dh εt η w (m w) (Pend D Dh εt η m vs (T D Dh εt η w 0 φ)) σ =
        Sk D Dh εt η w (Function.update m w (m w + 1) w)
          (Pend D Dh εt η (Function.update m w (m w + 1)) vs φ) σ
      rw [e, Function.update_self, Pend_update_of_not_mem D Dh εt η m w _ vs nd.1]
      exact Sk_T0 D Dh εt hε η w (m w) _ σ hσ
    · have hu' : u ∈ vs := by
        rcases List.mem_cons.1 hu with e | e
        · exact absurd e.symm h
        · exact e
      show EqI Dh (Sk D Dh εt η w (m w) (Pend D Dh εt η m vs (T D Dh εt η u 0 φ)))
        (Sk D Dh εt η w (Function.update m u (m u + 1) w)
          (Pend D Dh εt η (Function.update m u (m u + 1)) vs φ))
      rw [Function.update_of_ne h]
      exact Sk_congr D Dh εt η w _ (ih hu' nd.2)

lemma Pend_S_comm (η : ℕ → ℝ) (m : ℕ → ℕ) (u v : ℕ) (vs : List ℕ) (hu : m u = 0)
    (hv : m v = 0) (φ : St → ENNReal) :
    Pend D Dh εt η m vs (S D Dh εt η true u v φ) =
      S D Dh εt η true u v (Pend D Dh εt η m vs φ) := by
  induction vs with
  | nil => rfl
  | cons w vs ih =>
    show Sk D Dh εt η w (m w) (Pend D Dh εt η m vs (S D Dh εt η true u v φ)) =
      S D Dh εt η true u v (Sk D Dh εt η w (m w) (Pend D Dh εt η m vs φ))
    rw [ih]
    generalize Pend D Dh εt η m vs φ = ψ
    by_cases hw : m w = 0
    · have : ∀ χ, Sk D Dh εt η w (m w) χ = χ := fun χ => by funext σ; simp [Sk, hw]
      rw [this, this]
    have hwu : w ≠ u := fun e => hw (e ▸ hu)
    have hwv : w ≠ v := fun e => hw (e ▸ hv)
    have hk : ∀ χ, Sk D Dh εt η w (m w) χ =
        B D Dh w 0 (fun c => 1 - (1 - pr D Dh εt η w c) ^ (m w)) χ :=
      fun χ => by funext σ; simp [Sk, hw]
    funext σ
    -- the add decision does not depend on detector `w`
    have key : ∀ χ : St → ENNReal, S D Dh εt η true u v χ σ =
        (T D Dh εt η u (if (true && !σ.f u && !σ.f v) then 1 else 0)
          (T D Dh εt η v (if (true && !σ.f u && !σ.f v) then 1 else 0) χ))
          (addH (true && !σ.f u && !σ.f v) u v σ) := fun χ => rfl
    set add := (true && !σ.f u && !σ.f v) with hadd
    set a : ℝ := if add then 1 else 0 with ha
    have comm : Sk D Dh εt η w (m w) (T D Dh εt η u a (T D Dh εt η v a ψ)) =
        T D Dh εt η u a (T D Dh εt η v a (Sk D Dh εt η w (m w) ψ)) := by
      rw [Sk_T_comm D Dh εt η w u _ _ hwu, Sk_T_comm D Dh εt η w v _ _ hwv]
    rw [key, ← comm]
    -- states reached from `σ` by detector `w` keep the flags of `u`, `v`
    have hS : ∀ τ : St, τ.f u = σ.f u → τ.f v = σ.f v →
        S D Dh εt η true u v ψ τ = T D Dh εt η u a (T D Dh εt η v a ψ) (addH add u v τ) := by
      intro τ h1 h2
      have : (true && !τ.f u && !τ.f v) = add := by rw [h1, h2]
      unfold S
      simp only [this]
      rfl
    have hbr : ∀ (b : Bool) (τ : St), br D Dh w 0 b (addH add u v τ) =
        addH add u v (br D Dh w 0 b τ) := by
      intro b τ
      unfold br addH
      by_cases h : τ.f w = true <;> simp [h]
    rw [hk, hk]
    unfold B
    have e1 : (addH add u v σ).f w = σ.f w := rfl
    have e2 : (addH add u v σ).c w = σ.c w := rfl
    rw [e1, e2, hbr, hbr,
      hS _ (br_f_ne D Dh w u 0 true σ hwu.symm) (br_f_ne D Dh w v 0 true σ hwv.symm),
      hS _ (br_f_ne D Dh w u 0 false σ hwu.symm) (br_f_ne D Dh w v 0 false σ hwv.symm),
      hS σ rfl rfl]

/-- The condition that the call numbers of the lex-ordered pairs are the `piPos`. -/
def Good (n : ℕ) (vs : List ℕ) : (ℕ → ℕ) → List (ℕ × ℕ) → Prop
  | k, [] => ∀ u ∈ vs, k u + 1 = n
  | k, p :: l => p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2 ∧ piPos p.1 p.2 = k p.1 + 1 ∧
      piPos p.2 p.1 = k p.2 + 1 ∧
      Good n vs (Function.update (Function.update k p.1 (k p.1 + 1)) p.2 (k p.2 + 1)) l

lemma main_eq (hε : 0 < εt) (η : ℕ → ℝ) (E : Finset (Sym2 ℕ)) (vs : List ℕ) (nd : vs.Nodup)
    (n : ℕ) (φ : St → ENNReal) (l : List (ℕ × ℕ)) :
    ∀ k s : ℕ → ℕ, Good n vs k l → (∀ u, s u ≤ k u + 1) →
      EqI Dh (Pend D Dh εt η (fun u => k u + 1 - s u) vs (V1 D Dh εt η E l φ))
        (V5 D Dh εt η E vs n φ s l) := by
  induction l with
  | nil =>
    intro k s hg _
    have : ∀ (ws : List ℕ), (∀ u ∈ ws, k u + 1 = n) →
        Pend D Dh εt η (fun u => k u + 1 - s u) ws φ =
          Pend D Dh εt η (fun u => n - s u) ws φ := by
      intro ws
      induction ws with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro h
        show Sk D Dh εt η w (k w + 1 - s w) _ = Sk D Dh εt η w (n - s w) _
        rw [h w List.mem_cons_self]
        exact congrArg (Sk D Dh εt η w (n - s w)) (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))
    intro σ _
    exact congrFun (this vs hg) σ
  | cons p l ih =>
    intro k s hg hs
    obtain ⟨u, v⟩ := p
    obtain ⟨hu, hv, huv, hpu, hpv, hg'⟩ := hg
    simp only at hu hv huv hpu hpv hg'
    set k' := Function.update (Function.update k u (k u + 1)) v (k v + 1) with hk'
    have hk'u : k' u = k u + 1 := by
      rw [hk', Function.update_of_ne huv, Function.update_self]
    have hk'v : k' v = k v + 1 := by rw [hk', Function.update_self]
    have hk'o : ∀ w, w ≠ u → w ≠ v → k' w = k w := fun w h1 h2 => by
      rw [hk', Function.update_of_ne h2, Function.update_of_ne h1]
    set m : ℕ → ℕ := fun w => k w + 1 - s w with hm
    have hV1 : V1 D Dh εt η E ((u, v) :: l) φ =
        S D Dh εt η (decide (s(u, v) ∈ E)) u v (V1 D Dh εt η E l φ) := rfl
    rw [hV1]
    by_cases he : s(u, v) ∈ E
    · set s' := Function.update (Function.update s u (piPos u v + 1)) v (piPos v u + 1) with hs'
      have hs'u : s' u = k u + 2 := by
        rw [hs', Function.update_of_ne huv, Function.update_self, hpu]
      have hs'v : s' v = k v + 2 := by rw [hs', Function.update_self, hpv]
      have hs'o : ∀ w, w ≠ u → w ≠ v → s' w = s w := fun w h1 h2 => by
        rw [hs', Function.update_of_ne h2, Function.update_of_ne h1]
      have hle : ∀ w, s' w ≤ k' w + 1 := by
        intro w
        by_cases h1 : w = u
        · rw [h1, hs'u, hk'u]
        by_cases h2 : w = v
        · rw [h2, hs'v, hk'v]
        rw [hs'o w h1 h2, hk'o w h1 h2]; exact hs w
      have IH := ih k' s' hg' hle
      have hV5 : V5 D Dh εt η E vs n φ s ((u, v) :: l) =
          Sk D Dh εt η u (piPos u v - s u) (Sk D Dh εt η v (piPos v u - s v)
            (S D Dh εt η true u v (V5 D Dh εt η E vs n φ s' l))) := by
        show (if s(u, v) ∈ E then _ else _) = _
        rw [if_pos he]
      rw [hV5, decide_eq_true he]
      set m0 := Function.update (Function.update m u 0) v 0 with hm0
      have h0u : m0 u = 0 := by rw [hm0, Function.update_of_ne huv, Function.update_self]
      have h0v : m0 v = 0 := by rw [hm0, Function.update_self]
      have hm' : (fun w => k' w + 1 - s' w) = m0 := by
        funext w
        by_cases h1 : w = u
        · rw [h1, h0u, hs'u, hk'u]; omega
        by_cases h2 : w = v
        · rw [h2, h0v, hs'v, hk'v]; omega
        rw [hs'o w h1 h2, hk'o w h1 h2, hm0, Function.update_of_ne h2, Function.update_of_ne h1]
      rw [Pend_extract D Dh εt η m u vs hu nd,
        Pend_extract D Dh εt η (Function.update m u 0) v vs hv nd,
        Function.update_of_ne huv.symm, ← hm0, Pend_S_comm D Dh εt η m0 u v vs h0u h0v]
      have a1 : m u = piPos u v - s u := by rw [hpu]
      have a2 : m v = piPos v u - s v := by rw [hpv]
      rw [a1, a2]
      rw [hm'] at IH
      exact Sk_congr D Dh εt η u _ (Sk_congr D Dh εt η v _ (S_congr D Dh εt η true u v IH))
    · have hle : ∀ w, s w ≤ k' w + 1 := by
        intro w
        by_cases h1 : w = u
        · rw [h1, hk'u]; have := hs u; omega
        by_cases h2 : w = v
        · rw [h2, hk'v]; have := hs v; omega
        rw [hk'o w h1 h2]; exact hs w
      have IH := ih k' s hg' hle
      have hV5 : V5 D Dh εt η E vs n φ s ((u, v) :: l) = V5 D Dh εt η E vs n φ s l := by
        show (if s(u, v) ∈ E then _ else _) = _
        rw [if_neg he]
      have hS : S D Dh εt η (decide (s(u, v) ∈ E)) u v (V1 D Dh εt η E l φ) =
          T D Dh εt η u 0 (T D Dh εt η v 0 (V1 D Dh εt η E l φ)) := by
        funext σ
        unfold S
        simp [he, addH]
      rw [hV5, hS]
      intro σ hσ
      rw [Pend_T0 D Dh εt hε η m u vs hu nd _ σ hσ,
        Pend_T0 D Dh εt hε η _ v vs hv nd _ σ hσ]
      have hm' : Function.update (Function.update m u (m u + 1)) v
          (Function.update m u (m u + 1) v + 1) = fun w => k' w + 1 - s w := by
        funext w
        by_cases h2 : w = v
        · rw [h2, Function.update_self, Function.update_of_ne huv.symm, hk'v]
          have := hs v
          simp only [hm]; omega
        rw [Function.update_of_ne h2]
        by_cases h1 : w = u
        · rw [h1, Function.update_self, hk'u]
          have := hs u
          simp only [hm]; omega
        rw [Function.update_of_ne h1, hk'o w h1 h2]
      rw [hm']
      exact IH σ hσ

end

end NodeStableProj.Dev.B1law
end

section
/-! Lemma B.1, first conjunct: Algorithm 5 and Algorithm 1 have the same output law. -/

open MeasureTheory

namespace NodeStableProj.Dev.B1law
open NodeStableProj.Main PrivLearn.Generic

local instance instMSFinsetSym2 : MeasurableSpace (Finset (Sym2 ℕ)) := ⊤

local instance : DiscreteMeasurableSpace (Finset (Sym2 ℕ)) := ⟨fun _ => trivial⟩

local instance instMSSt : MeasurableSpace St :=
  MeasurableSpace.comap (fun σ : St => (σ.c, σ.f, σ.H, σ.bad)) inferInstance

section meas
variable {α : Type*} [MeasurableSpace α]

lemma meas_toProd : Measurable (fun σ : St => (σ.c, σ.f, σ.H, σ.bad)) :=
  comap_measurable _

lemma meas_c (u : ℕ) : Measurable (fun σ : St => σ.c u) :=
  (measurable_pi_apply u).comp (measurable_fst.comp meas_toProd)

lemma meas_f (u : ℕ) : Measurable (fun σ : St => σ.f u) :=
  (measurable_pi_apply u).comp (measurable_fst.comp (measurable_snd.comp meas_toProd))

lemma meas_cc : Measurable (fun σ : St => σ.c) := measurable_fst.comp meas_toProd

lemma meas_ff : Measurable (fun σ : St => σ.f) :=
  measurable_fst.comp (measurable_snd.comp meas_toProd)

lemma meas_H : Measurable (fun σ : St => σ.H) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp meas_toProd))

lemma meas_bad : Measurable (fun σ : St => σ.bad) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp meas_toProd))

lemma meas_mk {c : α → ℕ → ℝ} {f : α → ℕ → Bool} {H : α → Finset (Sym2 ℕ)} {b : α → Bool}
    (hc : Measurable c) (hf : Measurable f) (hH : Measurable H) (hb : Measurable b) :
    Measurable (fun x => St.mk (c x) (f x) (H x) (b x)) :=
  measurable_comap_iff.2 (hc.prodMk (hf.prodMk (hH.prodMk hb)))

lemma meas_update {γ : Type*} [MeasurableSpace γ] {g : α → ℕ → γ} {x : α → γ} (u : ℕ)
    (hg : Measurable g) (hx : Measurable x) :
    Measurable (fun a => Function.update (g a) u (x a)) := by
  refine measurable_pi_iff.2 fun w => ?_
  by_cases h : w = u
  · subst h; simpa using hx
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply w).comp hg

lemma meas_bool2 (op : Bool → Bool → Bool) {a b : α → Bool} (ha : Measurable a)
    (hb : Measurable b) : Measurable (fun x => op (a x) (b x)) :=
  (measurable_of_countable (fun p : Bool × Bool => op p.1 p.2)).comp (ha.prodMk hb)

lemma meas_not {a : α → Bool} (ha : Measurable a) : Measurable (fun x => !(a x)) :=
  (measurable_of_countable (fun b : Bool => !b)).comp ha

lemma meas_dec {p : α → Prop} [DecidablePred p] (h : MeasurableSet {x | p x}) :
    Measurable (fun x => decide (p x)) := by
  refine measurable_to_bool ?_
  have : (fun x => decide (p x)) ⁻¹' {true} = {x | p x} := by ext; simp
  rw [this]; exact h

lemma meas_br (D Dh u : ℕ) {a : α → ℝ} {b : α → Bool} {g : α → St} (ha : Measurable a)
    (hb : Measurable b) (hg : Measurable g) :
    Measurable (fun x => br D Dh u (a x) (b x) (g x)) := by
  unfold br
  have hc : Measurable (fun x => (g x).c u + a x) := ((meas_c u).comp hg).add ha
  refine Measurable.ite ?_ hg ?_
  · exact ((meas_f u).comp hg) (measurableSet_singleton true)
  refine meas_mk (meas_update u (meas_cc.comp hg) hc) (meas_update u (meas_ff.comp hg) hb)
    (meas_H.comp hg) ?_
  refine meas_bool2 or (meas_bool2 or (meas_bad.comp hg) (meas_bool2 and hb ?_))
    (meas_bool2 and (meas_not hb) ?_)
  · exact meas_dec (measurableSet_lt hc measurable_const)
  · exact meas_dec (measurableSet_le measurable_const hc)

lemma meas_addH (u v : ℕ) {b : α → Bool} {g : α → St} (hb : Measurable b) (hg : Measurable g) :
    Measurable (fun x => addH (b x) u v (g x)) := by
  unfold addH
  refine meas_mk (meas_cc.comp hg) (meas_ff.comp hg) ?_ (meas_bad.comp hg)
  refine Measurable.ite (hb (measurableSet_singleton true)) ?_ (meas_H.comp hg)
  exact (measurable_of_countable (fun H : Finset (Sym2 ℕ) => insert s(u, v) H)).comp
    (meas_H.comp hg)

end meas

/- Invariant preservation and integrals of one operation. -/

lemma meas_halfline (ν : Measure ℝ) [SFinite ν] (t : ℝ) :
    Measurable (fun z : ℝ × ℝ => ν {x | t + z.1 < z.2 + x}) := by
  have hs : MeasurableSet {q : (ℝ × ℝ) × ℝ | t + q.1.1 < q.1.2 + q.2} :=
    measurableSet_lt (measurable_const.add (measurable_fst.comp measurable_fst))
      ((measurable_snd.comp measurable_fst).add measurable_snd)
  exact measurable_measure_prodMk_left (ν := ν) hs

variable (D Dh : ℕ) (εt : ℝ)

noncomputable def test (η : ℕ → ℝ) (u : ℕ) (a x : ℝ) (σ : St) : St :=
  br D Dh u a (decide (tau D Dh + η u < σ.c u + a + x)) σ

noncomputable def skipOp (η : ℕ → ℝ) (u L : ℕ) (U : ℝ) (σ : St) : St :=
  if L = 0 then { σ with bad := σ.bad || (!σ.f u && decide ((Dh : ℝ) ≤ σ.c u)) }
  else br D Dh u 0 (decide (geomOfUniform (pr D Dh εt η u (σ.c u)).toReal U ≤ L)) σ

lemma test_inv (η : ℕ → ℝ) (u : ℕ) (a x : ℝ) (σ : St) (h : Inv Dh σ) :
    Inv Dh (test D Dh η u a x σ) := br_inv D Dh u a _ σ h

lemma skip0 (η : ℕ → ℝ) (u : ℕ) (U : ℝ) (σ : St) (h : Inv Dh σ) :
    skipOp D Dh εt η u 0 U σ = σ := by
  unfold skipOp
  rw [if_pos rfl]
  have : (σ.bad || (!σ.f u && decide ((Dh : ℝ) ≤ σ.c u))) = σ.bad := by
    by_cases hf : σ.f u = true
    · simp [hf]
    by_cases hc : (Dh : ℝ) ≤ σ.c u
    · simp [h u (by simpa using hf) hc]
    · simp [hc]
  rw [this]

lemma skip_inv (η : ℕ → ℝ) (u L : ℕ) (U : ℝ) (σ : St) (h : Inv Dh σ) :
    Inv Dh (skipOp D Dh εt η u L U σ) := by
  by_cases hL : L = 0
  · subst hL; rw [skip0 D Dh εt η u U σ h]; exact h
  · unfold skipOp; rw [if_neg hL]; exact br_inv D Dh u 0 _ σ h

lemma int_dec {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (p : X → Prop) [DecidablePred p] (hp : MeasurableSet {x | p x}) (f : Bool → ENNReal) :
    ∫⁻ x, f (decide (p x)) ∂μ = μ {x | p x} * f true + (1 - μ {x | p x}) * f false := by
  have e : (fun x => f (decide (p x))) = fun x =>
      {x | p x}.indicator (fun _ => f true) x + {x | p x}ᶜ.indicator (fun _ => f false) x := by
    funext x
    by_cases h : p x <;> simp [h]
  rw [e, lintegral_add_left (measurable_const.indicator hp),
    lintegral_indicator_const hp, lintegral_indicator_const hp.compl, prob_compl_eq_one_sub hp,
    mul_comm, mul_comm (f false)]

lemma lap4 (hε : 0 < εt) : IsProbabilityMeasure (laplace (4 / εt)) :=
  NodeStableProj.Dev.Lap.lap_prob _ (by positivity)

lemma int_test (hε : 0 < εt) (η : ℕ → ℝ) (u : ℕ) (a : ℝ) (ψ : St → ENNReal) (σ : St) :
    ∫⁻ x, ψ (test D Dh η u a x σ) ∂laplace (4 / εt) = T D Dh εt η u a ψ σ := by
  have := lap4 εt hε
  unfold T B test
  by_cases hf : σ.f u = true
  · simp only [br_pos D Dh u a _ σ hf, if_pos hf, lintegral_const, measure_univ, mul_one]
  rw [if_neg hf]
  have hm : MeasurableSet {x | tau D Dh + η u < σ.c u + a + x} :=
    measurableSet_lt measurable_const (measurable_const.add measurable_id)
  exact int_dec (laplace (4 / εt)) (fun x => tau D Dh + η u < σ.c u + a + x) hm
    (fun b => ψ (br D Dh u a b σ))

lemma geom_le (p U : ℝ) (L : ℕ) :
    geomOfUniform p U ≤ L ↔
      (∃ j, j ≤ L ∧ (1 ≤ j ∧ U ≤ 1 - (1 - p) ^ j)) ∨ ∀ j, ¬ (1 ≤ j ∧ U ≤ 1 - (1 - p) ^ j) := by
  unfold geomOfUniform
  set s : Set ℕ := {j : ℕ | 1 ≤ j ∧ U ≤ 1 - (1 - p) ^ j} with hs
  have hmem : ∀ j, j ∈ s ↔ (1 ≤ j ∧ U ≤ 1 - (1 - p) ^ j) := fun j => Iff.rfl
  simp only [← hmem]
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  constructor
  · intro hl
    exact Or.inl ⟨sInf s, hl, Nat.sInf_mem h⟩
  · rintro (⟨j, hj, hjs⟩ | h2)
    · exact (Nat.sInf_le hjs).trans hj
    · obtain ⟨j, hj⟩ := h
      exact absurd hj (h2 j)

lemma meas_geom {α : Type*} [MeasurableSpace α] {p U : α → ℝ} (hp : Measurable p)
    (hU : Measurable U) (L : ℕ) : MeasurableSet {x | geomOfUniform (p x) (U x) ≤ L} := by
  simp only [geom_le]
  have h : ∀ j : ℕ, MeasurableSet {x | 1 ≤ j ∧ U x ≤ 1 - (1 - p x) ^ j} := fun j =>
    (MeasurableSet.const _).inter
      (measurableSet_le hU (measurable_const.sub ((measurable_const.sub hp).pow_const j)))
  refine measurableSet_setOf.2 (Measurable.or ?_ ?_)
  · exact Measurable.exists fun j => Measurable.and measurable_const (measurableSet_setOf.1 (h j))
  · exact Measurable.forall fun j => (measurableSet_setOf.1 (h j)).not

lemma unif_geom (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (L : ℕ) (hL : 1 ≤ L) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) {U | geomOfUniform p U ≤ L} =
      ENNReal.ofReal (1 - (1 - p) ^ L) := by
  set q := 1 - (1 - p) ^ L with hq
  have hr0 : 0 ≤ 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hq1 : q ≤ 1 := by
    have := pow_nonneg hr0 L
    linarith
  have hae : {U : ℝ | geomOfUniform p U ≤ L} =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Set.Iic q := by
    have h1 : ∀ᵐ U ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), U ≠ 1 :=
      ae_restrict_of_ae (by
        rw [ae_iff]
        simp)
    have h2 : ∀ᵐ U ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), U ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [h1, h2] with U hU1 hU
    have hU' : U < 1 := lt_of_le_of_ne hU.2 hU1
    refine propext ?_
    show geomOfUniform p U ≤ L ↔ U ≤ q
    rw [geom_le]
    constructor
    · rintro (⟨j, hj, _, h⟩ | h)
      · have : (1 - p) ^ L ≤ (1 - p) ^ j := pow_le_pow_of_le_one hr0 hr1.le hj
        linarith
      · exfalso
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - U by linarith) hr1
        refine h (n + 1) ⟨by omega, ?_⟩
        have : (1 - p) ^ (n + 1) ≤ (1 - p) ^ n :=
          pow_le_pow_of_le_one hr0 hr1.le (by omega)
        linarith
    · intro h
      exact Or.inl ⟨L, le_rfl, hL, h⟩
  rw [measure_congr hae, Measure.restrict_apply measurableSet_Iic]
  have : Set.Iic q ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 q := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hq1⟩
  rw [this, Real.volume_Icc, sub_zero]

instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

lemma pr_pos (hε : 0 < εt) (η : ℕ → ℝ) (u : ℕ) (c : ℝ) : 0 < pr D Dh εt η u c := by
  have hs : {x : ℝ | tau D Dh + η u < c + x} = Set.Ioi (tau D Dh + η u - c) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  unfold pr laplace
  rw [hs, pos_iff_ne_zero, Ne, withDensity_apply_eq_zero (by fun_prop)]
  have : {x : ℝ | ENNReal.ofReal (Real.exp (-|x| / (4 / εt)) / (2 * (4 / εt))) ≠ 0} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have : 0 < 4 / εt := by positivity
    positivity
  rw [this, Set.univ_inter, Real.volume_Ioi]
  simp

lemma int_skip (hε : 0 < εt) (η : ℕ → ℝ) (u L : ℕ) (ψ : St → ENNReal) (σ : St)
    (hσ : Inv Dh σ) (hψ : Measurable ψ) :
    ∫⁻ x, ψ (skipOp D Dh εt η u L x.2 σ)
        ∂((laplace (4 / εt)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
      = Sk D Dh εt η u L ψ σ := by
  have := lap4 εt hε
  by_cases hL : L = 0
  · subst hL
    simp only [skip0 D Dh εt η u _ σ hσ, lintegral_const, measure_univ, mul_one]
    simp [Sk]
  have hm : Measurable (fun U => ψ (skipOp D Dh εt η u L U σ)) := by
    unfold skipOp
    simp only [if_neg hL]
    exact hψ.comp (meas_br D Dh u measurable_const
      (meas_dec (meas_geom measurable_const measurable_id L)) measurable_const)
  have hmar : ∫⁻ x, ψ (skipOp D Dh εt η u L x.2 σ)
        ∂((laplace (4 / εt)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
      = ∫⁻ U, ψ (skipOp D Dh εt η u L U σ) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (measurePreserving_snd (μ := laplace (4 / εt))
      (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).lintegral_comp hm
  rw [hmar]
  unfold skipOp Sk B
  simp only [if_neg hL]
  by_cases hf : σ.f u = true
  · simp only [br_pos D Dh u 0 _ σ hf, if_pos hf, lintegral_const, measure_univ, mul_one]
  rw [if_neg hf]
  set p := pr D Dh εt η u (σ.c u) with hp
  have hp1 : p ≤ 1 := pr_le_one D Dh εt hε η u _
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos (pr_pos D Dh εt hε η u _).ne' hpt
  have hpr1 : p.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hp1
    simpa using this
  have hset : MeasurableSet {U | geomOfUniform p.toReal U ≤ L} :=
    meas_geom measurable_const measurable_id L
  have hval : (volume.restrict (Set.Icc (0 : ℝ) 1)) {U | geomOfUniform p.toReal U ≤ L}
      = 1 - (1 - p) ^ L := by
    rw [unif_geom _ hpr0 hpr1 L (by omega), ENNReal.ofReal_sub _ (pow_nonneg (by linarith) L),
      ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_sub _ hpr0.le, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hpt]
  rw [← hval]
  exact int_dec _ (fun U => geomOfUniform p.toReal U ≤ L) hset (fun b => ψ (br D Dh u 0 b σ))

/- Measurability of the abstract operations in the state. -/

lemma meas_B (u : ℕ) (a : ℝ) {q : ℝ → ENNReal} (hq : Measurable q) {ψ : St → ENNReal}
    (hψ : Measurable ψ) : Measurable (B D Dh u a q ψ) := by
  unfold B
  have hq' : Measurable (fun σ : St => q (σ.c u)) := hq.comp (meas_c u)
  refine Measurable.ite ((meas_f u) (measurableSet_singleton true)) hψ ?_
  exact (hq'.mul (hψ.comp (meas_br D Dh u measurable_const measurable_const measurable_id))).add
    ((measurable_const.sub hq').mul
      (hψ.comp (meas_br D Dh u measurable_const measurable_const measurable_id)))

/- Coordinates. -/

variable {V : Finset ℕ} {N : ℕ}

def cd (u0 : ↥V) (hN : 0 < N) (u j : ℕ) : ↥V × Fin N :=
  (if h : u ∈ V then ⟨u, h⟩ else u0, if h : j < N then ⟨j, h⟩ else ⟨0, hN⟩)

lemma cd_inj (u0 : ↥V) (hN : 0 < N) (u j u' j' : ℕ) (hu : u ∈ V) (hu' : u' ∈ V) (hj : j < N)
    (hj' : j' < N) (h : cd u0 hN u j = cd u0 hN u' j') : u = u' ∧ j = j' := by
  unfold cd at h
  rw [dif_pos hu, dif_pos hu', dif_pos hj, dif_pos hj', Prod.mk.injEq, Subtype.mk.injEq,
    Fin.mk.injEq] at h
  exact h

lemma cd_snd (u0 : ↥V) (hN : 0 < N) (u j : ℕ) (hj : j < N) :
    ((cd u0 hN u j).2 : ℕ) = j := by
  simp [cd, hj]

def cnt (u : ℕ) (l : List (ℕ × ℕ)) : ℕ := l.countP (fun p => decide (p.1 = u ∨ p.2 = u))

lemma cnt_cons (u : ℕ) (p : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    cnt u (p :: l) = cnt u l + (if p.1 = u ∨ p.2 = u then 1 else 0) := by
  simp [cnt, List.countP_cons]

def bump (k : ℕ → ℕ) (u v d : ℕ) : ℕ → ℕ :=
  Function.update (Function.update k u (k u + d)) v (k v + d)

lemma bump_apply (k : ℕ → ℕ) (u v d w : ℕ) (h : u ≠ v) :
    bump k u v d w = k w + (if u = w ∨ v = w then d else 0) := by
  unfold bump
  by_cases h2 : w = v
  · subst h2; simp
  rw [Function.update_of_ne h2]
  by_cases h1 : w = u
  · subst h1; simp
  rw [Function.update_of_ne h1, if_neg (by tauto), add_zero]

/- Algorithm 1. -/

section alg1
variable (u0 : ↥V) (hN : 0 < N) (η : (↥V → Fin N → ℝ) → ℕ → ℝ) (E : Finset (Sym2 ℕ))

noncomputable def op1u (u v j : ℕ) : Op ↥V (Fin N) ℝ (St × ℝ) :=
  ⟨cd u0 hN u j, fun ω b x =>
    let add : Bool := decide (s(u, v) ∈ E) && !b.1.f u && !b.1.f v
    let a : ℝ := if add then 1 else 0
    (test D Dh (η ω) u a x (addH add u v b.1), a)⟩

noncomputable def op1v (v j : ℕ) : Op ↥V (Fin N) ℝ (St × ℝ) :=
  ⟨cd u0 hN v j, fun ω b x => (test D Dh (η ω) v b.2 x b.1, b.2)⟩

noncomputable def ops1 : (ℕ → ℕ) → List (ℕ × ℕ) → List (Op ↥V (Fin N) ℝ (St × ℝ))
  | _, [] => []
  | k, p :: l => op1u D Dh u0 hN η E p.1 p.2 (k p.1 + 1) ::
      op1v D Dh u0 hN η p.2 (k p.2 + 1) :: ops1 (bump k p.1 p.2 1) l

def PairsOK (V : Finset ℕ) (l : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ l, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2

lemma ops1_coords (l : List (ℕ × ℕ)) (hl : PairsOK V l) : ∀ k : ℕ → ℕ,
    ∀ o ∈ ops1 D Dh u0 hN η E k l, ∃ u j, o.i = cd u0 hN u j ∧ u ∈ V ∧ k u < j ∧
      j ≤ k u + cnt u l := by
  induction l with
  | nil => intro k o ho; simp [ops1] at ho
  | cons p l ih =>
    intro k o ho
    obtain ⟨h1, h2, h12⟩ := hl p List.mem_cons_self
    simp only [ops1, List.mem_cons] at ho
    rcases ho with rfl | rfl | ho
    · refine ⟨p.1, k p.1 + 1, rfl, h1, by omega, ?_⟩
      rw [cnt_cons, if_pos (Or.inl rfl)]; omega
    · refine ⟨p.2, k p.2 + 1, rfl, h2, by omega, ?_⟩
      rw [cnt_cons, if_pos (Or.inr rfl)]; omega
    · obtain ⟨u, j, e, hu, hlt, hle⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ o ho
      rw [bump_apply k _ _ _ _ h12] at hlt hle
      refine ⟨u, j, e, hu, by omega, ?_⟩
      rw [cnt_cons]; omega

lemma ops1_nodup (l : List (ℕ × ℕ)) (hl : PairsOK V l) : ∀ k : ℕ → ℕ,
    (∀ w ∈ V, k w + cnt w l < N) → ((ops1 D Dh u0 hN η E k l).map Op.i).Nodup := by
  induction l with
  | nil => intro k _; simp [ops1]
  | cons p l ih =>
    intro k hk
    obtain ⟨h1, h2, h12⟩ := hl p List.mem_cons_self
    have hl' : PairsOK V l := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hk1 := hk p.1 h1
    have hk2 := hk p.2 h2
    rw [cnt_cons, if_pos (Or.inl rfl)] at hk1
    rw [cnt_cons, if_pos (Or.inr rfl)] at hk2
    have hk' : ∀ w ∈ V, bump k p.1 p.2 1 w + cnt w l < N := by
      intro w hw
      have := hk w hw
      rw [cnt_cons] at this
      rw [bump_apply k _ _ _ _ h12]; omega
    have key : ∀ w j, w ∈ V → j < N → j ≤ bump k p.1 p.2 1 w →
        cd u0 hN w j ∉ (ops1 D Dh u0 hN η E (bump k p.1 p.2 1) l).map Op.i := by
      intro w j hw hj hjle hmem
      obtain ⟨o, ho, e⟩ := List.mem_map.1 hmem
      obtain ⟨u, j', e', hu, hlt, hle⟩ := ops1_coords D Dh u0 hN η E l hl' _ o ho
      have := hk' u hu
      obtain ⟨rfl, rfl⟩ := cd_inj u0 hN u j' w j hu hw (by omega) hj (e'.symm.trans e)
      omega
    simp only [ops1, List.map_cons, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨?_, ?_⟩, ?_, ih hl' _ hk'⟩
    · intro e
      exact h12 (cd_inj u0 hN _ _ _ _ h1 h2 (by omega) (by omega) e).1
    · refine key _ _ h1 (by omega) ?_
      rw [bump_apply k _ _ _ _ h12, if_pos (Or.inl rfl)]
    · refine key _ _ h2 (by omega) ?_
      rw [bump_apply k _ _ _ _ h12, if_pos (Or.inr rfl)]

lemma ops1_F (l : List (ℕ × ℕ)) (hl : PairsOK V l) (i : ↥V × Fin N)
    (hi : ∀ ω x, η (upd ω i x) = η ω) : ∀ k : ℕ → ℕ,
    ∀ o ∈ ops1 D Dh u0 hN η E k l, Ind i o.F := by
  induction l with
  | nil => intro k o ho; simp [ops1] at ho
  | cons p l ih =>
    intro k o ho
    simp only [ops1, List.mem_cons] at ho
    rcases ho with rfl | rfl | ho
    · intro ω x; unfold op1u; simp only [hi]
    · intro ω x; unfold op1v; simp only [hi]
    · exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ o ho

lemma meas_test {α : Type*} [MeasurableSpace α] (u : ℕ) {e : α → ℕ → ℝ} {a x : α → ℝ}
    {g : α → St} (he : Measurable e) (ha : Measurable a) (hx : Measurable x)
    (hg : Measurable g) : Measurable (fun z => test D Dh (e z) u (a z) (x z) (g z)) := by
  unfold test
  refine meas_br D Dh u ha (meas_dec ?_) hg
  exact measurableSet_lt (measurable_const.add ((measurable_pi_apply u).comp he))
    ((((meas_c u).comp hg).add ha).add hx)

lemma ops1_meas (hη : Measurable η) (l : List (ℕ × ℕ)) : ∀ k : ℕ → ℕ,
    ∀ o ∈ ops1 D Dh u0 hN η E k l, OpMeas o := by
  induction l with
  | nil => intro k o ho; simp [ops1] at ho
  | cons p l ih =>
    intro k o ho
    simp only [ops1, List.mem_cons] at ho
    have hs : Measurable (fun z : ((↥V → Fin N → ℝ) × (St × ℝ)) × ℝ => z.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have he : Measurable (fun z : ((↥V → Fin N → ℝ) × (St × ℝ)) × ℝ => η z.1.1) :=
      hη.comp (measurable_fst.comp measurable_fst)
    rcases ho with rfl | rfl | ho
    · unfold OpMeas op1u
      have hadd : Measurable (fun z : ((↥V → Fin N → ℝ) × (St × ℝ)) × ℝ =>
          decide (s(p.1, p.2) ∈ E) && !z.1.2.1.f p.1 && !z.1.2.1.f p.2) :=
        meas_bool2 and (meas_bool2 and measurable_const (meas_not ((meas_f _).comp hs)))
          (meas_not ((meas_f _).comp hs))
      have ha : Measurable (fun z : ((↥V → Fin N → ℝ) × (St × ℝ)) × ℝ =>
          if (decide (s(p.1, p.2) ∈ E) && !z.1.2.1.f p.1 && !z.1.2.1.f p.2) then (1 : ℝ) else 0) :=
        Measurable.ite (hadd (measurableSet_singleton true)) measurable_const measurable_const
      exact (meas_test D Dh p.1 he ha measurable_snd (meas_addH _ _ hadd hs)).prodMk ha
    · unfold OpMeas op1v
      have ha : Measurable (fun z : ((↥V → Fin N → ℝ) × (St × ℝ)) × ℝ => z.1.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_fst)
      exact (meas_test D Dh p.2 he ha measurable_snd hs).prodMk ha
    · exact ih _ o ho

lemma K1 (hε : 0 < εt) (μ : Fin N → Measure ℝ)
    (hμ : ∀ u j, 1 ≤ j → j < N → μ (cd u0 hN u j).2 = laplace (4 / εt))
    (φ : St → ENNReal) (ω : ↥V → Fin N → ℝ) (l : List (ℕ × ℕ)) (hl : PairsOK V l) :
    ∀ k : ℕ → ℕ, (∀ w ∈ V, k w + cnt w l < N) → ∀ (σ : St) (r : ℝ), Inv Dh σ →
      K μ (ops1 D Dh u0 hN η E k l) (fun _ b => φ b.1) ω (σ, r) =
        V1 D Dh εt (η ω) E l φ σ := by
  induction l with
  | nil => intro k _ σ r _; rfl
  | cons p l ih =>
    intro k hk σ r hσ
    obtain ⟨h1, h2, h12⟩ := hl p List.mem_cons_self
    have hl' : PairsOK V l := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hk1 := hk p.1 h1
    have hk2 := hk p.2 h2
    rw [cnt_cons, if_pos (Or.inl rfl)] at hk1
    rw [cnt_cons, if_pos (Or.inr rfl)] at hk2
    have hk' : ∀ w ∈ V, bump k p.1 p.2 1 w + cnt w l < N := by
      intro w hw
      have := hk w hw
      rw [cnt_cons] at this
      rw [bump_apply k _ _ _ _ h12]; omega
    have IH := ih hl' _ hk'
    set add : Bool := decide (s(p.1, p.2) ∈ E) && !σ.f p.1 && !σ.f p.2 with hadd
    set a : ℝ := if add then 1 else 0 with ha
    have e1 : V1 D Dh εt (η ω) E (p :: l) φ σ =
        T D Dh εt (η ω) p.1 a (T D Dh εt (η ω) p.2 a (V1 D Dh εt (η ω) E l φ))
          (addH add p.1 p.2 σ) := rfl
    rw [e1, ← int_test D Dh εt hε]
    show ∫⁻ x, K μ (op1v D Dh u0 hN η p.2 (k p.2 + 1) ::
        ops1 D Dh u0 hN η E (bump k p.1 p.2 1) l) (fun _ b => φ b.1) ω
          (test D Dh (η ω) p.1 a x (addH add p.1 p.2 σ), a)
        ∂μ (cd u0 hN p.1 (k p.1 + 1)).2 = _
    rw [hμ _ _ (by omega) (by omega)]
    refine lintegral_congr fun x => ?_
    set τ := test D Dh (η ω) p.1 a x (addH add p.1 p.2 σ) with hτ
    have hτi : Inv Dh τ := test_inv D Dh _ _ _ _ _ (addH_inv Dh _ _ _ σ hσ)
    rw [← int_test D Dh εt hε]
    show ∫⁻ y, K μ (ops1 D Dh u0 hN η E (bump k p.1 p.2 1) l) (fun _ b => φ b.1) ω
          (test D Dh (η ω) p.2 a y τ, a)
        ∂μ (cd u0 hN p.2 (k p.2 + 1)).2 = _
    rw [hμ _ _ (by omega) (by omega)]
    refine lintegral_congr fun y => ?_
    exact IH _ _ (test_inv D Dh _ _ _ _ _ hτi)

end alg1

noncomputable def abs1 (st : Alg1State) : St :=
  ⟨fun w => (st.det w).count, fun w => (st.det w).flag, st.H, st.bad⟩

lemma test_inc (η : ℕ → ℝ) (u : ℕ) (a : ℝ) (d : Detector) (noise : ℕ → ℝ) (σ : St)
    (hf : σ.f u = d.flag) (hc : σ.c u = d.count) (h0 : noise 0 = η u) :
    test D Dh η u a (noise (d.calls + 1)) σ =
      ⟨Function.update σ.c u (d.increment (tau D Dh) noise a).count,
       Function.update σ.f u (d.increment (tau D Dh) noise a).flag, σ.H,
       σ.bad || badStep D Dh d (d.increment (tau D Dh) noise a)⟩ := by
  unfold test
  by_cases h : d.flag = true
  · have e : d.increment (tau D Dh) noise a = { d with calls := d.calls + 1 } := by
      unfold Detector.increment; rw [if_pos h]
    have eb : badStep D Dh d { d with calls := d.calls + 1 } = false := by
      simp [badStep, h]
    rw [br_pos D Dh u a _ σ (hf.trans h), e, eb]
    simp only [← hf, ← hc, Function.update_eq_self, Bool.or_false]
  · have e : d.increment (tau D Dh) noise a =
        { count := d.count + a
          flag := decide (tau D Dh + noise 0 < d.count + a + noise (d.calls + 1))
          calls := d.calls + 1 } := by
      unfold Detector.increment; rw [if_neg h]
    rw [br_neg D Dh u a _ σ (by rw [hf]; exact h), e, h0, hc]
    have h' : d.flag = false := by simpa using h
    simp only [St.mk.injEq, true_and]
    unfold badStep
    simp only [h', true_and]
    generalize decide (tau D Dh + η u < d.count + a + noise (d.calls + 1)) = b
    cases b <;> simp [Bool.or_assoc]

lemma inc_calls (τ : ℝ) (noise : ℕ → ℝ) (a : ℝ) (d : Detector) :
    (d.increment τ noise a).calls = d.calls + 1 := by
  unfold Detector.increment; split <;> rfl

lemma step_abs (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (u v : ℕ) (huv : u ≠ v) :
    let add : Bool := decide (s(u, v) ∈ G.E) && !(abs1 st).f u && !(abs1 st).f v
    let a : ℝ := if add then 1 else 0
    abs1 (alg1Step D Dh G ν st (u, v)) =
      test D Dh (fun w => ν w 0) v a (ν v ((st.det v).calls + 1))
        (test D Dh (fun w => ν w 0) u a (ν u ((st.det u).calls + 1))
          (addH add u v (abs1 st))) ∧
    ∀ w, ((alg1Step D Dh G ν st (u, v)).det w).calls =
      bump (fun z => (st.det z).calls) u v 1 w := by
  intro add a
  have hstep : alg1Step D Dh G ν st (u, v) =
      { det := Function.update (Function.update st.det u
            ((st.det u).increment (tau D Dh) (ν u) a)) v
            ((st.det v).increment (tau D Dh) (ν v) a)
        H := if add then insert s(u, v) st.H else st.H
        bad := st.bad || badStep D Dh (st.det u) ((st.det u).increment (tau D Dh) (ν u) a)
          || badStep D Dh (st.det v) ((st.det v).increment (tau D Dh) (ν v) a) } := rfl
  constructor
  · rw [test_inc D Dh (fun w => ν w 0) u a (st.det u) (ν u) (addH add u v (abs1 st)) rfl rfl rfl]
    rw [test_inc D Dh (fun w => ν w 0) v a (st.det v) (ν v) _
      (by simp only [Function.update_of_ne huv.symm]; rfl)
      (by simp only [Function.update_of_ne huv.symm]; rfl) rfl]
    rw [hstep]
    unfold abs1 addH
    simp only [St.mk.injEq, and_true]
    constructor
    · funext w
      simp only [Function.update_apply]
      split_ifs <;> rfl
    · funext w
      simp only [Function.update_apply]
      split_ifs <;> rfl
  · intro w
    rw [hstep, bump_apply _ _ _ _ _ huv]
    simp only [Function.update_apply]
    by_cases h2 : w = v
    · subst h2; simp [inc_calls]
    by_cases h1 : w = u
    · subst h1; simp [h2, inc_calls]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

lemma run1 (G : Graph) (u0 : ↥V) (hN : 0 < N) (ω : ↥V → Fin N → ℝ) (ν : ℕ → ℕ → ℝ)
    (η : (↥V → Fin N → ℝ) → ℕ → ℝ) (hη : η ω = fun w => ν w 0)
    (hν : ∀ u ∈ V, ∀ j < N, ν u j = ω (cd u0 hN u j).1 (cd u0 hN u j).2)
    (l : List (ℕ × ℕ)) (hl : PairsOK V l) :
    ∀ (st : Alg1State) (k : ℕ → ℕ), (∀ w, (st.det w).calls = k w) →
      (∀ w ∈ V, k w + cnt w l < N) → ∀ r : ℝ,
      abs1 (l.foldl (alg1Step D Dh G ν) st) =
        (run (ops1 D Dh u0 hN η G.E k l) (abs1 st, r) ω).1 := by
  induction l with
  | nil => intro st k _ _ r; rfl
  | cons p l ih =>
    intro st k hc hk r
    obtain ⟨u, v⟩ := p
    obtain ⟨h1, h2, h12⟩ := hl (u, v) List.mem_cons_self
    simp only at h1 h2 h12
    have hl' : PairsOK V l := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hk1 := hk u h1
    have hk2 := hk v h2
    rw [cnt_cons, if_pos (Or.inl rfl)] at hk1
    rw [cnt_cons, if_pos (Or.inr rfl)] at hk2
    have hk' : ∀ w ∈ V, bump k u v 1 w + cnt w l < N := by
      intro w hw
      have := hk w hw
      rw [cnt_cons] at this
      simp only at this
      rw [bump_apply k _ _ _ _ h12]; omega
    obtain ⟨ha, hcalls⟩ := step_abs D Dh G ν st u v h12
    have hck : (fun z => (st.det z).calls) = k := funext hc
    rw [hck] at hcalls
    rw [List.foldl_cons, ih hl' _ (bump k u v 1) hcalls hk'
      (if (decide (s(u, v) ∈ G.E) && !(abs1 st).f u && !(abs1 st).f v) then 1 else 0), ha,
      hc u, hc v, hν u h1 _ (by omega), hν v h2 _ (by omega), ← hη]
    rfl

/- Algorithm 5. -/

section alg5
variable (u0 : ↥V) (hN : 0 < N) (η : (↥V → Fin N → ℝ × ℝ) → ℕ → ℝ) (n : ℕ)

noncomputable def op5s (u j L : ℕ) : Op ↥V (Fin N) (ℝ × ℝ) (St × ℝ) :=
  ⟨cd u0 hN u j, fun ω b x => (skipOp D Dh εt (η ω) u L x.2 b.1, b.2)⟩

noncomputable def op5u (u v j : ℕ) : Op ↥V (Fin N) (ℝ × ℝ) (St × ℝ) :=
  ⟨cd u0 hN u j, fun ω b x =>
    let add : Bool := true && !b.1.f u && !b.1.f v
    let a : ℝ := if add then 1 else 0
    (test D Dh (η ω) u a x.1 (addH add u v b.1), a)⟩

noncomputable def op5v (v j : ℕ) : Op ↥V (Fin N) (ℝ × ℝ) (St × ℝ) :=
  ⟨cd u0 hN v j, fun ω b x => (test D Dh (η ω) v b.2 x.1 b.1, b.2)⟩

noncomputable def fin5 (o s : ℕ → ℕ) (vs : List ℕ) :
    List (Op ↥V (Fin N) (ℝ × ℝ) (St × ℝ)) :=
  vs.map fun u => op5s D Dh εt u0 hN η u (o u + 1) (n - s u)

def snext (s : ℕ → ℕ) (u v : ℕ) : ℕ → ℕ :=
  Function.update (Function.update s u (piPos u v + 1)) v (piPos v u + 1)

noncomputable def ops5 (vs : List ℕ) : (ℕ → ℕ) → (ℕ → ℕ) → List (ℕ × ℕ) →
    List (Op ↥V (Fin N) (ℝ × ℝ) (St × ℝ))
  | o, s, [] => fin5 D Dh εt u0 hN η n o s vs
  | o, s, p :: l =>
      op5s D Dh εt u0 hN η p.1 (o p.1 + 1) (piPos p.1 p.2 - s p.1) ::
      op5s D Dh εt u0 hN η p.2 (o p.2 + 1) (piPos p.2 p.1 - s p.2) ::
      op5u D Dh u0 hN η p.1 p.2 (o p.1 + 2) ::
      op5v D Dh u0 hN η p.2 (o p.2 + 2) ::
      ops5 vs (bump o p.1 p.2 2) (snext s p.1 p.2) l

variable (vs : List ℕ) (hvs : ∀ u ∈ vs, u ∈ V)
include hvs

lemma ops5_coords (l : List (ℕ × ℕ)) (hl : PairsOK V l) : ∀ o s : ℕ → ℕ,
    ∀ z ∈ ops5 D Dh εt u0 hN η n vs o s l, ∃ u j, z.i = cd u0 hN u j ∧ u ∈ V ∧ o u < j ∧
      j ≤ o u + 2 * cnt u l + 1 := by
  induction l with
  | nil =>
    intro o s z hz
    simp only [ops5, fin5, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact ⟨u, o u + 1, rfl, hvs u hu, by omega, by omega⟩
  | cons p l ih =>
    intro o s z hz
    obtain ⟨h1, h2, h12⟩ := hl p List.mem_cons_self
    have c1 : cnt p.1 (p :: l) = cnt p.1 l + 1 := by rw [cnt_cons, if_pos (Or.inl rfl)]
    have c2 : cnt p.2 (p :: l) = cnt p.2 l + 1 := by rw [cnt_cons, if_pos (Or.inr rfl)]
    simp only [ops5, List.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | rfl | hz
    · exact ⟨p.1, o p.1 + 1, rfl, h1, by omega, by omega⟩
    · exact ⟨p.2, o p.2 + 1, rfl, h2, by omega, by omega⟩
    · exact ⟨p.1, o p.1 + 2, rfl, h1, by omega, by omega⟩
    · exact ⟨p.2, o p.2 + 2, rfl, h2, by omega, by omega⟩
    · obtain ⟨u, j, e, hu, hlt, hle⟩ :=
        ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ _ z hz
      rw [bump_apply o _ _ _ _ h12] at hlt hle
      refine ⟨u, j, e, hu, by omega, ?_⟩
      rw [cnt_cons]
      split_ifs at hle ⊢ <;> omega

lemma ops5_nodup (nd : vs.Nodup) (l : List (ℕ × ℕ)) (hl : PairsOK V l) : ∀ o s : ℕ → ℕ,
    (∀ w ∈ V, o w + 2 * cnt w l + 1 < N) →
      ((ops5 D Dh εt u0 hN η n vs o s l).map Op.i).Nodup := by
  induction l with
  | nil =>
    intro o s ho
    simp only [ops5, fin5, List.map_map]
    refine List.Nodup.map_on ?_ nd
    intro x hx y hy e
    have h1 := ho x (hvs x hx)
    have h2 := ho y (hvs y hy)
    exact (cd_inj u0 hN _ _ _ _ (hvs x hx) (hvs y hy) (by omega) (by omega) e).1
  | cons p l ih =>
    intro o s ho
    obtain ⟨h1, h2, h12⟩ := hl p List.mem_cons_self
    have hl' : PairsOK V l := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hk1 := ho p.1 h1
    have hk2 := ho p.2 h2
    rw [cnt_cons, if_pos (Or.inl rfl)] at hk1
    rw [cnt_cons, if_pos (Or.inr rfl)] at hk2
    have ho' : ∀ w ∈ V, bump o p.1 p.2 2 w + 2 * cnt w l + 1 < N := by
      intro w hw
      have := ho w hw
      rw [cnt_cons] at this
      rw [bump_apply o _ _ _ _ h12]
      split_ifs at this ⊢ <;> omega
    have key : ∀ w j, w ∈ V → j < N → j ≤ bump o p.1 p.2 2 w →
        cd u0 hN w j ∉
          (ops5 D Dh εt u0 hN η n vs (bump o p.1 p.2 2) (snext s p.1 p.2) l).map Op.i := by
      intro w j hw hj hjle hmem
      obtain ⟨z, hz, e⟩ := List.mem_map.1 hmem
      obtain ⟨u, j', e', hu, hlt, hle⟩ := ops5_coords D Dh εt u0 hN η n vs hvs l hl' _ _ z hz
      have := ho' u hu
      obtain ⟨rfl, rfl⟩ := cd_inj u0 hN u j' w j hu hw (by omega) hj (e'.symm.trans e)
      omega
    have ne12 : ∀ j j', j < N → j' < N → cd u0 hN p.1 j ≠ cd u0 hN p.2 j' :=
      fun j j' hj hj' e => h12 (cd_inj u0 hN _ _ _ _ h1 h2 hj hj' e).1
    have ne11 : ∀ w ∈ V, ∀ j j', j < N → j' < N → j ≠ j' → cd u0 hN w j ≠ cd u0 hN w j' :=
      fun w hw j j' hj hj' hne e => hne (cd_inj u0 hN _ _ _ _ hw hw hj hj' e).2
    have b1 : bump o p.1 p.2 2 p.1 = o p.1 + 2 := by
      rw [bump_apply o _ _ _ _ h12, if_pos (Or.inl rfl)]
    have b2 : bump o p.1 p.2 2 p.2 = o p.2 + 2 := by
      rw [bump_apply o _ _ _ _ h12, if_pos (Or.inr rfl)]
    simp only [ops5, List.map_cons, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ih hl' _ _ ho'⟩
    · exact ne12 _ _ (by omega) (by omega)
    · exact ne11 _ h1 _ _ (by omega) (by omega) (by omega)
    · exact ne12 _ _ (by omega) (by omega)
    · exact key _ _ h1 (by omega) (by omega)
    · exact (ne12 _ _ (by omega) (by omega)).symm
    · exact ne11 _ h2 _ _ (by omega) (by omega) (by omega)
    · exact key _ _ h2 (by omega) (by omega)
    · exact ne12 _ _ (by omega) (by omega)
    · exact key _ _ h1 (by omega) (by omega)
    · exact key _ _ h2 (by omega) (by omega)

omit hvs

lemma ops5_F (i : ↥V × Fin N) (hi : ∀ ω x, η (upd ω i x) = η ω) (l : List (ℕ × ℕ)) :
    ∀ o s : ℕ → ℕ, ∀ z ∈ ops5 D Dh εt u0 hN η n vs o s l, Ind i z.F := by
  induction l with
  | nil =>
    intro o s z hz
    simp only [ops5, fin5, List.mem_map] at hz
    obtain ⟨u, _, rfl⟩ := hz
    intro ω x; unfold op5s; simp only [hi]
  | cons p l ih =>
    intro o s z hz
    simp only [ops5, List.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | rfl | hz
    · intro ω x; unfold op5s; simp only [hi]
    · intro ω x; unfold op5s; simp only [hi]
    · intro ω x; unfold op5u; simp only [hi]
    · intro ω x; unfold op5v; simp only [hi]
    · exact ih _ _ z hz

lemma meas_pr (u : ℕ) (hε : 0 < εt) {α : Type*} [MeasurableSpace α] {e : α → ℕ → ℝ}
    {c : α → ℝ} (he : Measurable (fun a => e a u)) (hc : Measurable c) :
    Measurable (fun a => pr D Dh εt (e a) u (c a)) := by
  have := lap4 εt hε
  have h := (meas_halfline (laplace (4 / εt)) (tau D Dh)).comp (he.prodMk hc)
  unfold pr
  exact h

attribute [local irreducible] pr

lemma meas_skip (hε : 0 < εt) {α : Type*} [MeasurableSpace α] (u L : ℕ) {e : α → ℕ → ℝ}
    {x : α → ℝ} {g : α → St} (he : Measurable e) (hx : Measurable x) (hg : Measurable g) :
    Measurable (fun z => skipOp D Dh εt (e z) u L (x z) (g z)) := by
  unfold skipOp
  by_cases hL : L = 0
  · simp only [if_pos hL]
    refine meas_mk (meas_cc.comp hg) (meas_ff.comp hg) (meas_H.comp hg) ?_
    exact meas_bool2 or (meas_bad.comp hg) (meas_bool2 and (meas_not ((meas_f u).comp hg))
      (meas_dec (measurableSet_le measurable_const ((meas_c u).comp hg))))
  simp only [if_neg hL]
  refine meas_br D Dh u measurable_const (meas_dec (meas_geom ?_ hx L)) hg
  have : Measurable (fun z => pr D Dh εt (e z) u ((g z).c u)) :=
    meas_pr D Dh εt u hε ((measurable_pi_apply u).comp he) ((meas_c u).comp hg)
  exact this.ennreal_toReal

lemma ops5_meas (hε : 0 < εt) (hη : Measurable η) (l : List (ℕ × ℕ)) :
    ∀ o s : ℕ → ℕ, ∀ z ∈ ops5 D Dh εt u0 hN η n vs o s l, OpMeas z := by
  have hs : Measurable (fun z : ((↥V → Fin N → ℝ × ℝ) × (St × ℝ)) × (ℝ × ℝ) => z.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have he : Measurable (fun z : ((↥V → Fin N → ℝ × ℝ) × (St × ℝ)) × (ℝ × ℝ) => η z.1.1) :=
    hη.comp (measurable_fst.comp measurable_fst)
  have hr : Measurable (fun z : ((↥V → Fin N → ℝ × ℝ) × (St × ℝ)) × (ℝ × ℝ) => z.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hsk : ∀ u j L, OpMeas (op5s D Dh εt u0 hN η u j L) := by
    intro u j L
    unfold OpMeas op5s
    exact (meas_skip D Dh εt hε u L he (measurable_snd.comp measurable_snd) hs).prodMk hr
  induction l with
  | nil =>
    intro o s z hz
    simp only [ops5, fin5, List.mem_map] at hz
    obtain ⟨u, _, rfl⟩ := hz
    exact hsk _ _ _
  | cons p l ih =>
    intro o s z hz
    simp only [ops5, List.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | rfl | hz
    · exact hsk _ _ _
    · exact hsk _ _ _
    · unfold OpMeas op5u
      have hadd : Measurable (fun z : ((↥V → Fin N → ℝ × ℝ) × (St × ℝ)) × (ℝ × ℝ) =>
          true && !z.1.2.1.f p.1 && !z.1.2.1.f p.2) :=
        meas_bool2 and (meas_bool2 and measurable_const (meas_not ((meas_f _).comp hs)))
          (meas_not ((meas_f _).comp hs))
      have ha : Measurable (fun z : ((↥V → Fin N → ℝ × ℝ) × (St × ℝ)) × (ℝ × ℝ) =>
          if (true && !z.1.2.1.f p.1 && !z.1.2.1.f p.2) then (1 : ℝ) else 0) :=
        Measurable.ite (hadd (measurableSet_singleton true)) measurable_const measurable_const
      exact (meas_test D Dh p.1 he ha (measurable_fst.comp measurable_snd)
        (meas_addH _ _ hadd hs)).prodMk ha
    · unfold OpMeas op5v
      exact (meas_test D Dh p.2 he hr (measurable_fst.comp measurable_snd) hs).prodMk hr
    · exact ih _ _ z hz

variable (hε : 0 < εt) (μ : Fin N → Measure (ℝ × ℝ)) [∀ j, IsProbabilityMeasure (μ j)]
  (hμ : ∀ u j, 1 ≤ j → j < N → μ (cd u0 hN u j).2 =
    (laplace (4 / εt)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
  (φ : St → ENNReal) (hφ : Measurable φ) (ω : ↥V → Fin N → ℝ × ℝ)
include hε hμ

omit [∀ j, IsProbabilityMeasure (μ j)] in
lemma K_skip (u j L : ℕ) (hj : 1 ≤ j) (hjN : j < N)
    (os : List (Op ↥V (Fin N) (ℝ × ℝ) (St × ℝ))) (h : (↥V → Fin N → ℝ × ℝ) → St × ℝ → ENNReal)
    (W : St → ENNReal) (hW : Measurable W) (r : ℝ)
    (hK : ∀ τ, Inv Dh τ → K μ os h ω (τ, r) = W τ) (σ : St) (hσ : Inv Dh σ) :
    K μ (op5s D Dh εt u0 hN η u j L :: os) h ω (σ, r) = Sk D Dh εt (η ω) u L W σ := by
  show ∫⁻ x, K μ os h ω (skipOp D Dh εt (η ω) u L x.2 σ, r) ∂μ (cd u0 hN u j).2 = _
  rw [hμ _ _ hj hjN, ← int_skip D Dh εt hε (η ω) u L W σ hσ hW]
  exact lintegral_congr fun x => hK _ (skip_inv D Dh εt _ _ _ _ _ hσ)

omit [∀ j, IsProbabilityMeasure (μ j)] in
lemma K_test (u : ℕ) (j : ℕ) (hj : 1 ≤ j) (hjN : j < N) (a : ℝ) (W : St → ENNReal)
    (G : St → (ℝ × ℝ) → ENNReal) (τ : St) (hτ : Inv Dh τ)
    (hG : ∀ x, G τ x = W (test D Dh (η ω) u a x.1 τ)) (hW : Measurable W) :
    ∫⁻ x, G τ x ∂μ (cd u0 hN u j).2 = T D Dh εt (η ω) u a W τ := by
  have := lap4 εt hε
  rw [hμ _ _ hj hjN, ← int_test D Dh εt hε, lintegral_congr hG]
  have hm : Measurable (fun y => W (test D Dh (η ω) u a y τ)) :=
    hW.comp (meas_test D Dh u measurable_const measurable_const measurable_id measurable_const)
  exact (measurePreserving_fst (μ := laplace (4 / εt))
    (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).lintegral_comp hm

include hφ

lemma K5 (E : Finset (Sym2 ℕ)) (hvs : ∀ u ∈ vs, u ∈ V) (l : List (ℕ × ℕ))
    (hl : PairsOK V l) (hlE : ∀ p ∈ l, s(p.1, p.2) ∈ E) :
    ∀ o s : ℕ → ℕ, (∀ w ∈ V, o w + 2 * cnt w l + 1 < N) →
      ∃ W : St → ENNReal, Measurable W ∧
        (∀ σ r, Inv Dh σ →
          K μ (ops5 D Dh εt u0 hN η n vs o s l) (fun _ b => φ b.1) ω (σ, r) = W σ) ∧
        EqI Dh W (V5 D Dh εt (η ω) E vs n φ s l) := by
  have hmK : ∀ (os : List (Op ↥V (Fin N) (ℝ × ℝ) (St × ℝ))), (∀ z ∈ os, OpMeas z) →
      ∀ r : ℝ, Measurable (fun τ => K μ os (fun _ b => φ b.1) ω (τ, r)) := by
    intro os hos r
    have := K_meas μ os hos (fun _ b => φ b.1)
      (hφ.comp (measurable_fst.comp measurable_snd))
    exact this.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  induction l with
  | nil =>
    intro o s ho
    have key : ∀ ws : List ℕ, (∀ u ∈ ws, u ∈ V) →
        ∃ W : St → ENNReal, Measurable W ∧
          (∀ σ r, Inv Dh σ →
            K μ (fin5 D Dh εt u0 hN η n o s ws) (fun _ b => φ b.1) ω (σ, r) = W σ) ∧
          EqI Dh W (Pend D Dh εt (η ω) (fun u => n - s u) ws φ) := by
      intro ws
      induction ws with
      | nil => intro _; exact ⟨φ, hφ, fun _ _ _ => rfl, fun _ _ => rfl⟩
      | cons w ws ih =>
        intro hws
        obtain ⟨W, hWm, hWK, hWe⟩ := ih (fun u hu => hws u (List.mem_cons_of_mem _ hu))
        have hw := ho w (hws w List.mem_cons_self)
        have hval : ∀ σ r, Inv Dh σ →
            K μ (fin5 D Dh εt u0 hN η n o s (w :: ws)) (fun _ b => φ b.1) ω (σ, r) =
              Sk D Dh εt (η ω) w (n - s w) W σ := by
          intro σ r hσ
          exact K_skip D Dh εt u0 hN η hε μ hμ ω w (o w + 1) (n - s w) (by omega) (by omega)
            _ _ W hWm r (fun τ hτ => hWK τ r hτ) σ hσ
        refine ⟨fun σ => Sk D Dh εt (η ω) w (n - s w) W σ, ?_, hval,
          Sk_congr D Dh εt (η ω) w _ hWe⟩
        by_cases hL : n - s w = 0
        · have : (fun σ => Sk D Dh εt (η ω) w (n - s w) W σ) = W := by
            funext σ; simp [Sk, hL]
          rw [this]; exact hWm
        have : (fun σ => Sk D Dh εt (η ω) w (n - s w) W σ) =
            B D Dh w 0 (fun c => 1 - (1 - pr D Dh εt (η ω) w c) ^ (n - s w)) W := by
          funext σ; simp [Sk, hL]
        rw [this]
        refine meas_B D Dh w 0 ?_ hWm
        have : Measurable (fun c => pr D Dh εt (η ω) w c) :=
          meas_pr D Dh εt w hε (e := fun _ => η ω) measurable_const measurable_id
        exact measurable_const.sub ((measurable_const.sub this).pow_const _)
    exact key vs hvs
  | cons p l ih =>
    intro o s ho
    obtain ⟨h1, h2, h12⟩ := hl p List.mem_cons_self
    have hl' : PairsOK V l := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hk1 := ho p.1 h1
    have hk2 := ho p.2 h2
    rw [cnt_cons, if_pos (Or.inl rfl)] at hk1
    rw [cnt_cons, if_pos (Or.inr rfl)] at hk2
    have ho' : ∀ w ∈ V, bump o p.1 p.2 2 w + 2 * cnt w l + 1 < N := by
      intro w hw
      have := ho w hw
      rw [cnt_cons] at this
      rw [bump_apply o _ _ _ _ h12]
      split_ifs at this ⊢ <;> omega
    obtain ⟨W, hWm, hWK, hWe⟩ :=
      ih hl' (fun q hq => hlE q (List.mem_cons_of_mem _ hq)) _ (snext s p.1 p.2) ho'
    have hmpr : ∀ (u : ℕ) (a : ℝ), Measurable (fun c => pr D Dh εt (η ω) u (c + a)) :=
      fun u a => meas_pr D Dh εt u hε (e := fun _ => η ω) measurable_const
        (measurable_id.add_const a)
    have hmT : ∀ (u : ℕ) (a : ℝ) (χ : St → ENNReal), Measurable χ →
        Measurable (T D Dh εt (η ω) u a χ) :=
      fun u a χ hχ => meas_B D Dh u a (hmpr u a) hχ
    have hmSk : ∀ (u L : ℕ) (χ : St → ENNReal), Measurable χ →
        Measurable (Sk D Dh εt (η ω) u L χ) := by
      intro u L χ hχ
      by_cases hL : L = 0
      · have : Sk D Dh εt (η ω) u L χ = χ := by funext σ; simp [Sk, hL]
        rw [this]; exact hχ
      have : Sk D Dh εt (η ω) u L χ =
          B D Dh u 0 (fun c => 1 - (1 - pr D Dh εt (η ω) u c) ^ L) χ := by
        funext σ; simp [Sk, hL]
      rw [this]
      refine meas_B D Dh u 0 ?_ hχ
      have h0 : Measurable (fun c => pr D Dh εt (η ω) u c) := by
        simpa using hmpr u 0
      exact measurable_const.sub ((measurable_const.sub h0).pow_const _)
    have hmS : Measurable (S D Dh εt (η ω) true p.1 p.2 W) := by
      have hadd : Measurable (fun σ : St => true && !σ.f p.1 && !σ.f p.2) :=
        meas_bool2 and (meas_bool2 and measurable_const (meas_not (meas_f _)))
          (meas_not (meas_f _))
      have e : S D Dh εt (η ω) true p.1 p.2 W = fun σ =>
          if (true && !σ.f p.1 && !σ.f p.2) = true then
            T D Dh εt (η ω) p.1 1 (T D Dh εt (η ω) p.2 1 W) (addH true p.1 p.2 σ)
          else T D Dh εt (η ω) p.1 0 (T D Dh εt (η ω) p.2 0 W) (addH false p.1 p.2 σ) := by
        funext σ
        unfold S
        cases hb : (true && !σ.f p.1 && !σ.f p.2) <;> simp
      rw [e]
      refine Measurable.ite (hadd (measurableSet_singleton true)) ?_ ?_
      · exact (hmT _ _ _ (hmT _ _ _ hWm)).comp
          (meas_addH _ _ measurable_const measurable_id)
      · exact (hmT _ _ _ (hmT _ _ _ hWm)).comp
          (meas_addH _ _ measurable_const measurable_id)
    set rest := ops5 D Dh εt u0 hN η n vs (bump o p.1 p.2 2) (snext s p.1 p.2) l with hrest
    have step34 : ∀ σ r, Inv Dh σ →
        K μ (op5u D Dh u0 hN η p.1 p.2 (o p.1 + 2) :: op5v D Dh u0 hN η p.2 (o p.2 + 2) :: rest)
          (fun _ b => φ b.1) ω (σ, r) = S D Dh εt (η ω) true p.1 p.2 W σ := by
      intro σ r hσ
      set add : Bool := true && !σ.f p.1 && !σ.f p.2 with hadd
      set a : ℝ := if add then 1 else 0 with ha
      have e1 : S D Dh εt (η ω) true p.1 p.2 W σ =
          T D Dh εt (η ω) p.1 a (T D Dh εt (η ω) p.2 a W) (addH add p.1 p.2 σ) := rfl
      rw [e1]
      refine K_test D Dh εt u0 hN η hε μ hμ ω p.1 (o p.1 + 2) (by omega) (by omega) a
        (T D Dh εt (η ω) p.2 a W)
        (fun τ x => K μ (op5v D Dh u0 hN η p.2 (o p.2 + 2) :: rest) (fun _ b => φ b.1) ω
          (test D Dh (η ω) p.1 a x.1 τ, a))
        (addH add p.1 p.2 σ) (addH_inv Dh _ _ _ σ hσ) (fun x => ?_) (hmT _ _ _ hWm)
      have hτi : Inv Dh (test D Dh (η ω) p.1 a x.1 (addH add p.1 p.2 σ)) :=
        test_inv D Dh _ _ _ _ _ (addH_inv Dh _ _ _ σ hσ)
      exact K_test D Dh εt u0 hN η hε μ hμ ω p.2 (o p.2 + 2) (by omega) (by omega) a W
        (fun τ y => K μ rest (fun _ b => φ b.1) ω (test D Dh (η ω) p.2 a y.1 τ, a))
        _ hτi (fun y => hWK _ _ (test_inv D Dh _ _ _ _ _ hτi)) hWm
    have step2 : ∀ σ r, Inv Dh σ →
        K μ (op5s D Dh εt u0 hN η p.2 (o p.2 + 1) (piPos p.2 p.1 - s p.2) ::
          op5u D Dh u0 hN η p.1 p.2 (o p.1 + 2) :: op5v D Dh u0 hN η p.2 (o p.2 + 2) :: rest)
          (fun _ b => φ b.1) ω (σ, r) =
        Sk D Dh εt (η ω) p.2 (piPos p.2 p.1 - s p.2) (S D Dh εt (η ω) true p.1 p.2 W) σ :=
      fun σ r hσ => K_skip D Dh εt u0 hN η hε μ hμ ω _ _ _ (by omega) (by omega) _ _ _ hmS r
        (fun τ hτ => step34 τ r hτ) σ hσ
    refine ⟨Sk D Dh εt (η ω) p.1 (piPos p.1 p.2 - s p.1)
      (Sk D Dh εt (η ω) p.2 (piPos p.2 p.1 - s p.2) (S D Dh εt (η ω) true p.1 p.2 W)),
      hmSk _ _ _ (hmSk _ _ _ hmS), ?_, ?_⟩
    · intro σ r hσ
      exact K_skip D Dh εt u0 hN η hε μ hμ ω _ _ _ (by omega) (by omega) _ _ _
        (hmSk _ _ _ hmS) r (fun τ hτ => step2 τ r hτ) σ hσ
    · have e : V5 D Dh εt (η ω) E vs n φ s (p :: l) =
          Sk D Dh εt (η ω) p.1 (piPos p.1 p.2 - s p.1)
            (Sk D Dh εt (η ω) p.2 (piPos p.2 p.1 - s p.2)
              (S D Dh εt (η ω) true p.1 p.2
                (V5 D Dh εt (η ω) E vs n φ (snext s p.1 p.2) l))) := by
        show (if s(p.1, p.2) ∈ E then _ else _) = _
        rw [if_pos (hlE p List.mem_cons_self)]
        rfl
      rw [e]
      exact Sk_congr D Dh εt _ _ _ (Sk_congr D Dh εt _ _ _ (S_congr D Dh εt _ _ _ _ hWe))

end alg5

lemma V5_filter (η : ℕ → ℝ) (E : Finset (Sym2 ℕ)) (vs : List ℕ) (n : ℕ) (φ : St → ENNReal)
    (l : List (ℕ × ℕ)) : ∀ s,
    V5 D Dh εt η E vs n φ s (l.filter fun p => decide (s(p.1, p.2) ∈ E)) =
      V5 D Dh εt η E vs n φ s l := by
  induction l with
  | nil => intro s; rfl
  | cons p l ih =>
    intro s
    by_cases h : s(p.1, p.2) ∈ E
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [V5, if_pos h, ih]
    · rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [V5, if_neg h, ih]

/- Pointwise correspondence for Algorithm 5. -/

noncomputable def abs5 (st : Alg5State) : St :=
  ⟨fun w => (st.det w).count, fun w => (st.det w).flag, st.H, st.bad⟩

lemma apply_abs (u : ℕ) (f : FFDetector → FFDetector) (st : Alg5State) :
    abs5 (st.apply D Dh u f) =
      ⟨Function.update (abs5 st).c u (f (st.det u)).count,
       Function.update (abs5 st).f u (f (st.det u)).flag, st.H,
       st.bad || badStep D Dh (st.det u).toDetector (f (st.det u)).toDetector⟩ := by
  unfold abs5 Alg5State.apply
  simp only [St.mk.injEq, and_true]
  constructor
  · funext w; simp only [Function.update_apply]; split_ifs <;> rfl
  · funext w; simp only [Function.update_apply]; split_ifs <;> rfl

lemma apply_det (u : ℕ) (f : FFDetector → FFDetector) (st : Alg5State) (w : ℕ) :
    (st.apply D Dh u f).det w = if w = u then f (st.det u) else st.det w := by
  unfold Alg5State.apply
  simp only [Function.update_apply]

lemma skip_abs (η : ℕ → ℝ) (noise : ℕ → ℝ × ℝ) (u r : ℕ) (st : Alg5State)
    (h0 : (noise 0).1 = η u) :
    abs5 (st.apply D Dh u (FFDetector.skipTo (tau D Dh) εt noise r)) =
      skipOp D Dh εt η u (r - (st.det u).s) (noise ((st.det u).ops + 1)).2 (abs5 st) ∧
    ((FFDetector.skipTo (tau D Dh) εt noise r) (st.det u)).s = r ∧
    ((FFDetector.skipTo (tau D Dh) εt noise r) (st.det u)).ops = (st.det u).ops + 1 := by
  refine ⟨?_, ?_, ?_⟩
  swap
  · unfold FFDetector.skipTo; dsimp only; split <;> rfl
  swap
  · unfold FFDetector.skipTo; dsimp only; split <;> rfl
  rw [apply_abs]
  set d := st.det u with hd
  have hf : (abs5 st).f u = d.flag := rfl
  have hc : (abs5 st).c u = d.count := rfl
  by_cases h : d.flag = false ∧ d.s < r
  · have hL : r - d.s ≠ 0 := by omega
    have e : FFDetector.skipTo (tau D Dh) εt noise r d =
        { count := d.count
          flag := decide (geomOfUniform (pr D Dh εt η u d.count).toReal
            (noise (d.ops + 1)).2 ≤ r - d.s)
          s := r
          ops := d.ops + 1 } := by
      unfold FFDetector.skipTo pr
      dsimp only
      rw [if_pos h, h0]
    unfold skipOp
    rw [if_neg hL, br_neg D Dh u 0 _ _ (by rw [hf, h.1]; simp), e, hc]
    simp only [St.mk.injEq, add_zero, true_and]
    refine ⟨rfl, ?_⟩
    unfold badStep FFDetector.toDetector
    simp only [h.1, true_and]
    generalize decide (geomOfUniform (pr D Dh εt η u d.count).toReal
      (noise (d.ops + 1)).2 ≤ r - d.s) = b
    show _ = (st.bad || _ || _)
    cases b <;> simp
  · have e : FFDetector.skipTo (tau D Dh) εt noise r d = { d with s := r, ops := d.ops + 1 } := by
      unfold FFDetector.skipTo
      dsimp only
      rw [if_neg h]
    rw [e]
    unfold skipOp
    by_cases hfl : d.flag = true
    · have eb : badStep D Dh d.toDetector
          ({ d with s := r, ops := d.ops + 1 } : FFDetector).toDetector = false := by
        simp [badStep, FFDetector.toDetector, hfl]
      rw [eb]
      simp only [← hf, ← hc, Function.update_eq_self, Bool.or_false]
      split
      · have : (abs5 st).f u = true := hf.trans hfl
        simp only [this, Bool.not_true, Bool.false_and, Bool.or_false]
        rfl
      · rw [br_pos D Dh u 0 _ _ (hf.trans hfl)]
        rfl
    · have hfl' : d.flag = false := by simpa using hfl
      have hL : r - d.s = 0 := by
        have : ¬ d.s < r := fun h' => h ⟨hfl', h'⟩
        omega
      rw [if_pos hL]
      have eb : badStep D Dh d.toDetector
          ({ d with s := r, ops := d.ops + 1 } : FFDetector).toDetector =
          (!(abs5 st).f u && decide ((Dh : ℝ) ≤ (abs5 st).c u)) := by
        simp [badStep, FFDetector.toDetector, hfl', hf, hc]
      rw [eb]
      simp only [← hf, ← hc, Function.update_eq_self]
      rfl

lemma process_abs (η : ℕ → ℝ) (noise : ℕ → ℝ × ℝ) (u : ℕ) (a : ℝ) (st : Alg5State)
    (h0 : (noise 0).1 = η u) :
    abs5 (st.apply D Dh u (FFDetector.process (tau D Dh) noise a)) =
      test D Dh η u a (noise ((st.det u).ops + 1)).1 (abs5 st) ∧
    ((FFDetector.process (tau D Dh) noise a) (st.det u)).s = (st.det u).s + 1 ∧
    ((FFDetector.process (tau D Dh) noise a) (st.det u)).ops = (st.det u).ops + 1 := by
  refine ⟨?_, ?_, ?_⟩
  swap
  · unfold FFDetector.process; dsimp only; split <;> rfl
  swap
  · unfold FFDetector.process; dsimp only; split <;> rfl
  rw [apply_abs]
  set d := st.det u with hd
  have hf : (abs5 st).f u = d.flag := rfl
  have hc : (abs5 st).c u = d.count := rfl
  unfold test
  by_cases h : d.flag = false
  · have e : FFDetector.process (tau D Dh) noise a d =
        { count := d.count + a
          flag := decide (tau D Dh + (noise 0).1 < d.count + a + (noise (d.ops + 1)).1)
          s := d.s + 1
          ops := d.ops + 1 } := by
      unfold FFDetector.process
      dsimp only
      rw [if_pos h]
    rw [br_neg D Dh u a _ _ (by rw [hf, h]; simp), e, hc, h0]
    simp only [St.mk.injEq, true_and]
    refine ⟨rfl, ?_⟩
    unfold badStep FFDetector.toDetector
    simp only [h, true_and]
    generalize decide (tau D Dh + η u < d.count + a + (noise (d.ops + 1)).1) = b
    show _ = (st.bad || _ || _)
    cases b <;> simp
  · have e : FFDetector.process (tau D Dh) noise a d =
        { d with s := d.s + 1, ops := d.ops + 1 } := by
      unfold FFDetector.process
      dsimp only
      rw [if_neg h]
    have hfl : d.flag = true := by simpa using h
    have eb : badStep D Dh d.toDetector
        ({ d with s := d.s + 1, ops := d.ops + 1 } : FFDetector).toDetector = false := by
      simp [badStep, FFDetector.toDetector, hfl]
    rw [e, eb, br_pos D Dh u a _ _ (hf.trans hfl)]
    simp only [← hf, ← hc, Function.update_eq_self, Bool.or_false]
    rfl

lemma step5_abs (η : ℕ → ℝ) (ν : ℕ → ℕ → ℝ × ℝ) (st : Alg5State) (u v : ℕ) (huv : u ≠ v)
    (hu : (ν u 0).1 = η u) (hv : (ν v 0).1 = η v) (o s : ℕ → ℕ)
    (ho : ∀ w, (st.det w).ops = o w) (hs : ∀ w, (st.det w).s = s w) :
    let σ2 := skipOp D Dh εt η v (piPos v u - s v) (ν v (o v + 1)).2
      (skipOp D Dh εt η u (piPos u v - s u) (ν u (o u + 1)).2 (abs5 st))
    let add : Bool := true && !σ2.f u && !σ2.f v
    let a : ℝ := if add then 1 else 0
    abs5 (alg5Step D Dh εt ν st (u, v)) =
      test D Dh η v a (ν v (o v + 2)).1 (test D Dh η u a (ν u (o u + 2)).1 (addH add u v σ2)) ∧
    (∀ w, ((alg5Step D Dh εt ν st (u, v)).det w).ops = bump o u v 2 w) ∧
    (∀ w, ((alg5Step D Dh εt ν st (u, v)).det w).s = snext s u v w) := by
  intro σ2 add a
  set st1 := st.apply D Dh u (FFDetector.skipTo (tau D Dh) εt (ν u) (piPos u v)) with h1
  set st2 := st1.apply D Dh v (FFDetector.skipTo (tau D Dh) εt (ν v) (piPos v u)) with h2
  obtain ⟨a1, s1, o1⟩ := skip_abs D Dh εt η (ν u) u (piPos u v) st hu
  have d1v : st1.det v = st.det v := by rw [h1, apply_det, if_neg huv.symm]
  have d1u : st1.det u = FFDetector.skipTo (tau D Dh) εt (ν u) (piPos u v) (st.det u) := by
    rw [h1, apply_det, if_pos rfl]
  obtain ⟨a2, s2, o2⟩ := skip_abs D Dh εt η (ν v) v (piPos v u) st1 hv
  rw [d1v] at a2 s2 o2
  have d2u : st2.det u = st1.det u := by rw [h2, apply_det, if_neg huv]
  have d2v : st2.det v = FFDetector.skipTo (tau D Dh) εt (ν v) (piPos v u) (st.det v) := by
    rw [h2, apply_det, if_pos rfl, d1v]
  have e2 : abs5 st2 = σ2 := by
    rw [h2, a2, h1, a1, ho u, ho v, hs u, hs v]
  have hadd : (!(st2.det u).flag && !(st2.det v).flag) = add := by
    show _ = (true && !σ2.f u && !σ2.f v)
    rw [← e2]
    rfl
  set st3 : Alg5State := { st2 with H := if add then insert s(u, v) st2.H else st2.H } with h3
  have e3 : abs5 st3 = addH add u v σ2 := by
    rw [← e2]; rfl
  set st4 := st3.apply D Dh u (FFDetector.process (tau D Dh) (ν u) a) with h4
  set st5 := st4.apply D Dh v (FFDetector.process (tau D Dh) (ν v) a) with h5
  have hstep : alg5Step D Dh εt ν st (u, v) = st5 := by
    rw [h5, h4, h3]
    show _ = _
    unfold alg5Step
    dsimp only
    change (Alg5State.apply _ _ v (FFDetector.process (tau D Dh) (ν v)
        (if (!(st2.det u).flag && !(st2.det v).flag) then 1 else 0))
      (Alg5State.apply _ _ u (FFDetector.process (tau D Dh) (ν u)
        (if (!(st2.det u).flag && !(st2.det v).flag) then 1 else 0))
        { st2 with H := if (!(st2.det u).flag && !(st2.det v).flag) then insert s(u, v) st2.H
                        else st2.H })) = _
    rw [hadd]
  obtain ⟨a4, s4, o4⟩ := process_abs D Dh η (ν u) u a st3 hu
  have d3u : st3.det u = st2.det u := rfl
  have d3v : st3.det v = st2.det v := rfl
  have d4v : st4.det v = st2.det v := by rw [h4, apply_det, if_neg huv.symm, d3v]
  have d4u : st4.det u = FFDetector.process (tau D Dh) (ν u) a (st2.det u) := by
    rw [h4, apply_det, if_pos rfl, d3u]
  obtain ⟨a5, s5, o5⟩ := process_abs D Dh η (ν v) v a st4 hv
  rw [d3u] at a4 s4 o4
  rw [d4v] at a5 s5 o5
  have ou : (st2.det u).ops = o u + 1 := by rw [d2u, d1u, o1, ho]
  have ov : (st2.det v).ops = o v + 1 := by rw [d2v, o2, ho]
  have su : (st2.det u).s = piPos u v := by rw [d2u, d1u, s1]
  have sv : (st2.det v).s = piPos v u := by rw [d2v, s2]
  have d5u : st5.det u = FFDetector.process (tau D Dh) (ν u) a (st2.det u) := by
    rw [h5, apply_det, if_neg huv, d4u]
  have d5v : st5.det v = FFDetector.process (tau D Dh) (ν v) a (st2.det v) := by
    rw [h5, apply_det, if_pos rfl, d4v]
  have d5o : ∀ w, w ≠ u → w ≠ v → st5.det w = st.det w := by
    intro w hwu hwv
    have e5 : st5.det w = st4.det w := by rw [h5, apply_det, if_neg hwv]
    have e4 : st4.det w = st3.det w := by rw [h4, apply_det, if_neg hwu]
    have e33 : st3.det w = st2.det w := rfl
    have e22 : st2.det w = st1.det w := by rw [h2, apply_det, if_neg hwv]
    have e11 : st1.det w = st.det w := by rw [h1, apply_det, if_neg hwu]
    rw [e5, e4, e33, e22, e11]
  rw [hstep]
  refine ⟨?_, ?_, ?_⟩
  · rw [h5, a5, h4, a4, e3, ou, ov]
  · intro w
    rw [bump_apply _ _ _ _ _ huv]
    by_cases hwv : w = v
    · subst hwv
      rw [d5v, o5, ov, if_pos (Or.inr rfl)]
    by_cases hwu : w = u
    · subst hwu
      rw [d5u, o4, ou, if_pos (Or.inl rfl)]
    rw [d5o w hwu hwv, ho, if_neg (by rintro (h | h); exacts [hwu h.symm, hwv h.symm]),
      add_zero]
  · intro w
    unfold snext
    by_cases hwv : w = v
    · subst hwv
      rw [d5v, s5, sv, Function.update_self]
    rw [Function.update_of_ne hwv]
    by_cases hwu : w = u
    · subst hwu
      rw [d5u, s4, su, Function.update_self]
    rw [Function.update_of_ne hwu, d5o w hwu hwv, hs]

section
variable (u0 : ↥V) (hN : 0 < N) (ω : ↥V → Fin N → ℝ × ℝ) (ν : ℕ → ℕ → ℝ × ℝ)
  (η : (↥V → Fin N → ℝ × ℝ) → ℕ → ℝ) (hη : ∀ w ∈ V, (ν w 0).1 = η ω w)
  (hν : ∀ u ∈ V, ∀ j < N, ν u j = ω (cd u0 hN u j).1 (cd u0 hN u j).2)
include hη hν

lemma run5_fin (n : ℕ) (o s : ℕ → ℕ) (vs : List ℕ) (nd : vs.Nodup) (hvs : ∀ u ∈ vs, u ∈ V)
    (ho : ∀ w ∈ vs, o w + 1 < N) :
    ∀ (st : Alg5State), (∀ w ∈ vs, (st.det w).ops = o w) → (∀ w ∈ vs, (st.det w).s = s w) →
      ∀ r : ℝ,
      abs5 (vs.foldl (fun st u => st.apply D Dh u
          (FFDetector.skipTo (tau D Dh) εt (ν u) n)) st) =
        (run (fin5 D Dh εt u0 hN η n o s vs) (abs5 st, r) ω).1 := by
  induction vs with
  | nil => intro st _ _ r; rfl
  | cons u vs ih =>
    intro st h1 h2 r
    rw [List.nodup_cons] at nd
    have hu := hvs u List.mem_cons_self
    obtain ⟨a1, _, _⟩ := skip_abs D Dh εt (η ω) (ν u) u n st (hη u hu)
    have hne : ∀ w ∈ vs, w ≠ u := fun w hw e => nd.1 (e ▸ hw)
    have := ih nd.2 (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
      (fun w hw => ho w (List.mem_cons_of_mem _ hw))
      (st.apply D Dh u (FFDetector.skipTo (tau D Dh) εt (ν u) n))
      (fun w hw => by
        rw [apply_det, if_neg (hne w hw)]; exact h1 w (List.mem_cons_of_mem _ hw))
      (fun w hw => by
        rw [apply_det, if_neg (hne w hw)]; exact h2 w (List.mem_cons_of_mem _ hw)) r
    rw [List.foldl_cons, this, a1, h1 u List.mem_cons_self, h2 u List.mem_cons_self,
      hν u hu _ (ho u List.mem_cons_self)]
    rfl

lemma run5 (n : ℕ) (vs : List ℕ) (nd : vs.Nodup) (hvs : ∀ u ∈ vs, u ∈ V)
    (l : List (ℕ × ℕ)) (hl : PairsOK V l) :
    ∀ (st : Alg5State) (o s : ℕ → ℕ), (∀ w, (st.det w).ops = o w) → (∀ w, (st.det w).s = s w) →
      (∀ w ∈ V, o w + 2 * cnt w l + 1 < N) → ∀ r : ℝ,
      abs5 (vs.foldl (fun st u => st.apply D Dh u
          (FFDetector.skipTo (tau D Dh) εt (ν u) n))
          (l.foldl (alg5Step D Dh εt ν) st)) =
        (run (ops5 D Dh εt u0 hN η n vs o s l) (abs5 st, r) ω).1 := by
  induction l with
  | nil =>
    intro st o s h1 h2 ho r
    exact run5_fin D Dh εt u0 hN ω ν η hη hν n o s vs nd hvs
      (fun w hw => by have := ho w (hvs w hw); omega) st (fun w _ => h1 w) (fun w _ => h2 w) r
  | cons p l ih =>
    intro st o s h1 h2 ho r
    obtain ⟨u, v⟩ := p
    obtain ⟨hu, hv, huv⟩ := hl (u, v) List.mem_cons_self
    simp only at hu hv huv
    have hl' : PairsOK V l := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hk1 := ho u hu
    have hk2 := ho v hv
    rw [cnt_cons, if_pos (Or.inl rfl)] at hk1
    rw [cnt_cons, if_pos (Or.inr rfl)] at hk2
    have ho' : ∀ w ∈ V, bump o u v 2 w + 2 * cnt w l + 1 < N := by
      intro w hw
      have := ho w hw
      rw [cnt_cons] at this
      simp only at this
      rw [bump_apply o _ _ _ _ huv]
      split_ifs at this ⊢ <;> omega
    obtain ⟨ha, hops, hss⟩ :=
      step5_abs D Dh εt (η ω) ν st u v huv (hη u hu) (hη v hv) o s h1 h2
    set σ2 := skipOp D Dh εt (η ω) v (piPos v u - s v) (ν v (o v + 1)).2
      (skipOp D Dh εt (η ω) u (piPos u v - s u) (ν u (o u + 1)).2 (abs5 st)) with hσ2
    rw [List.foldl_cons, ih hl' _ _ _ hops hss ho'
      (if (true && !σ2.f u && !σ2.f v) then 1 else 0), ha, hσ2,
      hν u hu (o u + 1) (by omega), hν v hv (o v + 1) (by omega),
      hν u hu (o u + 2) (by omega), hν v hv (o v + 2) (by omega)]
    rfl

end

/- The lexicographic pairs. -/

def LT (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

lemma mem_lex (V : Finset ℕ) (p : ℕ × ℕ) :
    p ∈ lexPairs V ↔ p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 := by
  obtain ⟨a, b⟩ := p
  simp only [lexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, huv⟩, rfl, rfl⟩
    exact ⟨hu, hv, huv⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩

lemma lex_pairwise (V : Finset ℕ) : (lexPairs V).Pairwise LT := by
  have hs : (V.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort V).pairwise
  unfold lexPairs
  rw [List.pairwise_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (hs.filter _).imp fun h => Or.inr ⟨rfl, h⟩
  · refine hs.imp fun {a b} hab => ?_
    intro x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
    exact Or.inl hab

lemma lex_nodup (V : Finset ℕ) : (lexPairs V).Nodup :=
  (lex_pairwise V).imp fun {a b} h e => by
    subst e
    unfold LT at h
    omega

lemma cnt_card (u : ℕ) (l : List (ℕ × ℕ)) (nd : l.Nodup) (t : Finset (ℕ × ℕ))
    (h : ∀ p, p ∈ t ↔ p ∈ l ∧ (p.1 = u ∨ p.2 = u)) : cnt u l = t.card := by
  unfold cnt
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext p
  rw [h, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]

lemma cnt_total (n u : ℕ) (hu : u ∈ Finset.Icc 1 n) :
    cnt u (lexPairs (Finset.Icc 1 n)) = n - 1 := by
  rw [cnt_card u _ (lex_nodup _)
    (((Finset.Icc 1 n).erase u).image fun w => (min w u, max w u))]
  · rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hu, Nat.card_Icc]
    · omega
    · intro x _ y _ e
      simp only [Prod.mk.injEq] at e
      omega
  · intro p
    obtain ⟨a, b⟩ := p
    rw [Finset.mem_Icc] at hu
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_Icc, mem_lex, Prod.mk.injEq]
    constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl, rfl⟩
      omega
    · rintro ⟨⟨ha, hb, hab⟩, h | h⟩
      · exact ⟨b, by omega, by omega, by omega⟩
      · exact ⟨a, by omega, by omega, by omega⟩

lemma cnt_prefix (n : ℕ) (pre suf : List (ℕ × ℕ)) (u v : ℕ)
    (h : lexPairs (Finset.Icc 1 n) = pre ++ (u, v) :: suf) :
    piPos u v = cnt u pre + 1 ∧ piPos v u = cnt v pre + 1 := by
  have nd := lex_nodup (Finset.Icc 1 n)
  have pw := lex_pairwise (Finset.Icc 1 n)
  have hmem : (u, v) ∈ lexPairs (Finset.Icc 1 n) := by rw [h]; simp
  rw [mem_lex] at hmem
  simp only [Finset.mem_Icc] at hmem
  obtain ⟨hu, hv, huv⟩ := hmem
  rw [h] at nd pw
  have hpre : ∀ p, p ∈ pre ↔ p ∈ lexPairs (Finset.Icc 1 n) ∧ LT p (u, v) := by
    intro p
    rw [h]
    rw [List.pairwise_append, List.pairwise_cons] at pw
    constructor
    · intro hp
      exact ⟨List.mem_append_left _ hp, pw.2.2 p hp _ List.mem_cons_self⟩
    · rintro ⟨hp, hlt⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact hp
      rcases List.mem_cons.1 hp with rfl | hp
      · unfold LT at hlt; omega
      · have := pw.2.1.1 p hp
        unfold LT at hlt this; omega
  have ndp : pre.Nodup := nd.of_append_left
  constructor
  · rw [cnt_card u pre ndp (((Finset.Ico 1 v).erase u).image fun w => (min w u, max w u))]
    · rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (by simp; omega), Nat.card_Ico]
      · unfold piPos; rw [if_neg (by omega)]; omega
      · intro x _ y _ e
        simp only [Prod.mk.injEq] at e
        omega
    · intro p
      obtain ⟨a, b⟩ := p
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_Ico, hpre, mem_lex,
        Finset.mem_Icc, Prod.mk.injEq, LT]
      constructor
      · rintro ⟨w, ⟨h1, h2⟩, rfl, rfl⟩
        omega
      · rintro ⟨⟨⟨ha, hb, hab⟩, hlt⟩, h' | h'⟩
        · exact ⟨b, by omega, by omega, by omega⟩
        · exact ⟨a, by omega, by omega, by omega⟩
  · rw [cnt_card v pre ndp ((Finset.Ico 1 u).image fun w => (w, v))]
    · rw [Finset.card_image_of_injOn, Nat.card_Ico]
      · unfold piPos; rw [if_pos huv]; omega
      · intro x _ y _ e
        simp only [Prod.mk.injEq] at e
        omega
    · intro p
      obtain ⟨a, b⟩ := p
      simp only [Finset.mem_image, Finset.mem_Ico, hpre, mem_lex,
        Finset.mem_Icc, Prod.mk.injEq, LT]
      constructor
      · rintro ⟨w, h1, rfl, rfl⟩
        omega
      · rintro ⟨⟨⟨ha, hb, hab⟩, hlt⟩, h' | h'⟩
        · exact ⟨a, by omega, rfl, by omega⟩
        · exact ⟨a, by omega, rfl, by omega⟩

lemma good_lex (n : ℕ) (hn : 0 < n) (vs : List ℕ) (hvs : ∀ u, u ∈ vs ↔ u ∈ Finset.Icc 1 n)
    (suf : List (ℕ × ℕ)) : ∀ pre, lexPairs (Finset.Icc 1 n) = pre ++ suf →
      Good n vs (fun u => cnt u pre) suf := by
  induction suf with
  | nil =>
    intro pre h u hu
    rw [List.append_nil] at h
    show cnt u pre + 1 = n
    rw [← h, cnt_total n u ((hvs u).1 hu)]
    omega
  | cons p suf ih =>
    intro pre h
    obtain ⟨u, v⟩ := p
    have hmem : (u, v) ∈ lexPairs (Finset.Icc 1 n) := by rw [h]; simp
    rw [mem_lex] at hmem
    obtain ⟨hu, hv, huv⟩ := hmem
    simp only at hu hv huv
    obtain ⟨c1, c2⟩ := cnt_prefix n pre suf u v h
    refine ⟨(hvs u).2 hu, (hvs v).2 hv, huv.ne, c1, c2, ?_⟩
    have := ih (pre ++ [(u, v)]) (by rw [h]; simp)
    have e : (fun w => cnt w (pre ++ [(u, v)])) =
        bump (fun w => cnt w pre) u v 1 := by
      funext w
      rw [bump_apply _ _ _ _ _ huv.ne]
      simp [cnt, List.countP_append, List.countP_cons]
    rw [e] at this
    exact this

/- Assembly. -/

def ext (V : Finset ℕ) (θ : ↥V → ℝ) : ℕ → ℝ := fun u => if h : u ∈ V then θ ⟨u, h⟩ else 0

lemma meas_ext (V : Finset ℕ) : Measurable (ext V) := by
  refine measurable_pi_iff.2 fun u => ?_
  unfold ext
  by_cases h : u ∈ V
  · simp only [dif_pos h]; exact measurable_pi_apply _
  · simp only [dif_neg h]; exact measurable_const

noncomputable def out (F : Graph → Graph) (G : Graph) (σ : St) : Graph :=
  if σ.bad then F G else G.withEdges σ.H

lemma meas_out (F : Graph → Graph) (G : Graph) : Measurable (out F G) := by
  have : Measurable (fun p : Finset (Sym2 ℕ) × Bool =>
      if p.2 then F G else G.withEdges p.1) := measurable_of_countable _
  exact this.comp (meas_H.prodMk meas_bad)

def init : St := ⟨fun _ => 0, fun _ => false, ∅, false⟩

lemma init_inv (h : 0 < Dh) : Inv Dh init := by
  intro u _ hc
  have : (0 : ℝ) < Dh := by exact_mod_cast h
  simp only [init] at hc
  linarith

theorem chk_lemma_B_1_law :
    ∀ (n : ℕ) (G : Graph) (D Dhat : ℕ) (εt : ℝ) (F : Graph → Graph),
      G.V = Finset.Icc 1 n → 0 < D → D < Dhat → 0 < εt → IsFallbackRule Dhat F →
      alg5Law D Dhat εt F G = alg1Law D Dhat εt F G := by
  intro n G D Dh εt F hV hD hDD hε _
  have hl2 : IsProbabilityMeasure (laplace (2 / εt)) :=
    NodeStableProj.Dev.Lap.lap_prob _ (by positivity)
  have hl4 := lap4 εt hε
  have hlj : ∀ P : Prop, [Decidable P] →
      IsProbabilityMeasure (laplace (if P then 2 / εt else 4 / εt)) := by
    intro P _
    split <;> assumption
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hV0 : G.V = ∅ := by rw [hV, hn]; rfl
    have hlex : lexPairs G.V = [] := by simp [lexPairs, hV0]
    have h1 : (fun ν : ↥G.V → Fin G.V.card → ℝ => alg1Out D Dh F G (extendNoise ν)) =
        fun _ => G.withEdges ∅ := by
      funext ν
      simp [alg1Out, alg1Final, projTilde, hlex, Alg1State.init]
    have h5 : (fun ν : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ =>
        alg5Out D Dh εt F G (extendNoise5 ν)) = fun _ => G.withEdges ∅ := by
      funext ν
      have hs : G.V.sort (· ≤ ·) = [] := by simp [hV0]
      simp [alg5Out, lexEdges, hlex, hs, Alg5State.init]
    have u1 : noiseLaw εt G.V Set.univ = 1 := by
      have : ∀ j : Fin G.V.card,
          IsProbabilityMeasure (laplace (if (j : ℕ) = 0 then 2 / εt else 4 / εt)) :=
        fun j => hlj _
      unfold noiseLaw
      exact measure_univ
    have u5 : noise5Law εt G.V Set.univ = 1 := by
      have : ∀ j : Fin (2 * G.V.card + 1),
          IsProbabilityMeasure (laplace (if (j : ℕ) = 0 then 2 / εt else 4 / εt)) :=
        fun j => hlj _
      unfold noise5Law
      exact measure_univ
    unfold alg5Law alg1Law
    rw [h1, h5, Measure.map_const, Measure.map_const, u1, u5]
  have hcard : G.V.card = n := by rw [hV, Nat.card_Icc]; omega
  have hne : G.V.Nonempty := Finset.card_pos.1 (by omega)
  let u0 : ↥G.V := ⟨hne.choose, hne.choose_spec⟩
  have hN1 : 0 < G.V.card := by omega
  have hN5 : 0 < 2 * G.V.card + 1 := by omega
  set vs := G.V.sort (· ≤ ·) with hvsdef
  have vsnd : vs.Nodup := Finset.sort_nodup _ _
  have vsmem : ∀ u, u ∈ vs ↔ u ∈ G.V := fun u => Finset.mem_sort _
  have hlex : PairsOK G.V (lexPairs G.V) := fun p hp => by
    rw [mem_lex] at hp; exact ⟨hp.1, hp.2.1, hp.2.2.ne⟩
  have hcnt : ∀ w ∈ G.V, cnt w (lexPairs G.V) = n - 1 := by
    intro w hw
    rw [hV] at hw ⊢
    exact cnt_total n w hw
  have hedges : PairsOK G.V (lexEdges G) := fun p hp =>
    hlex p (List.mem_of_mem_filter hp)
  have hcnte : ∀ w ∈ G.V, cnt w (lexEdges G) ≤ n - 1 := by
    intro w hw
    rw [← hcnt w hw]
    exact List.filter_sublist.countP_le
  -- Algorithm 1 side
  let μ1 : Fin G.V.card → Measure ℝ := fun j =>
    laplace (if (j : ℕ) = 0 then 2 / εt else 4 / εt)
  have hμ1p : ∀ j, IsProbabilityMeasure (μ1 j) := fun j => hlj _
  let η1 : (↥G.V → Fin G.V.card → ℝ) → ℕ → ℝ := fun ω => ext G.V (fun u => ω u ⟨0, hN1⟩)
  have hη1m : Measurable η1 := (meas_ext _).comp
    (measurable_pi_iff.2 fun u => (measurable_pi_apply _).comp (measurable_pi_apply u))
  have hμ1 : ∀ u j, 1 ≤ j → j < G.V.card → μ1 (cd u0 hN1 u j).2 = laplace (4 / εt) := by
    intro u j hj hjN
    show laplace _ = _
    rw [cd_snd u0 hN1 u j hjN, if_neg (by omega)]
  have hk0 : ∀ w ∈ G.V, 0 + cnt w (lexPairs G.V) < G.V.card := by
    intro w hw
    rw [hcnt w hw]; omega
  set ops := ops1 D Dh u0 hN1 η1 G.E (fun _ => 0) (lexPairs G.V) with hops
  have hopsm : ∀ o ∈ ops, OpMeas o := ops1_meas D Dh u0 hN1 η1 G.E hη1m _ _
  have hrun1 : ∀ ω : ↥G.V → Fin G.V.card → ℝ,
      alg1Out D Dh F G (extendNoise ω) = out F G (run ops (init, 0) ω).1 := by
    intro ω
    have hν : ∀ u ∈ G.V, ∀ j < G.V.card,
        extendNoise ω u j = ω (cd u0 hN1 u j).1 (cd u0 hN1 u j).2 := by
      intro u hu j hj
      simp [extendNoise, cd, hu, hj]
    have hη : η1 ω = fun w => extendNoise ω w 0 := by
      funext w
      simp only [η1, ext, extendNoise, dif_pos hN1]
    have h := run1 D Dh G u0 hN1 ω (extendNoise ω) η1 hη hν (lexPairs G.V) hlex
      Alg1State.init (fun _ => 0) (fun _ => rfl) hk0 0
    have e : abs1 Alg1State.init = init := rfl
    rw [e, ← hops] at h
    rw [← h]
    rfl
  -- Algorithm 5 side
  let μ5 : Fin (2 * G.V.card + 1) → Measure (ℝ × ℝ) := fun c =>
    (laplace (if (c : ℕ) = 0 then 2 / εt else 4 / εt)).prod
      (volume.restrict (Set.Icc (0 : ℝ) 1))
  have hμ5p : ∀ j, IsProbabilityMeasure (μ5 j) := fun j => by
    have := hlj ((j : ℕ) = 0)
    exact inferInstanceAs (IsProbabilityMeasure (Measure.prod _ _))
  let η5 : (↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ) → ℕ → ℝ :=
    fun ω => ext G.V (fun u => (ω u ⟨0, hN5⟩).1)
  have hη5m : Measurable η5 := (meas_ext _).comp
    (measurable_pi_iff.2 fun u =>
      measurable_fst.comp ((measurable_pi_apply _).comp (measurable_pi_apply u)))
  have hμ5 : ∀ u j, 1 ≤ j → j < 2 * G.V.card + 1 → μ5 (cd u0 hN5 u j).2 =
      (laplace (4 / εt)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro u j hj hjN
    show Measure.prod (laplace _) _ = _
    rw [cd_snd u0 hN5 u j hjN, if_neg (by omega)]
  have ho0 : ∀ w ∈ G.V, 0 + 2 * cnt w (lexEdges G) + 1 < 2 * G.V.card + 1 := by
    intro w hw
    have := hcnte w hw
    omega
  have vsV : ∀ u ∈ vs, u ∈ G.V := fun u hu => (vsmem u).1 hu
  set opsF := ops5 D Dh εt u0 hN5 η5 G.V.card vs (fun _ => 0) (fun _ => 1) (lexEdges G)
    with hopsF
  have hopsFm : ∀ o ∈ opsF, OpMeas o :=
    ops5_meas D Dh εt u0 hN5 η5 G.V.card vs hε hη5m _ _ _
  have hrun5 : ∀ ω : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ,
      alg5Out D Dh εt F G (extendNoise5 ω) = out F G (run opsF (init, 0) ω).1 := by
    intro ω
    have hν : ∀ u ∈ G.V, ∀ j < 2 * G.V.card + 1,
        extendNoise5 ω u j = ω (cd u0 hN5 u j).1 (cd u0 hN5 u j).2 := by
      intro u hu j hj
      simp [extendNoise5, cd, hu, hj]
    have hη : ∀ w ∈ G.V, (extendNoise5 ω w 0).1 = η5 ω w := by
      intro w hw
      simp only [η5, ext, extendNoise5, dif_pos hw, dif_pos hN5]
    have h := run5 D Dh εt u0 hN5 ω (extendNoise5 ω) η5 hη hν G.V.card vs vsnd vsV
      (lexEdges G) hedges Alg5State.init (fun _ => 0) (fun _ => 1) (fun _ => rfl) (fun _ => rfl)
      ho0 0
    have e : abs5 Alg5State.init = init := rfl
    rw [e, ← hopsF] at h
    rw [← h]
    rfl
  -- compare
  refine Measure.ext fun A hA => ?_
  set φ : St → ENNReal := fun σ => A.indicator 1 (out F G σ) with hφdef
  have hφ : Measurable φ := (measurable_const.indicator hA).comp (meas_out F G)
  have hh1 : Measurable (Function.uncurry
      (fun (_ : ↥G.V → Fin G.V.card → ℝ) (b : St × ℝ) => φ b.1)) :=
    hφ.comp (measurable_fst.comp measurable_snd)
  have hh5 : Measurable (Function.uncurry
      (fun (_ : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ) (b : St × ℝ) => φ b.1)) :=
    hφ.comp (measurable_fst.comp measurable_snd)
  have law : ∀ {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω) (f : Ω → Graph) (g : Ω → St),
      (∀ ω, f ω = out F G (g ω)) → Measurable g → m.map f A = ∫⁻ ω, φ (g ω) ∂m := by
    intro Ω _ m f g hfg hg
    have hf : f = fun ω => out F G (g ω) := funext hfg
    have hfm : Measurable f := hf ▸ (meas_out F G).comp hg
    rw [Measure.map_apply hfm hA, ← lintegral_indicator_one (hfm hA)]
    refine lintegral_congr fun ω => ?_
    show _ = A.indicator 1 (out F G (g ω))
    rw [← hfg]
    rfl
  have g1m : Measurable (fun ω => (run ops (init, 0) ω).1) :=
    measurable_fst.comp (run_meas ops hopsm (fun _ => (init, 0)) measurable_const)
  have g5m : Measurable (fun ω => (run opsF (init, 0) ω).1) :=
    measurable_fst.comp (run_meas opsF hopsFm (fun _ => (init, 0)) measurable_const)
  have L1 : alg1Law D Dh εt F G A =
      ∫⁻ ω, K μ1 ops (fun _ b => φ b.1) ω (init, 0) ∂P (ι := ↥G.V) μ1 := by
    unfold alg1Law
    rw [law _ _ _ hrun1 g1m]
    have hcoord : ∀ o ∈ ops, ∀ ω x, η1 (upd ω o.i x) = η1 ω := by
      intro o ho ω x
      obtain ⟨u, j, e, hu, hlt, hle⟩ := ops1_coords D Dh u0 hN1 η1 G.E _ hlex _ o ho
      have hj : j < G.V.card := by have := hk0 u hu; omega
      simp only [η1]
      congr 1
      funext w
      refine upd_ne ω o.i (w, ⟨0, hN1⟩) ?_ x
      intro h
      have := congrArg (fun z => (z.2 : ℕ)) h
      simp only [e, cd_snd u0 hN1 u j hj] at this
      omega
    exact lazy μ1 ops hopsm (fun _ b => φ b.1) hh1 (fun _ => (init, 0)) measurable_const
      (ops1_nodup D Dh u0 hN1 η1 G.E _ hlex _ hk0)
      (fun o ho o' ho' => ops1_F D Dh u0 hN1 η1 G.E _ hlex o.i (hcoord o ho) _ o' ho')
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have L5 : alg5Law D Dh εt F G A =
      ∫⁻ ω, K μ5 opsF (fun _ b => φ b.1) ω (init, 0) ∂P (ι := ↥G.V) μ5 := by
    unfold alg5Law
    rw [law _ _ _ hrun5 g5m]
    have hcoord : ∀ o ∈ opsF, ∀ ω x, η5 (upd ω o.i x) = η5 ω := by
      intro o ho ω x
      obtain ⟨u, j, e, hu, hlt, hle⟩ :=
        ops5_coords D Dh εt u0 hN5 η5 G.V.card vs vsV _ hedges _ _ o ho
      have hj : j < 2 * G.V.card + 1 := by have := ho0 u hu; omega
      simp only [η5]
      congr 1
      funext w
      refine congrArg Prod.fst (upd_ne ω o.i (w, ⟨0, hN5⟩) ?_ x)
      intro h
      have := congrArg (fun z => (z.2 : ℕ)) h
      simp only [e, cd_snd u0 hN5 u j hj] at this
      omega
    exact lazy μ5 opsF hopsFm (fun _ b => φ b.1) hh5 (fun _ => (init, 0)) measurable_const
      (ops5_nodup D Dh εt u0 hN5 η5 G.V.card vs vsV vsnd _ hedges _ _ ho0)
      (fun o ho o' ho' =>
        ops5_F D Dh εt u0 hN5 η5 G.V.card vs o.i (hcoord o ho) _ _ _ o' ho')
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  -- the common function of the thresholds
  set W : (↥G.V → ℝ) → ENNReal := fun θ =>
    V1 D Dh εt (ext G.V θ) G.E (lexPairs G.V) φ init with hW
  have hinit : Inv Dh init := init_inv Dh (by omega)
  have W1 : ∀ ω, K μ1 ops (fun _ b => φ b.1) ω (init, 0) = W (fun u => ω u ⟨0, hN1⟩) :=
    fun ω => K1 D Dh εt u0 hN1 η1 G.E hε μ1 hμ1 φ ω _ hlex _ hk0 init 0 hinit
  have W5 : ∀ ω, K μ5 opsF (fun _ b => φ b.1) ω (init, 0) = W (fun u => (ω u ⟨0, hN5⟩).1) := by
    intro ω
    obtain ⟨X, _, hXK, hXe⟩ := K5 D Dh εt u0 hN5 η5 G.V.card vs hε μ5 hμ5 φ hφ ω G.E vsV
      (lexEdges G) hedges (fun p hp => by simpa [lexEdges] using (List.mem_filter.1 hp).2)
      _ (fun _ => 1) ho0
    rw [hopsF, hXK init 0 hinit, hXe init hinit]
    have hfil : lexEdges G = (lexPairs G.V).filter fun p => decide (s(p.1, p.2) ∈ G.E) := rfl
    rw [hfil, V5_filter]
    have hg : Good G.V.card vs (fun _ => 0) (lexPairs G.V) := by
      have := good_lex n hn vs (fun u => by rw [vsmem, hV]) (lexPairs (Finset.Icc 1 n)) [] rfl
      have e0 : (fun u => cnt u []) = fun _ => 0 := rfl
      rw [e0] at this
      rw [hcard]
      rw [← hV] at this
      exact this
    have hm := main_eq D Dh εt hε (η5 ω) G.E vs vsnd G.V.card φ (lexPairs G.V) (fun _ => 0)
      (fun _ => 1) hg (fun _ => le_rfl) init hinit
    rw [← hm]
    have hP : ∀ (ws : List ℕ) (ψ : St → ENNReal),
        Pend D Dh εt (η5 ω) (fun _ => 0 + 1 - 1) ws ψ = ψ := by
      intro ws ψ
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        show Sk D Dh εt (η5 ω) w (0 + 1 - 1) _ = ψ
        funext σ
        simp only [Sk, Nat.add_sub_cancel, if_true]
        exact congrFun ih σ
    rw [hP]
  have Wm : Measurable W := by
    have e : W = fun θ => K μ1 ops (fun _ b => φ b.1) (fun u _ => θ u) (init, 0) := by
      funext θ
      rw [W1]
    rw [e]
    have := K_meas μ1 ops hopsm (fun _ b => φ b.1) hh1
    exact this.comp ((measurable_pi_iff.2 fun u => measurable_pi_iff.2 fun _ =>
      measurable_pi_apply u).prodMk measurable_const)
  have mp1 : MeasurePreserving (fun (ω : ↥G.V → Fin G.V.card → ℝ) u => ω u ⟨0, hN1⟩)
      (P (ι := ↥G.V) μ1) (Measure.pi fun _ : ↥G.V => laplace (2 / εt)) := by
    refine measurePreserving_pi (fun _ : ↥G.V => Measure.pi μ1)
      (fun _ : ↥G.V => laplace (2 / εt)) (f := fun _ x => x ⟨0, hN1⟩) (fun _ => ?_)
    have h := measurePreserving_eval μ1 ⟨0, hN1⟩
    have e : μ1 ⟨0, hN1⟩ = laplace (2 / εt) := by
      show laplace _ = _
      rw [if_pos rfl]
    rw [e] at h
    exact h
  have mp5 : MeasurePreserving
      (fun (ω : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ) u => (ω u ⟨0, hN5⟩).1)
      (P (ι := ↥G.V) μ5) (Measure.pi fun _ : ↥G.V => laplace (2 / εt)) := by
    refine measurePreserving_pi (fun _ : ↥G.V => Measure.pi μ5)
      (fun _ : ↥G.V => laplace (2 / εt)) (f := fun _ x => (x ⟨0, hN5⟩).1) (fun _ => ?_)
    have h := measurePreserving_eval μ5 ⟨0, hN5⟩
    have e : μ5 ⟨0, hN5⟩ = (laplace (2 / εt)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      show Measure.prod (laplace _) _ = _
      rw [if_pos rfl]
    rw [e] at h
    exact (measurePreserving_fst (μ := laplace (2 / εt))
      (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).comp h
  rw [L1, L5, lintegral_congr W1, lintegral_congr W5, mp1.lintegral_comp Wm,
    mp5.lintegral_comp Wm]

end NodeStableProj.Dev.B1law
end

section
open MeasureTheory

namespace NodeStableProj.Dev.B1red
open NodeStableProj.Main

theorem chk_lemma_B_1 :
    (∀ (n : ℕ) (G : Graph) (D Dhat : ℕ) (εt : ℝ) (F : Graph → Graph),
      G.V = Finset.Icc 1 n → 0 < D → D < Dhat → 0 < εt → IsFallbackRule Dhat F →
      alg5Law D Dhat εt F G = alg1Law D Dhat εt F G) ∧
    (∃ P : Program, Admissible P ∧
      (∀ (n : ℕ) (G : Graph) (D Dhat : ℕ) (εt : ℝ) (vs : List ℕ),
        G.V = Finset.Icc 1 n → 0 < D → D < Dhat → 0 < εt → IsEncoding G vs (lexEdges G) →
        ∃ F : Graph → Graph, IsFallbackRule Dhat F ∧
          projectionProgramLaw P D Dhat εt vs (lexEdges G) =
            (alg5Law D Dhat εt F G).map edgeOutput) ∧
      ∃ C : ℝ, ∀ (n : ℕ) (G : Graph) (D Dhat : ℕ) (εt : ℝ) (vs : List ℕ),
        G.V = Finset.Icc 1 n → 0 < D → D < Dhat → 0 < εt → IsEncoding G vs (lexEdges G) →
        2 ≤ n → 2 ≤ G.E.card →
        HaltsWithin P (projectionInit D Dhat εt vs (lexEdges G)) (C * (n + G.E.card))) ∧
    (∃ P : Program, Admissible P ∧
      (∀ (n : ℕ) (G : Graph) (D Dhat : ℕ) (εt : ℝ) (vs : List ℕ) (es : List (ℕ × ℕ)),
        G.V = Finset.Icc 1 n → 0 < D → D < Dhat → 0 < εt → IsEncoding G vs es →
        ∃ F : Graph → Graph, IsFallbackRule Dhat F ∧
          projectionProgramLaw P D Dhat εt vs es =
            (alg5Law D Dhat εt F G).map edgeOutput) ∧
      ∃ C : ℝ, ∀ (n : ℕ) (G : Graph) (D Dhat : ℕ) (εt : ℝ) (vs : List ℕ) (es : List (ℕ × ℕ)),
        G.V = Finset.Icc 1 n → 0 < D → D < Dhat → 0 < εt → IsEncoding G vs es →
        2 ≤ n → 2 ≤ G.E.card →
        HaltsWithin P (projectionInit D Dhat εt vs es)
          (C * (n + G.E.card * Real.log G.E.card))) :=
  ⟨NodeStableProj.Dev.B1law.chk_lemma_B_1_law, lemma_B_1_sorted_program, lemma_B_1_general_program⟩

end NodeStableProj.Dev.B1red
end

theorem solution : type_of% @NodeStableProj.Dev.B1red.chk_lemma_B_1 := @NodeStableProj.Dev.B1red.chk_lemma_B_1
