-- Prove2me | solution 1 for SkipListConc.lemma_4_11
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:07:09.194721+00:00
-- url     : https://prove2.me/submissions/cab03334-3d6d-47e3-a320-30028e1b395b

import Mathlib
import Definitions.hex_73.hex_d5.Def_SkipListConc_IsPromotionNoise
import Definitions.hex_7b.hex_08.Def_SkipListConc_height
import Definitions.hex_41.hex_6d.Def_SkipListConc_servedHeight
import Definitions.hex_3d.hex_5c.Def_SkipListConc_gapA
import Definitions.hex_2e.hex_3d.Def_SkipListConc_presentAt
import Definitions.hex_2e.hex_d2.Def_SkipListConc_heightAt
import Definitions.hex_7c.hex_4b.Def_SkipListConc_failuresBefore
import Theorems.hex_5a.hex_62.Thm_SkipListConc_lemma_4_1
import Theorems.hex_4b.hex_fe.Thm_SkipListConc_corollary_3_5

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.QCommon

open SkipListConc

noncomputable def F (p : ℝ) {K : ℕ} (c : ℕ) (w : ℝ × (ℕ → Fin K) × ℕ) : ℕ :=
  if w.1 ≤ p ^ c then c + ((w.2.1 c : ℕ) + 1) + w.2.2 else c

lemma measF_slice (p : ℝ) (K : ℕ) (c : ℕ) : Measurable (F p (K := K) c) := by
  unfold F
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ measurable_const
  have h1 : Measurable (fun w : ℝ × (ℕ → Fin K) × ℕ => ((w.2.1 c : ℕ) + 1)) :=
    (measurable_from_top (f := fun i : Fin K => (i : ℕ) + 1)).comp
      ((measurable_pi_apply c).comp (measurable_fst.comp measurable_snd))
  exact (measurable_const.add h1).add (measurable_snd.comp measurable_snd)

lemma measF {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (K : ℕ) (A : Ω → ℕ)
    (W : Ω → ℝ × (ℕ → Fin K) × ℕ) (hA : Measurable A) (hW : Measurable W) :
    Measurable (fun ω => F p (A ω) (W ω)) := by
  have : Measurable (fun q : ℕ × (ℝ × (ℕ → Fin K) × ℕ) => F p q.1 q.2) :=
    measurable_from_prod_countable_right (fun c => measF_slice p K c)
  exact this.comp (hA.prodMk hW)

lemma height_succ (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (i : ℕ) (ω : Ω) :
    height p ξ x (i + 2) ω = F p (height p ξ x (i + 1) ω) (ξ (x, i + 2) ω) := by
  simp only [height, F]

lemma height_meas {Ω : Type*} [m : MeasurableSpace Ω] (p : ℝ) {K : ℕ} {α : Type*}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (i : ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ i → Measurable (ξ (x, k))) : Measurable (height p ξ x i) := by
  induction i with
  | zero => exact measurable_const
  | succ n ih =>
    rcases n with _ | n
    · have h1 := h 1 le_rfl le_rfl
      have h2 : Measurable (fun w : ℝ × (ℕ → Fin K) × ℕ => (((w.2.1 0 : ℕ) + 1) + w.2.2)) :=
        ((measurable_from_top (f := fun i : Fin K => (i : ℕ) + 1)).comp
          ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))).add
          (measurable_snd.comp measurable_snd)
      exact h2.comp h1
    · have h1 := ih (fun k hk1 hk2 => h k hk1 (by omega))
      have h2 := h (n + 2) (by omega) le_rfl
      have := measF p K _ _ h1 h2
      have e : height p ξ x (n + 1 + 1) = fun ω => F p (height p ξ x (n + 1) ω) (ξ (x, n + 2) ω) := by
        funext ω; exact height_succ p ξ x n ω
      rw [e]; exact this

lemma le_F (p : ℝ) {K : ℕ} (c : ℕ) (w : ℝ × (ℕ → Fin K) × ℕ) : c ≤ F p c w := by
  unfold F; split_ifs <;> omega

lemma height_mono (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (ω : Ω) : Monotone (fun j => height p ξ x j ω) := by
  apply monotone_nat_of_le_succ
  intro n
  rcases n with _ | n
  · simp only [height]; omega
  · show height p ξ x (n + 1) ω ≤ height p ξ x (n + 2) ω
    rw [height_succ]; exact le_F p _ _

lemma height_pos (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (ω : Ω) (j : ℕ) : 1 ≤ height p ξ x j ω := by
  have := height_mono p ξ x ω (Nat.zero_le j)
  simpa [height] using this

def Sx {α : Type*} (x : α) (j : ℕ) : Set (α × ℕ) := {i | i.1 = x ∧ 1 ≤ i.2 ∧ i.2 ≤ j}

noncomputable def Mset {α Ω : Type*} {K : ℕ} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (S : Set (α × ℕ)) : MeasurableSpace Ω :=
  ⨆ i ∈ S, MeasurableSpace.comap (ξ i) inferInstance

lemma Mset_mono {α Ω : Type*} {K : ℕ}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) {S T : Set (α × ℕ)} (h : S ⊆ T) :
    Mset ξ S ≤ Mset ξ T :=
  iSup₂_le fun i hi => le_iSup₂ (f := fun i (_ : i ∈ T) =>
    MeasurableSpace.comap (ξ i) inferInstance) i (h hi)

lemma meas_xi_M {α Ω : Type*} {K : ℕ}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) {S : Set (α × ℕ)} {i : α × ℕ} (hi : i ∈ S) :
    Measurable[Mset ξ S] (ξ i) :=
  Measurable.mono (comap_measurable (ξ i))
    (le_iSup₂ (f := fun i (_ : i ∈ S) => MeasurableSpace.comap (ξ i) inferInstance) i hi) le_rfl

lemma height_meas_M (p : ℝ) {α Ω : Type*} {K : ℕ}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (j j' : ℕ) (h : j ≤ j') :
    Measurable[Mset ξ (Sx x j')] (height p ξ x j) := by
  refine @height_meas Ω (Mset ξ (Sx x j')) p K α ξ x j ?_
  intro k hk1 hk2
  exact meas_xi_M ξ (show (x, k) ∈ Sx x j' from ⟨rfl, hk1, by omega⟩)


lemma indepB {α Ω : Type*} [DecidableEq α] [mΩ : MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P]
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hmeas : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ P) (σ : List α) :
    iIndep (fun y : σ.toFinset => Mset ξ (Sx (y : α) (σ.count (y : α)))) P := by
  have hm : iIndep (fun i => MeasurableSpace.comap (ξ i) (inferInstance : MeasurableSpace _)) P :=
    hind
  have hle : ∀ i, MeasurableSpace.comap (ξ i) (inferInstance : MeasurableSpace _) ≤ mΩ :=
    fun i => (hmeas i).comap_le
  rw [iIndep_iff]
  intro s f hf
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, MeasurableSet[Mset ξ (Sx (i : α) (σ.count (i : α)))] (f i) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih hf']
    let U : Set (α × ℕ) := {i | ∃ z ∈ s, i ∈ Sx (z : α) (σ.count (z : α))}
    have hdisj : Disjoint (Sx (a : α) (σ.count (a : α))) U := by
      rw [Set.disjoint_left]
      rintro ⟨u, v⟩ ⟨h1, h2, h3⟩ ⟨z, hz, h4, h5, h6⟩
      simp only at h1 h4
      have : (z : α) = (a : α) := h4.symm.trans h1
      have hza : z = a := Subtype.ext this
      exact ha (hza ▸ hz)
    have hI := indep_iSup_of_disjoint hle hm hdisj
    have h1 : MeasurableSet[Mset ξ (Sx (a : α) (σ.count (a : α)))] (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : MeasurableSet[Mset ξ U] (⋂ i ∈ s, f i) := by
      refine @Finset.measurableSet_biInter _ _ (Mset ξ U) _ s (fun z hz => ?_)
      have hsub : Sx (z : α) (σ.count (z : α)) ⊆ U := fun i hi => ⟨z, hz, hi⟩
      exact Mset_mono ξ hsub _ (hf' z hz)
    exact (Indep_iff _ _ _).1 hI _ _ h1 h2



end SkipListConc.Dev.QCommon
end

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.L411

open SkipListConc

lemma levelSteps_emb {β α : Type*} [LinearOrder β] [LinearOrder α] (ι : β ↪o α) (S : Finset β)
    (h : α → ℕ) (x : β) (ℓ : ℕ) :
    levelSteps (S.map ι.toEmbedding) h (ι x) ℓ = levelSteps S (h ∘ ι) x ℓ := by
  unfold levelSteps
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro y hy
  simp [Function.comp]

lemma fb_ge {Ω : Type*} (B : ℕ → Ω → Bool) (m : ℕ) (ω : Ω)
    (h : (m : ℕ∞) ≤ failuresBefore B 1 ω) : ∀ i < m, B i ω = false := by
  intro i hi
  by_contra hb
  have hb' : B i ω = true := by simpa using hb
  have hex : ∃ n, 1 ≤ ((Finset.range n).filter fun i => B i ω = true).card :=
    ⟨i + 1, Finset.card_pos.2 ⟨i, by simp [hb']⟩⟩
  unfold failuresBefore at h
  rw [dif_pos hex] at h
  have h1 : Nat.find hex ≤ i + 1 := Nat.find_min' hex (Finset.card_pos.2 ⟨i, by simp [hb']⟩)
  have h2 : m ≤ Nat.find hex - 1 := by exact_mod_cast h
  omega

lemma present_sub {α : Type*} [LinearOrder α] (σ : List α) (t : ℕ) :
    SkipListConc.presentAt σ t ⊆ σ.toFinset := by
  intro y hy
  unfold SkipListConc.presentAt at hy
  exact List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hy))

lemma tail_fb {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (B : ℕ → Ω' → Bool) (hBm : ∀ i, Measurable (B i))
    (hBind : iIndepFun B P') (hBp : ∀ i, P' {ω | B i ω = true} = ENNReal.ofReal p) (m : ℕ) :
    P' {ω | (m : ℕ∞) ≤ failuresBefore B 1 ω} ≤ ENNReal.ofReal ((1 - p) ^ m) := by
  have hsub : {ω | (m : ℕ∞) ≤ failuresBefore B 1 ω} ⊆
      ⋂ i ∈ (Finset.range m : Finset ℕ), B i ⁻¹' {false} := by
    intro ω hω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_range]
    exact fb_ge B m ω hω
  refine (measure_mono hsub).trans ?_
  have := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hBind) (Finset.range m)
    (sets := fun _ => ({false} : Set Bool)) (fun i _ => measurableSet_singleton _)
  rw [this]
  have h1 : ∀ i, P' (B i ⁻¹' {false}) = ENNReal.ofReal (1 - p) := by
    intro i
    have hc : B i ⁻¹' {false} = {ω | B i ω = true}ᶜ := by
      ext ω; simp
    have hm : MeasurableSet {ω | B i ω = true} := (hBm i) (measurableSet_singleton true)
    rw [hc, prob_compl_eq_one_sub hm, hBp i]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
  simp only [h1, Finset.prod_const, Finset.card_range]
  rw [ENNReal.ofReal_pow (by linarith)]

lemma reduction (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {α Ω : Type*} [LinearOrder α]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Finset α) (x : α)
    (hx : x ∈ S) (h : α → Ω → ℕ) (hmeas : ∀ y, Measurable (h y))
    (hpos : ∀ y ∈ S, ∀ ω, 1 ≤ h y ω) (hind : iIndepFun (fun y : S => h y) P)
    (hhaz : ∀ y ∈ S, y ≠ x → ∀ ℓ : ℕ, 1 ≤ ℓ →
      ENNReal.ofReal p * P {ω | ℓ ≤ h y ω} ≤ P {ω | ℓ + 1 ≤ h y ω})
    (r : ℕ) (hr : 1 ≤ r) :
    P {ω | r ≤ levelSteps S (fun y => h y ω) x (h x ω)} ≤ ENNReal.ofReal ((1 - p) ^ (r - 1)) := by
  classical
  set n := S.card with hn
  let ι : Fin n ↪o α := S.orderEmbOfFin rfl
  have hιS : ∀ i, ι i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  have hrange : ∀ y ∈ S, ∃ i, ι i = y := by
    intro y hy
    have : y ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hy
    exact this
  have hSmap : S = (Finset.univ : Finset (Fin n)).map ι.toEmbedding := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hy; obtain ⟨i, hi⟩ := hrange y hy; exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩; exact hιS i
  obtain ⟨j, hj⟩ := hrange x hx
  subst hj
  let π₀ : Ω → (Fin n → ℕ) := fun ω i => h (ι i) ω
  have hπ₀ : Measurable π₀ := measurable_pi_lambda _ (fun i => hmeas _)
  let P₀ : Measure (Fin n → ℕ) := P.map π₀
  haveI : IsProbabilityMeasure P₀ := Measure.isProbabilityMeasure_map hπ₀.aemeasurable
  let h₀ : Fin n → (Fin n → ℕ) → ℕ := fun i w => max 1 (w i)
  have hh₀m : ∀ i, Measurable (h₀ i) := fun i =>
    measurable_const.max (measurable_pi_apply i)
  have hh₀π : ∀ i ω, h₀ i (π₀ ω) = h (ι i) ω := fun i ω =>
    max_eq_right (hpos _ (hιS i) ω)
  have hP₀ : ∀ i (A : Set ℕ), P₀ (h₀ i ⁻¹' A) = P (h (ι i) ⁻¹' A) := by
    intro i A
    rw [Measure.map_apply hπ₀ ((hh₀m i) (MeasurableSet.of_discrete))]
    congr 1
    ext ω
    simp [hh₀π]
  have hind'' : iIndepFun (fun i : Fin n => h (ι i)) P :=
    hind.precomp (g := fun i : Fin n => (⟨ι i, hιS i⟩ : S)) (fun a b hab => by
      simpa using hab)
  have hind₀ : iIndepFun (fun i : Fin n => h₀ i) P₀ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    have hI : P₀ (⋂ i ∈ s, h₀ i ⁻¹' sets i) = P (⋂ i ∈ s, h (ι i) ⁻¹' sets i) := by
      rw [Measure.map_apply hπ₀ (Finset.measurableSet_biInter _
        (fun i _ => (hh₀m i) MeasurableSet.of_discrete))]
      congr 1
      ext ω
      simp [hh₀π]
    rw [hI, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind'') s
      (fun i _ => MeasurableSet.of_discrete)]
    exact Finset.prod_congr rfl (fun i _ => (hP₀ i (sets i)).symm)
  have hind₀' : iIndepFun (fun y : (Finset.univ : Finset (Fin n)) => h₀ y) P₀ :=
    hind₀.precomp (g := fun y : (Finset.univ : Finset (Fin n)) => (y : Fin n)) Subtype.val_injective
  obtain ⟨Ω', _, P', π, B, hP', hmp, hBm, hBind, hBp, _, hlev, _, _⟩ :=
    lemma_4_1 p hp0 hp1 (Finset.univ : Finset (Fin n)) j (Finset.mem_univ _) P₀ h₀ hh₀m
      (fun y _ w => le_max_left _ _) hind₀'
      (fun y _ hy ℓ hℓ => by
        have h1 := hP₀ y (Set.Ici ℓ)
        have h2 := hP₀ y (Set.Ici (ℓ + 1))
        have h3 := hhaz (ι y) (hιS y) (fun e => hy (ι.injective e)) ℓ hℓ
        show ENNReal.ofReal p * P₀ (h₀ y ⁻¹' Set.Ici ℓ) ≤ P₀ (h₀ y ⁻¹' Set.Ici (ℓ + 1))
        rw [h1, h2]; exact h3)
  haveI := hP'
  let g : (Fin n → ℕ) → ℕ := fun w => levelSteps Finset.univ (fun i => h₀ i w) j (h₀ j w)
  have hg : Measurable g := measurable_of_countable g
  have e1 : ∀ ω, levelSteps S (fun y => h y ω) (ι j) (h (ι j) ω) = g (π₀ ω) := by
    intro ω
    have := levelSteps_emb ι Finset.univ (fun y => h y ω) j (h (ι j) ω)
    rw [← hSmap] at this
    rw [this]
    simp only [g, hh₀π]
    rfl
  have hset : {ω | r ≤ levelSteps S (fun y => h y ω) (ι j) (h (ι j) ω)} =
      π₀ ⁻¹' {w | r ≤ g w} := by
    ext ω; simp [e1]
  have hmeasG : MeasurableSet {w : Fin n → ℕ | r ≤ g w} := hg measurableSet_Ici
  calc P {ω | r ≤ levelSteps S (fun y => h y ω) (ι j) (h (ι j) ω)}
      = P₀ {w | r ≤ g w} := by rw [hset, Measure.map_apply hπ₀ hmeasG]
    _ = P' (π ⁻¹' {w | r ≤ g w}) := (hmp.measure_preimage hmeasG.nullMeasurableSet).symm
    _ ≤ P' {ω' | ((r - 1 : ℕ) : ℕ∞) ≤ failuresBefore B 1 ω'} := by
        apply measure_mono
        intro ω' hω'
        have h1 := hlev ω'
        have h2 : (r : ℕ∞) ≤ ((g (π ω') : ℕ) : ℕ∞) := by exact_mod_cast hω'
        have h3 := h2.trans h1
        simp only [Set.mem_setOf_eq]
        generalize failuresBefore B 1 ω' = N at h3 ⊢
        induction N using ENat.recTopCoe with
        | top => exact le_top
        | coe m =>
          have : r ≤ 1 + m := by exact_mod_cast h3
          exact_mod_cast (by omega : r - 1 ≤ m)
    _ ≤ ENNReal.ofReal ((1 - p) ^ (r - 1)) :=
        tail_fb P' p hp0.le hp1.le B hBm hBind hBp (r - 1)

lemma indep_heights {α Ω : Type*} [DecidableEq α] [mΩ : MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) (σ : List α)
    (a : σ.toFinset → ℕ) (ha : ∀ y, a y ≤ σ.count (y : α)) :
    iIndepFun (fun y : σ.toFinset => height p ξ (y : α) (a y)) P := by
  have hBind := QCommon.indepB P ξ hmeas hind σ
  rw [iIndepFun_iff_iIndep (fun y => inferInstance)]
  rw [iIndep_iff]
  intro s g hg
  refine (iIndep_iff _ _).1 hBind s (fun i hi => ?_)
  exact (QCommon.height_meas_M p ξ (i : α) (a i) (σ.count (i : α)) (ha i)).comap_le _ (hg i hi)

lemma hazard_of_cor {α Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (hmeas : ∀ i, Measurable (ξ i)) (x : α) (j : ℕ)
    (hcor : ∀ ℓ : ℕ, 1 ≤ ℓ → P {ω | ℓ ≤ height p ξ x j ω} ≠ 0 →
        ENNReal.ofReal p ≤ ProbabilityTheory.cond P {ω | ℓ ≤ height p ξ x j ω}
            {ω | ℓ + 1 ≤ height p ξ x j ω}) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ENNReal.ofReal p * P {ω | ℓ ≤ height p ξ x j ω} ≤ P {ω | ℓ + 1 ≤ height p ξ x j ω} := by
  have hH : Measurable (height p ξ x j) := QCommon.height_meas p ξ x j (fun k _ _ => hmeas _)
  have hA : MeasurableSet {ω | ℓ ≤ height p ξ x j ω} := hH measurableSet_Ici
  by_cases h0 : P {ω | ℓ ≤ height p ξ x j ω} = 0
  · rw [h0, mul_zero]; exact bot_le
  · have h1 := hcor ℓ hℓ h0
    rw [ProbabilityTheory.cond_apply hA] at h1
    have hsub : {ω | ℓ + 1 ≤ height p ξ x j ω} ∩ {ω | ℓ ≤ height p ξ x j ω} =
        {ω | ℓ + 1 ≤ height p ξ x j ω} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; omega
    have hinter : {ω | ℓ ≤ height p ξ x j ω} ∩ {ω | ℓ + 1 ≤ height p ξ x j ω} =
        {ω | ℓ + 1 ≤ height p ξ x j ω} := by
      rw [Set.inter_comm]; exact hsub
    rw [hinter] at h1
    have h2 : ENNReal.ofReal p * P {ω | ℓ ≤ height p ξ x j ω} ≤ ((P {ω | ℓ ≤ height p ξ x j ω})⁻¹ * P {ω | ℓ + 1 ≤ height p ξ x j ω}) * P {ω | ℓ ≤ height p ξ x j ω} := by gcongr
    refine h2.trans (le_of_eq ?_)
    rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

end SkipListConc.Dev.L411

namespace SkipListConc

open MeasureTheory ProbabilityTheory

theorem chk_lemma_4_11 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α Ω : Type*} [LinearOrder α] [MeasurableSpace Ω] (P : Measure Ω)
    (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (hξ : IsPromotionNoise p K μJ P ξ) (σ : List α) (t : Fin σ.length) (r : ℕ) (hr : 1 ≤ r) :
    P {ω | r ≤ gapA p ξ σ (servedHeight p ξ σ t ω) t ω} ≤
      ENNReal.ofReal ((1 - p) ^ (r - 1)) := by
  haveI := hξ.isProbabilityMeasure
  have hcnt : ∀ y ∈ σ.toFinset, (σ.take t).count y ≤ σ.count y := fun y _ =>
    (List.take_sublist _ _).count_le y
  have hmeasH : ∀ y, Measurable (fun ω => heightAt p ξ σ t y ω) := fun y =>
    Dev.QCommon.height_meas p ξ y _ (fun k _ _ => hξ.measurable _)
  have hind := Dev.L411.indep_heights P p ξ hξ.measurable hξ.indep σ
    (fun y => (σ.take t).count (y : α)) (fun y => hcnt y y.2)
  have hind' : iIndepFun (fun y : presentAt σ t => fun ω => heightAt p ξ σ t (y : α) ω) P :=
    hind.precomp (g := fun y : presentAt σ t => (⟨(y : α), Dev.L411.present_sub σ t y.2⟩ : σ.toFinset))
      (fun a b hab => Subtype.ext (by simpa using hab))
  have hx : σ.get t ∈ presentAt σ t := by
    unfold presentAt
    rw [List.mem_toFinset]
    have : t.1 < (σ.take (t.1 + 1)).length := by simp
    have := List.getElem_mem this
    simpa [List.getElem_take] using this
  have hj : ∀ y ∈ presentAt σ t, y ≠ σ.get t → 1 ≤ opCount σ y t := by
    intro y hy hne
    unfold presentAt at hy
    rw [List.mem_toFinset, List.take_succ, List.getElem?_eq_getElem t.2] at hy
    simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | hy
    · exact List.count_pos_iff.2 hy
    · exact absurd hy hne
  exact Dev.L411.reduction p hp0 hp1 P (presentAt σ t) (σ.get t) hx
    (fun y ω => heightAt p ξ σ t y ω) hmeasH
    (fun y _ ω => Dev.QCommon.height_pos p ξ y ω _) hind'
    (fun y hy hne ℓ hℓ =>
      Dev.L411.hazard_of_cor P p ξ hξ.measurable y (opCount σ y t)
        (fun ℓ hℓ h0 => (corollary_3_5 p hp0 hp1 K hK P μJ ξ hξ y (opCount σ y t)
          (hj y hy hne)).2 ℓ hℓ h0) ℓ hℓ) r hr

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_4_11 := @SkipListConc.chk_lemma_4_11
