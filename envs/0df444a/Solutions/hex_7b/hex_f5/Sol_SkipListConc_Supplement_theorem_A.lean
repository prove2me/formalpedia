-- Prove2me | solution 1 for SkipListConc.Supplement.theorem_A
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:59:35.572843+00:00
-- url     : https://prove2.me/submissions/617bdf71-d894-4d49-afa9-b822925e99fd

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
import Definitions.hex_b1.hex_c8.Def_SennottDP_ResidualLife_Distributions
import Definitions.hex_2b.hex_1a.Def_SkipListConc_dVert
import Definitions.hex_86.hex_a4.Def_SkipListConc_dMor
import Definitions.hex_9e.hex_3a.Def_SkipListConc_hitTime
import Theorems.hex_8a.hex_57.Thm_SkipListConc_lemma_2_5
import Theorems.hex_f9.hex_55.Thm_SkipListConc_lemma_2_6
import Theorems.hex_18.hex_bc.Thm_SkipListConc_lemma_2_7
import Definitions.hex_ac.hex_af.Def_SkipListConc_Supplement_chargeBench
import Definitions.hex_f1.hex_77.Def_SkipListConc_Supplement_chargeCost
import Definitions.hex_41.hex_6f.Def_SkipListConc_horSteps
import Definitions.hex_24.hex_7a.Def_SkipListConc_searchCost
import Theorems.hex_4a.hex_af.Thm_SkipListConc_lemma_2_2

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

lemma present_sub {α : Type*} [LinearOrder α] (σ : List α) (t : ℕ) :
    SkipListConc.presentAt σ t ⊆ σ.toFinset := by
  intro y hy
  unfold SkipListConc.presentAt at hy
  exact List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hy))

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

end SkipListConc
end

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.L46

lemma geomTrials_sum (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑' k : ℕ, ENNReal.ofReal (q * (1 - q) ^ k) = 1 := by
  have hs : Summable (fun k : ℕ => q * (1 - q) ^ k) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left q
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by
    have : 0 ≤ 1 - q := by linarith
    positivity) hs, tsum_mul_left,
    tsum_geometric_of_lt_one (by linarith) (by linarith)]
  have : q * (1 - (1 - q))⁻¹ = 1 := by rw [sub_sub_cancel]; exact mul_inv_cancel₀ hq0.ne'
  rw [this]; simp

lemma ae_ne_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (G : Ω → ℕ∞) (hG : Measurable G)
    (hlaw : ∀ m : ℕ, 1 ≤ m → P {ω | G ω = m} = SennottDP.ResidualLife.geomTrials q m) :
    ∀ᵐ ω ∂P, G ω ≠ ⊤ := by
  have hmeasE : ∀ m : ℕ, MeasurableSet {ω | G ω = ((m + 1 : ℕ) : ℕ∞)} :=
    fun m => hG (measurableSet_singleton _)
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ => {ω | G ω = ((m + 1 : ℕ) : ℕ∞)}) := by
    intro a b hab
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2
    rw [h1] at h2
    have := Nat.cast_injective h2
    omega
  have h1 : P (⋃ m : ℕ, {ω | G ω = ((m + 1 : ℕ) : ℕ∞)}) = 1 := by
    rw [measure_iUnion hdisj hmeasE]
    have : ∀ m : ℕ, P {ω | G ω = ((m + 1 : ℕ) : ℕ∞)} = ENNReal.ofReal (q * (1 - q) ^ m) := by
      intro m
      rw [hlaw (m + 1) (by omega)]
      simp [SennottDP.ResidualLife.geomTrials]
    simp_rw [this]
    exact geomTrials_sum q hq0 hq1
  have hsub : {ω | G ω = ⊤} ⊆ (⋃ m : ℕ, {ω | G ω = ((m + 1 : ℕ) : ℕ∞)})ᶜ := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_setOf_eq, hω, not_exists]
    intro i
    exact ENat.top_ne_coe _
  have hmU : MeasurableSet (⋃ m : ℕ, {ω | G ω = ((m + 1 : ℕ) : ℕ∞)}) := MeasurableSet.iUnion hmeasE
  have : P {ω | G ω = ⊤} = 0 := by
    refine le_antisymm ?_ bot_le
    calc P {ω | G ω = ⊤} ≤ P (⋃ m : ℕ, {ω | G ω = ((m + 1 : ℕ) : ℕ∞)})ᶜ := measure_mono hsub
      _ = 0 := by rw [prob_compl_eq_one_sub hmU, h1]; simp
  rw [ae_iff]
  simpa using this


lemma prod_indep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : ℕ → Ω → ℕ∞) (hGm : ∀ r, 1 ≤ r → Measurable (G r))
    (hGi : iIndepFun (fun r : {r : ℕ // 1 ≤ r} => G r) P)
    (Y : ℕ → ℕ∞ → ENNReal) (hY : ∀ r, Measurable (Y r)) (n : ℕ) :
    ∫⁻ ω, ∏ r ∈ Finset.Icc 1 n, Y r (G r ω) ∂P = ∏ r ∈ Finset.Icc 1 n, ∫⁻ ω, Y r (G r ω) ∂P := by
  have hX : iIndepFun (fun r : {r : ℕ // 1 ≤ r} => (Y r) ∘ (G r)) P :=
    hGi.comp (fun r : {r : ℕ // 1 ≤ r} => Y r) (fun r => hY r)
  have := lintegral_prod_eq_prod_lintegral_of_indepFun
    ((Finset.Icc 1 n).subtype (fun r => 1 ≤ r)) (fun (r : {r : ℕ // 1 ≤ r}) => (Y r) ∘ (G r)) hX
    (fun r => (hY r).comp (hGm r r.2))
  have hfil : (Finset.Icc 1 n).filter (fun r => 1 ≤ r) = Finset.Icc 1 n :=
    Finset.filter_true_of_mem (fun r hr => (Finset.mem_Icc.1 hr).1)
  have e1 : ∀ ω, ∏ x ∈ (Finset.Icc 1 n).subtype (fun r => 1 ≤ r), ((Y x) ∘ (G x)) ω =
      ∏ r ∈ Finset.Icc 1 n, Y r (G r ω) := by
    intro ω
    simp only [Function.comp_apply]
    rw [Finset.prod_subtype_eq_prod_filter (fun r => Y r (G r ω)), hfil]
  have e2 : ∏ x ∈ (Finset.Icc 1 n).subtype (fun r => 1 ≤ r), ∫⁻ ω, ((Y x) ∘ (G x)) ω ∂P =
      ∏ r ∈ Finset.Icc 1 n, ∫⁻ ω, Y r (G r ω) ∂P := by
    simp only [Function.comp_apply]
    rw [Finset.prod_subtype_eq_prod_filter (fun r => ∫⁻ ω, Y r (G r ω) ∂P), hfil]
  simp only [e1, e2] at this
  exact this


lemma toNat_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (q : ℝ) (G : Ω → ℕ∞)
    (hlaw : ∀ m : ℕ, 1 ≤ m → P {ω | G ω = m} = SennottDP.ResidualLife.geomTrials q m) :
    ∀ m : ℕ, 1 ≤ m → P {ω | (G ω).toNat = m} = SennottDP.ResidualLife.geomTrials q m := by
  intro m hm
  have : {ω | (G ω).toNat = m} = {ω | G ω = m} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    exact ENat.toNat_eq_iff (by omega)
  rw [this]; exact hlaw m hm

end SkipListConc.Dev.L46

namespace SkipListConc

end SkipListConc
end

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.SA

open SkipListConc

lemma fb_lt {Ω : Type*} (B : ℕ → Ω → Bool) (r : ℕ) (hr : 1 ≤ r) (n : ℕ) (ω : Ω)
    (h : (n : ℕ∞) ≤ failuresBefore B r ω) :
    ((Finset.range (n + r - 1)).filter fun i => B i ω = true).card < r := by
  by_contra hc
  push_neg at hc
  have hex : ∃ m, r ≤ ((Finset.range m).filter fun i => B i ω = true).card := ⟨_, hc⟩
  unfold failuresBefore at h
  rw [dif_pos hex] at h
  have h1 : Nat.find hex ≤ n + r - 1 := Nat.find_min' hex hc
  have h2 : n ≤ Nat.find hex - r := by exact_mod_cast h
  have h3 : r ≤ ((Finset.range (n + r - 1)).filter fun i => B i ω = true).card := hc
  have h4 : ((Finset.range (n + r - 1)).filter fun i => B i ω = true).card ≤ n + r - 1 :=
    (Finset.card_filter_le _ _).trans (by simp)
  omega

lemma nb_tail {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (B : ℕ → Ω' → Bool) (hBm : ∀ i, Measurable (B i))
    (hBind : iIndepFun B P') (hBp : ∀ i, P' {ω | B i ω = true} = ENNReal.ofReal p)
    (r : ℕ) (hr : 1 ≤ r) (n : ℕ) :
    P' {ω | (n : ℕ∞) ≤ failuresBefore B r ω} ≤
      ENNReal.ofReal (Real.exp (r * Real.log 2 - p * ((n : ℝ) + r - 1) / 2)) := by
  set X : ℕ → Ω' → ℝ := fun i ω => if B i ω = true then 1 else 0 with hX
  have hXm : ∀ i, Measurable (X i) := fun i =>
    Measurable.ite (hBm i (measurableSet_singleton true)) measurable_const measurable_const
  have hXi : iIndepFun X P' :=
    hBind.comp (fun _ b => if b = true then (1 : ℝ) else 0) (fun _ => measurable_of_countable _)
  set m := n + r - 1 with hm
  set S : Ω' → ℝ := ∑ i ∈ Finset.range m, X i with hS
  have hsub : {ω | (n : ℕ∞) ≤ failuresBefore B r ω} ⊆ {ω | S ω ≤ r} := by
    intro ω hω
    have h1 := fb_lt B r hr n ω hω
    simp only [Set.mem_setOf_eq, hS, hX]
    rw [Finset.sum_apply, Finset.sum_boole]
    exact_mod_cast h1.le
  have hmgf : ∀ i, mgf (X i) P' (-Real.log 2) = 1 - p / 2 := by
    intro i
    have hA : MeasurableSet {ω | B i ω = true} := hBm i (measurableSet_singleton true)
    have hfun : (fun ω => Real.exp (-Real.log 2 * X i ω)) =
        fun ω => 1 - (1 / 2) * ({ω | B i ω = true}.indicator (1 : Ω' → ℝ) ω) := by
      ext ω
      by_cases hb : B i ω = true
      · simp [hX, hb, Real.exp_neg, Real.exp_log]
        norm_num
      · simp [hX, hb]
    unfold mgf
    rw [hfun, integral_sub (integrable_const _), integral_const_mul, integral_indicator_one hA]
    · simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      have : P'.real {ω | B i ω = true} = p := by
        rw [Measure.real, hBp i, ENNReal.toReal_ofReal hp0.le]
      rw [this]; ring
    · exact ((integrable_const (1 : ℝ)).indicator hA).const_mul _
  have hSm : Measurable S := by
    have : S = fun ω => ∑ i ∈ Finset.range m, X i ω := by
      ext ω; simp [hS, Finset.sum_apply]
    rw [this]; exact Finset.measurable_sum _ (fun i _ => hXm i)
  have hint : Integrable (fun ω => Real.exp (-Real.log 2 * S ω)) P' := by
    refine Integrable.of_bound (C := 2 ^ m) ?_ ?_
    · exact (Real.measurable_exp.comp (measurable_const.mul hSm)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : -Real.log 2 * S ω ≤ m * Real.log 2 := by
        have h0 : 0 ≤ S ω := by
          rw [hS, Finset.sum_apply]
          exact Finset.sum_nonneg (fun i _ => by simp only [hX]; split_ifs <;> norm_num)
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      calc Real.exp (-Real.log 2 * S ω) ≤ Real.exp (m * Real.log 2) := Real.exp_le_exp.2 this
        _ = 2 ^ m := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hch := measure_le_le_exp_mul_mgf (μ := P') (X := S) (t := -Real.log 2) (r : ℝ)
    (by have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num); linarith) hint
  have hmgfS : mgf S P' (-Real.log 2) = (1 - p / 2) ^ m := by
    rw [hS, iIndepFun.mgf_sum hXi hXm, Finset.prod_congr rfl (fun i _ => hmgf i)]
    simp
  rw [hmgfS] at hch
  calc P' {ω | (n : ℕ∞) ≤ failuresBefore B r ω} ≤ P' {ω | S ω ≤ r} := measure_mono hsub
    _ = ENNReal.ofReal (P'.real {ω | S ω ≤ r}) := by rw [ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-(-Real.log 2) * r) * (1 - p / 2) ^ m) :=
        ENNReal.ofReal_le_ofReal hch
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : (1 - p / 2) ^ m ≤ Real.exp (-(p / 2)) ^ m := by
          apply pow_le_pow_left₀ (by linarith)
          have := Real.add_one_le_exp (-(p / 2))
          linarith
        have h2 : (m : ℝ) = n + r - 1 := by
          rw [hm]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        calc Real.exp (-(-Real.log 2) * r) * (1 - p / 2) ^ m
            ≤ Real.exp (-(-Real.log 2) * r) * Real.exp (-(p / 2)) ^ m :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = _ := by
              rw [← Real.exp_nat_mul, ← Real.exp_add, h2]
              congr 1; ring


lemma fb_mono {Ω' : Type*} (B : ℕ → Ω' → Bool) (r r' : ℕ) (hr : 1 ≤ r) (hrr : r ≤ r')
    (hmono : ∀ k : ℕ, 1 ≤ k → ∀ ω' : Ω', failuresBefore B k ω' ≤ failuresBefore B (k + 1) ω')
    (ω' : Ω') : failuresBefore B r ω' ≤ failuresBefore B r' ω' := by
  induction r', hrr using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (hmono k (le_trans hr hk) ω')

lemma hor_emb {β α : Type*} [LinearOrder β] [LinearOrder α] (ι : β ↪o α) (S : Finset β)
    (h : α → ℕ) (x : β) :
    horSteps (S.map ι.toEmbedding) h (ι x) = horSteps S (h ∘ ι) x ∧
      (S.map ι.toEmbedding).sup h = S.sup (h ∘ ι) := by
  have hs : (S.map ι.toEmbedding).sup h = S.sup (h ∘ ι) := Finset.sup_map _ _ _
  refine ⟨?_, hs⟩
  unfold horSteps
  rw [hs]
  refine Finset.sum_congr (by simp [Function.comp]) (fun ℓ _ => ?_)
  exact L411.levelSteps_emb ι S h x ℓ

lemma reduction2 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {α Ω : Type*} [LinearOrder α]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Finset α) (x : α)
    (hx : x ∈ S) (h : α → Ω → ℕ) (hmeas : ∀ y, Measurable (h y))
    (hpos : ∀ y ∈ S, ∀ ω, 1 ≤ h y ω) (hind : iIndepFun (fun y : S => h y) P)
    (hhaz : ∀ y ∈ S, y ≠ x → ∀ ℓ : ℕ, 1 ≤ ℓ →
      ENNReal.ofReal p * P {ω | ℓ ≤ h y ω} ≤ P {ω | ℓ + 1 ≤ h y ω})
    (r0 : ℕ) (hr0 : 1 ≤ r0) (n : ℕ) :
    P {ω | S.sup (fun y => h y ω) - h x ω + 1 ≤ r0 ∧ n < horSteps S (fun y => h y ω) x} ≤
      ENNReal.ofReal (Real.exp (r0 * Real.log 2 - p * ((n : ℝ) + r0 - 1) / 2)) := by
  classical
  set k := S.card with hk
  let ι : Fin k ↪o α := S.orderEmbOfFin rfl
  have hιS : ∀ i, ι i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  have hrange : ∀ y ∈ S, ∃ i, ι i = y := by
    intro y hy
    have : y ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hy
    exact this
  have hSmap : S = (Finset.univ : Finset (Fin k)).map ι.toEmbedding := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hy; obtain ⟨i, hi⟩ := hrange y hy; exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩; exact hιS i
  obtain ⟨j, hj⟩ := hrange x hx
  subst hj
  let π₀ : Ω → (Fin k → ℕ) := fun ω i => h (ι i) ω
  have hπ₀ : Measurable π₀ := measurable_pi_lambda _ (fun i => hmeas _)
  let P₀ : Measure (Fin k → ℕ) := P.map π₀
  haveI : IsProbabilityMeasure P₀ := Measure.isProbabilityMeasure_map hπ₀.aemeasurable
  let h₀ : Fin k → (Fin k → ℕ) → ℕ := fun i w => max 1 (w i)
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
  have hind'' : iIndepFun (fun i : Fin k => h (ι i)) P :=
    hind.precomp (g := fun i : Fin k => (⟨ι i, hιS i⟩ : S)) (fun a b hab => by
      simpa using hab)
  have hind₀ : iIndepFun (fun i : Fin k => h₀ i) P₀ := by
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
  have hind₀' : iIndepFun (fun y : (Finset.univ : Finset (Fin k)) => h₀ y) P₀ :=
    hind₀.precomp (g := fun y : (Finset.univ : Finset (Fin k)) => (y : Fin k)) Subtype.val_injective
  obtain ⟨Ω', _, P', π, B, hP', hmp, hBm, hBind, hBp, hlev, _, _, hmono⟩ :=
    lemma_4_1 p hp0 hp1 (Finset.univ : Finset (Fin k)) j (Finset.mem_univ _) P₀ h₀ hh₀m
      (fun y _ w => le_max_left _ _) hind₀'
      (fun y _ hy ℓ hℓ => by
        have h1 := hP₀ y (Set.Ici ℓ)
        have h2 := hP₀ y (Set.Ici (ℓ + 1))
        have h3 := hhaz (ι y) (hιS y) (fun e => hy (ι.injective e)) ℓ hℓ
        show ENNReal.ofReal p * P₀ (h₀ y ⁻¹' Set.Ici ℓ) ≤ P₀ (h₀ y ⁻¹' Set.Ici (ℓ + 1))
        rw [h1, h2]; exact h3)
  haveI := hP'
  let g : (Fin k → ℕ) → Prop := fun w =>
    (Finset.univ : Finset (Fin k)).sup (fun i => h₀ i w) - h₀ j w + 1 ≤ r0 ∧
      n < horSteps Finset.univ (fun i => h₀ i w) j
  have hmeasG : MeasurableSet {w : Fin k → ℕ | g w} := MeasurableSet.of_discrete
  have e1 : ∀ ω, (S.sup (fun y => h y ω) - h (ι j) ω + 1 ≤ r0 ∧
      n < horSteps S (fun y => h y ω) (ι j)) ↔ g (π₀ ω) := by
    intro ω
    have := hor_emb ι Finset.univ (fun y => h y ω) j
    rw [← hSmap] at this
    rw [this.1, this.2]
    simp only [g, hh₀π]
    rfl
  have hset : {ω | S.sup (fun y => h y ω) - h (ι j) ω + 1 ≤ r0 ∧
      n < horSteps S (fun y => h y ω) (ι j)} = π₀ ⁻¹' {w | g w} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage]; exact e1 ω
  calc P {ω | S.sup (fun y => h y ω) - h (ι j) ω + 1 ≤ r0 ∧
        n < horSteps S (fun y => h y ω) (ι j)}
      = P₀ {w | g w} := by rw [hset, Measure.map_apply hπ₀ hmeasG]
    _ = P' (π ⁻¹' {w | g w}) := (hmp.measure_preimage hmeasG.nullMeasurableSet).symm
    _ ≤ P' {ω' | (n : ℕ∞) ≤ failuresBefore B r0 ω'} := by
        apply measure_mono
        intro ω' hω'
        obtain ⟨hR, hn⟩ := hω'
        have h1 := hlev ω'
        have hR1 : 1 ≤ (Finset.univ : Finset (Fin k)).sup (fun i => h₀ i (π ω')) - h₀ j (π ω') + 1 :=
          Nat.le_add_left _ _
        have h5 := fb_mono B _ r0 hR1 hR hmono ω'
        have h6 : ((horSteps Finset.univ (fun i => h₀ i (π ω')) j : ℕ) : ℕ∞) ≤ 1 + failuresBefore B r0 ω' :=
          h1.trans (by gcongr)
        have h2 : ((n + 1 : ℕ) : ℕ∞) ≤ ((horSteps Finset.univ (fun i => h₀ i (π ω')) j : ℕ) : ℕ∞) := by
          exact_mod_cast hn
        have h3 := h2.trans h6
        simp only [Set.mem_setOf_eq]
        generalize failuresBefore B r0 ω' = N at h3 ⊢
        induction N using ENat.recTopCoe with
        | top => exact le_top
        | coe m =>
          have : n + 1 ≤ 1 + m := by exact_mod_cast h3
          exact_mod_cast (by omega : n ≤ m)
    _ ≤ _ := nb_tail P' p hp0 hp1 B hBm hBind hBp r0 hr0 n


lemma count_sum_le {α : Type*} [DecidableEq α] (l : List α) (A : Finset α) :
    ∑ y ∈ A, l.count y ≤ l.length := by
  calc ∑ y ∈ A, l.count y ≤ ∑ y ∈ A ∪ l.toFinset, l.count y :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ y ∈ l.toFinset, l.count y := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro y _ hy
        exact List.count_eq_zero.2 (fun h => hy (List.mem_toFinset.2 h))
    _ = l.length := List.sum_toFinset_count_eq_length l

lemma p_rpow_logb (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (z : ℝ) (hz : 0 < z) :
    p ^ Real.logb (1 / p) z = z⁻¹ := by
  have hb0 : 0 < 1 / p := by positivity
  have hb1 : 1 / p ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq hp0.ne'] at h; linarith
  have h1 := Real.rpow_logb hb0 hb1 hz
  rw [one_div, Real.inv_rpow hp0.le] at h1
  rw [one_div]
  calc p ^ Real.logb p⁻¹ z = ((p ^ Real.logb p⁻¹ z)⁻¹)⁻¹ := (inv_inv _).symm
    _ = z⁻¹ := by rw [h1]

lemma term_tail (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ) (y : α)
    (j : ℕ) (T : ℝ) (hjT : (j : ℝ) ≤ T) (hT : 1 ≤ T) (a : ℝ) (ha : 0 < a) :
    P {ω | (K : ℝ) + Real.logb (1 / p) T + a ≤ (height p ξ y j ω : ℝ)} ≤
      ENNReal.ofReal (p ^ a * j / T) := by
  have hlog : 0 ≤ Real.logb (1 / p) T := by
    apply Real.logb_nonneg _ hT
    rw [lt_div_iff₀ hp0]; linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : {ω | (K : ℝ) + Real.logb (1 / p) T + a ≤ (height p ξ y 0 ω : ℝ)} = ∅ := by
      ext ω
      simp only [height, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      push_cast; linarith
    rw [this]; simp
  · have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hjT' : 0 < T / j := by positivity
    have h2 := (lemma_2_2 p hp0 hp1 K hK P μJ ξ hξ y).2 j hj (a + Real.logb (1 / p) (T / j))
      (by
        have : 0 ≤ Real.logb (1 / p) (T / j) := by
          apply Real.logb_nonneg _ ((one_le_div hj').2 hjT)
          rw [lt_div_iff₀ hp0]; linarith
        linarith)
    have heq : (K : ℝ) + Real.logb (1 / p) j + (a + Real.logb (1 / p) (T / j)) =
        (K : ℝ) + Real.logb (1 / p) T + a := by
      have : Real.logb (1 / p) T = Real.logb (1 / p) j + Real.logb (1 / p) (T / j) := by
        rw [← Real.logb_mul hj'.ne' hjT'.ne']; congr 1; field_simp
      linarith
    rw [heq] at h2
    refine h2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [Real.rpow_add hp0, p_rpow_logb p hp0 hp1 _ hjT']
    field_simp

lemma hmax_tail (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α Ω : Type*} [LinearOrder α] [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ)
    (σ : List α) (t : ℕ) (a : ℝ) (ha : 0 < a) :
    P {ω | (K : ℝ) + Real.logb (1 / p) ((t : ℝ) + 1) + a ≤
        (((presentAt σ t).sup (fun y => heightAt p ξ σ t y ω) : ℕ) : ℝ)} ≤
      ENNReal.ofReal (p ^ a) := by
  set T : ℝ := (t : ℝ) + 1 with hT
  have hT1 : 1 ≤ T := by rw [hT]; linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  have hlog : 0 ≤ Real.logb (1 / p) T := by
    apply Real.logb_nonneg _ hT1
    rw [lt_div_iff₀ hp0]; linarith
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hsub : {ω | (K : ℝ) + Real.logb (1 / p) T + a ≤
        (((presentAt σ t).sup (fun y => heightAt p ξ σ t y ω) : ℕ) : ℝ)} ⊆
      ⋃ y ∈ presentAt σ t, {ω | (K : ℝ) + Real.logb (1 / p) T + a ≤
        (height p ξ y (opCount σ y t) ω : ℝ)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    by_cases hne : (presentAt σ t).Nonempty
    · obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_sup _ hne (fun y => heightAt p ξ σ t y ω)
      rw [hyeq] at hω
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨y, hy, hω⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne] at hω
      simp only [Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero] at hω
      linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ y ∈ presentAt σ t, P {ω | (K : ℝ) + Real.logb (1 / p) T + a ≤
        (height p ξ y (opCount σ y t) ω : ℝ)} ≤
      ENNReal.ofReal (p ^ a * (opCount σ y t : ℝ) / T) := by
    intro y _
    refine term_tail p hp0 hp1 K hK P μJ ξ hξ y _ T ?_ hT1 a ha
    have : opCount σ y t ≤ t := by
      unfold opCount
      exact (List.count_le_length).trans (by simp)
    rw [hT]; exact_mod_cast Nat.le_succ_of_le this
  refine (Finset.sum_le_sum hterm).trans ?_
  have hpa : 0 ≤ p ^ a := Real.rpow_nonneg hp0.le _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.sum_div, ← Finset.mul_sum]
  have h1 : (∑ y ∈ presentAt σ t, (opCount σ y t : ℝ)) ≤ T := by
    have := count_sum_le (σ.take t) (presentAt σ t)
    have h2 : ∑ y ∈ presentAt σ t, opCount σ y t ≤ t := by
      unfold opCount; exact this.trans (by simp)
    have : ((∑ y ∈ presentAt σ t, opCount σ y t : ℕ) : ℝ) ≤ t := by exact_mod_cast h2
    push_cast at this
    rw [hT]; linarith
  calc p ^ a * (∑ y ∈ presentAt σ t, (opCount σ y t : ℝ)) / T ≤ p ^ a * T / T := by
        gcongr
    _ = p ^ a := by field_simp


lemma markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y)
    (B : ℝ) (hB : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ ≤ ENNReal.ofReal B) (c : ℝ) (hc : 0 < c) :
    μ {ω | c ≤ Y ω} ≤ ENNReal.ofReal (B / c) := by
  have h1 := mul_meas_ge_le_lintegral₀ (μ := μ) (f := fun ω => ENNReal.ofReal (Y ω))
    (ENNReal.measurable_ofReal.comp hY).aemeasurable (ENNReal.ofReal c)
  have h2 : μ {ω | c ≤ Y ω} ≤ μ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (Y ω)} :=
    measure_mono (fun ω hω => ENNReal.ofReal_le_ofReal hω)
  have h3 : ENNReal.ofReal c * μ {ω | c ≤ Y ω} ≤ ENNReal.ofReal B :=
    (by gcongr : ENNReal.ofReal c * μ {ω | c ≤ Y ω} ≤ ENNReal.ofReal c * μ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (Y ω)}).trans (h1.trans hB)
  rw [ENNReal.ofReal_div_of_pos hc]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hc)) (Or.inl ENNReal.ofReal_ne_top)]
  rwa [mul_comm]

lemma morris_mono (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α)
    (ω : Ω) : Monotone (fun j => morris p ξ x j ω) := by
  apply monotone_nat_of_le_succ
  intro n
  rcases n with _ | n
  · simp [morris]
  · show morris p ξ x (n + 1) ω ≤ morris p ξ x (n + 2) ω
    simp only [morris]
    split_ifs <;> omega

lemma geom_sum_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, p ^ m / p ^ r ≤ 1 / (1 - p) := by
  have h1 : ∀ r ∈ Finset.Icc 1 m, p ^ m / p ^ r = p ^ (m - r) := by
    intro r hr
    have := (Finset.mem_Icc.1 hr).2
    rw [div_eq_iff (pow_pos hp0 r).ne', ← pow_add]
    congr 1; omega
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ r ∈ Finset.Icc 1 m, p ^ (m - r) ≤ ∑ i ∈ Finset.range m, p ^ i := by
    apply le_of_eq
    rw [Finset.range_eq_Ico]
    apply Finset.sum_bij (fun r _ => m - r)
    · intro r hr; simp only [Finset.mem_Icc, Finset.mem_Ico] at hr ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
    · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨m - b, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro r _; rfl
  refine h2.trans ?_
  rw [geom_sum_eq hp1.ne]
  have h1p : 0 < 1 - p := by linarith
  have hne : p - 1 ≠ 0 := by linarith
  have : (p ^ m - 1) / (p - 1) = (1 - p ^ m) / (1 - p) := by
    rw [← neg_sub 1 p, ← neg_sub (1 : ℝ) (p ^ m), div_neg, neg_div]
    simp
  rw [this]
  apply div_le_div_of_nonneg_right _ h1p.le
  have := pow_pos hp0 m
  linarith

lemma serv_tail (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ) (x : α)
    (j m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) :
    P {ω | height p ξ x j ω < m + 1} ≤
      ENNReal.ofReal (Real.exp (1 / (1 - p) - p ^ m * j / 2)) := by
  haveI := hξ.isProbabilityMeasure
  obtain ⟨G, hG1, hG2, hG3⟩ := lemma_2_6 p hp0 hp1 K hK P μJ ξ hξ x
  have hq : ∀ r, 0 < p ^ r ∧ p ^ r ≤ 1 :=
    fun r => ⟨pow_pos hp0 r, pow_le_one₀ hp0.le hp1.le⟩
  have hae : ∀ᵐ ω ∂P, ∀ r, 1 ≤ r → G r ω ≠ ⊤ := by
    rw [ae_all_iff]
    intro r
    by_cases hr : 1 ≤ r
    · exact (L46.ae_ne_top P (p ^ r) (hq r).1 (hq r).2 (G r) (hG1 r hr).1
        (hG1 r hr).2).mono (fun ω h _ => h)
    · exact Filter.Eventually.of_forall (fun ω h => absurd h hr)
  set lam : ℝ := p ^ m / 2 with hlam
  have hlam0 : 0 < lam := by positivity
  set Z : Ω → ℝ := fun ω => ∑ r ∈ Finset.Icc 1 m, (((G r ω).toNat : ℕ) : ℝ) with hZ
  have hZm : Measurable Z := by
    refine Finset.measurable_sum _ (fun r hr => ?_)
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    exact (measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp
      ((measurable_of_countable (fun g : ℕ∞ => g.toNat)).comp (hG1 r hr1).1)
  have hsub : ∀ᵐ ω ∂P, height p ξ x j ω < m + 1 → (j : ℝ) ≤ Z ω := by
    filter_upwards [hae] with ω hω hlt
    have hM : morris p ξ x j ω < m + 1 := lt_of_le_of_lt (lemma_2_5 p hp0 hp1 ξ x ω j hj) hlt
    have hH : ((j : ℕ) : ℕ∞) < hitTime p ξ x (m + 1) ω := by
      unfold hitTime
      by_cases h : ∃ j', 1 ≤ j' ∧ m + 1 ≤ morris p ξ x j' ω
      · rw [dif_pos h]
        have hspec := Nat.find_spec h
        have : j < Nat.find h := by
          by_contra hc
          push_neg at hc
          have := morris_mono p ξ x ω hc
          have h2 := hspec.2
          simp only at this
          omega
        exact_mod_cast this
      · rw [dif_neg h]; exact ENat.coe_lt_top _
    rw [hG3 ω (m + 1) (by omega)] at hH
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm1] at hH
    have hfin : ∑ r ∈ Finset.Icc 1 m, G r ω = (((∑ r ∈ Finset.Icc 1 m, (G r ω).toNat : ℕ)) : ℕ∞) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      exact (ENat.coe_toNat (hω r (Finset.mem_Icc.1 hr).1)).symm
    rw [hfin] at hH
    have : j < 1 + ∑ r ∈ Finset.Icc 1 m, (G r ω).toNat := by exact_mod_cast hH
    have h3 : j ≤ ∑ r ∈ Finset.Icc 1 m, (G r ω).toNat := by omega
    simp only [hZ]
    exact_mod_cast h3
  have hmom : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Z ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (1 / (1 - p))) := by
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp (lam * Z ω)) =
        ∏ r ∈ Finset.Icc 1 m, ENNReal.ofReal (Real.exp (lam * (((G r ω).toNat : ℕ) : ℝ))) := by
      intro ω
      simp only [hZ]
      rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun r _ => (Real.exp_pos _).le)]
    simp_rw [hpt]
    have hmeasY : ∀ _r : ℕ, Measurable (fun g : ℕ∞ =>
        ENNReal.ofReal (Real.exp (lam * ((g.toNat : ℕ) : ℝ)))) :=
      fun _ => measurable_of_countable _
    rw [L46.prod_indep P G (fun r hr => (hG1 r hr).1) hG2
      (fun _ g => ENNReal.ofReal (Real.exp (lam * ((g.toNat : ℕ) : ℝ)))) hmeasY m]
    have h1 : ∀ r ∈ Finset.Icc 1 m, ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (((G r ω).toNat : ℕ) : ℝ))) ∂P ≤
        ENNReal.ofReal (Real.exp (2 * lam / p ^ r)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
      have hrm : r ≤ m := (Finset.mem_Icc.1 hr).2
      have hle : lam ≤ p ^ r / 2 := by
        rw [hlam]
        have : p ^ m ≤ p ^ r := pow_le_pow_of_le_one hp0.le hp1.le hrm
        linarith
      exact lemma_2_7 P (p ^ r) (hq r).1 (hq r).2 (fun ω => (G r ω).toNat)
        ((measurable_of_countable (fun g : ℕ∞ => g.toNat)).comp (hG1 r hr1).1)
        (L46.toNat_law P (p ^ r) (G r) ((hG1 r hr1).2)) lam hlam0.le hle
    refine (Finset.prod_le_prod' h1).trans ?_
    rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ => (Real.exp_pos _).le), ← Real.exp_sum]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have : ∑ r ∈ Finset.Icc 1 m, 2 * lam / p ^ r = ∑ r ∈ Finset.Icc 1 m, p ^ m / p ^ r := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [hlam]; ring
    rw [this]
    exact geom_sum_le p hp0 hp1 m
  have hcj : 0 < Real.exp (lam * j) := Real.exp_pos _
  have hmk := markov P (fun ω => Real.exp (lam * Z ω))
    (Real.measurable_exp.comp (measurable_const.mul hZm)) _ hmom _ hcj
  calc P {ω | height p ξ x j ω < m + 1} ≤ P {ω | Real.exp (lam * j) ≤ Real.exp (lam * Z ω)} := by
        apply measure_mono_ae
        filter_upwards [hsub] with ω hω hlt
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hω hlt) hlam0.le)
    _ ≤ _ := hmk.trans (le_of_eq (by
        congr 1
        rw [← Real.exp_sub]; congr 1; rw [hlam]; ring))


noncomputable def Bnd (p : ℝ) (K : ℕ) (a u : ℝ) : ℝ :=
  (K : ℝ) + a + u / Real.log (1 / p) + Real.logb (1 / p) 2 +
    Real.logb (1 / p) (2 * (u + 1 / (1 - p)))

noncomputable def nBnd (p : ℝ) (r0 : ℕ) (u : ℝ) : ℕ :=
  ⌈(2 / p) * ((r0 : ℝ) * Real.log 2 + u)⌉₊

lemma Bnd_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K) (a u : ℝ)
    (ha : 1 ≤ a) (hu : 1 ≤ u) : 1 ≤ Bnd p K a u := by
  have hL : 0 < Real.log (1 / p) := Real.log_pos (by rw [lt_div_iff₀ hp0]; linarith)
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1p : 0 < 1 - p := by linarith
  have hc0 : 1 ≤ 1 / (1 - p) := by rw [le_div_iff₀ h1p]; linarith
  have h2 : 0 ≤ Real.logb (1 / p) 2 := by
    unfold Real.logb; exact div_nonneg (Real.log_nonneg (by norm_num)) hL.le
  have h3 : 0 ≤ Real.logb (1 / p) (2 * (u + 1 / (1 - p))) := by
    unfold Real.logb; exact div_nonneg (Real.log_nonneg (by linarith)) hL.le
  have h4 : 0 ≤ u / Real.log (1 / p) := div_nonneg (by linarith) hL.le
  unfold Bnd; linarith

lemma Bnd_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ a u : ℝ, 1 ≤ a → 1 ≤ u → Bnd p K a u ≤ D * (a + u) := by
  have hL : 0 < Real.log (1 / p) := Real.log_pos (by rw [lt_div_iff₀ hp0]; linarith)
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1p : 0 < 1 - p := by linarith
  set c0 : ℝ := 1 / (1 - p) with hc0
  have hc0' : 1 ≤ c0 := by rw [hc0, le_div_iff₀ h1p]; linarith
  refine ⟨K + 1 + (3 + 2 * c0 + Real.log 2) / Real.log (1 / p), by positivity, ?_⟩
  intro a u ha hu
  have hlog : Real.logb (1 / p) (2 * (u + c0)) ≤ (2 * u + 2 * c0) / Real.log (1 / p) := by
    unfold Real.logb
    apply div_le_div_of_nonneg_right _ hL.le
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * (u + c0) by linarith)
    linarith
  have hl2 : Real.logb (1 / p) 2 = Real.log 2 / Real.log (1 / p) := rfl
  have hE : 2 ≤ a + u := by linarith
  unfold Bnd
  rw [← hc0]
  have e1 : u / Real.log (1 / p) + Real.log 2 / Real.log (1 / p) + (2 * u + 2 * c0) / Real.log (1 / p)
      = (3 * u + 2 * c0 + Real.log 2) / Real.log (1 / p) := by ring
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have e2 : (3 * u + 2 * c0 + Real.log 2) / Real.log (1 / p) ≤
      (3 + 2 * c0 + Real.log 2) / Real.log (1 / p) * (a + u) := by
    rw [← mul_div_right_comm]
    apply div_le_div_of_nonneg_right _ hL.le
    nlinarith
  have : (K : ℝ) + a + u / Real.log (1 / p) + Real.logb (1 / p) 2 +
      Real.logb (1 / p) (2 * (u + c0)) ≤ K + a + (3 * u + 2 * c0 + Real.log 2) / Real.log (1 / p) := by
    rw [hl2] at *
    linarith
  refine this.trans ?_
  nlinarith

lemma total_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ a u : ℝ, 1 ≤ a → 1 ≤ u →
      ((⌈Bnd p K a u⌉₊ : ℕ) : ℝ) + (nBnd p ⌈Bnd p K a u⌉₊ u : ℝ) ≤ C1 * (a + u) := by
  obtain ⟨D, hD, hDle⟩ := Bnd_le p hp0 hp1 K hK
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨(D + 1) + (2 / p) * (Real.log 2 * (D + 1) + 1) + 1, by positivity, ?_⟩
  intro a u ha hu
  have hB1 := Bnd_pos p hp0 hp1 K hK a u ha hu
  have hB := hDle a u ha hu
  set B := Bnd p K a u with hBdef
  set r0 := ⌈B⌉₊ with hr0
  have hr0le : (r0 : ℝ) ≤ B + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hnle : (nBnd p r0 u : ℝ) ≤ (2 / p) * ((r0 : ℝ) * Real.log 2 + u) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hE : 1 ≤ a + u := by linarith
  have hB' : B + 1 ≤ (D + 1) * (a + u) := by nlinarith
  have h2p : 0 < 2 / p := by positivity
  have h3 : (r0 : ℝ) * Real.log 2 + u ≤ (Real.log 2 * (D + 1) + 1) * (a + u) := by
    have : (r0 : ℝ) * Real.log 2 ≤ ((D + 1) * (a + u)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (hr0le.trans hB') hl2
    nlinarith
  have h4 : (2 / p) * ((r0 : ℝ) * Real.log 2 + u) ≤ (2 / p) * ((Real.log 2 * (D + 1) + 1) * (a + u)) :=
    mul_le_mul_of_nonneg_left h3 h2p.le
  nlinarith


lemma hor_tail (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α Ω : Type*} [LinearOrder α] [MeasurableSpace Ω] (P : Measure Ω)
    (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (hξ : IsPromotionNoise p K μJ P ξ) (σ : List α) (t : Fin σ.length) (r0 : ℕ) (hr0 : 1 ≤ r0)
    (n : ℕ) :
    P {ω | (presentAt σ t).sup (fun y => heightAt p ξ σ t y ω) - heightAt p ξ σ t (σ.get t) ω + 1 ≤ r0 ∧
        n < horSteps (presentAt σ t) (fun y => heightAt p ξ σ t y ω) (σ.get t)} ≤
      ENNReal.ofReal (Real.exp (r0 * Real.log 2 - p * ((n : ℝ) + r0 - 1) / 2)) := by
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
  exact reduction2 p hp0 hp1 P (presentAt σ t) (σ.get t) hx
    (fun y ω => heightAt p ξ σ t y ω) hmeasH
    (fun y _ ω => Dev.QCommon.height_pos p ξ y ω _) hind'
    (fun y hy hne ℓ hℓ =>
      Dev.L411.hazard_of_cor P p ξ hξ.measurable y (opCount σ y t)
        (fun ℓ hℓ h0 => (corollary_3_5 p hp0 hp1 K hK P μJ ξ hξ y (opCount σ y t)
          (hj y hy hne)).2 ℓ hℓ h0) ℓ hℓ) r0 hr0 n


noncomputable def mOf (p : ℝ) (j : ℕ) (u : ℝ) : ℕ :=
  ⌊Real.logb (1 / p) ((j : ℝ) / (2 * (u + 1 / (1 - p))))⌋₊

lemma s_lower (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ) (u : ℝ) (hu : 1 ≤ u) (s : ℕ)
    (hs : 1 ≤ s) (hms : mOf p j u + 1 ≤ s) :
    Real.logb (1 / p) ((j : ℝ) + 1) - Real.logb (1 / p) 2 -
        Real.logb (1 / p) (2 * (u + 1 / (1 - p))) < s := by
  have hb : 1 < 1 / p := by rw [lt_div_iff₀ hp0]; linarith
  have h1p : 0 < 1 - p := by linarith
  have hc0 : 1 ≤ 1 / (1 - p) := by rw [le_div_iff₀ h1p]; linarith
  have hq : 0 < 2 * (u + 1 / (1 - p)) := by linarith
  have h2 : 0 ≤ Real.logb (1 / p) 2 := Real.logb_nonneg hb (by norm_num)
  have h3 : 0 ≤ Real.logb (1 / p) (2 * (u + 1 / (1 - p))) := Real.logb_nonneg hb (by linarith)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Nat.cast_zero, zero_add, Real.logb_one]
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  · have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hy : Real.logb (1 / p) ((j : ℝ) / (2 * (u + 1 / (1 - p)))) <
        (mOf p j u : ℝ) + 1 := Nat.lt_floor_add_one _
    have hms' : (mOf p j u : ℝ) + 1 ≤ s := by exact_mod_cast hms
    rw [Real.logb_div hj'.ne' hq.ne'] at hy
    have h4 : Real.logb (1 / p) ((j : ℝ) + 1) ≤ Real.logb (1 / p) 2 + Real.logb (1 / p) j := by
      rw [← Real.logb_mul (by norm_num) hj'.ne']
      apply Real.logb_le_logb_of_le hb (by linarith)
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    linarith

lemma e2_tail (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ) (x : α)
    (j : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    P {ω | height p ξ x j ω < mOf p j u + 1} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  have hb : 1 < 1 / p := by rw [lt_div_iff₀ hp0]; linarith
  have h1p : 0 < 1 - p := by linarith
  have hc0 : 1 ≤ 1 / (1 - p) := by rw [le_div_iff₀ h1p]; linarith
  rcases Nat.eq_zero_or_pos (mOf p j u) with hm | hm
  · have : {ω | height p ξ x j ω < mOf p j u + 1} = ∅ := by
      ext ω
      simp only [hm, zero_add, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact Dev.QCommon.height_pos p ξ x ω j
    rw [this]; simp
  · have hj : 1 ≤ j := by
      by_contra hj
      have : j = 0 := by omega
      subst this
      simp [mOf] at hm
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj
    have hq : 0 < 2 * (u + 1 / (1 - p)) := by linarith
    refine (serv_tail p hp0 hp1 K hK P μJ ξ hξ x j (mOf p j u) hj hm).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    -- p^m * j / 2 ≥ u + c0
    set y := Real.logb (1 / p) ((j : ℝ) / (2 * (u + 1 / (1 - p)))) with hy
    have hmy : ((mOf p j u : ℕ) : ℝ) ≤ y := by
      have hy0 : 0 ≤ y := by
        by_contra hneg
        push_neg at hneg
        have : mOf p j u = 0 := Nat.floor_of_nonpos hneg.le
        omega
      exact Nat.floor_le hy0
    have hrp : (1 / p) ^ y = (j : ℝ) / (2 * (u + 1 / (1 - p))) :=
      Real.rpow_logb (by positivity) hb.ne' (by positivity)
    have h5 : ((1 / p) ^ (mOf p j u)) ≤ (1 / p) ^ y := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hb.le hmy
    rw [hrp] at h5
    have h6 : p ^ (mOf p j u) * (1 / p) ^ (mOf p j u) = 1 := by
      rw [← mul_pow, mul_one_div_cancel hp0.ne', one_pow]
    have hpm : 0 < p ^ (mOf p j u) := pow_pos hp0 _
    have h7 : 2 * (u + 1 / (1 - p)) ≤ p ^ (mOf p j u) * j := by
      have h8 : (1 / p) ^ (mOf p j u) * (2 * (u + 1 / (1 - p))) ≤ j := by
        rw [le_div_iff₀ hq] at h5; exact h5
      calc 2 * (u + 1 / (1 - p)) =
            p ^ (mOf p j u) * ((1 / p) ^ (mOf p j u) * (2 * (u + 1 / (1 - p)))) := by
            rw [← mul_assoc, h6, one_mul]
        _ ≤ p ^ (mOf p j u) * j := mul_le_mul_of_nonneg_left h8 hpm.le
    linarith


lemma searchCost_eq {α : Type*} [LinearOrder α] (S : Finset α) (h : α → ℕ) (x : α) (hx : x ∈ S) :
    searchCost S h x = (S.sup h - h x + 1) + horSteps S h x := by
  unfold searchCost horSteps
  rw [Finset.sum_add_distrib]
  have : h x ≤ S.sup h := Finset.le_sup (f := h) hx
  simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  congr 1
  omega

lemma p_rpow_div (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (u : ℝ) :
    p ^ (u / Real.log (1 / p)) = Real.exp (-u) := by
  have hL : 0 < Real.log (1 / p) := Real.log_pos (by rw [lt_div_iff₀ hp0]; linarith)
  rw [Real.rpow_def_of_pos hp0]
  congr 1
  have : Real.log p = - Real.log (1 / p) := by rw [one_div, Real.log_inv]; ring
  rw [this]; field_simp

lemma main_tail (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K) :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ {α : Type} [LinearOrder α] (σ : List α) {Ω : Type} [MeasurableSpace Ω]
        (P : Measure Ω) (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ),
        IsPromotionNoise p K μJ P ξ → ∀ t : Fin σ.length, ∀ u : ℝ, 1 ≤ u →
          P {ω | C1 * (Supplement.chargeBench p σ t + u) <
              (Supplement.chargeCost p ξ σ t ω : ℝ)} ≤ ENNReal.ofReal (3 * Real.exp (-u)) := by
  obtain ⟨C1, hC1, htot⟩ := total_le p hp0 hp1 K hK
  refine ⟨C1, hC1, ?_⟩
  intro α _ σ Ω _ P μJ ξ hξ t u hu
  have hb : 1 < 1 / p := by rw [lt_div_iff₀ hp0]; linarith
  have hL : 0 < Real.log (1 / p) := Real.log_pos hb
  have h1p : 0 < 1 - p := by linarith
  have hc0 : 1 ≤ 1 / (1 - p) := by rw [le_div_iff₀ h1p]; linarith
  set x := σ.get t with hxdef
  set S := presentAt σ t with hSdef
  set j := opCount σ x t with hjdef
  have hjt : j ≤ (t : ℕ) := by
    rw [hjdef]
    unfold opCount
    exact (List.count_le_length).trans (by simp)
  have hTj : (1 : ℝ) ≤ (((t : ℕ) : ℝ) + 1) / ((j : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have : (j : ℝ) ≤ (t : ℕ) := by exact_mod_cast hjt
    linarith
  have ha : 1 ≤ Supplement.chargeBench p σ t := by
    unfold Supplement.chargeBench
    have := Real.logb_nonneg hb hTj
    linarith
  have hadef : Supplement.chargeBench p σ t =
      1 + Real.logb (1 / p) (((t : ℕ) + 1 : ℝ) / ((j : ℝ) + 1)) := rfl
  set a := Supplement.chargeBench p σ t with hadef'
  set B := Bnd p K a u with hB
  have hB1 : 1 ≤ B := Bnd_pos p hp0 hp1 K hK a u ha hu
  set r0 := ⌈B⌉₊ with hr0def
  have hr0 : 1 ≤ r0 := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by linarith)))
  set n := nBnd p r0 u with hndef
  -- the three events
  set E1 : Set Ω := {ω | (K : ℝ) + Real.logb (1 / p) (((t : ℕ) : ℝ) + 1) + u / Real.log (1 / p) ≤
        ((S.sup (fun y => heightAt p ξ σ t y ω) : ℕ) : ℝ)} with hE1
  set E2 : Set Ω := {ω | heightAt p ξ σ t x ω < mOf p j u + 1} with hE2
  set E3 : Set Ω := {ω | S.sup (fun y => heightAt p ξ σ t y ω) - heightAt p ξ σ t x ω + 1 ≤ r0 ∧
        n < horSteps S (fun y => heightAt p ξ σ t y ω) x} with hE3
  have hP1 : P E1 ≤ ENNReal.ofReal (Real.exp (-u)) := by
    have := hmax_tail p hp0 hp1 K hK P μJ ξ hξ σ t (u / Real.log (1 / p)) (by positivity)
    rwa [p_rpow_div p hp0 hp1] at this
  have hP2 : P E2 ≤ ENNReal.ofReal (Real.exp (-u)) :=
    e2_tail p hp0 hp1 K hK P μJ ξ hξ x j u hu
  have hP3 : P E3 ≤ ENNReal.ofReal (Real.exp (-u)) := by
    refine (hor_tail p hp0 hp1 K hK P μJ ξ hξ σ t r0 hr0 n).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have h1 : (2 / p) * ((r0 : ℝ) * Real.log 2 + u) ≤ n := Nat.le_ceil _
    have h2 : (1 : ℝ) ≤ r0 := by exact_mod_cast hr0
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have : (r0 : ℝ) * Real.log 2 + u ≤ p * n / 2 := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ p / 2 by positivity)
      have e : p / 2 * (2 / p * ((r0 : ℝ) * Real.log 2 + u)) = (r0 : ℝ) * Real.log 2 + u := by
        field_simp
      linarith
    nlinarith
  have hsub : {ω | C1 * (a + u) < (Supplement.chargeCost p ξ σ t ω : ℝ)} ⊆ E1 ∪ E2 ∪ E3 := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hnot
    have hxS : x ∈ S := by
      rw [hSdef, hxdef]
      unfold presentAt
      rw [List.mem_toFinset]
      have : t.1 < (σ.take (t.1 + 1)).length := by simp
      have := List.getElem_mem this
      simpa [List.getElem_take] using this
    have hcost : Supplement.chargeCost p ξ σ t ω =
        (S.sup (fun y => heightAt p ξ σ t y ω) - heightAt p ξ σ t x ω + 1) +
          horSteps S (fun y => heightAt p ξ σ t y ω) x :=
      searchCost_eq S _ x hxS
    simp only [hE1, Set.mem_setOf_eq, not_le] at hn1
    simp only [hE2, Set.mem_setOf_eq, not_lt] at hn2
    simp only [hE3, Set.mem_setOf_eq, not_and, not_lt] at hn3
    set s := heightAt p ξ σ t x ω with hs
    have hs1 : 1 ≤ s := Dev.QCommon.height_pos p ξ x ω _
    have hsup : s ≤ S.sup (fun y => heightAt p ξ σ t y ω) := Finset.le_sup (f := fun y => heightAt p ξ σ t y ω) hxS
    have hslow := s_lower p hp0 hp1 j u hu s hs1 hn2
    have hRr : ((S.sup (fun y => heightAt p ξ σ t y ω) - s + 1 : ℕ) : ℝ) < B := by
      rw [Nat.cast_add, Nat.cast_sub hsup, Nat.cast_one]
      have hlt : Real.logb (1 / p) (((t : ℕ) : ℝ) + 1) =
          Real.logb (1 / p) (((t : ℕ) + 1 : ℝ) / ((j : ℝ) + 1)) + Real.logb (1 / p) ((j : ℝ) + 1) := by
        rw [← Real.logb_mul (by positivity) (by positivity)]
        congr 1; field_simp
      rw [hB]; unfold Bnd
      linarith [hadef]
    have hRle : S.sup (fun y => heightAt p ξ σ t y ω) - s + 1 ≤ r0 := by
      have : ((S.sup (fun y => heightAt p ξ σ t y ω) - s + 1 : ℕ) : ℝ) < r0 :=
        hRr.trans_le (Nat.le_ceil _)
      exact (Nat.cast_lt.1 this).le
    have hhor := hn3 hRle
    have hcost2 : Supplement.chargeCost p ξ σ t ω ≤ r0 + n := by
      rw [hcost]; omega
    have hcost3 : (Supplement.chargeCost p ξ σ t ω : ℝ) ≤ (r0 : ℝ) + n := by exact_mod_cast hcost2
    have h4 : (r0 : ℝ) + n ≤ C1 * (a + u) := htot a u ha hu
    simp only [Set.mem_setOf_eq] at hω
    linarith
  calc P {ω | C1 * (a + u) < (Supplement.chargeCost p ξ σ t ω : ℝ)} ≤ P (E1 ∪ E2 ∪ E3) :=
        measure_mono hsub
    _ ≤ P E1 + P E2 + P E3 := (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-u)) + ENNReal.ofReal (Real.exp (-u)) +
          ENNReal.ofReal (Real.exp (-u)) := by gcongr
    _ = ENNReal.ofReal (3 * Real.exp (-u)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
        congr 1; ring


lemma bench_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {α : Type*} [LinearOrder α] (σ : List α)
    (t : Fin σ.length) : 1 ≤ Supplement.chargeBench p σ t := by
  have hb : 1 < 1 / p := by rw [lt_div_iff₀ hp0]; linarith
  have hjt : opCount σ (σ.get t) t ≤ (t : ℕ) := by
    unfold opCount
    exact (List.count_le_length).trans (by simp)
  have hTj : (1 : ℝ) ≤ (((t : ℕ) : ℝ) + 1) / ((opCount σ (σ.get t) t : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have : (opCount σ (σ.get t) t : ℝ) ≤ (t : ℕ) := by exact_mod_cast hjt
    linarith
  unfold Supplement.chargeBench
  have := Real.logb_nonneg hb hTj
  linarith

lemma log3_gt : 1 < Real.log 3 := by
  have h := Real.exp_one_lt_d9
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith

end SkipListConc.Dev.SA

namespace SkipListConc.Supplement

open SkipListConc

theorem chk_theorem_A (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [LinearOrder α] (σ : List α) {Ω : Type} [MeasurableSpace Ω]
        (P : Measure Ω) (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ),
        IsPromotionNoise p K μJ P ξ → ∀ t : Fin σ.length,
          (∀ u : ℝ, 0 ≤ u →
            P {ω | C * (chargeBench p σ t + u) < (chargeCost p ξ σ t ω : ℝ)} ≤
              ENNReal.ofReal (3 * Real.exp (-u))) ∧
          ∀ δ : ℝ, 0 < δ → δ < 1 →
            P {ω | C * (1 + Real.logb (1 / p)
                  (((t : ℕ) + 1 : ℝ) / ((opCount σ (σ.get t) t : ℝ) + 1)) + Real.log (1 / δ)) <
                (chargeCost p ξ σ t ω : ℝ)} ≤ ENNReal.ofReal δ := by
  obtain ⟨C1, hC1, hmain⟩ := Dev.SA.main_tail p hp0 hp1 K hK
  have hl3 := Dev.SA.log3_gt
  refine ⟨C1 * (1 + Real.log 3), by positivity, ?_⟩
  intro α _ σ Ω _ P μJ ξ hξ t
  haveI := hξ.isProbabilityMeasure
  have ha := Dev.SA.bench_ge p hp0 hp1 σ t
  have hC1le : C1 ≤ C1 * (1 + Real.log 3) := by nlinarith
  constructor
  · intro u hu
    by_cases hu1 : u < 1
    · have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (3 * Real.exp (-u)) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have h2 : Real.exp (-1) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
        have h3 := Real.exp_one_lt_d9
        have h4 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
        have h5 : (1 : ℝ) / 3 < Real.exp (-1) := by
          rw [h4, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
          linarith
        linarith
      exact (prob_le_one).trans h1
    · push_neg at hu1
      refine le_trans (measure_mono ?_) (hmain σ P μJ ξ hξ t u hu1)
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      have : C1 * (chargeBench p σ t + u) ≤ C1 * (1 + Real.log 3) * (chargeBench p σ t + u) :=
        mul_le_mul_of_nonneg_right hC1le (by linarith)
      linarith
  · intro δ hδ0 hδ1
    set w := Real.log (1 / δ) with hw
    have hw0 : 0 ≤ w := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    have hmk := hmain σ P μJ ξ hξ t (Real.log 3 + w) (by linarith)
    have heq : 3 * Real.exp (-(Real.log 3 + w)) = δ := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), hw, Real.log_div (by norm_num) hδ0.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hδ0]
      field_simp
    rw [heq] at hmk
    refine le_trans (measure_mono ?_) hmk
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hch : Supplement.chargeBench p σ t = 1 + Real.logb (1 / p)
        (((t : ℕ) + 1 : ℝ) / ((opCount σ (σ.get t) t : ℝ) + 1)) := rfl
    rw [← hch] at hω
    have h1 : C1 * (chargeBench p σ t + (Real.log 3 + w)) ≤
        C1 * (1 + Real.log 3) * (chargeBench p σ t + w) := by
      have : chargeBench p σ t + (Real.log 3 + w) ≤ (1 + Real.log 3) * (chargeBench p σ t + w) := by
        nlinarith
      calc C1 * (chargeBench p σ t + (Real.log 3 + w)) ≤ C1 * ((1 + Real.log 3) * (chargeBench p σ t + w)) :=
            mul_le_mul_of_nonneg_left this hC1.le
        _ = _ := by ring
    linarith

end SkipListConc.Supplement
end

theorem solution : type_of% @SkipListConc.Supplement.chk_theorem_A := @SkipListConc.Supplement.chk_theorem_A
