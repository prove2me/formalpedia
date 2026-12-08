-- Prove2me | solution 1 for MFIrrev.Equilibrium.stopTime_canonical
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:03:05.992538+00:00
-- url     : https://prove2.me/submissions/20ce2b1f-b7d2-47b4-ae3f-1b485906fcee

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevMK
open MFIrrev.Equilibrium

section General
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- `X ⊥ Y` and `(X,Y) ⊥ Z` give `X ⊥ (Y,Z)` (σ-algebra form). -/
lemma indep_triple [IsProbabilityMeasure μ] {mX mY mZ : MeasurableSpace Ω}
    (hX : mX ≤ mΩ) (hY : mY ≤ mΩ) (hZ : mZ ≤ mΩ)
    (h1 : Indep mX mY μ) (h2 : Indep (mX ⊔ mY) mZ μ) : Indep mX (mY ⊔ mZ) μ := by
  set p2 : Set (Set Ω) := {T | ∃ G H, MeasurableSet[mY] G ∧ MeasurableSet[mZ] H ∧ T = G ∩ H}
    with hp2
  have hpi2 : IsPiSystem p2 := by
    rintro _ ⟨G, H, hG, hH, rfl⟩ _ ⟨G', H', hG', hH', rfl⟩ _
    exact ⟨G ∩ G', H ∩ H', hG.inter hG', hH.inter hH', by ext; simp; tauto⟩
  have hgen2 : mY ⊔ mZ = MeasurableSpace.generateFrom p2 := by
    apply le_antisymm
    · refine sup_le (fun G hG => ?_) (fun H hH => ?_)
      · exact MeasurableSpace.measurableSet_generateFrom ⟨G, univ, hG, MeasurableSet.univ, by simp⟩
      · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, H, MeasurableSet.univ, hH, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨G, H, hG, hH, rfl⟩
      exact (le_sup_left (a := mY) (b := mZ) _ hG).inter (le_sup_right (a := mY) (b := mZ) _ hH)
  refine IndepSets.indep hX (sup_le hY hZ) (@MeasurableSpace.isPiSystem_measurableSet Ω mX) hpi2
    (@MeasurableSpace.generateFrom_measurableSet Ω mX).symm hgen2 ?_
  rw [IndepSets_iff]
  rintro E _ hE ⟨G, H, hG, hH, rfl⟩
  have hEG : MeasurableSet[mX ⊔ mY] (E ∩ G) :=
    (le_sup_left (a := mX) (b := mY) _ hE).inter (le_sup_right (a := mX) (b := mY) _ hG)
  have hG' : MeasurableSet[mX ⊔ mY] G := le_sup_right (a := mX) (b := mY) _ hG
  rw [← Set.inter_assoc, (Indep_iff _ _ _).1 h2 _ _ hEG hH, (Indep_iff _ _ _).1 h1 _ _ hE hG,
    (Indep_iff _ _ _).1 h2 _ _ hG' hH, mul_assoc]

/-- the σ-algebra of null sets is trivial -/
lemma nullSets_trivial [IsProbabilityMeasure μ] (M : Set Ω)
    (hM : MeasurableSet[MeasurableSpace.generateFrom {A | MeasurableSet[mΩ] A ∧ μ A = 0}] M) :
    MeasurableSet[mΩ] M ∧ (μ M = 0 ∨ μ Mᶜ = 0) := by
  induction M, hM using MeasurableSpace.generateFrom_induction with
  | hC t ht => exact ⟨ht.1, Or.inl ht.2⟩
  | empty => exact ⟨MeasurableSet.empty, Or.inl measure_empty⟩
  | compl t _ ih => exact ⟨ih.1.compl, ih.2.symm.imp id (by rw [compl_compl]; exact id)⟩
  | iUnion f _ ih =>
    refine ⟨MeasurableSet.iUnion fun n => (ih n).1, ?_⟩
    by_cases h : ∃ n, μ (f n)ᶜ = 0
    · obtain ⟨n, hn⟩ := h
      right
      exact measure_mono_null (compl_subset_compl.2 (subset_iUnion f n)) hn
    · push Not at h
      left
      exact measure_iUnion_null fun n => ((ih n).2.resolve_right (h n))

lemma indep_nullSets [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ) :
    Indep m (MeasurableSpace.generateFrom {A | MeasurableSet[mΩ] A ∧ μ A = 0}) μ := by
  rw [Indep_iff]
  intro E M hE hM
  obtain ⟨hMm, h | h⟩ := nullSets_trivial (mΩ := mΩ) M hM
  · rw [h, mul_zero]; exact measure_mono_null Set.inter_subset_right h
  · have h1 : μ M = 1 := by
      rw [← prob_compl_eq_zero_iff hMm]; exact h
    rw [measure_inter_conull h, h1, mul_one]

/-- conditioning on an event of the second σ-algebra preserves independence -/
lemma indep_cond [IsProbabilityMeasure μ] {m1 m2 : MeasurableSpace Ω} (h1 : m1 ≤ mΩ)
    (h2 : m2 ≤ mΩ) (h : Indep m1 m2 μ) {A : Set Ω} (hA : MeasurableSet[m2] A) (hA0 : μ A ≠ 0) :
    Indep m1 m2 (μ[|A]) ∧ ∀ E, MeasurableSet[m1] E → μ[E|A] = μ E := by
  have hAm : MeasurableSet[mΩ] A := h2 _ hA
  have hfin : μ A ≠ ⊤ := measure_ne_top _ _
  have hE : ∀ E, MeasurableSet[m1] E → μ[E|A] = μ E := by
    intro E hE
    rw [cond_apply hAm, Set.inter_comm, (Indep_iff _ _ _).1 h _ _ hE hA, mul_comm (μ E),
      ← mul_assoc, ENNReal.inv_mul_cancel hA0 hfin, one_mul]
  refine ⟨?_, hE⟩
  rw [Indep_iff]
  intro E G hEm hGm
  rw [hE E hEm, cond_apply hAm, cond_apply hAm]
  have : A ∩ (E ∩ G) = E ∩ (G ∩ A) := by ext; simp; tauto
  rw [this, (Indep_iff _ _ _).1 h _ _ hEm (hGm.inter hA), Set.inter_comm G A]
  ring

end General


lemma comap_comp_le {α β γ : Type*} [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    (F : α → β) (g : β → γ) (hg : Measurable g) :
    MeasurableSpace.comap (g ∘ F) mγ ≤ MeasurableSpace.comap F mβ := by
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

section Setting
variable {m : Params} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {S : Setting Ω}

lemma B_meas (hS : IsSetting m P S) (r : ℝ≥0) : Measurable (S.B r) := by
  haveI : P.IsComplete := hS.2.1
  exact aemeasurable_iff_measurable.1 (hS.2.2.1.toIsPreBrownianReal.aemeasurable r)

lemma eps_meas (hS : IsSetting m P S) (r : ℝ≥0) : Measurable (S.ε r) :=
  (hS.2.2.2.1.1 r).mono (S.ℱ.le r) le_rfl

lemma B_adapted (hS : IsSetting m P S) (r : ℝ≥0) : Measurable[S.ℱ r] (S.B r) := by
  refine Measurable.of_comap_le ?_
  rw [hS.2.2.2.2.2.2.1 r]
  exact le_sup_of_le_left (le_iSup₂_of_le (f := fun s (_ : s ≤ r) =>
    MeasurableSpace.comap (S.B s) inferInstance ⊔ MeasurableSpace.comap (S.ε s) inferInstance)
    r le_rfl le_sup_left)

/-- σ-algebra of the increment -/
def mXd (S : Setting Ω) (s u : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => S.B u ω - S.B s ω) inferInstance
/-- σ-algebra of the Brownian past -/
def mYd (S : Setting Ω) (s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (r : Iic s) => S.B r ω) inferInstance
/-- σ-algebra of the chain path -/
def mZd (S : Setting Ω) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (r : ℝ≥0) => S.ε r ω) inferInstance
/-- null sets -/
def nullD (P : Measure Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | MeasurableSet[mΩ] A ∧ P A = 0}

/-- the Brownian increment after `s` is independent of `𝓕_s` -/
lemma incr_indep (hS : IsSetting m P S) {s u : ℝ≥0} (hsu : s ≤ u) :
    Indep (mXd S s u) (S.ℱ s) P := by
  haveI : IsProbabilityMeasure P := hS.1
  have hB := hS.2.2.1
  have hind := hS.2.2.2.2.2.1
  have hF := hS.2.2.2.2.2.2.1
  have Bm := B_meas hS
  have εm := eps_meas hS
  have Dm : Measurable (fun ω => S.B u ω - S.B s ω) := (Bm u).sub (Bm s)
  have Ym : Measurable (fun ω (r : Iic s) => S.B r ω) := measurable_pi_lambda _ fun r => Bm r
  have Em : Measurable (fun ω (r : ℝ≥0) => S.ε r ω) := measurable_pi_lambda _ fun r => εm r
  have hX : mXd S s u ≤ mΩ := Dm.comap_le
  have hYle : mYd S s ≤ mΩ := Ym.comap_le
  have hZle : mZd S ≤ mΩ := Em.comap_le
  -- `D ⊥ Y` by the weak Markov property
  have h1 : Indep (mXd S s u) (mYd S s) P := by
    have hsh := hB.toIsPreBrownianReal.indepFun_shift s
    rw [IndepFun_iff_Indep] at hsh
    refine indep_of_indep_of_le_left hsh ?_
    have : (fun ω => S.B u ω - S.B s ω) = fun ω =>
        (fun ω t => S.B (s + t) ω - S.B s ω) ω (u - s) := by
      funext ω; simp only [add_tsub_cancel_of_le hsu]
    unfold mXd
    rw [this]
    exact comap_comp_le (fun ω t => S.B (s + t) ω - S.B s ω) (fun f : ℝ≥0 → ℝ => f (u - s))
      (measurable_pi_apply _)
  -- `(D, Y) ⊥ ε`, since `B ⊥ ε`
  have h2 : Indep (mXd S s u ⊔ mYd S s) (mZd S) P := by
    rw [IndepFun_iff_Indep] at hind
    refine indep_of_indep_of_le_left hind (sup_le ?_ ?_)
    · exact comap_comp_le (fun ω (t : ℝ≥0) => S.B t ω) (fun f : ℝ≥0 → ℝ => f u - f s)
        ((measurable_pi_apply u).sub (measurable_pi_apply s))
    · exact comap_comp_le (fun ω (t : ℝ≥0) => S.B t ω) (fun (f : ℝ≥0 → ℝ) (r : Iic s) => f r)
        (measurable_pi_lambda _ fun r => measurable_pi_apply (r : ℝ≥0))
  have hT := indep_triple hX hYle hZle h1 h2
  have hNle : nullD P ≤ mΩ := MeasurableSpace.generateFrom_le fun A hA => hA.1
  have hT2 := indep_triple hX (sup_le hYle hZle) hNle hT
    (indep_nullSets (μ := P) _ (sup_le hX (sup_le hYle hZle)))
  refine indep_of_indep_of_le_right hT2 ?_
  rw [hF s]
  refine sup_le (iSup₂_le fun r hr => sup_le ?_ ?_) le_sup_right
  · refine le_trans ?_ (le_sup_left (a := mYd S s ⊔ mZd S))
    refine le_trans ?_ (le_sup_left (a := mYd S s))
    exact comap_comp_le (fun ω (r' : Iic s) => S.B r' ω) (fun f : Iic s → ℝ => f ⟨r, hr⟩)
      (measurable_pi_apply _)
  · refine le_trans ?_ (le_sup_left (a := mYd S s ⊔ mZd S))
    refine le_trans ?_ (le_sup_right (a := mYd S s))
    exact comap_comp_le (fun ω (r' : ℝ≥0) => S.ε r' ω) (fun f : ℝ≥0 → Fin 2 => f r)
      (measurable_pi_apply _)



/-! ## Markov property of the driving pair at a deterministic time -/

/-- path spaces -/
abbrev PB := ℝ≥0 → ℝ
abbrev PE := ℝ≥0 → Fin 2

/-- shifted Brownian path `t ↦ B_{s+t} − B_s` -/
def thB (S : Setting Ω) (s : ℝ≥0) (ω : Ω) : PB := fun t => S.B (s + t) ω - S.B s ω
/-- shifted regime path `t ↦ ε_{s+t}` -/
def thE (S : Setting Ω) (s : ℝ≥0) (ω : Ω) : PE := fun t => S.ε (s + t) ω
/-- Brownian path -/
def pB (S : Setting Ω) (ω : Ω) : PB := fun t => S.B t ω
/-- regime path -/
def pE (S : Setting Ω) (ω : Ω) : PE := fun t => S.ε t ω

lemma thB_meas (hS : IsSetting m P S) (s : ℝ≥0) : Measurable (thB S s) :=
  measurable_pi_lambda _ fun _ => (B_meas hS _).sub (B_meas hS _)
lemma thE_meas (hS : IsSetting m P S) (s : ℝ≥0) : Measurable (thE S s) :=
  measurable_pi_lambda _ fun _ => eps_meas hS _
lemma pB_meas (hS : IsSetting m P S) : Measurable (pB S) :=
  measurable_pi_lambda _ fun _ => B_meas hS _
lemma pE_meas (hS : IsSetting m P S) : Measurable (pE S) :=
  measurable_pi_lambda _ fun _ => eps_meas hS _

lemma thE_zero (S : Setting Ω) : thE S 0 = pE S := by
  funext ω t; simp [thE, pE]

/-- the shifted Brownian path is independent of `𝓕_s ∨ σ(ε)` -/
lemma theta_indep (hS : IsSetting m P S) (s : ℝ≥0) :
    Indep (MeasurableSpace.comap (thB S s) inferInstance) (S.ℱ s ⊔ mZd S) P := by
  haveI : IsProbabilityMeasure P := hS.1
  have hB := hS.2.2.1
  have hind := hS.2.2.2.2.2.1
  have hF := hS.2.2.2.2.2.2.1
  have Bm := B_meas hS
  have εm := eps_meas hS
  have Ym : Measurable (fun ω (r : Iic s) => S.B r ω) := measurable_pi_lambda _ fun r => Bm r
  have Em : Measurable (fun ω (r : ℝ≥0) => S.ε r ω) := measurable_pi_lambda _ fun r => εm r
  have hX : MeasurableSpace.comap (thB S s) inferInstance ≤ mΩ := (thB_meas hS s).comap_le
  have hYle : mYd S s ≤ mΩ := Ym.comap_le
  have hZle : mZd S ≤ mΩ := Em.comap_le
  have h1 : Indep (MeasurableSpace.comap (thB S s) inferInstance) (mYd S s) P := by
    have hsh := hB.toIsPreBrownianReal.indepFun_shift s
    rw [IndepFun_iff_Indep] at hsh
    exact hsh
  have h2 : Indep (MeasurableSpace.comap (thB S s) inferInstance ⊔ mYd S s) (mZd S) P := by
    rw [IndepFun_iff_Indep] at hind
    refine indep_of_indep_of_le_left hind (sup_le ?_ ?_)
    · exact comap_comp_le (fun ω (t : ℝ≥0) => S.B t ω) (fun (f : ℝ≥0 → ℝ) (t : ℝ≥0) => f (s + t) - f s)
        (measurable_pi_lambda _ fun t => (measurable_pi_apply _).sub (measurable_pi_apply _))
    · exact comap_comp_le (fun ω (t : ℝ≥0) => S.B t ω) (fun (f : ℝ≥0 → ℝ) (r : Iic s) => f r)
        (measurable_pi_lambda _ fun r => measurable_pi_apply (r : ℝ≥0))
  have hT := indep_triple hX hYle hZle h1 h2
  have hNle : nullD P ≤ mΩ := MeasurableSpace.generateFrom_le fun A hA => hA.1
  have hT2 := indep_triple hX (sup_le hYle hZle) hNle hT
    (indep_nullSets (μ := P) _ (sup_le hX (sup_le hYle hZle)))
  refine indep_of_indep_of_le_right hT2 (sup_le ?_ ?_)
  · rw [hF s]
    refine sup_le (iSup₂_le fun r hr => sup_le ?_ ?_) le_sup_right
    · refine le_trans ?_ (le_sup_left (a := mYd S s ⊔ mZd S))
      refine le_trans ?_ (le_sup_left (a := mYd S s))
      exact comap_comp_le (fun ω (r' : Iic s) => S.B r' ω) (fun f : Iic s → ℝ => f ⟨r, hr⟩)
        (measurable_pi_apply _)
    · refine le_trans ?_ (le_sup_left (a := mYd S s ⊔ mZd S))
      refine le_trans ?_ (le_sup_right (a := mYd S s))
      exact comap_comp_le (fun ω (r' : ℝ≥0) => S.ε r' ω) (fun f : ℝ≥0 → Fin 2 => f r)
        (measurable_pi_apply _)
  · exact le_trans (le_sup_right (a := mYd S s)) (le_sup_left (a := mYd S s ⊔ mZd S))

/-- the shifted Brownian path has the law of the Brownian path -/
lemma law_shift (hS : IsSetting m P S) (s : ℝ≥0) : P.map (thB S s) = P.map (pB S) := by
  haveI : IsProbabilityMeasure P := hS.1
  have hB := hS.2.2.1.toIsPreBrownianReal
  have h1 : IsProjectiveLimit (P.map (thB S s)) ProbabilityTheory.BrownianReal.projectiveFamily :=
    fun I => by
      rw [Measure.map_map (Finset.measurable_restrict I) (thB_meas hS s)]
      exact ((hB.shift s).hasLaw I).map_eq
  have h2 : IsProjectiveLimit (P.map (pB S)) ProbabilityTheory.BrownianReal.projectiveFamily :=
    fun I => by
      rw [Measure.map_map (Finset.measurable_restrict I) (pB_meas hS)]
      exact (hB.hasLaw I).map_eq
  exact h1.unique h2

lemma shift_prob (hS : IsSetting m P S) (s : ℝ≥0) (C : Set PB) (hC : MeasurableSet C) :
    P (thB S s ⁻¹' C) = P (pB S ⁻¹' C) := by
  rw [← Measure.map_apply (thB_meas hS s) hC, ← Measure.map_apply (pB_meas hS) hC, law_shift hS s]

/-- one transition step of the chain on an event of `𝓕_r` on which `ε_r = k` -/
lemma trans_step (hS : IsSetting m P S) (r h : ℝ≥0) (k l : Fin 2) (D : Set Ω)
    (hD : MeasurableSet[S.ℱ r] D) (hDk : D ⊆ S.ε r ⁻¹' {k}) :
    P (D ∩ S.ε (r + h) ⁻¹' {l}) = P D * ENNReal.ofReal (twoStateTrans m.p h k l) := by
  haveI : IsProbabilityMeasure P := hS.1
  have hc := hS.2.2.2.1.2.2.2 r h l
  have hDm : MeasurableSet D := S.ℱ.le r D hD
  have hEm : MeasurableSet (S.ε (r + h) ⁻¹' {l}) := eps_meas hS _ (measurableSet_singleton l)
  have hint : Integrable ((S.ε (r + h) ⁻¹' {l}).indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const 1).indicator hEm
  have h1 := setIntegral_condExp (S.ℱ.le r) hint hD
  rw [setIntegral_congr_ae hDm (hc.mono fun ω hω _ => hω)] at h1
  have h2 : ∫ ω in D, twoStateTrans m.p h (S.ε r ω) l ∂P = (P D).toReal * twoStateTrans m.p h k l := by
    rw [setIntegral_congr_fun hDm (fun ω hω => by rw [show S.ε r ω = k from hDk hω])]
    simp [Measure.real]
  have h3 : ∫ ω in D, (S.ε (r + h) ⁻¹' {l}).indicator (fun _ => (1 : ℝ)) ω ∂P =
      (P (D ∩ S.ε (r + h) ⁻¹' {l})).toReal := by
    rw [integral_indicator hEm, Measure.restrict_restrict hEm, setIntegral_const]
    simp [Measure.real, inter_comm]
  rw [h2, h3] at h1
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (D ∩ _)), ← h1,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top P D)]

/-- finite-dimensional cylinder of regime paths -/
def cyl (I : Finset ℝ≥0) (g : ℝ≥0 → Fin 2) : Set PE := {e | ∀ u ∈ I, e u = g u}

lemma cyl_meas (I : Finset ℝ≥0) (g : ℝ≥0 → Fin 2) : MeasurableSet (cyl I g) := by
  have : cyl I g = ⋂ u ∈ (I : Set ℝ≥0), (fun e : PE => e u) ⁻¹' {g u} := by
    ext e; simp [cyl]
  rw [this]
  exact MeasurableSet.biInter I.countable_toSet fun u _ =>
    measurable_pi_apply u (measurableSet_singleton _)

lemma thE_cyl (S : Setting Ω) (s : ℝ≥0) (I : Finset ℝ≥0) (g : ℝ≥0 → Fin 2) :
    thE S s ⁻¹' cyl I g = ⋂ u ∈ (I : Set ℝ≥0), S.ε (s + u) ⁻¹' {g u} := by
  ext ω; simp [cyl, thE]

lemma thE_cyl_adapt (hS : IsSetting m P S) (s b : ℝ≥0) (I : Finset ℝ≥0) (g : ℝ≥0 → Fin 2)
    (hI : ∀ u ∈ I, u ≤ b) : MeasurableSet[S.ℱ (s + b)] (thE S s ⁻¹' cyl I g) := by
  rw [thE_cyl]
  exact MeasurableSet.biInter I.countable_toSet fun u hu =>
    ((hS.2.2.2.1.1 (s + u)).mono (S.ℱ.mono (add_le_add le_rfl (hI u hu))) le_rfl)
      (measurableSet_singleton _)

lemma pcond_apply' (hS : IsSetting m P S) (k : Fin 2) (E : Set Ω) (hE : MeasurableSet E) :
    Pcond P S k E = (P (S.ε 0 ⁻¹' {k}))⁻¹ * P (S.ε 0 ⁻¹' {k} ∩ E) := by
  unfold Pcond
  rw [cond_apply (eps_meas hS 0 (measurableSet_singleton k))]

/-- single-time law -/
lemma chain_one (hS : IsSetting m P S) (s a : ℝ≥0) (l : Fin 2) (C : Set Ω)
    (hC : MeasurableSet[S.ℱ s] C) :
    P (C ∩ S.ε (s + a) ⁻¹' {l}) =
      ∑ k : Fin 2, P (C ∩ S.ε s ⁻¹' {k}) * ENNReal.ofReal (twoStateTrans m.p a k l) := by
  have hCm : MeasurableSet C := S.ℱ.le s C hC
  have hsplit : C ∩ S.ε (s + a) ⁻¹' {l} =
      ⋃ k : Fin 2, (C ∩ S.ε s ⁻¹' {k}) ∩ S.ε (s + a) ⁻¹' {l} := by
    ext ω; simp
  rw [hsplit, measure_iUnion]
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact trans_step hS s a k l _ (hC.inter ((hS.2.2.2.1.1 s) (measurableSet_singleton k)))
      inter_subset_right
  · intro k k' hkk'
    refine Disjoint.mono (inter_subset_left.trans inter_subset_right)
      (inter_subset_left.trans inter_subset_right) ?_
    exact Disjoint.preimage _ (disjoint_singleton.2 hkk')
  · intro k
    exact (hCm.inter (eps_meas hS s (measurableSet_singleton k))).inter
      (eps_meas hS _ (measurableSet_singleton l))

lemma pcond_one (hS : IsSetting m P S) (k : Fin 2) (a : ℝ≥0) (l : Fin 2) :
    Pcond P S k (S.ε a ⁻¹' {l}) = ENNReal.ofReal (twoStateTrans m.p a k l) := by
  haveI : IsProbabilityMeasure P := hS.1
  have hk : P (S.ε 0 ⁻¹' {k}) ≠ 0 := (hS.2.2.2.2.1 k).ne'
  rw [pcond_apply' hS k _ (eps_meas hS a (measurableSet_singleton l))]
  have h := trans_step hS 0 a k l (S.ε 0 ⁻¹' {k}) ((hS.2.2.2.1.1 0) (measurableSet_singleton k))
    subset_rfl
  rw [zero_add] at h
  rw [h, ← mul_assoc, ENNReal.inv_mul_cancel hk (measure_ne_top _ _), one_mul]

/-- one more time point, after the last one -/
lemma chain_step (hS : IsSetting m P S) (s : ℝ≥0) (I : Finset ℝ≥0) (hI : I.Nonempty) (a : ℝ≥0)
    (ha : ∀ x ∈ I, x < a) (g : ℝ≥0 → Fin 2) (C : Set Ω) (hC : MeasurableSet[S.ℱ s] C) :
    P (C ∩ thE S s ⁻¹' cyl (insert a I) g) = P (C ∩ thE S s ⁻¹' cyl I g) *
      ENNReal.ofReal (twoStateTrans m.p ((a - I.max' hI : ℝ≥0) : ℝ) (g (I.max' hI)) (g a)) := by
  set b := I.max' hI with hb
  have hbI : b ∈ I := I.max'_mem hI
  have hba : b ≤ a := (ha b hbI).le
  have hset : C ∩ thE S s ⁻¹' cyl (insert a I) g =
      (C ∩ thE S s ⁻¹' cyl I g) ∩ S.ε ((s + b) + (a - b)) ⁻¹' {g a} := by
    rw [add_assoc, add_tsub_cancel_of_le hba]
    ext ω; simp [cyl, thE]; tauto
  rw [hset]
  refine trans_step hS (s + b) (a - b) (g b) (g a) _ ?_ ?_
  · exact (S.ℱ.mono le_self_add C hC).inter
      (thE_cyl_adapt hS s b I g fun u hu => I.le_max' u hu)
  · intro ω hω
    exact hω.2 b hbI

lemma pcond_step (hS : IsSetting m P S) (k : Fin 2) (I : Finset ℝ≥0) (hI : I.Nonempty) (a : ℝ≥0)
    (ha : ∀ x ∈ I, x < a) (g : ℝ≥0 → Fin 2) :
    Pcond P S k (thE S 0 ⁻¹' cyl (insert a I) g) = Pcond P S k (thE S 0 ⁻¹' cyl I g) *
      ENNReal.ofReal (twoStateTrans m.p ((a - I.max' hI : ℝ≥0) : ℝ) (g (I.max' hI)) (g a)) := by
  rw [pcond_apply' hS k _ ((thE_meas hS 0) (cyl_meas _ _)),
    pcond_apply' hS k _ ((thE_meas hS 0) (cyl_meas _ _)),
    chain_step hS 0 I hI a ha g _ ((hS.2.2.2.1.1 0) (measurableSet_singleton k)), mul_assoc]

/-- finite-dimensional laws of the shifted chain -/
lemma chain_fdd (hS : IsSetting m P S) (I : Finset ℝ≥0) (g : ℝ≥0 → Fin 2) :
    ∀ (s : ℝ≥0) (C : Set Ω), MeasurableSet[S.ℱ s] C →
      P (C ∩ thE S s ⁻¹' cyl I g) =
        ∑ k : Fin 2, P (C ∩ S.ε s ⁻¹' {k}) * Pcond P S k (thE S 0 ⁻¹' cyl I g) := by
  haveI : IsProbabilityMeasure P := hS.1
  induction I using Finset.induction_on_max with
  | empty =>
    intro s C hC
    have hCm : MeasurableSet C := S.ℱ.le s C hC
    haveI : ∀ k, IsProbabilityMeasure (Pcond P S k) := fun k => by
      unfold Pcond
      exact cond_isProbabilityMeasure (hS.2.2.2.2.1 k).ne'
    simp only [cyl, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, setOf_true,
      preimage_univ, inter_univ, measure_univ, mul_one]
    have hsplit : C = ⋃ k : Fin 2, C ∩ S.ε s ⁻¹' {k} := by ext ω; simp
    conv_lhs => rw [hsplit]
    rw [measure_iUnion, tsum_fintype]
    · intro k k' hkk'
      exact Disjoint.mono inter_subset_right inter_subset_right
        (Disjoint.preimage _ (disjoint_singleton.2 hkk'))
    · intro k
      exact hCm.inter (eps_meas hS s (measurableSet_singleton k))
  | insert a I ha ih =>
    intro s C hC
    rcases I.eq_empty_or_nonempty with hI | hI
    · subst hI
      have e1 : ∀ s', thE S s' ⁻¹' cyl (insert a ∅) g = S.ε (s' + a) ⁻¹' {g a} := fun s' => by
        ext ω; simp [cyl, thE]
      rw [e1 s, chain_one hS s a (g a) C hC, e1 0, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pcond_one hS k a (g a)]
    · rw [chain_step hS s I hI a ha g C hC, ih s C hC, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pcond_step hS k I hI a ha g, mul_assoc]

/-- cylinders of regime paths, together with `∅` -/
def chainCyl : Set (Set PE) := insert ∅ {E | ∃ (I : Finset ℝ≥0) (g : ℝ≥0 → Fin 2), E = cyl I g}

lemma univ_mem_chainCyl : (univ : Set PE) ∈ chainCyl :=
  Or.inr ⟨∅, fun _ => 0, by ext e; simp [cyl]⟩

lemma chainCyl_inter {E F : Set PE} (hE : E ∈ chainCyl) (hF : F ∈ chainCyl) : E ∩ F ∈ chainCyl := by
  rcases hE with rfl | ⟨I, g, rfl⟩
  · exact Or.inl (empty_inter _)
  rcases hF with rfl | ⟨J, h, rfl⟩
  · exact Or.inl (inter_empty _)
  classical
  by_cases hc : ∀ u ∈ I, u ∈ J → g u = h u
  · refine Or.inr ⟨I ∪ J, fun u => if u ∈ I then g u else h u, ?_⟩
    ext e
    simp only [cyl, mem_inter_iff, mem_setOf_eq, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ u hu
      by_cases huI : u ∈ I
      · simp [huI, h1 u huI]
      · simp [huI, h2 u (hu.resolve_left huI)]
    · intro H
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · have := H u (Or.inl hu); simpa [hu] using this
      · have := H u (Or.inr hu)
        by_cases huI : u ∈ I
        · simp only [huI, if_true] at this; rw [this, hc u huI hu]
        · simpa [huI] using this
  · push_neg at hc
    obtain ⟨u, huI, huJ, hne⟩ := hc
    refine Or.inl ?_
    ext e
    simp only [cyl, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact hne ((h1 u huI).symm.trans (h2 u huJ))

lemma isPiSystem_chainCyl : IsPiSystem chainCyl := fun _ hE _ hF _ => chainCyl_inter hE hF

lemma pi_eq_chainCyl : (MeasurableSpace.pi : MeasurableSpace PE) =
    MeasurableSpace.generateFrom chainCyl := by
  apply le_antisymm
  · refine iSup_le fun u => ?_
    have hm : Measurable[MeasurableSpace.generateFrom chainCyl] (fun e : PE => e u) := by
      refine @measurable_to_countable' (Fin 2) PE _ _ (MeasurableSpace.generateFrom chainCyl) _
        fun l => ?_
      refine MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨{u}, fun _ => l, ?_⟩)
      ext e; simp [cyl]
    exact hm.comap_le
  · refine MeasurableSpace.generateFrom_le fun E hE => ?_
    rcases hE with rfl | ⟨I, g, rfl⟩
    · exact MeasurableSet.empty
    · exact cyl_meas I g

variable {γ : Type} [mγ : MeasurableSpace γ]

/-- rectangles `D × C × E` with `E` a regime cylinder -/
def rectT : Set (Set (γ × (PB × PE))) :=
  {X | ∃ (D : Set γ) (C : Set PB) (E : Set PE), MeasurableSet D ∧ MeasurableSet C ∧
    E ∈ chainCyl ∧ X = D ×ˢ (C ×ˢ E)}

lemma isPiSystem_rectT : IsPiSystem (rectT (γ := γ)) := by
  rintro _ ⟨D, C, E, hD, hC, hE, rfl⟩ _ ⟨D', C', E', hD', hC', hE', rfl⟩ _
  refine ⟨D ∩ D', C ∩ C', E ∩ E', hD.inter hD', hC.inter hC', chainCyl_inter hE hE', ?_⟩
  ext q; simp only [mem_inter_iff, mem_prod]; tauto

lemma gen_rectT : (inferInstance : MeasurableSpace (γ × (PB × PE))) =
    MeasurableSpace.generateFrom (rectT (γ := γ)) := by
  apply le_antisymm
  · show MeasurableSpace.comap Prod.fst mγ ⊔
      MeasurableSpace.comap Prod.snd
        (MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd
          (MeasurableSpace.pi : MeasurableSpace PE)) ≤ _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    refine sup_le ?_ (sup_le ?_ ?_)
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro D hD
      refine MeasurableSpace.measurableSet_generateFrom ⟨D, univ, univ, hD, MeasurableSet.univ,
        univ_mem_chainCyl, ?_⟩
      ext q; simp
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro C hC
      refine MeasurableSpace.measurableSet_generateFrom ⟨univ, C, univ, MeasurableSet.univ, hC,
        univ_mem_chainCyl, ?_⟩
      ext q; simp
    · rw [pi_eq_chainCyl, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨E, hE, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨univ, univ, E, MeasurableSet.univ,
        MeasurableSet.univ, hE, ?_⟩
      ext q; simp
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨D, C, E, hD, hC, hE, rfl⟩
    have hEm : MeasurableSet E := by
      rcases hE with rfl | ⟨I, g, rfl⟩
      · exact MeasurableSet.empty
      · exact cyl_meas I g
    exact hD.prod (hC.prod hEm)

/-- the law of the regime path under `P_i` and under `P` restricted to `{ε_s = j}` -/
noncomputable def lawJ (P : Measure Ω) (S : Setting Ω) (j : Fin 2) : Measure (PB × PE) :=
  (Pcond P S j).map (fun ω => (pB S ω, pE S ω))

lemma pcond_indep (hS : IsSetting m P S) (j : Fin 2) (C : Set PB) (hC : MeasurableSet C)
    (E : Set PE) (hE : MeasurableSet E) :
    Pcond P S j (pB S ⁻¹' C ∩ pE S ⁻¹' E) = P (pB S ⁻¹' C) * Pcond P S j (pE S ⁻¹' E) := by
  haveI : IsProbabilityMeasure P := hS.1
  have hind := hS.2.2.2.2.2.1
  rw [IndepFun_iff_Indep] at hind
  have hA : MeasurableSet[mZd S] (S.ε 0 ⁻¹' {j}) :=
    ⟨(fun f : PE => f 0) ⁻¹' {j}, measurable_pi_apply 0 (measurableSet_singleton j), rfl⟩
  have hc := indep_cond (pB_meas hS).comap_le (pE_meas hS).comap_le hind hA
    (hS.2.2.2.2.1 j).ne'
  have hCm : MeasurableSet[MeasurableSpace.comap (pB S) inferInstance] (pB S ⁻¹' C) := ⟨C, hC, rfl⟩
  have hEm : MeasurableSet[mZd S] (pE S ⁻¹' E) := ⟨E, hE, rfl⟩
  unfold Pcond
  rw [(Indep_iff _ _ _).1 hc.1 _ _ hCm hEm, hc.2 _ hCm]

/-- **Markov property of `(B, ε)` at a deterministic time** (measure form) -/
lemma markov_measure (hS : IsSetting m P S) (s : ℝ≥0) (Z : Ω → γ) (hZ : Measurable[S.ℱ s] Z) :
    P.map (fun ω => (Z ω, (thB S s ω, thE S s ω))) =
      ∑ j : Fin 2, ((P.restrict (S.ε s ⁻¹' {j})).map Z).prod (lawJ P S j) := by
  haveI : IsProbabilityMeasure P := hS.1
  have hZm : Measurable Z := hZ.mono (S.ℱ.le s) le_rfl
  have hmap : Measurable (fun ω => (Z ω, (thB S s ω, thE S s ω))) :=
    hZm.prodMk ((thB_meas hS s).prodMk (thE_meas hS s))
  have hpp : Measurable (fun ω => (pB S ω, pE S ω)) := (pB_meas hS).prodMk (pE_meas hS)
  haveI : ∀ j, IsFiniteMeasure (lawJ P S j) := fun j => by unfold lawJ Pcond; infer_instance
  have key : ∀ X ∈ rectT (γ := γ), P.map (fun ω => (Z ω, (thB S s ω, thE S s ω))) X =
      (∑ j : Fin 2, ((P.restrict (S.ε s ⁻¹' {j})).map Z).prod (lawJ P S j)) X := by
    rintro _ ⟨D, C, E, hD, hC, hE, rfl⟩
    have hEm : MeasurableSet E := by
      rcases hE with rfl | ⟨I, g, rfl⟩
      · exact MeasurableSet.empty
      · exact cyl_meas I g
    rw [Measure.map_apply hmap (hD.prod (hC.prod hEm)), Measure.coe_finsetSum, Finset.sum_apply]
    have hpre : (fun ω => (Z ω, (thB S s ω, thE S s ω))) ⁻¹' (D ×ˢ (C ×ˢ E)) =
        thB S s ⁻¹' C ∩ (Z ⁻¹' D ∩ thE S s ⁻¹' E) := by
      ext ω; simp; tauto
    have hpre2 : (fun ω => (pB S ω, pE S ω)) ⁻¹' (C ×ˢ E) = pB S ⁻¹' C ∩ pE S ⁻¹' E := by
      ext ω; simp
    rw [hpre]
    rw [show (∑ j : Fin 2, (((P.restrict (S.ε s ⁻¹' {j})).map Z).prod (lawJ P S j)) (D ×ˢ (C ×ˢ E)))
        = ∑ j : Fin 2, P (Z ⁻¹' D ∩ S.ε s ⁻¹' {j}) * Pcond P S j (pB S ⁻¹' C ∩ pE S ⁻¹' E) from
      Finset.sum_congr rfl fun j _ => by
        rw [Measure.prod_prod, lawJ, Measure.map_apply hZm hD, Measure.map_apply hpp (hC.prod hEm),
          Measure.restrict_apply (hZm hD), hpre2]]
    rcases hE with rfl | ⟨I, g, rfl⟩
    · simp
    -- independence of the Brownian shift
    have hCθ : MeasurableSet[MeasurableSpace.comap (thB S s) inferInstance] (thB S s ⁻¹' C) :=
      ⟨C, hC, rfl⟩
    have hR : MeasurableSet[S.ℱ s ⊔ mZd S] (Z ⁻¹' D ∩ thE S s ⁻¹' cyl I g) := by
      refine (le_sup_left (a := S.ℱ s) (b := mZd S) _ (hZ hD)).inter
        (le_sup_right (a := S.ℱ s) (b := mZd S) _ ?_)
      exact ⟨(fun (f : PE) (t : ℝ≥0) => f (s + t)) ⁻¹' cyl I g,
        (measurable_pi_lambda _ fun t => measurable_pi_apply (s + t)) (cyl_meas I g), rfl⟩
    rw [(Indep_iff _ _ _).1 (theta_indep hS s) _ _ hCθ hR, shift_prob hS s C hC,
      chain_fdd hS I g s (Z ⁻¹' D) (hZ hD), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pcond_indep hS j C hC _ (cyl_meas I g), ← thE_zero S]
    ring
  refine MeasureTheory.ext_of_generate_finite _ gen_rectT isPiSystem_rectT key ?_
  exact key univ ⟨univ, univ, univ, MeasurableSet.univ, MeasurableSet.univ, univ_mem_chainCyl,
    by simp⟩

/-- **Markov property of `(B, ε)` at a deterministic time** (integral form) -/
theorem markov_lintegral (hS : IsSetting m P S) (s : ℝ≥0) (Z : Ω → γ)
    (hZ : Measurable[S.ℱ s] Z) (Φ : γ → PB → PE → ℝ≥0∞)
    (hΦ : Measurable fun q : γ × (PB × PE) => Φ q.1 q.2.1 q.2.2) :
    ∫⁻ ω, Φ (Z ω) (thB S s ω) (thE S s ω) ∂P =
      ∑ j : Fin 2, ∫⁻ ω in S.ε s ⁻¹' {j},
        ∫⁻ ω', Φ (Z ω) (pB S ω') (pE S ω') ∂(Pcond P S j) ∂P := by
  haveI : IsProbabilityMeasure P := hS.1
  have hZm : Measurable Z := hZ.mono (S.ℱ.le s) le_rfl
  have hmap : Measurable (fun ω => (Z ω, (thB S s ω, thE S s ω))) :=
    hZm.prodMk ((thB_meas hS s).prodMk (thE_meas hS s))
  have hpp : Measurable (fun ω => (pB S ω, pE S ω)) := (pB_meas hS).prodMk (pE_meas hS)
  set F : γ × (PB × PE) → ℝ≥0∞ := fun q => Φ q.1 q.2.1 q.2.2 with hFdef
  have h1 : ∫⁻ ω, Φ (Z ω) (thB S s ω) (thE S s ω) ∂P =
      ∫⁻ q, F q ∂(P.map (fun ω => (Z ω, (thB S s ω, thE S s ω)))) := by
    rw [lintegral_map hΦ hmap]
  rw [h1, markov_measure hS s Z hZ, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun j _ => ?_
  haveI : IsFiniteMeasure (lawJ P S j) := by
    unfold lawJ Pcond; infer_instance
  rw [lintegral_prod _ hΦ.aemeasurable, lintegral_map (hΦ.lintegral_prod_right') hZm]
  refine lintegral_congr fun ω => ?_
  rw [lawJ, lintegral_map (f := fun y => F (Z ω, y)) (hΦ.comp measurable_prodMk_left) hpp]

/-! ## Doob–Dynkin representation of stopping times -/

/-- a set measurable for `m' ⊔ (null sets)` is a.e. equal to an `m'`-measurable set -/
lemma aeq_of_sup_null (m' : MeasurableSpace Ω) (A : Set Ω)
    (hA : MeasurableSet[m' ⊔ @nullD Ω mΩ P] A) : ∃ B, MeasurableSet[m'] B ∧ A =ᵐ[P] B := by
  let M0 : MeasurableSpace Ω :=
    { MeasurableSet' := fun A => ∃ B, MeasurableSet[m'] B ∧ A =ᵐ[P] B
      measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m', EventuallyEq.rfl⟩
      measurableSet_compl := fun A ⟨B, hB, h⟩ => ⟨Bᶜ, hB.compl, h.compl⟩
      measurableSet_iUnion := fun f hf => by
        choose B hB h using hf
        exact ⟨⋃ n, B n, MeasurableSet.iUnion hB, Filter.EventuallyEq.countable_iUnion h⟩ }
  have hle : m' ⊔ @nullD Ω mΩ P ≤ M0 := sup_le (fun A hA => ⟨A, hA, EventuallyEq.rfl⟩)
    (MeasurableSpace.generateFrom_le fun A hA => ⟨∅, @MeasurableSet.empty _ m', ae_eq_empty.2 hA.2⟩)
  exact hle A hA

/-- canonical σ-algebra of the coordinates up to time `t` on path space -/
def Gc (t : ℝ≥0) : MeasurableSpace (PB × PE) :=
  ⨆ (u : ℝ≥0) (_ : u ≤ t), (MeasurableSpace.comap (fun q : PB × PE => q.1 u) inferInstance ⊔
    MeasurableSpace.comap (fun q : PB × PE => q.2 u) inferInstance)

lemma Gc_mono {s t : ℝ≥0} (h : s ≤ t) : Gc s ≤ Gc t :=
  iSup₂_le fun u hu => le_iSup₂_of_le (f := fun (u : ℝ≥0) (_ : u ≤ t) =>
    MeasurableSpace.comap (fun q : PB × PE => q.1 u) inferInstance ⊔
    MeasurableSpace.comap (fun q : PB × PE => q.2 u) inferInstance) u (hu.trans h) le_rfl

lemma Gc_le (t : ℝ≥0) : Gc t ≤ (inferInstance : MeasurableSpace (PB × PE)) :=
  iSup₂_le fun u _ => sup_le
    ((measurable_pi_apply u).comp measurable_fst).comap_le
    ((measurable_pi_apply u).comp measurable_snd).comap_le

lemma comap_path_Gc (S : Setting Ω) (t : ℝ≥0) :
    MeasurableSpace.comap (fun ω => (pB S ω, pE S ω)) (Gc t) =
      ⨆ (u : ℝ≥0) (_ : u ≤ t), (MeasurableSpace.comap (S.B u) inferInstance ⊔
        MeasurableSpace.comap (S.ε u) inferInstance) := by
  unfold Gc
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
  rfl

/-- every stopping time is a.s. a non-anticipating functional of the paths -/
theorem stop_canonical (hS : IsSetting m P S) (τ : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime S.ℱ τ) :
    ∃ T : PB × PE → WithTop ℝ≥0, (∀ t : ℝ≥0, MeasurableSet[Gc t] {q | T q < t}) ∧
      ∀ᵐ ω ∂P, τ ω = T (pB S ω, pE S ω) := by
  haveI : IsProbabilityMeasure P := hS.1
  have hF := hS.2.2.2.2.2.2.1
  have hrep : ∀ q : ℚ≥0, ∃ G : Set (PB × PE), MeasurableSet[Gc (q : ℝ≥0)] G ∧
      {ω | τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0)} =ᵐ[P] (fun ω => (pB S ω, pE S ω)) ⁻¹' G := by
    intro q
    have h1 := hτ (q : ℝ≥0)
    rw [hF, ← comap_path_Gc S] at h1
    obtain ⟨B, hB, hAB⟩ := aeq_of_sup_null _ _ h1
    obtain ⟨G, hG, rfl⟩ := hB
    exact ⟨G, hG, hAB⟩
  choose G hG hae using hrep
  set T : PB × PE → WithTop ℝ≥0 := fun y => ⨅ (q : ℚ≥0) (_ : y ∈ G q), (((q : ℝ≥0)) : WithTop ℝ≥0)
    with hTdef
  refine ⟨T, fun t => ?_, ?_⟩
  · have : {y | T y < t} = ⋃ (q : ℚ≥0), (if ((q : ℝ≥0) < t) then G q else ∅) := by
      ext y
      simp only [Set.mem_setOf_eq, hTdef, iInf_lt_iff, mem_iUnion]
      constructor
      · rintro ⟨q, hq, hlt⟩
        refine ⟨q, ?_⟩
        rw [if_pos (WithTop.coe_lt_coe.1 hlt)]; exact hq
      · rintro ⟨q, hq⟩
        by_cases h : ((q : ℝ≥0) < t)
        · rw [if_pos h] at hq; exact ⟨q, hq, WithTop.coe_lt_coe.2 h⟩
        · rw [if_neg h] at hq; exact absurd hq (notMem_empty y)
    rw [this]
    refine MeasurableSet.iUnion fun q => ?_
    by_cases h : ((q : ℝ≥0) < t)
    · rw [if_pos h]; exact Gc_mono h.le _ (hG q)
    · rw [if_neg h]; exact @MeasurableSet.empty _ (Gc t)
  · have hall : ∀ᵐ ω ∂P, ∀ q : ℚ≥0,
        (τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0)) ↔ (pB S ω, pE S ω) ∈ G q := by
      rw [ae_all_iff]
      intro q
      filter_upwards [hae q] with ω hω
      exact Iff.of_eq hω
    filter_upwards [hall] with ω hω
    apply le_antisymm
    · refine le_iInf₂ fun q hq => (hω q).2 hq
    · -- `T ≤ τ`
      cases hτω : τ ω with
      | top => exact le_top
      | coe r =>
        have hbd : ∀ n : ℕ, T (pB S ω, pE S ω) ≤ ((r + (1 / ((n : ℝ≥0) + 1)) : ℝ≥0) : WithTop ℝ≥0) := by
          intro n
          have hpos : (r : ℝ) < r + 1 / ((n : ℝ) + 1) := by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hpos
          have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast le_trans r.2 hq1.le
          set q' : ℚ≥0 := q.toNNRat with hq'
          have hq'r : ((q' : ℝ≥0) : ℝ) = q := by
            have h : ((q.toNNRat : ℚ≥0) : ℚ) = q := Rat.coe_toNNRat q hq0
            calc ((q' : ℝ≥0) : ℝ) = (((q.toNNRat : ℚ≥0) : ℚ) : ℝ) := by rw [hq']; norm_cast
              _ = q := by rw [h]
          have hle : τ ω ≤ ((q' : ℝ≥0) : WithTop ℝ≥0) := by
            rw [hτω, WithTop.coe_le_coe, ← NNReal.coe_le_coe, hq'r]; exact hq1.le
          refine (iInf₂_le q' ((hω q').1 hle)).trans ?_
          rw [WithTop.coe_le_coe, ← NNReal.coe_le_coe, hq'r]
          push_cast
          exact hq2.le
        cases hT : T (pB S ω, pE S ω) with
        | top =>
          have := hbd 0
          rw [hT] at this
          exact absurd this (not_le.2 (WithTop.coe_lt_top _))
        | coe t' =>
          rw [WithTop.coe_le_coe]
          have : ∀ n : ℕ, (t' : ℝ) ≤ r + 1 / ((n : ℝ) + 1) := by
            intro n
            have h := hbd n
            rw [hT, WithTop.coe_le_coe, ← NNReal.coe_le_coe] at h
            push_cast at h
            exact h
          rw [← NNReal.coe_le_coe]
          refine le_of_forall_pos_lt_add fun e he => ?_
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
          have := this n
          linarith

end Setting
end MFIrrevMK

open MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (τ : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime S.ℱ τ) :
    ∃ T : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) → WithTop ℝ≥0,
      (∀ t : ℝ≥0, MeasurableSet[⨆ (u : ℝ≥0) (_ : u ≤ t),
          (MeasurableSpace.comap (fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) => q.1 u) inferInstance ⊔
            MeasurableSpace.comap (fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) => q.2 u) inferInstance)]
          {q | T q < t}) ∧
      ∀ᵐ ω ∂P, τ ω = T (fun t => S.B t ω, fun t => S.ε t ω) :=
  MFIrrevMK.stop_canonical hS τ hτ
