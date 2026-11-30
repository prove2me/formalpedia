-- Prove2me | solution 1 for GevreyGibbsSep.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:22:32.964153+00:00
-- url     : https://prove2.me/submissions/471d1422-7ce6-418b-b24c-76aee3122257

import Mathlib
import Definitions.hex_86.hex_5b.Def_GevreyGibbsSep_Torus
import Definitions.hex_73.hex_b6.Def_GevreyGibbsSep_toTorus
import Definitions.hex_d1.hex_cb.Def_GevreyGibbsSep_periodCube
import Definitions.hex_e8.hex_f2.Def_GevreyGibbsSep_partitionFn
import Definitions.hex_15.hex_cb.Def_GevreyGibbsSep_gibbs
import Definitions.hex_74.hex_02.Def_GevreyGibbsSep_torusRep
import Definitions.hex_76.hex_06.Def_GevreyGibbsSep_tv
import Definitions.hex_79.hex_b2.Def_GevreyGibbsSep_oracle
import Definitions.hex_f5.hex_ad.Def_GevreyGibbsSep_Ncl
import Definitions.hex_2d.hex_1c.Def_GevreyGibbsSep_IsBump
import Definitions.hex_92.hex_10.Def_GevreyGibbsSep_nullAnswer
import Definitions.hex_12.hex_e1.Def_GevreyGibbsSep_runAnswers
import Definitions.hex_4c.hex_5f.Def_GevreyGibbsSep_SamplingAlg

open MeasureTheory
open scoped ENNReal

namespace GevreyGibbsSep.LB1

theorem toTorus_torusRep {d : ℕ} (q : Torus d) : toTorus (torusRep q) = q := by
  funext i
  simp only [toTorus, torusRep]
  exact AddCircle.coe_equivIco

theorem iterPartial_congr {d : ℕ} (l : List (Fin d)) {f g : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ}
    (h : f =ᶠ[nhds y] g) : iterPartial l f =ᶠ[nhds y] iterPartial l g := by
  induction l with
  | nil => simpa [iterPartial] using h
  | cons i l ih =>
    have h2 := ih.fderiv (𝕜 := ℝ)
    filter_upwards [h2] with x hx
    simp only [iterPartial, hx]

theorem iterPartial_const {d : ℕ} (l : List (Fin d)) (c : ℝ) (y : Fin d → ℝ) :
    iterPartial l (fun _ => c) y = if l = [] then c else 0 := by
  induction l generalizing y with
  | nil => simp [iterPartial]
  | cons i l ih =>
    simp only [iterPartial, reduceCtorEq, if_false]
    have : iterPartial l (fun _ : Fin d → ℝ => c) = fun _ => (if l = [] then c else 0) := by
      funext z; exact ih z
    rw [this]; simp

theorem oracle_flat {d : ℕ} (k : ℕ∞) (V : (Fin d → ℝ) → ℝ)
    (Ω : Set (Torus d)) (κ : ℝ) (hΩ : IsClosed Ω) (hκ : 0 < κ)
    (hflat : ∀ x : Fin d → ℝ, toTorus x ∉ Ω → Real.exp (- V x) / partitionFn V = κ)
    (q : Torus d) (hq : q ∉ Ω) : oracle k V q = nullAnswer d κ := by
  have hcont : Continuous (toTorus (d := d)) := by
    unfold toTorus; fun_prop
  have hopen : IsOpen {y : Fin d → ℝ | toTorus y ∉ Ω} := hΩ.isOpen_compl.preimage hcont
  have hmem : torusRep q ∈ {y : Fin d → ℝ | toTorus y ∉ Ω} := by
    simp only [Set.mem_ofPred_eq, toTorus_torusRep]; exact hq
  have hev : (fun y => - V y - Real.log (partitionFn V)) =ᶠ[nhds (torusRep q)]
      (fun _ => Real.log κ) := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    have h1 := hflat y hy
    have hZ : partitionFn V ≠ 0 := by
      intro h0; rw [h0, div_zero] at h1; linarith
    rw [← h1, Real.log_div (Real.exp_pos _).ne' hZ, Real.log_exp]
  funext j idx
  simp only [oracle, nullAnswer]
  have hk : ((j : ℕ) : ℕ∞) ≤ k ∨ ¬ ((j : ℕ) : ℕ∞) ≤ k := em _
  rw [(iterPartial_congr (List.ofFn idx) hev).eq_of_nhds, iterPartial_const]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj; simp
  · have hne : List.ofFn idx ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    simp [hne, hj.ne']

theorem run_null {d : ℕ} (A : SamplingAlg d) (k : ℕ∞) (V : (Fin d → ℝ) → ℝ)
    (Ω : Set (Torus d)) (κ : ℝ) (hΩ : IsClosed Ω) (hκ : 0 < κ)
    (hflat : ∀ x : Fin d → ℝ, toTorus x ∉ Ω → Real.exp (- V x) / partitionFn V = κ)
    (ω : A.Ω) (n : ℕ) (hn : ∀ m < n, A.Q m ω (fun _ => nullAnswer d κ) ∉ Ω) :
    runAnswers A k V ω n = fun _ => nullAnswer d κ := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    have ih' := ih (fun m hm => hn m (by omega))
    rw [runAnswers, ih', oracle_flat k V Ω κ hΩ hκ hflat _ (hn n (by omega))]
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp

end GevreyGibbsSep.LB1

namespace GevreyGibbsSep.T3

theorem toTorus_torusRep {d : ℕ} (q : Torus d) : toTorus (torusRep q) = q := by
  funext i
  simp only [toTorus, torusRep]
  exact AddCircle.coe_equivIco

theorem torusRep_toTorus {d : ℕ} (x : Fin d → ℝ) (hx : x ∈ periodCube d) :
    torusRep (toTorus x) = x := by
  funext i
  simp only [toTorus, torusRep]
  apply AddCircle.equivIco_coe_of_mem
  have := hx i (Set.mem_univ _)
  simpa using this

theorem measurable_toTorus {d : ℕ} : Measurable (toTorus (d := d)) := by
  unfold toTorus
  exact measurable_pi_lambda _ (fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i))

theorem measurable_torusRep {d : ℕ} : Measurable (torusRep (d := d)) := by
  unfold torusRep
  refine measurable_pi_lambda _ (fun i => ?_)
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable.comp (measurable_pi_apply i))

theorem measurableSet_periodCube (d : ℕ) : MeasurableSet (periodCube d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem measurePreserving_toTorus (d : ℕ) :
    MeasurePreserving (toTorus (d := d)) (volume.restrict (periodCube d)) volume := by
  have h1 : ∀ i : Fin d, MeasurePreserving (fun x : ℝ => (x : AddCircle (2 * Real.pi)))
      ((volume : Measure ℝ).restrict (Set.Ico 0 (2 * Real.pi))) volume := by
    intro i
    have := AddCircle.measurePreserving_mk (2 * Real.pi) 0
    rw [zero_add] at this
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have h2 := measurePreserving_pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico 0 (2 * Real.pi)))
    (fun _ : Fin d => (volume : Measure (AddCircle (2 * Real.pi)))) h1
  have h3 : (volume : Measure (Fin d → ℝ)).restrict (periodCube d)
      = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico 0 (2 * Real.pi))) := by
    rw [periodCube, ← Measure.restrict_pi_pi]; rfl
  rw [h3]
  exact h2

theorem map_torusRep (d : ℕ) :
    Measure.map (torusRep (d := d)) volume = volume.restrict (periodCube d) := by
  rw [← (measurePreserving_toTorus d).map_eq, Measure.map_map measurable_torusRep measurable_toTorus]
  conv_rhs => rw [← Measure.map_id (μ := volume.restrict (periodCube d))]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (measurableSet_periodCube d)] with x hx
  exact torusRep_toTorus x hx

theorem measurableEmbedding_torusRep (d : ℕ) : MeasurableEmbedding (torusRep (d := d)) := by
  refine MeasurableEmbedding.of_measurable_inverse measurable_torusRep ?_ measurable_toTorus
    toTorus_torusRep
  have : Set.range (torusRep (d := d)) = periodCube d := by
    ext x; constructor
    · rintro ⟨q, rfl⟩
      intro i _
      simp only [torusRep]
      have := (AddCircle.equivIco (2 * Real.pi) 0 (q i)).2
      simpa using this
    · intro hx; exact ⟨toTorus x, torusRep_toTorus x hx⟩
  rw [this]; exact measurableSet_periodCube d

theorem integral_cube {d : ℕ} (G : (Fin d → ℝ) → ℝ) :
    ∫ x in periodCube d, G x = ∫ q : Torus d, G (torusRep q) := by
  rw [← map_torusRep, (measurableEmbedding_torusRep d).integral_map]

theorem gibbs_apply {d : ℕ} (V : (Fin d → ℝ) → ℝ) (S : Set (Torus d)) (hS : MeasurableSet S) :
    gibbs V S = ∫⁻ q, S.indicator
      (fun q => ENNReal.ofReal (Real.exp (- V (torusRep q)) / partitionFn V)) q := by
  rw [gibbs, Measure.map_apply measurable_toTorus hS,
    withDensity_apply _ (measurable_toTorus hS), ← lintegral_indicator (measurable_toTorus hS),
    ← map_torusRep, (measurableEmbedding_torusRep d).lintegral_map]
  congr 1; funext q
  show (toTorus ⁻¹' S).indicator _ (torusRep q) = _
  have h : (torusRep q ∈ toTorus ⁻¹' S) ↔ q ∈ S := by rw [Set.mem_preimage, toTorus_torusRep]
  by_cases hq : q ∈ S
  · rw [Set.indicator_of_mem (h.2 hq), Set.indicator_of_mem hq]
  · rw [Set.indicator_of_notMem (fun h' => hq (h.1 h')), Set.indicator_of_notMem hq]


theorem per_single {d : ℕ} (V : (Fin d → ℝ) → ℝ)
    (hper : ∀ (x : Fin d → ℝ) (i : Fin d), V (x + Pi.single i (2 * Real.pi)) = V x)
    (z : Fin d → ℝ) (j : Fin d) (n : ℤ) :
    V (z + Pi.single j ((n : ℝ) * (2 * Real.pi))) = V z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have : z + Pi.single j (((n + 1 : ℤ) : ℝ) * (2 * Real.pi))
        = (z + Pi.single j (((n : ℤ) : ℝ) * (2 * Real.pi))) + Pi.single j (2 * Real.pi) := by
      rw [add_assoc, ← Pi.single_add]; push_cast; ring_nf
    rw [this, hper, ih]
  | pred n ih =>
    have e : z + Pi.single j (((-(n : ℤ)) : ℤ) * (2 * Real.pi))
        = (z + Pi.single j (((-(n:ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) + Pi.single j (2 * Real.pi) := by
      rw [add_assoc, ← Pi.single_add]; push_cast; ring_nf
    rw [← ih]
    conv_rhs => rw [e]
    rw [hper]

theorem per_eq {d : ℕ} (V : (Fin d → ℝ) → ℝ)
    (hper : ∀ (x : Fin d → ℝ) (i : Fin d), V (x + Pi.single i (2 * Real.pi)) = V x)
    (x y : Fin d → ℝ) (h : toTorus x = toTorus y) : V x = V y := by
  have hn : ∀ i, ∃ n : ℤ, x i = y i + (n : ℝ) * (2 * Real.pi) := by
    intro i
    have hi := congrFun h i
    simp only [toTorus] at hi
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at hi
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [zsmul_eq_mul] at hk; linarith⟩
  choose n hn using hn
  have key : ∀ s : Finset (Fin d),
      V (y + ∑ i ∈ s, Pi.single i ((n i : ℝ) * (2 * Real.pi))) = V y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, add_comm (Pi.single j _) _, ← add_assoc, per_single V hper, ih]
  have hx : x = y + ∑ i, Pi.single i ((n i : ℝ) * (2 * Real.pi)) := by
    funext i
    rw [Pi.add_apply, Finset.sum_apply]
    simp [Pi.single_apply, hn i]
  rw [hx, key]

theorem toTorus_add {d : ℕ} (x y : Fin d → ℝ) : toTorus (x + y) = toTorus x + toTorus y := by
  funext i; simp [toTorus]


theorem toTorus_shift {d : ℕ} (q : Torus d) (x : Fin d → ℝ) :
    toTorus (x + torusRep q) = toTorus x + q := by
  rw [toTorus_add, toTorus_torusRep]

theorem partitionFn_shift {d : ℕ} (V : (Fin d → ℝ) → ℝ)
    (hper : ∀ (x : Fin d → ℝ) (i : Fin d), V (x + Pi.single i (2 * Real.pi)) = V x)
    (g : Torus d) : partitionFn (fun x => V (x + torusRep g)) = partitionFn V := by
  unfold partitionFn
  rw [integral_cube, integral_cube]
  have h : ∀ q : Torus d, Real.exp (- V (torusRep q + torusRep g))
      = (fun q => Real.exp (- V (torusRep q))) (q + g) := by
    intro q
    simp only
    rw [per_eq V hper (torusRep q + torusRep g) (torusRep (q + g))
      (by rw [toTorus_shift, toTorus_torusRep, toTorus_torusRep])]
  simp_rw [h]
  exact integral_add_right_eq_self (fun q => Real.exp (- V (torusRep q))) g

theorem gibbs_shift {d : ℕ} (V : (Fin d → ℝ) → ℝ)
    (hper : ∀ (x : Fin d → ℝ) (i : Fin d), V (x + Pi.single i (2 * Real.pi)) = V x)
    (g : Torus d) (S : Set (Torus d)) (hS : MeasurableSet S) :
    gibbs (fun x => V (x + torusRep g)) ((fun q => q + g) ⁻¹' S) = gibbs V S := by
  have hS' : MeasurableSet ((fun q => q + g) ⁻¹' S) := measurable_add_const g hS
  rw [gibbs_apply _ _ hS', gibbs_apply _ _ hS, partitionFn_shift V hper g]
  have h : ∀ q : Torus d, ((fun q => q + g) ⁻¹' S).indicator
      (fun q => ENNReal.ofReal (Real.exp (- V (torusRep q + torusRep g)) / partitionFn V)) q
      = (S.indicator (fun q => ENNReal.ofReal (Real.exp (- V (torusRep q)) / partitionFn V)))
          (q + g) := by
    intro q
    by_cases hq : q + g ∈ S
    · rw [Set.indicator_of_mem (show q ∈ (fun q => q + g) ⁻¹' S from hq), Set.indicator_of_mem hq]
      rw [per_eq V hper (torusRep q + torusRep g) (torusRep (q + g))
        (by rw [toTorus_shift, toTorus_torusRep, toTorus_torusRep])]
    · rw [Set.indicator_of_notMem (show q ∉ (fun q => q + g) ⁻¹' S from hq),
        Set.indicator_of_notMem hq]
  simp_rw [h]
  exact lintegral_add_right_eq_self _ g

theorem tv_ge {d : ℕ} (μ ν : Measure (Torus d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Set (Torus d)) (hS : MeasurableSet S) :
    |(μ S).toReal - (ν S).toReal| ≤ tv μ ν := by
  unfold tv
  have hb : BddAbove (Set.range fun A : Set (Torus d) =>
      ⨆ (_ : MeasurableSet A), |(μ A).toReal - (ν A).toReal|) := by
    refine ⟨(μ Set.univ).toReal + (ν Set.univ).toReal, ?_⟩
    rintro _ ⟨A, rfl⟩
    apply Real.iSup_le _ (by positivity)
    intro _
    have h1 : (μ A).toReal ≤ (μ Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    have h2 : (ν A).toReal ≤ (ν Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    have h3 : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
    have h4 : 0 ≤ (ν A).toReal := ENNReal.toReal_nonneg
    rw [abs_le]; constructor <;> linarith
  refine le_trans ?_ (le_ciSup hb S)
  have : Nonempty (MeasurableSet S) := ⟨hS⟩
  rw [ciSup_const]


/-- null run query/output sequence. -/
noncomputable def nullSeq {d : ℕ} (A : SamplingAlg d) (κ : ℝ) (N m : ℕ) (ω : A.Ω) : Torus d :=
  if m < N then A.Q m ω (fun _ => nullAnswer d κ) else A.Ψ N ω (fun _ => nullAnswer d κ)

theorem measurable_nullSeq {d : ℕ} (A : SamplingAlg d) (κ : ℝ) (N m : ℕ) :
    Measurable (nullSeq A κ N m) := by
  unfold nullSeq
  split_ifs
  · exact (A.measurable_Q m).comp (measurable_id.prodMk measurable_const)
  · exact (A.measurable_Ψ N).comp (measurable_id.prodMk measurable_const)

theorem pointwise_bound {d : ℕ} (A : SamplingAlg d) (k : ℕ∞) (V₀ : (Fin d → ℝ) → ℝ)
    (hper : ∀ (x : Fin d → ℝ) (i : Fin d), V₀ (x + Pi.single i (2 * Real.pi)) = V₀ x)
    (Ω₀ : Set (Torus d)) (δ κ : ℝ) (hbump : IsBump V₀ Ω₀ δ κ) (N : ℕ) (η : ℝ) (g : Torus d)
    (hacc : tv (outputLaw A k (fun x => V₀ (x + torusRep g)) N)
      (gibbs (fun x => V₀ (x + torusRep g))) ≤ η) :
    ENNReal.ofReal (δ - η) ≤
      ∑ m ∈ Finset.range (N + 1), A.P {ω | nullSeq A κ N m ω + g ∈ Ω₀} := by
  obtain ⟨hcl, -, -, -, -, hκ, hprob, hδeq, -, hflat⟩ := hbump
  set V' : (Fin d → ℝ) → ℝ := fun x => V₀ (x + torusRep g) with hV'
  set Ω' : Set (Torus d) := (fun q => q + g) ⁻¹' Ω₀ with hΩ'
  have hcl' : IsClosed Ω' := hcl.preimage (continuous_add_const g)
  have hmeas' : MeasurableSet Ω' := hcl'.measurableSet
  have hZ : partitionFn V' = partitionFn V₀ := partitionFn_shift V₀ hper g
  have hflat' : ∀ x : Fin d → ℝ, toTorus x ∉ Ω' → Real.exp (- V' x) / partitionFn V' = κ := by
    intro x hx
    rw [hZ]
    apply hflat
    rw [toTorus_shift]; exact hx
  have hgib : gibbs V' Ω' = gibbs V₀ Ω₀ := gibbs_shift V₀ hper g Ω₀ hcl.measurableSet
  have hfin : IsFiniteMeasure (gibbs V') := by
    refine ⟨?_⟩
    have := gibbs_shift V₀ hper g Set.univ MeasurableSet.univ
    rw [Set.preimage_univ] at this
    rw [this, measure_univ]; exact ENNReal.one_lt_top
  have hfo : IsFiniteMeasure (outputLaw A k V' N) := by unfold outputLaw; infer_instance
  have htv := le_trans (tv_ge (outputLaw A k V' N) (gibbs V') Ω' hmeas') hacc
  rw [hgib, hδeq] at htv
  have hge : δ - η ≤ (outputLaw A k V' N Ω').toReal := by
    have := (abs_le.mp htv).1; linarith
  set f : A.Ω → Torus d := fun ω => A.Ψ N ω (runAnswers A k V' ω N) with hf
  have hle : outputLaw A k V' N Ω' ≤ A.P (f ⁻¹' Ω') := by
    unfold outputLaw
    by_cases hae : AEMeasurable f A.P
    · rw [Measure.map_apply_of_aemeasurable hae hmeas']
    · rw [Measure.map_of_not_aemeasurable hae]; simp
  have hsub : f ⁻¹' Ω' ⊆ ⋃ m ∈ Finset.range (N + 1), {ω | nullSeq A κ N m ω + g ∈ Ω₀} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, not_exists] at hcon
    have hn : ∀ m < N, A.Q m ω (fun _ => nullAnswer d κ) ∉ Ω' := by
      intro m hm hmem
      apply hcon m (by omega)
      have : nullSeq A κ N m ω = A.Q m ω (fun _ => nullAnswer d κ) := by
        simp [nullSeq, hm]
      rw [this]; exact hmem
    have hrun := GevreyGibbsSep.LB1.run_null A k V' Ω' κ hcl' hκ hflat' ω N hn
    have : f ω = A.Ψ N ω (fun _ => nullAnswer d κ) := by simp only [hf, hrun]
    apply hcon N (by omega)
    have h2 : nullSeq A κ N N ω = A.Ψ N ω (fun _ => nullAnswer d κ) := by
      simp [nullSeq]
    rw [h2, ← this]; exact hω
  calc ENNReal.ofReal (δ - η) ≤ ENNReal.ofReal (outputLaw A k V' N Ω').toReal :=
        ENNReal.ofReal_le_ofReal hge
    _ = outputLaw A k V' N Ω' := ENNReal.ofReal_toReal (measure_ne_top _ _)
    _ ≤ A.P (f ⁻¹' Ω') := hle
    _ ≤ A.P (⋃ m ∈ Finset.range (N + 1), {ω | nullSeq A κ N m ω + g ∈ Ω₀}) := measure_mono hsub
    _ ≤ _ := measure_biUnion_finset_le _ _


theorem volume_univ_torus (d : ℕ) :
    (volume : Measure (Torus d)) Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  rw [volume_pi, Measure.pi_univ]
  simp only [AddCircle.measure_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

theorem avg_term {d : ℕ} (A : SamplingAlg d) (κ : ℝ) (N m : ℕ) (Ω₀ : Set (Torus d))
    (hΩ : MeasurableSet Ω₀) :
    ∫⁻ g : Torus d, A.P {ω | nullSeq A κ N m ω + g ∈ Ω₀} = volume Ω₀ := by
  set S : Set (A.Ω × Torus d) := {p | nullSeq A κ N m p.1 + p.2 ∈ Ω₀} with hSdef
  have hS : MeasurableSet S :=
    hΩ.preimage (((measurable_nullSeq A κ N m).comp measurable_fst).add measurable_snd)
  have h1 := Measure.prod_apply_symm (μ := A.P) (ν := (volume : Measure (Torus d))) hS
  have h2 := Measure.prod_apply (μ := A.P) (ν := (volume : Measure (Torus d))) hS
  have h3 : ∀ ω : A.Ω, (volume : Measure (Torus d)) (Prod.mk ω ⁻¹' S) = volume Ω₀ := by
    intro ω
    exact measure_preimage_add volume (nullSeq A κ N m ω) Ω₀
  simp_rw [h3] at h2
  rw [lintegral_const, measure_univ, mul_one] at h2
  rw [← h2, h1]; rfl

theorem main_bound {d : ℕ} (V₀ : (Fin d → ℝ) → ℝ)
    (hper : ∀ (x : Fin d → ℝ) (i : Fin d), V₀ (x + Pi.single i (2 * Real.pi)) = V₀ x)
    (Ω₀ : Set (Torus d)) (δ κ : ℝ) (hbump : IsBump V₀ Ω₀ δ κ)
    (P : Set ((Fin d → ℝ) → ℝ)) (hP : ∀ g : Fin d → ℝ, (fun x => V₀ (x - g)) ∈ P)
    (k : ℕ∞) (ε : ℝ) (hε : ε < δ) (A : SamplingAlg d) (N : ℕ)
    (hN : ∃ η < ε, ∀ V ∈ P, tv (outputLaw A k V N) (gibbs V) ≤ η) :
    (2 * Real.pi) ^ d * (δ - ε) / (volume Ω₀).toReal - 1 ≤ N := by
  obtain ⟨η, hηε, hη⟩ := hN
  have hb := hbump
  obtain ⟨hcl, hvpos, hvlt, -⟩ := hb
  have hpt : ∀ g : Torus d, ENNReal.ofReal (δ - η) ≤
      ∑ m ∈ Finset.range (N + 1), A.P {ω | nullSeq A κ N m ω + g ∈ Ω₀} := by
    intro g
    apply pointwise_bound A k V₀ hper Ω₀ δ κ hbump N η g
    apply hη
    have := hP (- torusRep g)
    simp only [sub_neg_eq_add] at this
    exact this
  have hint := lintegral_mono hpt (μ := (volume : Measure (Torus d)))
  have hmeas : ∀ m ∈ Finset.range (N + 1),
      Measurable (fun g : Torus d => A.P {ω | nullSeq A κ N m ω + g ∈ Ω₀}) := by
    intro m _
    exact measurable_measure_prodMk_right (μ := A.P)
      (s := {p : A.Ω × Torus d | nullSeq A κ N m p.1 + p.2 ∈ Ω₀})
      (hcl.measurableSet.preimage
        (((measurable_nullSeq A κ N m).comp measurable_fst).add measurable_snd))
  rw [lintegral_const, volume_univ_torus, lintegral_finsetSum _ hmeas] at hint
  simp_rw [avg_term A κ N _ Ω₀ hcl.measurableSet] at hint
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hint
  have hvne : volume Ω₀ ≠ ⊤ := ne_top_of_lt hvlt
  have hvr : 0 < (volume Ω₀).toReal := ENNReal.toReal_pos hvpos.ne' hvne
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hvne) hint
  have hδη : 0 ≤ δ - η := by linarith
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδη,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [show (((N + 1 : ℕ) : ℝ≥0∞)).toReal = (N : ℝ) + 1 by rw [ENNReal.toReal_natCast]; push_cast; ring] at hreal
  have hpow : 0 < (2 * Real.pi) ^ d := by positivity
  rw [div_sub_one hvr.ne', div_le_iff₀ hvr]
  have : (2 * Real.pi) ^ d * (δ - ε) ≤ (2 * Real.pi) ^ d * (δ - η) :=
    mul_le_mul_of_nonneg_left (by linarith) hpow.le
  nlinarith

end GevreyGibbsSep.T3

open GevreyGibbsSep in
theorem solution {d : ℕ} (V₀ : (Fin d → ℝ) → ℝ)
    (hper : ∀ (x : Fin d → ℝ) (i : Fin d), V₀ (x + Pi.single i (2 * Real.pi)) = V₀ x)
    (Ω₀ : Set (Torus d)) (δ κ : ℝ) (hbump : IsBump V₀ Ω₀ δ κ)
    (P : Set ((Fin d → ℝ) → ℝ)) (hP : ∀ g : Fin d → ℝ, (fun x => V₀ (x - g)) ∈ P)
    (k : ℕ∞) (ε : ℝ) (hε : ε < δ) :
    ENNReal.ofReal ((2 * Real.pi) ^ d * (δ - ε) / (volume Ω₀).toReal - 1)
      ≤ (Ncl d k P ε : ℝ≥0∞) := by
  set r : ℝ := (2 * Real.pi) ^ d * (δ - ε) / (volume Ω₀).toReal - 1
  have hn : ((⌈r⌉₊ : ℕ) : ℕ∞) ≤ Ncl d k P ε := by
    unfold Ncl queryCount
    refine le_iInf fun A => le_iInf fun N => le_iInf fun hN => ?_
    exact_mod_cast Nat.ceil_le.mpr
      (GevreyGibbsSep.T3.main_bound V₀ hper Ω₀ δ κ hbump P hP k ε hε A N hN)
  calc ENNReal.ofReal r ≤ ENNReal.ofReal (⌈r⌉₊ : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil r)
    _ = ((⌈r⌉₊ : ℕ∞) : ℝ≥0∞) := by rw [ENNReal.ofReal_natCast]; rfl
    _ ≤ (Ncl d k P ε : ℝ≥0∞) := ENat.toENNReal_le.mpr hn
