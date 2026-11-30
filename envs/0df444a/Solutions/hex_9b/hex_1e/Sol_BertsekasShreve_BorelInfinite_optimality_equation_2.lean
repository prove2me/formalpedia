-- Prove2me | solution 2 for BertsekasShreve.BorelInfinite.optimality_equation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:42:28.763051+00:00
-- url     : https://prove2.me/submissions/b65d7d22-6a0d-4a35-a730-fabdc7395be0

import Mathlib
import Definitions.hex_7b.hex_87.Def_BertsekasShreve_BorelInfinite_Analytic
import Definitions.hex_97.hex_71.Def_BertsekasShreve_BorelInfinite_ExtArith
import Definitions.hex_24.hex_4b.Def_BertsekasShreve_BorelInfinite_Model
import Definitions.hex_9a.hex_0b.Def_BertsekasShreve_BorelInfinite_Policy
import Definitions.hex_2d.hex_66.Def_BertsekasShreve_BorelInfinite_DetModel
import Theorems.hex_ed.hex_07.Thm_BertsekasShreve_BorelInfinite_Jbarstar_eq_expect_Jstar
import Theorems.hex_5e.hex_d1.Thm_BertsekasShreve_BorelInfinite_optimality_equation_DM
import Theorems.hex_f6.hex_85.Thm_BertsekasShreve_BorelInfinite_Jstar_sign
import Theorems.hex_e6.hex_85.Thm_BertsekasShreve_BorelInfinite_Jstar_lowerSemianalytic
import Theorems.hex_1f.hex_43.Thm_BertsekasShreve_AnalyticSelection_analytic_universallyMeasurable

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory

namespace BSOptEqMain

open BertsekasShreve.BorelInfinite BertsekasShreve.FiniteHorizon

/-! ### Extended-real arithmetic -/

lemma ereal_pos_sub_neg (a : EReal) (h : a.toENNReal ≠ ⊤) :
    ((a.toENNReal : EReal) - ((-a).toENNReal : EReal)) = a := by
  induction a using EReal.rec with
  | bot => simp
  | top => simp at h
  | coe r =>
    rcases le_total 0 r with hr | hr
    · have h1 : (-(r : EReal)).toENNReal = 0 := by
        rw [EReal.toENNReal_eq_zero_iff]; exact_mod_cast (by linarith : -r ≤ 0)
      rw [h1, EReal.coe_toENNReal (by exact_mod_cast hr)]; simp
    · have h1 : ((r : EReal)).toENNReal = 0 := by
        rw [EReal.toENNReal_eq_zero_iff]; exact_mod_cast hr
      rw [h1, EReal.coe_toENNReal (by exact_mod_cast (by linarith : 0 ≤ -r))]; simp

lemma badd_coe (u v : ENNReal) : badd (u : EReal) (v : EReal) = ((u + v : ENNReal) : EReal) := by
  unfold badd
  by_cases hu : u = ⊤
  · simp [hu]
  by_cases hv : v = ⊤
  · simp [hv]
  rw [if_neg (by simp [hu, hv]), EReal.coe_ennreal_add]

lemma badd_neg_coe (u v : ENNReal) :
    badd (-(u : EReal)) (-(v : EReal)) = -((u + v : ENNReal) : EReal) := by
  unfold badd
  rw [if_neg (by simp [EReal.neg_eq_top_iff, EReal.coe_ennreal_ne_bot]),
    EReal.coe_ennreal_add, EReal.neg_add (Or.inl (EReal.coe_ennreal_ne_bot u))
      (Or.inr (EReal.coe_ennreal_ne_bot v)), sub_eq_add_neg]

lemma mul_coe {α : ℝ} (hα : 0 ≤ α) (X : ENNReal) :
    (α : EReal) * (X : EReal) = ((ENNReal.ofReal α * X : ENNReal) : EReal) := by
  rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hα]

lemma neg_coe_nonpos (a : ENNReal) : -(a : EReal) ≤ 0 := by
  rw [EReal.neg_le]; simpa using EReal.coe_ennreal_nonneg a

lemma toENNReal_coe_sub (a b : ENNReal) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    ((a : EReal) - (b : EReal)).toENNReal = a - b := by
  lift a to NNReal using ha; lift b to NNReal using hb
  have e : ∀ t : NNReal, ((t : ENNReal) : EReal) = ((t : ℝ) : EReal) := fun t => rfl
  rw [e, e, ← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_sub _ (by positivity)]
  simp

lemma bsub_zero' (X : ENNReal) : bsub X 0 = (X : EReal) := by
  unfold bsub; split_ifs with h
  · simp [h]
  · simp

lemma zero_bsub' (Y : ENNReal) : bsub 0 Y = -(Y : EReal) := by
  unfold bsub; simp

lemma ereal_sub_eq_of_add_eq {a b u v : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hu : u ≠ ⊤)
    (hv : v ≠ ⊤) (h : a + v = u + b) : (a : EReal) - (u : EReal) = (b : EReal) - (v : EReal) := by
  lift a to NNReal using ha; lift b to NNReal using hb
  lift u to NNReal using hu; lift v to NNReal using hv
  have h' : (a : ℝ) + v = u + b := by exact_mod_cast h
  have e : ∀ t : NNReal, ((t : ENNReal) : EReal) = ((t : ℝ) : EReal) := fun t => rfl
  rw [e, e, e, e, ← EReal.coe_sub, ← EReal.coe_sub]
  congr 1; linarith

/-- the (D)-case arithmetic -/
lemma badd_sub_sub {α : ℝ} (hα : 0 ≤ α) {a b c d : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hc : c ≠ ⊤) (hd : d ≠ ⊤) :
    badd ((a : EReal) - (b : EReal)) ((α : EReal) * ((c : EReal) - (d : EReal))) =
      ((a + ENNReal.ofReal α * c : ENNReal) : EReal) - ((b + ENNReal.ofReal α * d : ENNReal) : EReal) := by
  lift a to NNReal using ha; lift b to NNReal using hb
  lift c to NNReal using hc; lift d to NNReal using hd
  have e : ∀ t : NNReal, ((t : ENNReal) : EReal) = ((t : ℝ) : EReal) := fun t => rfl
  have e2 : ∀ t : NNReal, ((ENNReal.ofReal α * (t : ENNReal) : ENNReal) : EReal) =
      ((α * (t : ℝ) : ℝ) : EReal) := by
    intro t
    rw [show ENNReal.ofReal α * (t : ENNReal) = ENNReal.ofReal (α * t) by
      rw [ENNReal.ofReal_mul hα]; simp]
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  have hx : ((a : ENNReal) : EReal) - ((b : ENNReal) : EReal) = (((a : ℝ) - b : ℝ) : EReal) := by
    rw [e, e, ← EReal.coe_sub]
  have hy : (α : EReal) * (((c : ENNReal) : EReal) - ((d : ENNReal) : EReal)) =
      ((α * ((c : ℝ) - d) : ℝ) : EReal) := by
    rw [e, e, ← EReal.coe_sub, ← EReal.coe_mul]
  rw [hx, hy, EReal.coe_ennreal_add, EReal.coe_ennreal_add, e2, e2, e, e, ← EReal.coe_add,
    ← EReal.coe_add, ← EReal.coe_sub]
  unfold badd
  rw [if_neg (by rw [not_or]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_top _⟩), ← EReal.coe_add]
  congr 1; ring

/-! ### Expectations -/

lemma expect_congr_ae {X : Type*} [MeasurableSpace X] (p : Measure X) {F G : X → EReal}
    (h : F =ᵐ[p] G) : DupacovaWets.Consistency.expect p F = DupacovaWets.Consistency.expect p G := by
  unfold DupacovaWets.Consistency.expect
  have h1 : (fun x => (F x).toENNReal) =ᵐ[p] fun x => (G x).toENNReal :=
    h.mono fun x hx => by simp only [hx]
  have h2 : (fun x => (-F x).toENNReal) =ᵐ[p] fun x => (-G x).toENNReal :=
    h.mono fun x hx => by simp only [hx]
  rw [lintegral_congr_ae h1, lintegral_congr_ae h2]

lemma expect_coe {X : Type*} [MeasurableSpace X] (p : Measure X) (A : X → ENNReal) :
    DupacovaWets.Consistency.expect p (fun x => (A x : EReal)) = ((∫⁻ x, A x ∂p : ENNReal) : EReal) := by
  unfold DupacovaWets.Consistency.expect
  simp only [EReal.toENNReal_coe]
  have : ∀ x, (-(A x : EReal)).toENNReal = 0 := fun x =>
    EReal.toENNReal_of_nonpos (neg_coe_nonpos _)
  simp only [this, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
  split_ifs with h
  · simp [h]
  · rfl

lemma expect_neg_coe {X : Type*} [MeasurableSpace X] (p : Measure X) (B : X → ENNReal) :
    DupacovaWets.Consistency.expect p (fun x => -(B x : EReal)) =
      -((∫⁻ x, B x ∂p : ENNReal) : EReal) := by
  unfold DupacovaWets.Consistency.expect
  have : ∀ x, (-(B x : EReal)).toENNReal = 0 := fun x =>
    EReal.toENNReal_of_nonpos (neg_coe_nonpos _)
  simp only [this, lintegral_zero, neg_neg, EReal.toENNReal_coe, ENNReal.zero_ne_top, if_false,
    EReal.coe_ennreal_zero, zero_sub]

lemma bsub_lintegral_eq_expect_D {X : Type*} [MeasurableSpace X] (p : Measure X)
    [IsProbabilityMeasure p] (A B : X → ENNReal) (hA : AEMeasurable A p) (hB : AEMeasurable B p)
    (c : ENNReal) (hc : c ≠ ⊤) (hD : ∀ᵐ x ∂p, A x ≤ c ∧ B x ≤ c) :
    ((∫⁻ x, A x ∂p : ENNReal) : EReal) - ((∫⁻ x, B x ∂p : ENNReal) : EReal) =
      DupacovaWets.Consistency.expect p (fun x => (A x : EReal) - (B x : EReal)) := by
  have hAc : ∫⁻ x, A x ∂p ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, c ∂p) (by simpa using hc)
      (lintegral_mono_ae (hD.mono fun x hx => hx.1))
  have hBc : ∫⁻ x, B x ∂p ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, c ∂p) (by simpa using hc)
      (lintegral_mono_ae (hD.mono fun x hx => hx.2))
  unfold DupacovaWets.Consistency.expect
  have hpos : ∀ᵐ x ∂p, ((A x : EReal) - (B x : EReal)).toENNReal = A x - B x := by
    filter_upwards [hD] with x hx
    exact toENNReal_coe_sub _ _ (ne_top_of_le_ne_top hc hx.1) (ne_top_of_le_ne_top hc hx.2)
  have hneg : ∀ᵐ x ∂p, (-((A x : EReal) - (B x : EReal))).toENNReal = B x - A x := by
    filter_upwards [hD] with x hx
    have h1 : A x ≠ ⊤ := ne_top_of_le_ne_top hc hx.1
    have h2 : B x ≠ ⊤ := ne_top_of_le_ne_top hc hx.2
    rw [← toENNReal_coe_sub _ _ h2 h1]
    congr 1
    lift A x to NNReal using h1 with a
    lift B x to NNReal using h2 with b
    have e : ∀ t : NNReal, ((t : ENNReal) : EReal) = ((t : ℝ) : EReal) := fun t => rfl
    rw [e, e, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg]
    congr 1; ring
  rw [lintegral_congr_ae hpos, lintegral_congr_ae hneg]
  have hle1 : ∫⁻ x, A x - B x ∂p ≤ ∫⁻ x, A x ∂p := lintegral_mono fun x => tsub_le_self
  have hle2 : ∫⁻ x, B x - A x ∂p ≤ ∫⁻ x, B x ∂p := lintegral_mono fun x => tsub_le_self
  rw [if_neg (ne_top_of_le_ne_top hAc hle1)]
  symm
  apply ereal_sub_eq_of_add_eq (ne_top_of_le_ne_top hAc hle1) hAc
    (ne_top_of_le_ne_top hBc hle2) hBc
  rw [← lintegral_add_right' _ hB, ← lintegral_add_right' _ hA]
  refine lintegral_congr fun x => ?_
  rw [tsub_add_eq_max, tsub_add_eq_max, max_comm]

lemma expect_mono_ae {X : Type*} [MeasurableSpace X] (p : Measure X) {F G : X → EReal}
    (h : ∀ᵐ x ∂p, F x ≤ G x) :
    DupacovaWets.Consistency.expect p F ≤ DupacovaWets.Consistency.expect p G := by
  unfold DupacovaWets.Consistency.expect
  have h1 : ∫⁻ x, (F x).toENNReal ∂p ≤ ∫⁻ x, (G x).toENNReal ∂p :=
    lintegral_mono_ae (h.mono fun x hx => EReal.toENNReal_le_toENNReal hx)
  have h2 : ∫⁻ x, (-G x).toENNReal ∂p ≤ ∫⁻ x, (-F x).toENNReal ∂p :=
    lintegral_mono_ae (h.mono fun x hx => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hx))
  by_cases hG : ∫⁻ x, (G x).toENNReal ∂p = ⊤
  · rw [if_pos hG]; exact le_top
  · rw [if_neg hG, if_neg (ne_top_of_le_ne_top hG h1)]
    exact EReal.sub_le_sub (by exact_mod_cast h1) (by exact_mod_cast h2)

lemma expect_const {X : Type*} [MeasurableSpace X] (p : Measure X) [IsProbabilityMeasure p]
    (τ : EReal) : DupacovaWets.Consistency.expect p (fun _ => τ) = τ := by
  unfold DupacovaWets.Consistency.expect
  simp only [lintegral_const, measure_univ, mul_one]
  split_ifs with h
  · rw [EReal.toENNReal_eq_top_iff] at h; exact h.symm
  · exact ereal_pos_sub_neg τ h

lemma expect_dirac {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (x : S) (J : S → EReal) :
    DupacovaWets.Consistency.expect (Measure.dirac x) J = J x := by
  unfold DupacovaWets.Consistency.expect
  rw [lintegral_dirac, lintegral_dirac]
  split_ifs with h
  · rw [EReal.toENNReal_eq_top_iff] at h; exact h.symm
  · exact ereal_pos_sub_neg _ h

/-! ### Measurability -/

universe u v

lemma secondCountable_of_isBorel {X : Type u} [TopologicalSpace X]
    [BertsekasShreve.AnalyticSelection.IsBorelSpace X] : SecondCountableTopology X := by
  obtain ⟨Z, _, _, _, B, _, ⟨e⟩⟩ :=
    BertsekasShreve.AnalyticSelection.IsBorelSpace.exists_homeomorph_borel (X := X)
  exact e.isEmbedding.secondCountableTopology

lemma t2_of_isBorel {X : Type u} [TopologicalSpace X]
    [BertsekasShreve.AnalyticSelection.IsBorelSpace X] : T2Space X := by
  obtain ⟨Z, _, _, _, B, _, ⟨e⟩⟩ :=
    BertsekasShreve.AnalyticSelection.IsBorelSpace.exists_homeomorph_borel (X := X)
  exact e.isEmbedding.t2Space

lemma isBorel_prod {X : Type u} {Y : Type v} [TopologicalSpace X]
    [BertsekasShreve.AnalyticSelection.IsBorelSpace X]
    [TopologicalSpace Y] [BertsekasShreve.AnalyticSelection.IsBorelSpace Y] :
    BertsekasShreve.AnalyticSelection.IsBorelSpace (X × Y) := by
  obtain ⟨Z, i1, i2, i3, B, hB, ⟨e⟩⟩ :=
    BertsekasShreve.AnalyticSelection.IsBorelSpace.exists_homeomorph_borel (X := X)
  obtain ⟨Z', j1, j2, j3, B', hB', ⟨e'⟩⟩ :=
    BertsekasShreve.AnalyticSelection.IsBorelSpace.exists_homeomorph_borel (X := Y)
  letI := i1; letI := j1
  refine ⟨⟨Z × Z', inferInstance, inferInstance, inferInstance, B ×ˢ B', ?_, ⟨?_⟩⟩⟩
  · letI : MeasurableSpace Z := borel Z
    haveI : BorelSpace Z := ⟨rfl⟩
    letI : MeasurableSpace Z' := borel Z'
    haveI : BorelSpace Z' := ⟨rfl⟩
    have h := hB.prod hB'
    rwa [(Prod.borelSpace (α := Z) (β := Z')).measurable_eq] at h
  · exact (e.prodCongr e').trans (Homeomorph.Set.prod B B').symm

lemma nullMeasurableSet_of_um {X : Type*} [MeasurableSpace X] {E : Set X}
    (hE : BertsekasShreve.AnalyticSelection.IsUniversallyMeasurable E) (q : Measure X)
    [IsFiniteMeasure q] : NullMeasurableSet E q := by
  by_cases h0 : q Set.univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h0]; exact NullMeasurableSet.of_null (by simp)
  · have hfin : q Set.univ ≠ ⊤ := measure_ne_top _ _
    set P := (q Set.univ)⁻¹ • q with hP
    haveI : IsProbabilityMeasure P := by
      constructor; simp [P, ENNReal.inv_mul_cancel h0 hfin]
    have hE' := hE P inferInstance
    refine hE'.mono_ac ?_
    have : q = (q Set.univ) • P := by
      simp [P, smul_smul, ENNReal.mul_inv_cancel h0 hfin]
    rw [this]
    exact Measure.AbsolutelyContinuous.smul_left (Measure.AbsolutelyContinuous.refl _) _

lemma analytic_nullMeasurable {X : Type u} [TopologicalSpace X]
    [BertsekasShreve.AnalyticSelection.IsBorelSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hA : AnalyticSet A) (q : Measure X) [IsFiniteMeasure q] :
    NullMeasurableSet A q :=
  nullMeasurableSet_of_um (BertsekasShreve.AnalyticSelection.analytic_universallyMeasurable A hA) q

/-- lower semianalytic functions are a.e.-measurable -/
lemma lsaFun_aemeasurable {X : Type u} [TopologicalSpace X]
    [BertsekasShreve.AnalyticSelection.IsBorelSpace X] [MeasurableSpace X] [BorelSpace X]
    {J : X → EReal} (hJ : IsLowerSemianalyticFun J) (p : Measure X) [IsFiniteMeasure p] :
    AEMeasurable J p := by
  have hr : ∀ r : ℝ, NullMeasurableSet {x | J x < (r : EReal)} p := by
    intro r
    have : {x | J x < (r : EReal)} = Subtype.val '' {x : (Set.univ : Set X) | J x < (r : EReal)} := by
      ext x; simp
    rw [this]
    exact analytic_nullMeasurable (hJ.2 r) p
  refine NullMeasurable.aemeasurable ?_
  refine measurable_of_Iio (δ := NullMeasurableSpace X p) fun c => ?_
  change NullMeasurableSet (J ⁻¹' Set.Iio c) p
  induction c using EReal.rec with
  | bot => simp
  | coe r => exact hr r
  | top =>
    have : J ⁻¹' Set.Iio ⊤ = ⋃ n : ℕ, {x | J x < ((n : ℝ) : EReal)} := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · intro hx
        induction h : J x using EReal.rec with
        | bot => exact ⟨0, EReal.bot_lt_coe _⟩
        | top => rw [h] at hx; exact absurd hx (lt_irrefl _)
        | coe r =>
          obtain ⟨n, hn⟩ := exists_nat_gt r
          exact ⟨n, by exact_mod_cast hn⟩
      · rintro ⟨n, hn⟩; exact hn.trans (EReal.coe_lt_top _)
    rw [this]
    exact NullMeasurableSet.iUnion fun n => hr n

variable {S C W : Type*}
    [TopologicalSpace S] [BertsekasShreve.AnalyticSelection.IsBorelSpace S] [MeasurableSpace S]
    [BorelSpace S]
    [TopologicalSpace C] [BertsekasShreve.AnalyticSelection.IsBorelSpace C] [MeasurableSpace C]
    [BorelSpace C] [MeasurableSpace W]

lemma measurable_t (M : Model S C W) : Measurable M.t := by
  haveI := M.p_markov
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hf : Measurable (fun zw : (S × C) × W => M.f (zw.1.1, zw.1.2, zw.2)) :=
    M.f_measurable.comp (by fun_prop)
  have key : (fun z => M.t z s) =
      fun z => M.p z (Prod.mk z ⁻¹' ((fun zw : (S × C) × W => M.f (zw.1.1, zw.1.2, zw.2)) ⁻¹' s)) := by
    funext z
    simp only [Model.t]
    have hz : Measurable (fun w => M.f (z.1, z.2, w)) := M.f_measurable.comp (by fun_prop)
    rw [Measure.map_apply hz hs]
    rfl
  rw [key]
  exact Kernel.measurable_kernel_prodMk_left (hf hs)

instance t_isProb (M : Model S C W) (z : S × C) : IsProbabilityMeasure (M.t z) := by
  haveI := M.p_markov
  have hf : Measurable (fun w => M.f (z.1, z.2, w)) := M.f_measurable.comp (by fun_prop)
  simp only [Model.t]
  exact Measure.isProbabilityMeasure_map hf.aemeasurable

lemma Γ_nullMeasurable (M : Model S C W) (q : Measure (S × C)) [IsFiniteMeasure q] :
    NullMeasurableSet M.Γ q := by
  haveI := secondCountable_of_isBorel (X := S)
  haveI := secondCountable_of_isBorel (X := C)
  haveI : BertsekasShreve.AnalyticSelection.IsBorelSpace (S × C) := isBorel_prod
  exact analytic_nullMeasurable M.graph_analytic q

lemma Γ_lt_nullMeasurable (M : Model S C W) (q : Measure (S × C)) [IsFiniteMeasure q] (c : EReal) :
    NullMeasurableSet {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < c} q := by
  haveI := secondCountable_of_isBorel (X := S)
  haveI := secondCountable_of_isBorel (X := C)
  haveI : BertsekasShreve.AnalyticSelection.IsBorelSpace (S × C) := isBorel_prod
  have hr : ∀ r : ℝ, NullMeasurableSet {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < (r : EReal)} q := by
    intro r
    have : {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < (r : EReal)} =
        Subtype.val '' {z : {z : S × C | z.2 ∈ M.U z.1} | M.g z.1.1 z.1.2 < (r : EReal)} := by
      ext z; constructor
      · rintro ⟨hz, hlt⟩; exact ⟨⟨z, hz⟩, hlt, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩
    rw [this]; exact analytic_nullMeasurable (M.g_lowerSemianalytic.2 r) q
  induction c using EReal.rec with
  | bot => simp
  | coe r => exact hr r
  | top =>
    have : {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < ⊤} =
        ⋃ n : ℕ, {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < ((n : ℝ) : EReal)} := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hz, hlt⟩
        induction h : M.g z.1 z.2 using EReal.rec with
        | bot => exact ⟨0, hz, EReal.bot_lt_coe _⟩
        | top => rw [h] at hlt; exact absurd hlt (lt_irrefl _)
        | coe r =>
          obtain ⟨n, hn⟩ := exists_nat_gt r
          exact ⟨n, hz, by exact_mod_cast hn⟩
      · rintro ⟨n, hz, hlt⟩; exact ⟨hz, hlt.trans (EReal.coe_lt_top _)⟩
    rw [this]
    exact NullMeasurableSet.iUnion fun n => hr n

open Classical in
/-- `g` set to `0` off `Γ` -/
noncomputable def ghat (M : Model S C W) (z : S × C) : EReal := if z ∈ M.Γ then M.g z.1 z.2 else 0

lemma ghat_nullMeasurable (M : Model S C W) (q : Measure (S × C)) [IsFiniteMeasure q] :
    NullMeasurable (ghat M) q := by
  refine measurable_of_Iio (δ := NullMeasurableSpace (S × C) q) fun c => ?_
  change NullMeasurableSet (ghat M ⁻¹' Set.Iio c) q
  have : ghat M ⁻¹' Set.Iio c = {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < c} ∪
      (M.Γᶜ ∩ {_z | (0 : EReal) < c}) := by
    ext z; by_cases hz : z ∈ M.Γ <;> simp [ghat, hz]
  rw [this]
  refine (Γ_lt_nullMeasurable M q c).union ((Γ_nullMeasurable M q).compl.inter ?_)
  by_cases h : (0 : EReal) < c
  · simp [h]
  · simp [h]

lemma ae_Γ_of (M : Model S C W) {q : Measure (S × C)} (hq : q M.Γᶜ = 0) : ∀ᵐ z ∂q, z ∈ M.Γ := by
  rw [ae_iff]; exact hq

lemma ghat_ae_eq (M : Model S C W) (q : Measure (S × C)) (hq : q M.Γᶜ = 0) :
    ghat M =ᵐ[q] fun z => M.g z.1 z.2 := by
  filter_upwards [ae_Γ_of M hq] with z hz
  simp [ghat, hz]

lemma aemeasurable_gpos (M : Model S C W) (q : Measure (S × C)) [IsFiniteMeasure q]
    (hq : q M.Γᶜ = 0) : AEMeasurable (fun z => (M.g z.1 z.2).toENNReal) q := by
  have h1 : AEMeasurable (fun z => (ghat M z).toENNReal) q :=
    EReal.continuous_toENNReal.measurable.comp_aemeasurable (ghat_nullMeasurable M q).aemeasurable
  refine h1.congr ?_
  filter_upwards [ghat_ae_eq M q hq] with z hz
  rw [hz]

lemma aemeasurable_gneg (M : Model S C W) (q : Measure (S × C)) [IsFiniteMeasure q]
    (hq : q M.Γᶜ = 0) : AEMeasurable (fun z => (-(M.g z.1 z.2)).toENNReal) q := by
  have h1 : AEMeasurable (fun z => (-(ghat M z)).toENNReal) q :=
    EReal.continuous_toENNReal.measurable.comp_aemeasurable
      (measurable_neg.comp_aemeasurable (ghat_nullMeasurable M q).aemeasurable)
  refine h1.congr ?_
  filter_upwards [ghat_ae_eq M q hq] with z hz
  simp only [hz]

lemma measure_Γ_compl (M : Model S C W) (q : Measure (S × C)) [IsProbabilityMeasure q]
    (h : q M.Γ = 1) : q M.Γᶜ = 0 := by
  rw [measure_compl₀ (Γ_nullMeasurable M q) (measure_ne_top _ _), h, measure_univ, tsub_self]

/-- `∫ h d(p.bind K) = ∫∫ h dK x dp` for `h` a.e.-measurable for the mixture. -/
lemma lintegral_bind_ae {X β : Type*} [MeasurableSpace X] [MeasurableSpace β] (p : Measure X)
    (K : X → Measure β) (hK : Measurable K) (h : β → ENNReal) (hh : AEMeasurable h (p.bind K)) :
    ∫⁻ z, h z ∂(p.bind K) = ∫⁻ x, ∫⁻ z, h z ∂(K x) ∂p ∧
      AEMeasurable (fun x => ∫⁻ z, h z ∂(K x)) p := by
  obtain ⟨h', hh'm, hhh'⟩ := hh
  obtain ⟨N, hNsub, hNm, hN0⟩ : ∃ N, {z | h z ≠ h' z} ⊆ N ∧ MeasurableSet N ∧ p.bind K N = 0 :=
    ⟨toMeasurable _ _, subset_toMeasurable _ _, measurableSet_toMeasurable _ _,
      by rw [measure_toMeasurable]; exact ae_iff.1 hhh'⟩
  have hae : ∀ᵐ x ∂p, K x N = 0 := by
    rw [Measure.bind_apply hNm hK.aemeasurable] at hN0
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe hNm).comp hK)).1 hN0
  have hin : ∀ᵐ x ∂p, ∫⁻ z, h z ∂(K x) = ∫⁻ z, h' z ∂(K x) := by
    filter_upwards [hae] with x hx
    refine lintegral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null hNsub hx
  refine ⟨?_, ⟨_, (Measure.measurable_lintegral hh'm).comp hK, hin⟩⟩
  rw [lintegral_congr_ae hhh', Measure.lintegral_bind hK.aemeasurable hh'm.aemeasurable]
  exact (lintegral_congr_ae hin).symm

lemma expect_of_neg_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : X → EReal)
    (h : ∫⁻ x, (-(F x)).toENNReal ∂μ = 0) :
    DupacovaWets.Consistency.expect μ F = ((∫⁻ x, (F x).toENNReal ∂μ : ENNReal) : EReal) := by
  unfold DupacovaWets.Consistency.expect
  rw [h]
  split_ifs with h'
  · rw [h']; rfl
  · simp

lemma expect_of_pos_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : X → EReal)
    (h : ∫⁻ x, (F x).toENNReal ∂μ = 0) :
    DupacovaWets.Consistency.expect μ F = -((∫⁻ x, (-(F x)).toENNReal ∂μ : ENNReal) : EReal) := by
  unfold DupacovaWets.Consistency.expect
  rw [h, if_neg ENNReal.zero_ne_top]; simp

/-- **One-step mixing identity.** -/
lemma onestep (M : Model S C W) (J : S → EReal)
    (hcase : (M.CaseP ∧ ∀ x, 0 ≤ J x) ∨ (M.CaseN ∧ ∀ x, J x ≤ 0) ∨
      (M.CaseD ∧ ∃ c : ℝ, ∀ x, -(c : EReal) ≤ J x ∧ J x ≤ (c : EReal)))
    (q : Measure (S × C)) [IsProbabilityMeasure q] (hq : q M.Γᶜ = 0)
    (hJ : AEMeasurable J (q.bind M.t)) :
    badd (M.gbar q) ((M.α : EReal) * DupacovaWets.Consistency.expect (M.fbar q) J) =
      DupacovaWets.Consistency.expect q (fun z => M.H z.1 z.2 J) := by
  have hα := M.α_pos.le
  set A : S × C → ENNReal := fun z => (M.g z.1 z.2).toENNReal
  set B : S × C → ENNReal := fun z => (-(M.g z.1 z.2)).toENNReal
  set Ip : S × C → ENNReal := fun z => ∫⁻ y, (J y).toENNReal ∂(M.t z)
  set In : S × C → ENNReal := fun z => ∫⁻ y, (-(J y)).toENNReal ∂(M.t z)
  have hA : AEMeasurable A q := aemeasurable_gpos M q hq
  have hB : AEMeasurable B q := aemeasurable_gneg M q hq
  obtain ⟨hIp, hIpm⟩ := lintegral_bind_ae q M.t (measurable_t M) (fun y => (J y).toENNReal)
    (EReal.continuous_toENNReal.measurable.comp_aemeasurable hJ)
  obtain ⟨hIn, hInm⟩ := lintegral_bind_ae q M.t (measurable_t M) (fun y => (-(J y)).toENNReal)
    (EReal.continuous_toENNReal.measurable.comp_aemeasurable
      (measurable_neg.comp_aemeasurable hJ))
  have hΓ := ae_Γ_of M hq
  have hgbar : M.gbar q = DupacovaWets.Consistency.expect q (fun z => M.g z.1 z.2) := rfl
  have hfbar : M.fbar q = q.bind M.t := rfl
  have hH : ∀ z, M.H z.1 z.2 J =
      badd (M.g z.1 z.2) ((M.α : EReal) * DupacovaWets.Consistency.expect (M.t z) J) := fun z => rfl
  rcases hcase with ⟨hP, hJ0⟩ | ⟨hN, hJ0⟩ | ⟨⟨hα1, b, hb⟩, c, hc⟩
  · -- (P)
    have hB0 : ∫⁻ z, B z ∂q = 0 := by
      rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
      filter_upwards [hΓ] with z hz
      exact EReal.toENNReal_of_nonpos (by simpa using hP z.1 z.2 hz)
    have hIn0 : ∀ z, In z = 0 := fun z => by
      simp only [In]
      rw [lintegral_congr (g := fun _ => 0) fun y => EReal.toENNReal_of_nonpos
        (by simpa using hJ0 y), lintegral_zero]
    rw [hgbar, expect_of_neg_zero _ _ hB0, hfbar,
      expect_of_neg_zero _ _ (by rw [hIn]; exact (lintegral_congr fun z => hIn0 z).trans lintegral_zero), hIp, mul_coe hα, badd_coe,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hA,
      ← expect_coe]
    refine expect_congr_ae q ?_
    filter_upwards [hΓ] with z hz
    rw [hH, expect_of_neg_zero _ _ (hIn0 z), ← EReal.coe_toENNReal (hP z.1 z.2 hz), mul_coe hα,
      badd_coe]
  · -- (N)
    have hA0 : ∫⁻ z, A z ∂q = 0 := by
      rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
      filter_upwards [hΓ] with z hz
      exact EReal.toENNReal_of_nonpos (hN z.1 z.2 hz)
    have hIp0 : ∀ z, Ip z = 0 := fun z => by
      simp only [Ip]
      rw [lintegral_congr (g := fun _ => 0) fun y => EReal.toENNReal_of_nonpos (hJ0 y),
        lintegral_zero]
    rw [hgbar, expect_of_pos_zero _ _ hA0, hfbar,
      expect_of_pos_zero _ _ (by rw [hIp]; exact (lintegral_congr fun z => hIp0 z).trans lintegral_zero), hIn, mul_neg, mul_coe hα, badd_neg_coe,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hB,
      ← expect_neg_coe]
    refine expect_congr_ae q ?_
    filter_upwards [hΓ] with z hz
    have hgz : M.g z.1 z.2 = -((B z : ENNReal) : EReal) := by
      simp only [B]
      rw [EReal.coe_toENNReal (by rw [EReal.neg_nonneg]; exact hN z.1 z.2 hz), neg_neg]
    rw [hH, expect_of_pos_zero _ _ (hIp0 z), hgz, mul_neg, mul_coe hα, badd_neg_coe]
  · -- (D)
    have hbA : ∀ᵐ z ∂q, A z ≤ ENNReal.ofReal b ∧ B z ≤ ENNReal.ofReal b := by
      filter_upwards [hΓ] with z hz
      refine ⟨?_, ?_⟩
      · rw [← EReal.real_coe_toENNReal]
        exact EReal.toENNReal_le_toENNReal (hb z.1 z.2 hz).2
      · rw [← EReal.real_coe_toENNReal]
        refine EReal.toENNReal_le_toENNReal ?_
        have := (hb z.1 z.2 hz).1
        rw [EReal.neg_le] at this; exact this
    have hJc : ∀ y, (J y).toENNReal ≤ ENNReal.ofReal c ∧ (-(J y)).toENNReal ≤ ENNReal.ofReal c := by
      intro y
      refine ⟨?_, ?_⟩
      · rw [← EReal.real_coe_toENNReal]; exact EReal.toENNReal_le_toENNReal (hc y).2
      · rw [← EReal.real_coe_toENNReal]
        refine EReal.toENNReal_le_toENNReal ?_
        have := (hc y).1
        rw [EReal.neg_le] at this; exact this
    have hIc : ∀ z, Ip z ≤ ENNReal.ofReal c ∧ In z ≤ ENNReal.ofReal c := by
      intro z
      constructor
      · calc Ip z ≤ ∫⁻ _, ENNReal.ofReal c ∂(M.t z) := lintegral_mono fun y => (hJc y).1
          _ = ENNReal.ofReal c := by simp
      · calc In z ≤ ∫⁻ _, ENNReal.ofReal c ∂(M.t z) := lintegral_mono fun y => (hJc y).2
          _ = ENNReal.ofReal c := by simp
    have hfin : ∀ {a : ENNReal}, a ≤ ENNReal.ofReal c → a ≠ ⊤ := fun h =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    have hIntA : ∫⁻ z, A z ∂q ≤ ENNReal.ofReal b := by
      calc ∫⁻ z, A z ∂q ≤ ∫⁻ _, ENNReal.ofReal b ∂q := lintegral_mono_ae (hbA.mono fun z h => h.1)
        _ = _ := by simp
    have hIntB : ∫⁻ z, B z ∂q ≤ ENNReal.ofReal b := by
      calc ∫⁻ z, B z ∂q ≤ ∫⁻ _, ENNReal.ofReal b ∂q := lintegral_mono_ae (hbA.mono fun z h => h.2)
        _ = _ := by simp
    have hIntIp : ∫⁻ z, Ip z ∂q ≤ ENNReal.ofReal c := by
      calc ∫⁻ z, Ip z ∂q ≤ ∫⁻ _, ENNReal.ofReal c ∂q := lintegral_mono fun z => (hIc z).1
        _ = _ := by simp
    have hIntIn : ∫⁻ z, In z ∂q ≤ ENNReal.ofReal c := by
      calc ∫⁻ z, In z ∂q ≤ ∫⁻ _, ENNReal.ofReal c ∂q := lintegral_mono fun z => (hIc z).2
        _ = _ := by simp
    have hbfin : ∀ {a : ENNReal}, a ≤ ENNReal.ofReal b → a ≠ ⊤ := fun h =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    have e1 : M.gbar q = ((∫⁻ z, A z ∂q : ENNReal) : EReal) - ((∫⁻ z, B z ∂q : ENNReal) : EReal) := by
      rw [hgbar]; unfold DupacovaWets.Consistency.expect; rw [if_neg (hbfin hIntA)]
    have e2 : DupacovaWets.Consistency.expect (M.fbar q) J =
        ((∫⁻ z, Ip z ∂q : ENNReal) : EReal) - ((∫⁻ z, In z ∂q : ENNReal) : EReal) := by
      rw [hfbar]; unfold DupacovaWets.Consistency.expect
      rw [hIp, hIn, if_neg (hfin hIntIp)]
    rw [e1, e2, badd_sub_sub hα (hbfin hIntA) (hbfin hIntB) (hfin hIntIp) (hfin hIntIn),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hA,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hB]
    set c' := ENNReal.ofReal b + ENNReal.ofReal M.α * ENNReal.ofReal c
    have hc' : c' ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
    rw [bsub_lintegral_eq_expect_D q (fun z => A z + ENNReal.ofReal M.α * Ip z)
      (fun z => B z + ENNReal.ofReal M.α * In z)
      (show AEMeasurable (fun z => A z + ENNReal.ofReal M.α * Ip z) q from hA.add (hIpm.const_mul _))
      (show AEMeasurable (fun z => B z + ENNReal.ofReal M.α * In z) q from hB.add (hInm.const_mul _))
      c' hc' ?_]
    · refine expect_congr_ae q ?_
      filter_upwards [hΓ, hbA] with z hz hzb
      have hgz : M.g z.1 z.2 = ((A z : ENNReal) : EReal) - ((B z : ENNReal) : EReal) :=
        (ereal_pos_sub_neg _ (hbfin hzb.1)).symm
      have htz : DupacovaWets.Consistency.expect (M.t z) J =
          ((Ip z : ENNReal) : EReal) - ((In z : ENNReal) : EReal) := by
        unfold DupacovaWets.Consistency.expect; rw [if_neg (hfin (hIc z).1)]
      rw [hH, hgz, htz, badd_sub_sub hα (hbfin hzb.1) (hbfin hzb.2) (hfin (hIc z).1)
        (hfin (hIc z).2)]
    · filter_upwards [hbA] with z hzb
      exact ⟨add_le_add hzb.1 (mul_le_mul_right (hIc z).1 _),
        add_le_add hzb.2 (mul_le_mul_right (hIc z).2 _)⟩

lemma fbar_isProb (M : Model S C W) (q : Measure (S × C)) [IsProbabilityMeasure q] :
    IsProbabilityMeasure (M.fbar q) := by
  constructor
  simp only [Model.fbar]
  rw [Measure.bind_apply MeasurableSet.univ (measurable_t M).aemeasurable]
  simp

/-- `T̄(J̄)(p_x) = T(J)(x)` for `J̄(p) = ∫ J dp`. -/
lemma Tbar_dirac [MeasurableSingletonClass S] [MeasurableSingletonClass (S × C)]
    (M : Model S C W) (J : S → EReal)
    (hcase : (M.CaseP ∧ ∀ x, 0 ≤ J x) ∨ (M.CaseN ∧ ∀ x, J x ≤ 0) ∨
      (M.CaseD ∧ ∃ c : ℝ, ∀ x, -(c : EReal) ≤ J x ∧ J x ≤ (c : EReal)))
    (hJm : ∀ μ : Measure S, IsProbabilityMeasure μ → AEMeasurable J μ) (x : S) :
    M.Tbar (fun p' => DupacovaWets.Consistency.expect p' J) (Measure.dirac x) = M.T J x := by
  unfold Model.Tbar Model.T
  apply le_antisymm
  · refine le_iInf₂ fun u hu => ?_
    have hmem : Measure.dirac (x, u) ∈ M.Ubar (Measure.dirac x) := by
      refine ⟨inferInstance, Measure.dirac_apply_of_mem (show (x, u) ∈ M.Γ from hu), ?_⟩
      rw [Measure.map_dirac' measurable_fst]
    refine (iInf₂_le _ hmem).trans (le_of_eq ?_)
    have h1 : M.gbar (Measure.dirac (x, u)) = M.g x u := by
      simp only [Model.gbar]; rw [expect_dirac]
    have h2 : M.fbar (Measure.dirac (x, u)) = M.t (x, u) := by
      simp only [Model.fbar]; rw [Measure.dirac_bind (measurable_t M)]
    rw [h1, h2]; rfl
  · refine le_iInf₂ fun q hq => ?_
    haveI : IsProbabilityMeasure q := hq.1
    have hqΓ : q M.Γᶜ = 0 := measure_Γ_compl M q hq.2.1
    haveI := fbar_isProb M q
    rw [onestep M J hcase q hqΓ (hJm _ (fbar_isProb M q))]
    calc M.T J x = DupacovaWets.Consistency.expect q (fun _ => M.T J x) := (expect_const q _).symm
      _ ≤ _ := by
        refine expect_mono_ae q ?_
        have hx : ∀ᵐ z ∂q, z.1 = x := by
          rw [ae_iff]
          have : q {z | ¬ z.1 = x} = (q.map Prod.fst) {x}ᶜ := by
            rw [Measure.map_apply measurable_fst (measurableSet_singleton x).compl]; rfl
          rw [this, hq.2.2]; simp
        filter_upwards [hx, ae_Γ_of M hqΓ] with z hz1 hzΓ
        obtain ⟨z1, z2⟩ := z
        simp only at hz1; subst hz1
        exact iInf₂_le z2 hzΓ

end BSOptEqMain

open BSOptEqMain in
theorem solution {S C W : Type*}
    [TopologicalSpace S] [BertsekasShreve.AnalyticSelection.IsBorelSpace S] [MeasurableSpace S] [BorelSpace S] [Nonempty S]
    [TopologicalSpace C] [BertsekasShreve.AnalyticSelection.IsBorelSpace C] [MeasurableSpace C] [BorelSpace C] [Nonempty C]
    [TopologicalSpace W] [BertsekasShreve.AnalyticSelection.IsBorelSpace W] [MeasurableSpace W] [BorelSpace W] [Nonempty W]
    (M : BertsekasShreve.BorelInfinite.Model S C W)
    (hcase : M.CaseP ∨ M.CaseN ∨ M.CaseD) :
    M.Jstar = M.T M.Jstar := by
  haveI : T2Space S := t2_of_isBorel
  haveI : T2Space C := t2_of_isBorel
  haveI := secondCountable_of_isBorel (X := S)
  haveI := secondCountable_of_isBorel (X := C)
  funext x
  have hsign := BertsekasShreve.BorelInfinite.Jstar_sign M
  have hJ : (M.CaseP ∧ ∀ x, 0 ≤ M.Jstar x) ∨ (M.CaseN ∧ ∀ x, M.Jstar x ≤ 0) ∨
      (M.CaseD ∧ ∃ c : ℝ, ∀ x, -(c : EReal) ≤ M.Jstar x ∧ M.Jstar x ≤ (c : EReal)) := by
    rcases hcase with h | h | h
    · exact Or.inl ⟨h, hsign.1 h⟩
    · exact Or.inr (Or.inl ⟨h, hsign.2.1 h⟩)
    · exact Or.inr (Or.inr ⟨h, hsign.2.2 h⟩)
  have hlsa := BertsekasShreve.BorelInfinite.Jstar_lowerSemianalytic M hcase
  have hJm : ∀ μ : MeasureTheory.Measure S, MeasureTheory.IsProbabilityMeasure μ →
      AEMeasurable M.Jstar μ := fun μ _ => lsaFun_aemeasurable hlsa μ
  have h95 : ∀ (p : MeasureTheory.Measure S), MeasureTheory.IsProbabilityMeasure p →
      M.Jbarstar p = DupacovaWets.Consistency.expect p M.Jstar :=
    fun p hp => BertsekasShreve.BorelInfinite.Jbarstar_eq_expect_Jstar M hcase p
  have hT : M.Tbar M.Jbarstar (MeasureTheory.Measure.dirac x) =
      M.Tbar (fun p' => DupacovaWets.Consistency.expect p' M.Jstar)
        (MeasureTheory.Measure.dirac x) := by
    unfold BertsekasShreve.BorelInfinite.Model.Tbar
    refine iInf_congr fun q => iInf_congr fun hq => ?_
    haveI : MeasureTheory.IsProbabilityMeasure q := hq.1
    haveI := fbar_isProb M q
    rw [h95 (M.fbar q) inferInstance]
  calc M.Jstar x = DupacovaWets.Consistency.expect (MeasureTheory.Measure.dirac x) M.Jstar :=
        (expect_dirac x _).symm
    _ = M.Jbarstar (MeasureTheory.Measure.dirac x) := (h95 _ inferInstance).symm
    _ = M.Tbar M.Jbarstar (MeasureTheory.Measure.dirac x) :=
        BertsekasShreve.BorelInfinite.optimality_equation_DM M hcase _
    _ = M.Tbar (fun p' => DupacovaWets.Consistency.expect p' M.Jstar)
          (MeasureTheory.Measure.dirac x) := hT
    _ = M.T M.Jstar x := Tbar_dirac M M.Jstar hJ hJm x
