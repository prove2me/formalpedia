-- Prove2me | solution 1 for PhyloCSP.proposition_7_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:25:46.815733+00:00
-- url     : https://prove2.me/submissions/c43ad3c6-ddc9-488e-977f-313f3c4b3078

import Mathlib
import Definitions.hex_0e.hex_a0.Def_PhyloCSP_pPred
import Definitions.hex_5f.hex_65.Def_PhyloCSP_TransformationOfF
import Theorems.hex_33.hex_58.Thm_MeasureTheory_isProjectiveLimit_projectiveLimit
import Theorems.hex_c3.hex_4c.Thm_PhyloCSP_theorem_7_4

set_option autoImplicit false

open Filter Topology
open scoped ENNReal

namespace PhyloCSP.P78Aux


/-- Limit along a fixed free ultrafilter on `ℕ` (exists by compactness of `ℝ≥0∞`). -/
noncomputable def ulim (f : ℕ → ℝ≥0∞) : ℝ≥0∞ := ((hyperfilter ℕ).map f).lim

theorem tendsto_ulim (f : ℕ → ℝ≥0∞) : Tendsto f (hyperfilter ℕ) (𝓝 (ulim f)) :=
  Ultrafilter.le_nhds_lim ((hyperfilter ℕ).map f)

theorem hyper_le_atTop : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite

theorem ulim_eq_of_tendsto (f : ℕ → ℝ≥0∞) (l : ℝ≥0∞) (h : Tendsto f (hyperfilter ℕ) (𝓝 l)) :
    ulim f = l := tendsto_nhds_unique (tendsto_ulim f) h

theorem ulim_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    ulim (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, ulim (f i) :=
  ulim_eq_of_tendsto _ _ (tendsto_finsetSum s (fun i _ => tendsto_ulim (f i)))

theorem ulim_congr {f g : ℕ → ℝ≥0∞} (h : ∀ᶠ n in atTop, f n = g n) : ulim f = ulim g :=
  ulim_eq_of_tendsto _ _ ((tendsto_ulim g).congr' (hyper_le_atTop (h.mono fun _ h => h.symm)))

theorem ulim_ite (c : Prop) [Decidable c] (f : ℕ → ℝ≥0∞) :
    ulim (fun n => if c then f n else 0) = if c then ulim f else 0 := by
  split_ifs
  · rfl
  · exact ulim_eq_of_tendsto _ _ tendsto_const_nhds

theorem ulim_mul_left (a : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (ha : a ≠ ⊤) :
    ulim (fun n => a * f n) = a * ulim f :=
  ulim_eq_of_tendsto _ _ (ENNReal.Tendsto.const_mul (tendsto_ulim f) (Or.inr ha))

theorem le_ulim (c : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (h : ∀ᶠ n in atTop, c ≤ f n) : c ≤ ulim f :=
  ge_of_tendsto (tendsto_ulim f) (hyper_le_atTop h)

/-- If `a n ≤ b n + n⁻¹` eventually, then `ulim a ≤ ulim b`. -/
theorem ulim_le_of_close (a b : ℕ → ℝ≥0∞) (h : ∀ᶠ n in atTop, a n ≤ b n + (n : ℝ≥0∞)⁻¹) :
    ulim a ≤ ulim b := by
  have h1 : Tendsto (fun n => b n + (n : ℝ≥0∞)⁻¹) (hyperfilter ℕ) (𝓝 (ulim b + 0)) :=
    (tendsto_ulim b).add (ENNReal.tendsto_inv_nat_nhds_zero.mono_left hyper_le_atTop)
  rw [add_zero] at h1
  exact le_of_tendsto_of_tendsto (tendsto_ulim a) h1 (hyper_le_atTop h)

theorem ulim_eq_of_close (a b : ℕ → ℝ≥0∞)
    (h1 : ∀ᶠ n in atTop, a n ≤ b n + (n : ℝ≥0∞)⁻¹)
    (h2 : ∀ᶠ n in atTop, b n ≤ a n + (n : ℝ≥0∞)⁻¹) : ulim a = ulim b :=
  le_antisymm (ulim_le_of_close a b h1) (ulim_le_of_close b a h2)

section
variable {α : Type} [Fintype α]

theorem pmf_sum_eq_one (p : PMF α) : ∑ a, p a = 1 := by
  have h := PMF.tsum_coe p; rwa [tsum_fintype] at h

/-- Pointwise ultrafilter limit of PMFs on a finite type. -/
noncomputable def limPMF (p : ℕ → PMF α) : PMF α :=
  PMF.ofFintype (fun x => ulim (fun n => p n x)) (by
    rw [← ulim_sum]
    simp only [pmf_sum_eq_one]
    exact ulim_eq_of_tendsto _ _ tendsto_const_nhds)

theorem limPMF_apply (p : ℕ → PMF α) (x : α) : limPMF p x = ulim (fun n => p n x) := rfl

theorem limPMF_map {β : Type} [Fintype β] (p : ℕ → PMF α) (f : α → β) :
    (limPMF p).map f = limPMF (fun n => (p n).map f) := by
  classical
  ext y
  rw [limPMF_apply, PMF.map_apply, tsum_fintype]
  simp only [PMF.map_apply, tsum_fintype, limPMF_apply]
  rw [ulim_sum]
  exact Finset.sum_congr rfl (fun x _ => by rw [ulim_ite])

theorem limPMF_toOuterMeasure (p : ℕ → PMF α) (s : Set α) :
    (limPMF p).toOuterMeasure s = ulim (fun n => (p n).toOuterMeasure s) := by
  classical
  simp only [PMF.toOuterMeasure_apply, tsum_fintype, Set.indicator_apply]
  rw [ulim_sum]
  exact Finset.sum_congr rfl (fun x _ => by rw [ulim_ite]; rfl)

end

open MeasureTheory
noncomputable def eZ : Z ≃ ℕ := by
  haveI : Infinite Z := show Infinite (Finset ℚ) from inferInstance
  letI := Denumerable.ofEncodableOfInfinite Z
  exact Denumerable.eqv Z

noncomputable def ιK (K : Finset ℕ) : ↥K ↪ Z := ⟨fun s => eZ.symm s.1, by
  intro a b h; exact Subtype.ext (eZ.symm.injective h)⟩


def PZ : Pattern Z := ⟨fraisseRel, theorem_7_4.1.2.2.1⟩

noncomputable def TK (K : Finset ℕ) : Pattern ↥K := PZ.comap (ιK K)

/-- the `n`-th approximating law, restricted to `K` -/
noncomputable def pK (F : TreeTransformation) (K : Finset ℕ) (n : ℕ) : PMF (Pattern ↥K) :=
  if h : K ⊆ Finset.range n then
    (F.law (Finset.range n) (TK (Finset.range n))).map (Pattern.comap (inclEmb h))
  else PMF.pure (TK K)

noncomputable def νK (F : TreeTransformation) (K : Finset ℕ) : PMF (Pattern ↥K) := limPMF (pK F K)

theorem limPMF_congr {α : Type} [Fintype α] (p q : ℕ → PMF α) (h : ∀ᶠ n in atTop, p n = q n) :
    limPMF p = limPMF q := by
  ext x
  rw [limPMF_apply, limPMF_apply]
  exact ulim_congr (h.mono fun n hn => by rw [hn])

theorem νK_cons (F : TreeTransformation) {A K : Finset ℕ} (h : A ⊆ K) :
    (νK F K).map (Pattern.comap (inclEmb h)) = νK F A := by
  unfold νK
  rw [limPMF_map]
  apply limPMF_congr
  obtain ⟨N, hN⟩ : ∃ N, K ⊆ Finset.range N := ⟨K.sup id + 1, fun k hk => by
    simp only [Finset.mem_range]; have := Finset.le_sup (f := id) hk; simp at this; omega⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hK : K ⊆ Finset.range n := hN.trans (Finset.range_subset_range.mpr hn)
  have hA : A ⊆ Finset.range n := h.trans hK
  unfold pK
  rw [dif_pos hK, dif_pos hA, PMF.map_comp]
  rfl

noncomputable def ν (F : TreeTransformation) (K : Finset ℕ) : MeasureTheory.Measure (↥K → ↥K → ↥K → Bool) :=
  ((νK F K).map Subtype.val).toMeasure

instance (F : TreeTransformation) (K : Finset ℕ) : MeasureTheory.IsProbabilityMeasure (ν F K) := by
  unfold ν; infer_instance

def resK {A K : Finset ℕ} (h : A ⊆ K) (R : ↥K → ↥K → ↥K → Bool) : ↥A → ↥A → ↥A → Bool :=
  fun a b c => R (inclEmb h a) (inclEmb h b) (inclEmb h c)


open MeasureTheory in
theorem cons (F : TreeTransformation) {A K : Finset ℕ} (h : A ⊆ K) :
    ν F A = (ν F K).map (resK h) := by
  unfold ν
  rw [← νK_cons F h, PMF.toMeasure_map _ _ Measurable.of_discrete, PMF.map_comp, PMF.map_comp]
  rfl

def coords (J : Finset (ℕ × ℕ × ℕ)) : Finset ℕ :=
  J.image Prod.fst ∪ J.image (fun j => j.2.1) ∪ J.image (fun j => j.2.2)

def Cov (J : Finset (ℕ × ℕ × ℕ)) (K : Finset ℕ) : Prop :=
  ∀ j ∈ J, j.1 ∈ K ∧ j.2.1 ∈ K ∧ j.2.2 ∈ K

theorem cov_coords (J : Finset (ℕ × ℕ × ℕ)) : Cov J (coords J) := by
  intro j hj
  refine ⟨?_, ?_, ?_⟩ <;> simp only [coords, Finset.mem_union, Finset.mem_image]
  · exact Or.inl (Or.inl ⟨j, hj, rfl⟩)
  · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
  · exact Or.inr ⟨j, hj, rfl⟩

theorem coords_sub {J : Finset (ℕ × ℕ × ℕ)} {K : Finset ℕ} (h : Cov J K) : coords J ⊆ K := by
  intro n hn
  simp only [coords, Finset.mem_union, Finset.mem_image] at hn
  rcases hn with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · exact (h j hj).1
  · exact (h j hj).2.1
  · exact (h j hj).2.2

def gmap (J : Finset (ℕ × ℕ × ℕ)) (K : Finset ℕ) (h : Cov J K) (R : ↥K → ↥K → ↥K → Bool) :
    ↥J → Bool :=
  fun j => R ⟨j.1.1, (h j.1 j.2).1⟩ ⟨j.1.2.1, (h j.1 j.2).2.1⟩ ⟨j.1.2.2, (h j.1 j.2).2.2⟩

noncomputable def PF (F : TreeTransformation) (J : Finset (ℕ × ℕ × ℕ)) : Measure (↥J → Bool) :=
  (ν F (coords J)).map (gmap J (coords J) (cov_coords J))

instance (F : TreeTransformation) (J : Finset (ℕ × ℕ × ℕ)) : IsProbabilityMeasure (PF F J) := by
  unfold PF; exact Measure.isProbabilityMeasure_map (Measurable.of_discrete).aemeasurable

theorem indep (F : TreeTransformation) {J : Finset (ℕ × ℕ × ℕ)} {K : Finset ℕ}
    (h : Cov J K) : PF F J = (ν F K).map (gmap J K h) := by
  unfold PF
  rw [cons F (coords_sub h), Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

theorem proj (F : TreeTransformation) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ × ℕ × ℕ => Bool) (PF F) := by
  intro I J hJI
  have hc : Cov J (coords I) := fun j hj => cov_coords I j (hJI hj)
  rw [indep F hc]
  unfold PF
  rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℕ × ℕ × ℕ => Bool) hJI) Measurable.of_discrete]
  rfl


open MeasureTheory

instance polishB : ∀ i : ℕ × ℕ × ℕ, PolishSpace ((fun _ : ℕ × ℕ × ℕ => Bool) i) :=
  fun _ => inferInstance

instance borelB : ∀ i : ℕ × ℕ × ℕ, BorelSpace ((fun _ : ℕ × ℕ × ℕ => Bool) i) :=
  fun _ => inferInstance

noncomputable def μ0 (F : TreeTransformation) : Measure (ℕ × ℕ × ℕ → Bool) :=
  projectiveLimit (α := fun _ : ℕ × ℕ × ℕ => Bool) (PF F) (proj F)

theorem μ0_lim (F : TreeTransformation) :
    IsProjectiveLimit (α := fun _ : ℕ × ℕ × ℕ => Bool) (μ0 F) (PF F) :=
  isProjectiveLimit_projectiveLimit (proj F)
instance patDisc (S : Finset ℕ) : DiscreteMeasurableSpace (Pattern ↥S) :=
  ⟨fun s => s.toFinite.measurableSet⟩

noncomputable def Φ (f : ℕ × ℕ × ℕ → Bool) : Z → Z → Z → Bool := fun a b c => f (eZ a, eZ b, eZ c)

noncomputable def Ψ (D : Z → Z → Z → Bool) : ℕ × ℕ × ℕ → Bool := fun i => D (eZ.symm i.1) (eZ.symm i.2.1) (eZ.symm i.2.2)

theorem Φ_meas : Measurable Φ := by unfold Φ; fun_prop

theorem Ψ_meas : Measurable Ψ := by unfold Ψ; fun_prop

theorem Φ_Ψ (D : Z → Z → Z → Bool) : Φ (Ψ D) = D := by
  funext a b c; simp [Φ, Ψ]

theorem Ψ_Φ (f : ℕ × ℕ × ℕ → Bool) : Ψ (Φ f) = f := by
  funext i; simp [Φ, Ψ]

noncomputable def μZ (F : TreeTransformation) : Measure (Z → Z → Z → Bool) :=
  (μ0 F).map Φ

theorem res_meas {S : Finset ℕ} (x : ↥S ↪ Z) :
    Measurable (fun D : Z → Z → Z → Bool => fun a b c => D (x a) (x b) (x c)) := by
  fun_prop

theorem cyl (F : TreeTransformation) (K : Finset ℕ)
    (B : Set (↥K → ↥K → ↥K → Bool)) :
    μ0 F {f | (fun a b c : ↥K => f (a.1, b.1, c.1)) ∈ B} = ν F K B := by
  have hJ : Cov (K ×ˢ K ×ˢ K) K := by
    intro j hj
    simp only [Finset.mem_product] at hj
    exact hj
  let h : (↥(K ×ˢ K ×ˢ K) → Bool) → (↥K → ↥K → ↥K → Bool) := fun g a b c =>
    g ⟨(a.1, b.1, c.1), by simp only [Finset.mem_product]; exact ⟨a.2, b.2, c.2⟩⟩
  have hset : {f : ℕ × ℕ × ℕ → Bool | (fun a b c : ↥K => f (a.1, b.1, c.1)) ∈ B} =
      (K ×ˢ K ×ˢ K).restrict ⁻¹' (h ⁻¹' B) := rfl
  rw [hset, ← Measure.map_apply (Finset.measurable_restrict _) (MeasurableSet.of_discrete),
    μ0_lim F, indep F hJ, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rfl

theorem tree_of_fin {X : Type} [DecidableEq X] (C : X → X → X → Bool)
    (h : ∀ s : Finset X, IsTreeRel (fun a b c : ↥s => C a b c)) : IsTreeRel C := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z ⟨hxy, hxz, hyz⟩
    obtain ⟨h1, -, -, -⟩ := h {x, y, z}
    exact h1 ⟨x, by simp⟩ ⟨y, by simp⟩ ⟨z, by simp⟩
      ⟨fun e => hxy (congrArg Subtype.val e), fun e => hxz (congrArg Subtype.val e),
        fun e => hyz (congrArg Subtype.val e)⟩
  · intro x y z ⟨hxy, hxz, hyz⟩
    obtain ⟨-, h2, -, -⟩ := h {x, y, z}
    exact h2 ⟨x, by simp⟩ ⟨y, by simp⟩ ⟨z, by simp⟩
      ⟨fun e => hxy (congrArg Subtype.val e), fun e => hxz (congrArg Subtype.val e),
        fun e => hyz (congrArg Subtype.val e)⟩
  · intro x y z w ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩
    obtain ⟨-, -, h3, -⟩ := h {x, y, z, w}
    exact h3 ⟨x, by simp⟩ ⟨y, by simp⟩ ⟨z, by simp⟩ ⟨w, by simp⟩
      ⟨fun e => hxy (congrArg Subtype.val e), fun e => hxz (congrArg Subtype.val e),
        fun e => hxw (congrArg Subtype.val e), fun e => hyz (congrArg Subtype.val e),
        fun e => hyw (congrArg Subtype.val e), fun e => hzw (congrArg Subtype.val e)⟩
  · intro x y z hh
    obtain ⟨-, -, -, h4⟩ := h {x, y, z}
    apply h4 ⟨x, by simp⟩ ⟨y, by simp⟩ ⟨z, by simp⟩
    rcases hh with e | e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Or.inl (Subtype.ext e))
    · exact Or.inr (Or.inr (Subtype.ext e))

theorem tree_of_K (D : Z → Z → Z → Bool)
    (h : ∀ K : Finset ℕ, IsTreeRel (fun a b c : ↥K => D (ιK K a) (ιK K b) (ιK K c))) :
    IsTreeRel D := by
  apply tree_of_fin
  intro s
  let K : Finset ℕ := s.map eZ.toEmbedding
  let emb : ↥s ↪ ↥K := ⟨fun a => ⟨eZ a.1, Finset.mem_map_of_mem _ a.2⟩, by
    intro a b hab
    exact Subtype.ext (eZ.injective (congrArg Subtype.val hab))⟩
  have := (h K).comap emb
  have e1 : (fun a b c : ↥s => D a b c) = fun a b c =>
      D (ιK K (emb a)) (ιK K (emb b)) (ιK K (emb c)) := by
    funext a b c
    show D a.1 b.1 c.1 = D (eZ.symm (eZ a.1)) (eZ.symm (eZ b.1)) (eZ.symm (eZ c.1))
    simp only [Equiv.symm_apply_apply]
  rw [e1]; exact this

theorem prob (F : TreeTransformation) : IsProbabilityMeasure (μZ F) := by
  have h0 : IsProbabilityMeasure (μ0 F) := by
    constructor
    have := congrArg (fun m => m Set.univ) (μ0_lim F ∅)
    simp only at this
    rw [Measure.map_apply (Finset.measurable_restrict _) MeasurableSet.univ, Set.preimage_univ]
      at this
    rw [this]; exact measure_univ
  unfold μZ
  exact Measure.isProbabilityMeasure_map Φ_meas.aemeasurable


theorem cylK (F : TreeTransformation) (K : Finset ℕ) (B : Set (↥K → ↥K → ↥K → Bool)) :
    μZ F {D | (fun a b c : ↥K => D (ιK K a) (ιK K b) (ιK K c)) ∈ B} = ν F K B := by
  unfold μZ
  rw [Measure.map_apply Φ_meas
    (s := {D : Z → Z → Z → Bool | (fun a b c : ↥K => D (ιK K a) (ιK K b) (ιK K c)) ∈ B})
    ((res_meas (ιK K)) MeasurableSet.of_discrete)]
  have : Φ ⁻¹' {D : Z → Z → Z → Bool | (fun a b c : ↥K => D (ιK K a) (ιK K b) (ιK K c)) ∈ B} =
      {f | (fun a b c : ↥K => f (a.1, b.1, c.1)) ∈ B} := by
    ext f
    show (fun a b c : ↥K => f (eZ (eZ.symm a.1), eZ (eZ.symm b.1), eZ (eZ.symm c.1))) ∈ B ↔ _
    simp only [Equiv.apply_symm_apply]; rfl
  rw [this, cyl]

theorem ae_tree (F : TreeTransformation) : ∀ᵐ D ∂(μZ F), IsTreeRel D := by
  have : ∀ᵐ D ∂(μZ F), ∀ K : Finset ℕ,
      IsTreeRel (fun a b c : ↥K => D (ιK K a) (ιK K b) (ιK K c)) := by
    rw [ae_all_iff]
    intro K
    rw [ae_iff]
    have e := cylK F K {R | ¬ IsTreeRel R}
    simp only [Set.mem_ofPred_eq] at e
    rw [e]
    unfold ν
    rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, PMF.support_map]
    rw [Set.disjoint_left]
    rintro _ ⟨P, _, rfl⟩ hP
    exact hP P.2
  filter_upwards [this] with D hD
  exact tree_of_K D hD

theorem guarantee (F : TreeTransformation) {k : ℕ} (φ : Predicate k) (x : Fin k ↪ Z)
    (hx : relSat fraisseRel x (canonRelax φ)) : pPred F φ ≤ μZ F {D | relSat D x φ} := by
  classical
  let K : Finset ℕ := Finset.univ.map (x.trans eZ.toEmbedding)
  let y : Fin k ↪ ↥K := ⟨fun i => ⟨eZ (x i), Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩,
    fun a b h => x.injective (eZ.injective (congrArg Subtype.val h))⟩
  have hxy : ∀ i, ιK K (y i) = x i := fun i => by
    show eZ.symm (eZ (x i)) = x i; exact eZ.symm_apply_apply _
  let B : Set (↥K → ↥K → ↥K → Bool) :=
    {R | ∃ P ∈ φ, ∀ a b c, P.1 a b c = R (y a) (y b) (y c)}
  have hset : {D : Z → Z → Z → Bool | relSat D x φ} =
      {D | (fun a b c : ↥K => D (ιK K a) (ιK K b) (ιK K c)) ∈ B} := by
    ext D
    simp only [Set.mem_ofPred_eq, relSat, B, hxy]
  rw [hset, cylK]
  unfold ν
  rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete MeasurableSet.of_discrete,
    PMF.toMeasure_apply_eq_toOuterMeasure, νK, limPMF_toOuterMeasure]
  apply le_ulim
  obtain ⟨N, hN⟩ : ∃ N, K ⊆ Finset.range N := ⟨K.sup id + 1, fun k hk => by
    simp only [Finset.mem_range]; have := Finset.le_sup (f := id) hk; simp at this; omega⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hK : K ⊆ Finset.range n := hN.trans (Finset.range_subset_range.mpr hn)
  unfold pK
  rw [dif_pos hK, PMF.toOuterMeasure_map_apply]
  let z : Fin k ↪ ↥(Finset.range n) := y.trans (inclEmb hK)
  obtain ⟨P0, hP0, hP0eq⟩ := hx
  have hz : (TK (Finset.range n)).comap z ∈ canonRelax φ := by
    convert hP0 using 1
    apply Subtype.ext; funext a b c
    rw [hP0eq]
    show fraisseRel (ιK _ (z a)) (ιK _ (z b)) (ιK _ (z c)) = _
    have : ∀ i, ιK (Finset.range n) (z i) = x i := fun i => by
      show eZ.symm (eZ (x i)) = x i; exact eZ.symm_apply_apply _
    rw [this, this, this]
  refine iInf_le_of_le (Finset.range n) (iInf_le_of_le (TK (Finset.range n))
    (iInf_le_of_le z (iInf_le_of_le hz ?_)))
  apply OuterMeasure.mono
  intro Q hQ
  exact ⟨Q.comap z, hQ, fun a b c => rfl⟩

end PhyloCSP.P78Aux

open PhyloCSP PhyloCSP.P78Aux in
theorem solution (F : TreeTransformation) :
    ∃ μ : MeasureTheory.Measure (Z → Z → Z → Bool), IsTransformationOfF μ ∧
      ∀ L : ConstraintLanguage, pLang F L ≤ pLangF μ L :=
  ⟨μZ F, ⟨prob F, ae_tree F⟩, fun L => iInf_mono fun i =>
    le_iInf₂ fun x hx => guarantee F (L.sat i) x hx⟩
