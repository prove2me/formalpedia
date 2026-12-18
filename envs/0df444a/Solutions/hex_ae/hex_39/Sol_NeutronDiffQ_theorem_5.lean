-- Prove2me | solution 1 for NeutronDiffQ.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:37:04.471559+00:00
-- url     : https://prove2.me/submissions/d4fd3981-610c-478b-a279-1d4425679874

import Mathlib
import Definitions.hex_b8.hex_d4.Def_NeutronDiffQ_BabuskaOsborn
import Theorems.hex_e6.hex_00.Thm_HunterPDE_Shared_gradient_convolution_ae
import Theorems.hex_d1.hex_89.Thm_MeasureTheory_tendsto_eLpNorm_sub_normed_convolution

set_option autoImplicit false

open MeasureTheory
open NeutronDiffQ HunterPDE.Shared





namespace T5A

lemma multiIndexList_single {d : ℕ} (i : Fin d) :
    multiIndexList (Pi.single i 1 : Fin d → ℕ) = [i] := by
  unfold multiIndexList
  have h1 : ∀ j : Fin d, List.replicate ((Pi.single i 1 : Fin d → ℕ) j) j =
      if j = i then [j] else [] := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp only [h1]
  have key : ∀ L : List (Fin d), L.flatMap (fun j => if j = i then [j] else []) =
      List.replicate (L.count i) i := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.flatMap_cons, ih, List.count_cons]
      by_cases h : a = i
      · subst h; simp [List.replicate_succ]
      · simp [h]
  rw [key, List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange i)]
  rfl

lemma multiDeriv_single {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    multiDeriv φ (Pi.single i 1) = fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  unfold multiDeriv
  rw [multiIndexList_single]
  rfl

/-- A Lipschitz function has the a.e. line derivative as weak derivative. -/
lemma hasWeakDeriv_lip {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {C : NNReal} (hf : LipschitzWith C f) (i : Fin d) :
    HasWeakDeriv Ω (Pi.single i 1) f (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) := by
  refine ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,
    (hf.locallyIntegrable_lineDeriv _).locallyIntegrableOn _, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, hφΩ⟩ := hφ
  obtain ⟨Cφ, hCφ⟩ := hφs.lipschitzWith_of_hasCompactSupport hφc (by simp)
  have hdiff : Differentiable ℝ φ := hφs.differentiable (by simp)
  have h1 : ∫ x in Ω, lineDeriv ℝ f x (EuclideanSpace.single i 1) * φ x =
      ∫ x, lineDeriv ℝ f x (EuclideanSpace.single i 1) * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφΩ h)), mul_zero]
  have h2 : ∫ x in Ω, f x * multiDeriv φ (Pi.single i 1) x =
      ∫ x, f x * multiDeriv φ (Pi.single i 1) x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [multiDeriv_single]
    have hx' : x ∉ tsupport φ := fun h => hx (hφΩ h)
    have : fderiv ℝ φ x = 0 := by
      have := (tsupport_fderiv_subset ℝ (f := φ)).mt hx'
      exact image_eq_zero_of_notMem_tsupport this
    simp [this]
  rw [h1, h2, hf.integral_lineDeriv_mul_eq hCφ hφc, multiDeriv_single]
  have h3 : ∀ x, lineDeriv ℝ φ x (-EuclideanSpace.single i 1) * f x =
      -(f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    intro x
    rw [(hdiff x).lineDeriv_eq_fderiv, map_neg]; ring
  simp only [h3, integral_neg, Finset.sum_pi_single', Finset.mem_univ, if_true, pow_one]
  ring

/-- Weak derivatives are unique a.e. on an open set. -/
lemma weakDeriv_ae_eq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (α : Fin d → ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : HasWeakDeriv Ω α f g) :
    weakDeriv Ω α f =ᵐ[volume.restrict Ω] g := by
  have hex : ∃ g, HasWeakDeriv Ω α f g := ⟨g, hg⟩
  have hg' : HasWeakDeriv Ω α f (weakDeriv Ω α f) := by
    unfold weakDeriv; rw [dif_pos hex]; exact hex.choose_spec
  set g' := weakDeriv Ω α f
  have hint : ∀ (k : EuclideanSpace ℝ (Fin d) → ℝ), LocallyIntegrableOn k Ω volume →
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsTestFunction Ω φ →
      Integrable (fun x => k x * φ x) (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
        ∫ x in Ω, k x * φ x = ∫ x, k x * φ x := by
    intro k hk φ hφ
    obtain ⟨hφs, hφc, hφΩ⟩ := hφ
    have hK : IsCompact (tsupport φ) := hφc
    have hkK : IntegrableOn k (tsupport φ) := hk.integrableOn_compact_subset hφΩ hK
    have hprod : IntegrableOn (fun x => k x * φ x) (tsupport φ) :=
      hkK.mul_continuousOn hφs.continuous.continuousOn hK
    have hzero : ∀ x ∉ tsupport φ, k x * φ x = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    refine ⟨hprod.integrable_of_forall_notMem_eq_zero hzero, ?_⟩
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    exact hzero x (fun h => hx (hφΩ h))
  have h0 : ∀ᵐ x ∂volume, x ∈ Ω → (g' - g) x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg'.2.1.sub hg.2.1)
    intro φ hφs hφc hφΩ
    have hφ : IsTestFunction Ω φ := ⟨hφs, hφc, hφΩ⟩
    have e1 := hg'.2.2 φ hφ
    have e2 := hg.2.2 φ hφ
    obtain ⟨i1, j1⟩ := hint g' hg'.2.1 φ hφ
    obtain ⟨i2, j2⟩ := hint g hg.2.1 φ hφ
    have : ∫ x, φ x • (g' - g) x = (∫ x, g' x * φ x) - ∫ x, g x * φ x := by
      calc ∫ x, φ x • (g' - g) x = ∫ x, (g' x * φ x - g x * φ x) := by
            congr 1; ext x; simp only [smul_eq_mul, Pi.sub_apply]; ring
        _ = (∫ x, g' x * φ x) - ∫ x, g x * φ x := integral_sub i1 i2
    rw [this, ← j1, ← j2, e1, e2, sub_self]
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [h0] with x hx hxΩ
  have := hx hxΩ
  simpa [sub_eq_zero] using this



lemma hat_lip (n m : ℕ) : LipschitzWith (n : NNReal) (hat n m) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [hat, Real.dist_eq, NNReal.coe_natCast]
  calc |max 0 (1 - |(n : ℝ) * x - m|) - max 0 (1 - |(n : ℝ) * y - m|)|
      ≤ |(1 - |(n : ℝ) * x - m|) - (1 - |(n : ℝ) * y - m|)| := by
        rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
    _ = abs (|(n : ℝ) * y - m| - |(n : ℝ) * x - m|) := by congr 1; ring
    _ ≤ |((n : ℝ) * y - m) - ((n : ℝ) * x - m)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = n * |x - y| := by
        rw [show ((n : ℝ) * y - m) - ((n : ℝ) * x - m) = -((n : ℝ) * (x - y)) by ring, abs_neg,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]


lemma isOpen_cube (d : ℕ) : IsOpen (openUnitCube d) := by
  have : openUnitCube d = ⋂ i, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Set.Ioo 0 1 := by
    ext x; simp [openUnitCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)



lemma lip_mul {E : Type*} [PseudoMetricSpace E] (f g : E → ℝ) (Kf Kg : NNReal)
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) (hf1 : ∀ x, |f x| ≤ 1)
    (hg1 : ∀ x, |g x| ≤ 1) : LipschitzWith (Kf + Kg) (fun x => f x * g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [e]
  have h1 : |f x * (g x - g y)| ≤ Kg * dist x y := by
    rw [abs_mul]
    calc |f x| * |g x - g y| ≤ 1 * |g x - g y| :=
          mul_le_mul_of_nonneg_right (hf1 x) (abs_nonneg _)
      _ = dist (g x) (g y) := by rw [one_mul, Real.dist_eq]
      _ ≤ Kg * dist x y := hg.dist_le_mul x y
  have h2 : |g y * (f x - f y)| ≤ Kf * dist x y := by
    rw [abs_mul]
    calc |g y| * |f x - f y| ≤ 1 * |f x - f y| :=
          mul_le_mul_of_nonneg_right (hg1 y) (abs_nonneg _)
      _ = dist (f x) (f y) := by rw [one_mul, Real.dist_eq]
      _ ≤ Kf * dist x y := hf.dist_le_mul x y
  calc |f x * (g x - g y) + g y * (f x - f y)| ≤ |f x * (g x - g y)| + |g y * (f x - f y)| :=
        abs_add_le _ _
    _ ≤ Kg * dist x y + Kf * dist x y := add_le_add h1 h2
    _ = ↑(Kf + Kg) * dist x y := by push_cast; ring


lemma coord_measurable (i : Fin 3) : Measurable (fun x : E3 => x i) :=
  (by fun_prop : Continuous (fun x : E3 => x i)).measurable

lemma measurableSet_box (I : Fin 3 → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) :
    MeasurableSet {x : E3 | ∀ i, x i ∈ I i} := by
  have : {x : E3 | ∀ i, x i ∈ I i} = ⋂ i, (fun x : E3 => x i) ⁻¹' (I i) := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun i => coord_measurable i (hI i)

lemma measurableSet_Omega : MeasurableSet Omega := by
  have : Omega = {x : E3 | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by
    ext x; simp [Omega, openUnitCube]
  rw [this]; exact measurableSet_box _ fun _ => measurableSet_Ioo

lemma Omega_sub : Omega ⊆ closedCube := by
  intro x hx i
  exact ⟨(hx i).1.le, (hx i).2.le⟩

lemma volume_Omega : volume Omega ≠ ⊤ := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : Omega = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [Omega, openUnitCube]
  rw [hs, hm.measure_preimage (MeasurableSet.nullMeasurableSet
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)), Real.volume_pi_Ioo]
  simp

lemma region_meas (data : NeutronData) (r : Fin data.z) : MeasurableSet (data.region r) := by
  obtain ⟨I, hI, hreg⟩ := data.region_cuboid r
  rw [hreg]
  exact measurableSet_box I fun i => (hI i).1.measurableSet

/-- A function constant on each material region is a.e.-strongly measurable on `Ω`. -/
lemma aesm_of_const (data : NeutronData) (f : E3 → ℝ)
    (hf : ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r, f x = f y) :
    AEStronglyMeasurable f (volume.restrict Omega) := by
  classical
  let cval : Fin data.z → ℝ := fun r => if h : (data.region r).Nonempty then f h.some else 0
  let g : E3 → ℝ := fun x => ∑ r, (data.region r).indicator (fun _ => cval r) x
  have hg : Measurable g := Finset.measurable_sum _ fun r _ =>
    (measurable_const.indicator (region_meas data r))
  have heq : ∀ x ∈ Omega, g x = f x := by
    intro x hx
    have hxc : x ∈ closedCube := Omega_sub hx
    rw [← data.region_cover] at hxc
    obtain ⟨r0, hr0⟩ := Set.mem_iUnion.mp hxc
    simp only [g]
    rw [Finset.sum_eq_single r0]
    · rw [Set.indicator_of_mem hr0]
      simp only [cval]
      rw [dif_pos ⟨x, hr0⟩]
      exact hf r0 _ (Set.Nonempty.some_mem _) x hr0
    · intro r _ hr
      apply Set.indicator_of_notMem
      intro hxr
      exact Set.disjoint_left.mp (data.region_disjoint hr) hxr hr0
    · simp
  exact (hg.aestronglyMeasurable).congr (ae_restrict_of_forall_mem measurableSet_Omega heq)

lemma closedCube_nonempty : closedCube.Nonempty := ⟨0, fun i => by simp⟩

end T5A


namespace T5A

open HunterPDE.Regularity

lemma multiDeriv_zero {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) : multiDeriv φ 0 = φ := by
  unfold multiDeriv multiIndexList
  rw [show (List.finRange d).flatMap (fun i => List.replicate ((0 : Fin d → ℕ) i) i) = [] by
    simp [List.flatMap_eq_nil_iff]]
  rfl

lemma hasWeakDeriv_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : LocallyIntegrableOn f Ω volume) :
    HasWeakDeriv Ω 0 f f :=
  ⟨hf, hf, fun φ _ => by simp [multiDeriv_zero]⟩

lemma mi31 : multiIndicesLe 3 1 =
    {0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} := by
  decide

lemma sum_mi31 {R : Type*} [AddCommMonoid R] (F : (Fin 3 → ℕ) → R) :
    ∑ α ∈ multiIndicesLe 3 1, F α = F 0 + ∑ i : Fin 3, F (Pi.single i 1) := by
  rw [mi31, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Fin.sum_univ_three]
  simp only [add_assoc]

/-! ### Data bounds -/

section data
variable (data : NeutronData)

lemma img_finite (f : E3 → ℝ)
    (hf : ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r, f x = f y) :
    (f '' closedCube).Finite := by
  have : f '' closedCube ⊆ ⋃ r, f '' data.region r := by
    rw [← data.region_cover, Set.image_iUnion]
  refine Set.Finite.subset (Set.finite_iUnion fun r => ?_) this
  apply Set.Subsingleton.finite
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact hf r x hx y hy

lemma inf_le' (f : E3 → ℝ)
    (hf : ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r, f x = f y)
    (x : E3) (hx : x ∈ closedCube) : sInf (f '' closedCube) ≤ f x :=
  csInf_le (img_finite data f hf).bddBelow ⟨x, hx, rfl⟩

lemma le_sup' (f : E3 → ℝ)
    (hf : ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r, f x = f y)
    (x : E3) (hx : x ∈ closedCube) : f x ≤ sSup (f '' closedCube) :=
  le_csSup (img_finite data f hf).bddAbove ⟨x, hx, rfl⟩

lemma inf_mem' (f : E3 → ℝ)
    (hf : ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r, f x = f y) :
    ∃ x ∈ closedCube, f x = sInf (f '' closedCube) := by
  obtain ⟨x, hx, hxe⟩ := (closedCube_nonempty.image f).csInf_mem (img_finite data f hf)
  exact ⟨x, hx, hxe⟩

lemma Dmin_pos : 0 < data.Dmin := by
  obtain ⟨x, hx, hxe⟩ := inf_mem' data data.D data.D_const
  unfold NeutronData.Dmin; rw [← hxe]; exact data.D_pos x hx

lemma SaMin_pos : 0 < data.SaMin := by
  obtain ⟨x, hx, hxe⟩ := inf_mem' data data.Sa data.Sa_const
  unfold NeutronData.SaMin; rw [← hxe]; exact data.Sa_pos x hx

lemma D_bounds (x : E3) (hx : x ∈ Omega) : data.Dmin ≤ data.D x ∧ data.D x ≤ data.Dmax :=
  ⟨inf_le' data _ data.D_const x (Omega_sub hx), le_sup' data _ data.D_const x (Omega_sub hx)⟩

lemma Sa_bounds (x : E3) (hx : x ∈ Omega) : data.SaMin ≤ data.Sa x ∧ data.Sa x ≤ data.SaMax :=
  ⟨inf_le' data _ data.Sa_const x (Omega_sub hx), le_sup' data _ data.Sa_const x (Omega_sub hx)⟩

lemma nuSf_bounds (x : E3) (hx : x ∈ Omega) : 0 ≤ data.nuSf x ∧ data.nuSf x ≤ data.nuSfMax :=
  ⟨data.nuSf_nonneg x (Omega_sub hx), le_sup' data _ data.nuSf_const x (Omega_sub hx)⟩

lemma Dmax_pos : 0 < data.Dmax := by
  have h : (fun _ => (1 / 2 : ℝ)) (0 : Fin 3) = 1 / 2 := rfl
  have hx : (WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)) : E3) ∈ Omega := fun i => by
    simp only [PiLp.toLp_apply]; norm_num
  exact (data.D_pos _ (Omega_sub hx)).trans_le (D_bounds data _ hx).2

lemma SaMax_pos : 0 < data.SaMax := by
  have hx : (WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)) : E3) ∈ Omega := fun i => by
    simp only [PiLp.toLp_apply]; norm_num
  exact (data.Sa_pos _ (Omega_sub hx)).trans_le (Sa_bounds data _ hx).2

lemma nuSfMax_nonneg : 0 ≤ data.nuSfMax := by
  have hx : (WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)) : E3) ∈ Omega := fun i => by
    simp only [PiLp.toLp_apply]; norm_num
  exact (nuSf_bounds data _ hx).1.trans (nuSf_bounds data _ hx).2

end data

/-! ### `W^{1,2}` basics -/

lemma isOpen_Omega : IsOpen Omega := isOpen_cube 3

lemma wd0_ae (f : E3 → ℝ) (hf : LocallyIntegrableOn f Omega volume) :
    weakDeriv Omega 0 f =ᵐ[volume.restrict Omega] f :=
  weakDeriv_ae_eq Omega isOpen_Omega 0 f f (hasWeakDeriv_zero Omega f hf)

lemma memW_L2 (f : E3 → ℝ) (hf : MemW 1 2 Omega f) :
    LocallyIntegrableOn f Omega volume ∧ MemLp f 2 (volume.restrict Omega) := by
  have h0 : (0 : Fin 3 → ℕ) ∈ multiIndicesLe 3 1 := by rw [mi31]; simp
  obtain ⟨g, hg, hgL⟩ := hf 0 h0
  have hloc : LocallyIntegrableOn f Omega volume := hg.1
  refine ⟨hloc, ?_⟩
  have e1 := weakDeriv_ae_eq Omega isOpen_Omega 0 f g hg
  have e2 := wd0_ae f hloc
  exact hgL.ae_eq (e1.symm.trans e2)

lemma memW_grad (f : E3 → ℝ) (hf : MemW 1 2 Omega f) (i : Fin 3) :
    HasWeakDeriv Omega (Pi.single i 1) f (wpartial i f) ∧
      MemLp (wpartial i f) 2 (volume.restrict Omega) := by
  have hi : (Pi.single i 1 : Fin 3 → ℕ) ∈ multiIndicesLe 3 1 := by
    rw [mi31]; fin_cases i <;> simp
  obtain ⟨g, hg, hgL⟩ := hf _ hi
  have hex : ∃ g, HasWeakDeriv Omega (Pi.single i 1) f g := ⟨g, hg⟩
  have hw : HasWeakDeriv Omega (Pi.single i 1) f (wpartial i f) := by
    unfold wpartial weakDeriv; rw [dif_pos hex]; exact hex.choose_spec
  exact ⟨hw, hgL.ae_eq (weakDeriv_ae_eq Omega isOpen_Omega _ f g hg).symm⟩

/-- The real `L²(Ω)` norm. -/
noncomputable def nL2 (g : E3 → ℝ) : ℝ := (eLpNorm g 2 (volume.restrict Omega)).toReal

lemma nL2_nonneg (g : E3 → ℝ) : 0 ≤ nL2 g := ENNReal.toReal_nonneg

lemma eLpNorm_eq_ofReal (g : E3 → ℝ) (hg : MemLp g 2 (volume.restrict Omega)) :
    eLpNorm g 2 (volume.restrict Omega) = ENNReal.ofReal (nL2 g) := by
  unfold nL2; rw [ENNReal.ofReal_toReal hg.2.ne]

lemma nL2_sq (g : E3 → ℝ) (hg : MemLp g 2 (volume.restrict Omega)) :
    nL2 g ^ 2 = ∫ x in Omega, g x ^ 2 := by
  unfold nL2
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  simp only [h2]
  have hI : ∫ x in Omega, ‖g x‖ ^ (2 : ℝ) = ∫ x in Omega, g x ^ 2 := by
    congr 1; funext x; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hI]
  have hnn : 0 ≤ ∫ x in Omega, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [ENNReal.toReal_ofReal (by positivity), show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]

lemma sobolevNorm_eq (f : E3 → ℝ) (hf : MemW 1 2 Omega f) :
    sobolevNorm 1 2 Omega f =
      (eLpNorm f 2 (volume.restrict Omega) ^ (2 : ℝ) +
        ∑ i, eLpNorm (wpartial i f) 2 (volume.restrict Omega) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  unfold sobolevNorm
  rw [if_neg (by simp), sum_mi31]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2, eLpNorm_congr_ae (wd0_ae f (memW_L2 f hf).1)]
  rfl

lemma normH1_eq (f : E3 → ℝ) (hf : MemW 1 2 Omega f) :
    normH1 f = Real.sqrt (nL2 f ^ 2 + ∑ i, nL2 (wpartial i f) ^ 2) := by
  unfold normH1
  rw [sobolevNorm_eq f hf, eLpNorm_eq_ofReal f (memW_L2 f hf).2]
  simp only [fun i => eLpNorm_eq_ofReal (wpartial i f) (memW_grad f hf i).2]
  rw [← ENNReal.toReal_rpow]
  have hfin : ∀ x : ℝ, ENNReal.ofReal x ^ (2 : ℝ) ≠ ⊤ := fun x =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_add (hfin _) (ENNReal.sum_ne_top.mpr fun i _ => hfin _),
    ENNReal.toReal_sum (fun i _ => hfin _)]
  simp only [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (nL2_nonneg _)]
  rw [Real.sqrt_eq_rpow]
  congr 1
  simp only [Real.rpow_two]

lemma normH1_nonneg (f : E3 → ℝ) : 0 ≤ normH1 f := ENNReal.toReal_nonneg

end T5A


namespace T5B

open HunterPDE.Regularity T5A

/-- Integrating against a continuous compactly supported function with support in `Ω`. -/
lemma int_cc (k : E3 → ℝ) (hk : LocallyIntegrableOn k Omega volume) (ψ : E3 → ℝ)
    (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Omega) :
    Integrable (fun x => k x * ψ x) ∧ ∫ x in Omega, k x * ψ x = ∫ x, k x * ψ x := by
  have hK : IsCompact (tsupport ψ) := hψs
  have hkK : IntegrableOn k (tsupport ψ) := hk.integrableOn_compact_subset hψΩ hK
  have hprod : IntegrableOn (fun x => k x * ψ x) (tsupport ψ) :=
    hkK.mul_continuousOn hψc.continuousOn hK
  have hzero : ∀ x ∉ tsupport ψ, k x * ψ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  refine ⟨hprod.integrable_of_forall_notMem_eq_zero hzero, ?_⟩
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  exact hzero x (fun h => hx (hψΩ h))

lemma pd_facts (φ : E3 → ℝ) (hφ : IsTestFunction Omega φ) (i : Fin 3) :
    Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) ∧
    HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) ∧
    tsupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) ⊆ Omega := by
  obtain ⟨hs, hc, hΩ⟩ := hφ
  refine ⟨(hs.continuous_fderiv (by simp)).clm_apply continuous_const, ?_, ?_⟩
  · exact (hc.fderiv (𝕜 := ℝ)).mono fun x hx => by
      rw [Function.mem_support] at hx ⊢
      intro h; apply hx; rw [h]; rfl
  · have hsub : Function.support (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) ⊆
        Function.support (fderiv ℝ φ) := by
      intro x hx; rw [Function.mem_support] at hx ⊢; intro h; apply hx; rw [h]; rfl
    exact (closure_mono hsub).trans ((tsupport_fderiv_subset ℝ).trans hΩ)

lemma hwd_add (f g u v : E3 → ℝ) (i : Fin 3)
    (hu : HasWeakDeriv Omega (Pi.single i 1) f u) (hv : HasWeakDeriv Omega (Pi.single i 1) g v) :
    HasWeakDeriv Omega (Pi.single i 1) (f + g) (u + v) := by
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, fun φ hφ => ?_⟩
  obtain ⟨hpc, hps, hpΩ⟩ := pd_facts φ hφ i
  have e1 := hu.2.2 φ hφ
  have e2 := hv.2.2 φ hφ
  rw [multiDeriv_single] at e1 e2 ⊢
  obtain ⟨iu, ju⟩ := int_cc u hu.2.1 φ hφ.1.continuous hφ.2.1 hφ.2.2
  obtain ⟨iv, jv⟩ := int_cc v hv.2.1 φ hφ.1.continuous hφ.2.1 hφ.2.2
  obtain ⟨if', jf⟩ := int_cc f hu.1 _ hpc hps hpΩ
  obtain ⟨ig, jg⟩ := int_cc g hv.1 _ hpc hps hpΩ
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (iu.integrableOn) (iv.integrableOn),
    integral_add (if'.integrableOn) (ig.integrableOn), e1, e2]
  ring

lemma hwd_smul (f u : E3 → ℝ) (i : Fin 3) (c : ℝ)
    (hu : HasWeakDeriv Omega (Pi.single i 1) f u) :
    HasWeakDeriv Omega (Pi.single i 1) (c • f) (c • u) := by
  refine ⟨hu.1.smul c, hu.2.1.smul c, fun φ hφ => ?_⟩
  have e1 := hu.2.2 φ hφ
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul, e1]
  ring

lemma hwd0_add (f g : E3 → ℝ) (hf : MemW 1 2 Omega f) (hg : MemW 1 2 Omega g) :
    MemW 1 2 Omega (f + g) := by
  intro α hα
  rw [mi31] at hα
  simp only [Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl | rfl
  · refine ⟨f + g, hasWeakDeriv_zero Omega _ ((memW_L2 f hf).1.add (memW_L2 g hg).1),
      (memW_L2 f hf).2.add (memW_L2 g hg).2⟩
  all_goals exact ⟨_, hwd_add f g _ _ _ (memW_grad f hf _).1 (memW_grad g hg _).1,
      (memW_grad f hf _).2.add (memW_grad g hg _).2⟩

lemma hwd0_smul (f : E3 → ℝ) (c : ℝ) (hf : MemW 1 2 Omega f) : MemW 1 2 Omega (c • f) := by
  intro α hα
  rw [mi31] at hα
  simp only [Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl | rfl
  · exact ⟨c • f, hasWeakDeriv_zero Omega _ ((memW_L2 f hf).1.smul c),
      (memW_L2 f hf).2.const_smul c⟩
  all_goals exact ⟨_, hwd_smul f _ _ c (memW_grad f hf _).1, (memW_grad f hf _).2.const_smul c⟩

lemma wp_add (f g : E3 → ℝ) (hf : MemW 1 2 Omega f) (hg : MemW 1 2 Omega g) (i : Fin 3) :
    wpartial i (f + g) =ᵐ[volume.restrict Omega] wpartial i f + wpartial i g :=
  weakDeriv_ae_eq Omega isOpen_Omega _ _ _
    (hwd_add f g _ _ i (memW_grad f hf i).1 (memW_grad g hg i).1)

lemma wp_smul (f : E3 → ℝ) (c : ℝ) (hf : MemW 1 2 Omega f) (i : Fin 3) :
    wpartial i (c • f) =ᵐ[volume.restrict Omega] c • wpartial i f :=
  weakDeriv_ae_eq Omega isOpen_Omega _ _ _ (hwd_smul f _ i c (memW_grad f hf i).1)

end T5B


namespace T5C

open HunterPDE.Regularity T5A T5B

lemma integ_wuv (w u v : E3 → ℝ) (K : ℝ) (hw : AEStronglyMeasurable w (volume.restrict Omega))
    (hwb : ∀ x ∈ Omega, |w x| ≤ K) (hu : MemLp u 2 (volume.restrict Omega))
    (hv : MemLp v 2 (volume.restrict Omega)) :
    Integrable (fun x => w x * (u x * v x)) (volume.restrict Omega) := by
  have huv : Integrable (u * v) (volume.restrict Omega) := hu.integrable_mul hv
  exact huv.bdd_mul hw (ae_restrict_of_forall_mem measurableSet_Omega fun x hx => by
    rw [Real.norm_eq_abs]; exact hwb x hx)

lemma nL2_eq_sqrt (u : E3 → ℝ) (hu : MemLp u 2 (volume.restrict Omega)) :
    nL2 u = Real.sqrt (∫ x in Omega, u x ^ 2) := by
  rw [← nL2_sq u hu, Real.sqrt_sq (nL2_nonneg u)]

lemma holder (u v : E3 → ℝ) (hu : MemLp u 2 (volume.restrict Omega))
    (hv : MemLp v 2 (volume.restrict Omega)) :
    ∫ x in Omega, |u x| * |v x| ≤ nL2 u * nL2 v := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict Omega)
    (p := 2) (q := 2) (f := fun x => |u x|) (g := fun x => |v x|) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => abs_nonneg _)
    (Filter.Eventually.of_forall fun x => abs_nonneg _) (by rw [h2]; exact hu.abs)
    (by rw [h2]; exact hv.abs)
  have e : ∀ w : E3 → ℝ, MemLp w 2 (volume.restrict Omega) →
      (∫ x in Omega, |w x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = nL2 w := by
    intro w hw
    rw [nL2_eq_sqrt w hw, Real.sqrt_eq_rpow]
    congr 1
    congr 1; funext x; rw [Real.rpow_two, sq_abs]
  rw [e u hu, e v hv] at h
  exact h

lemma abs_int_wuv (w u v : E3 → ℝ) (K : ℝ) (hw : AEStronglyMeasurable w (volume.restrict Omega))
    (hwb : ∀ x ∈ Omega, |w x| ≤ K) (hu : MemLp u 2 (volume.restrict Omega))
    (hv : MemLp v 2 (volume.restrict Omega)) :
    |∫ x in Omega, w x * (u x * v x)| ≤ K * (nL2 u * nL2 v) := by
  have hK : ∀ x ∈ Omega, |w x * (u x * v x)| ≤ K * (|u x| * |v x|) := by
    intro x hx
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hwb x hx) (by positivity)
  have hint1 : Integrable (fun x => |u x| * |v x|) (volume.restrict Omega) :=
    (hu.abs.integrable_mul hv.abs)
  calc |∫ x in Omega, w x * (u x * v x)| ≤ ∫ x in Omega, |w x * (u x * v x)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in Omega, K * (|u x| * |v x|) := by
        apply integral_mono_ae (integ_wuv w u v K hw hwb hu hv).abs (hint1.const_mul K)
        exact ae_restrict_of_forall_mem measurableSet_Omega hK
    _ = K * ∫ x in Omega, |u x| * |v x| := integral_const_mul _ _
    _ ≤ K * (nL2 u * nL2 v) := by
        have hK0 : 0 ≤ K := by
          have hx : (WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)) : E3) ∈ Omega := fun i => by
            simp only [PiLp.toLp_apply]; norm_num
          exact (abs_nonneg _).trans (hwb _ hx)
        exact mul_le_mul_of_nonneg_left (holder u v hu hv) hK0

lemma int_lin1 (w u u' v U : E3 → ℝ) (K : ℝ) (hw : AEStronglyMeasurable w (volume.restrict Omega))
    (hwb : ∀ x ∈ Omega, |w x| ≤ K) (hu : MemLp u 2 (volume.restrict Omega))
    (hu' : MemLp u' 2 (volume.restrict Omega)) (hv : MemLp v 2 (volume.restrict Omega))
    (hU : U =ᵐ[volume.restrict Omega] u + u') :
    ∫ x in Omega, w x * (U x * v x) =
      (∫ x in Omega, w x * (u x * v x)) + ∫ x in Omega, w x * (u' x * v x) := by
  rw [← integral_add (integ_wuv w u v K hw hwb hu hv) (integ_wuv w u' v K hw hwb hu' hv)]
  refine integral_congr_ae ?_
  filter_upwards [hU] with x hx
  rw [hx, Pi.add_apply]; ring

lemma int_lin2 (w u v v' V : E3 → ℝ) (K : ℝ) (hw : AEStronglyMeasurable w (volume.restrict Omega))
    (hwb : ∀ x ∈ Omega, |w x| ≤ K) (hu : MemLp u 2 (volume.restrict Omega))
    (hv : MemLp v 2 (volume.restrict Omega)) (hv' : MemLp v' 2 (volume.restrict Omega))
    (hV : V =ᵐ[volume.restrict Omega] v + v') :
    ∫ x in Omega, w x * (u x * V x) =
      (∫ x in Omega, w x * (u x * v x)) + ∫ x in Omega, w x * (u x * v' x) := by
  rw [← integral_add (integ_wuv w u v K hw hwb hu hv) (integ_wuv w u v' K hw hwb hu hv')]
  refine integral_congr_ae ?_
  filter_upwards [hV] with x hx
  rw [hx, Pi.add_apply]; ring

lemma int_sm1 (w u v U : E3 → ℝ) (c : ℝ) (hU : U =ᵐ[volume.restrict Omega] c • u) :
    ∫ x in Omega, w x * (U x * v x) = c * ∫ x in Omega, w x * (u x * v x) := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hU] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]; ring

lemma int_sm2 (w u v V : E3 → ℝ) (c : ℝ) (hV : V =ᵐ[volume.restrict Omega] c • v) :
    ∫ x in Omega, w x * (u x * V x) = c * ∫ x in Omega, w x * (u x * v x) := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hV] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]; ring

end T5C


namespace T5D

open HunterPDE.Regularity T5A T5B T5C

section
variable (data : NeutronData)

lemma D_aesm : AEStronglyMeasurable data.D (volume.restrict Omega) :=
  aesm_of_const data data.D data.D_const
lemma Sa_aesm : AEStronglyMeasurable data.Sa (volume.restrict Omega) :=
  aesm_of_const data data.Sa data.Sa_const
lemma nuSf_aesm : AEStronglyMeasurable data.nuSf (volume.restrict Omega) :=
  aesm_of_const data data.nuSf data.nuSf_const

lemma D_absb : ∀ x ∈ Omega, |data.D x| ≤ data.Dmax := fun x hx => by
  rw [abs_of_pos (data.D_pos x (Omega_sub hx))]; exact (D_bounds data x hx).2
lemma Sa_absb : ∀ x ∈ Omega, |data.Sa x| ≤ data.SaMax := fun x hx => by
  rw [abs_of_pos (data.Sa_pos x (Omega_sub hx))]; exact (Sa_bounds data x hx).2
lemma nuSf_absb : ∀ x ∈ Omega, |data.nuSf x| ≤ data.nuSfMax := fun x hx => by
  rw [abs_of_nonneg (nuSf_bounds data x hx).1]; exact (nuSf_bounds data x hx).2

lemma aForm_split (f g : E3 → ℝ) (hf : MemW 1 2 Omega f) (hg : MemW 1 2 Omega g) :
    aForm data f g = ∑ i, (∫ x in Omega, data.D x * (wpartial i f x * wpartial i g x)) +
      ∫ x in Omega, data.Sa x * (f x * g x) := by
  unfold aForm gradDot
  have h1 : ∀ i, Integrable (fun x => data.D x * (wpartial i f x * wpartial i g x))
      (volume.restrict Omega) := fun i =>
    integ_wuv _ _ _ _ (D_aesm data) (D_absb data) (memW_grad f hf i).2 (memW_grad g hg i).2
  have h2 : Integrable (fun x => data.Sa x * (f x * g x)) (volume.restrict Omega) :=
    integ_wuv _ _ _ _ (Sa_aesm data) (Sa_absb data) (memW_L2 f hf).2 (memW_L2 g hg).2
  have e : (fun x => data.D x * ∑ i : Fin 3, wpartial i f x * wpartial i g x +
      data.Sa x * f x * g x) = fun x => (∑ i : Fin 3, data.D x * (wpartial i f x *
      wpartial i g x)) + data.Sa x * (f x * g x) := by
    funext x; rw [Finset.mul_sum]; ring
  rw [e, integral_add (integrable_finset_sum _ fun i _ => h1 i) h2,
    integral_finset_sum _ fun i _ => h1 i]

lemma bForm_eq (f g : E3 → ℝ) : bForm data f g = ∫ x in Omega, data.nuSf x * (f x * g x) := by
  unfold bForm; congr 1; funext x; ring

lemma aForm_bilin : IsBilinearH10 (aForm data) := by
  intro f f' g hf hf' hg c
  have mf := hf.1
  have mf' := hf'.1
  have mg := hg.1
  have Df := fun i => (memW_grad f mf i).2
  have Df' := fun i => (memW_grad f' mf' i).2
  have Dg := fun i => (memW_grad g mg i).2
  have Lf := (memW_L2 f mf).2
  have Lf' := (memW_L2 f' mf').2
  have Lg := (memW_L2 g mg).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [aForm_split data _ _ (hwd0_add f f' mf mf') mg, aForm_split data f g mf mg,
      aForm_split data f' g mf' mg]
    have h1 : ∀ i : Fin 3, ∫ x in Omega, data.D x * (wpartial i (f + f') x * wpartial i g x) =
        (∫ x in Omega, data.D x * (wpartial i f x * wpartial i g x)) +
          ∫ x in Omega, data.D x * (wpartial i f' x * wpartial i g x) := fun i =>
      int_lin1 _ _ _ _ _ _ (D_aesm data) (D_absb data) (Df i) (Df' i) (Dg i)
        (wp_add f f' mf mf' i)
    have h0 := int_lin1 data.Sa f f' g (f + f') _ (Sa_aesm data) (Sa_absb data) Lf Lf' Lg
      Filter.EventuallyEq.rfl
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, h0]
    ring
  · rw [aForm_split data _ _ (hwd0_smul f c mf) mg, aForm_split data f g mf mg]
    have h1 : ∀ i : Fin 3, ∫ x in Omega, data.D x * (wpartial i (c • f) x * wpartial i g x) =
        c * ∫ x in Omega, data.D x * (wpartial i f x * wpartial i g x) := fun i =>
      int_sm1 _ _ _ _ c (wp_smul f c mf i)
    have h0 := int_sm1 data.Sa f g (c • f) c Filter.EventuallyEq.rfl
    rw [Finset.sum_congr rfl fun i _ => h1 i, h0, ← Finset.mul_sum]
    ring
  · rw [aForm_split data _ _ mg (hwd0_add f f' mf mf'), aForm_split data g f mg mf,
      aForm_split data g f' mg mf']
    have h1 : ∀ i : Fin 3, ∫ x in Omega, data.D x * (wpartial i g x * wpartial i (f + f') x) =
        (∫ x in Omega, data.D x * (wpartial i g x * wpartial i f x)) +
          ∫ x in Omega, data.D x * (wpartial i g x * wpartial i f' x) := fun i =>
      int_lin2 _ _ _ _ _ _ (D_aesm data) (D_absb data) (Dg i) (Df i) (Df' i)
        (wp_add f f' mf mf' i)
    have h0 := int_lin2 data.Sa g f f' (f + f') _ (Sa_aesm data) (Sa_absb data) Lg Lf Lf'
      Filter.EventuallyEq.rfl
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, h0]
    ring
  · rw [aForm_split data _ _ mg (hwd0_smul f c mf), aForm_split data g f mg mf]
    have h1 : ∀ i : Fin 3, ∫ x in Omega, data.D x * (wpartial i g x * wpartial i (c • f) x) =
        c * ∫ x in Omega, data.D x * (wpartial i g x * wpartial i f x) := fun i =>
      int_sm2 _ _ _ _ c (wp_smul f c mf i)
    have h0 := int_sm2 data.Sa g f (c • f) c Filter.EventuallyEq.rfl
    rw [Finset.sum_congr rfl fun i _ => h1 i, h0, ← Finset.mul_sum]
    ring

lemma bForm_bilin : IsBilinearH10 (bForm data) := by
  intro f f' g hf hf' hg c
  have Lf := (memW_L2 f hf.1).2
  have Lf' := (memW_L2 f' hf'.1).2
  have Lg := (memW_L2 g hg.1).2
  simp only [bForm_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact int_lin1 data.nuSf f f' g (f + f') _ (nuSf_aesm data) (nuSf_absb data) Lf Lf' Lg
      Filter.EventuallyEq.rfl
  · exact int_sm1 data.nuSf f g (c • f) c Filter.EventuallyEq.rfl
  · exact int_lin2 data.nuSf g f f' (f + f') _ (nuSf_aesm data) (nuSf_absb data) Lg Lf Lf'
      Filter.EventuallyEq.rfl
  · exact int_sm2 data.nuSf g f (c • f) c Filter.EventuallyEq.rfl

end

lemma cs4 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (ha3 : 0 ≤ a3) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) :
    a0 * b0 + (a1 * b1 + a2 * b2 + a3 * b3) ≤
      Real.sqrt (a0 ^ 2 + (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) *
        Real.sqrt (b0 ^ 2 + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a0 * b1 - a1 * b0), sq_nonneg (a0 * b2 - a2 * b0),
    sq_nonneg (a0 * b3 - a3 * b0), sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1),
    sq_nonneg (a2 * b3 - a3 * b2)]

lemma normH1_sq (f : E3 → ℝ) (hf : MemW 1 2 Omega f) :
    normH1 f ^ 2 = nL2 f ^ 2 + ∑ i, nL2 (wpartial i f) ^ 2 := by
  rw [normH1_eq f hf, Real.sq_sqrt (by positivity)]

lemma nL2_le_normH1 (f : E3 → ℝ) (hf : MemW 1 2 Omega f) : nL2 f ≤ normH1 f := by
  rw [normH1_eq f hf]
  calc nL2 f = Real.sqrt (nL2 f ^ 2) := (Real.sqrt_sq (nL2_nonneg f)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by
        have : 0 ≤ ∑ i, nL2 (wpartial i f) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        linarith)

end T5D


namespace T5E

open HunterPDE.Regularity T5A T5B T5C T5D

section
variable (data : NeutronData)

lemma aForm_bound (f g : E3 → ℝ) (hf : MemW 1 2 Omega f) (hg : MemW 1 2 Omega g) :
    |aForm data f g| ≤ (data.Dmax + data.SaMax) * normH1 f * normH1 g := by
  rw [aForm_split data f g hf hg, normH1_eq f hf, normH1_eq g hg]
  have h1 : ∀ i, |∫ x in Omega, data.D x * (wpartial i f x * wpartial i g x)| ≤
      data.Dmax * (nL2 (wpartial i f) * nL2 (wpartial i g)) := fun i =>
    abs_int_wuv _ _ _ _ (D_aesm data) (D_absb data) (memW_grad f hf i).2 (memW_grad g hg i).2
  have h0 : |∫ x in Omega, data.Sa x * (f x * g x)| ≤ data.SaMax * (nL2 f * nL2 g) :=
    abs_int_wuv _ _ _ _ (Sa_aesm data) (Sa_absb data) (memW_L2 f hf).2 (memW_L2 g hg).2
  have hcs := cs4 (nL2 f) (nL2 (wpartial 0 f)) (nL2 (wpartial 1 f)) (nL2 (wpartial 2 f))
    (nL2 g) (nL2 (wpartial 0 g)) (nL2 (wpartial 1 g)) (nL2 (wpartial 2 g))
    (nL2_nonneg _) (nL2_nonneg _) (nL2_nonneg _) (nL2_nonneg _)
    (nL2_nonneg _) (nL2_nonneg _) (nL2_nonneg _) (nL2_nonneg _)
  simp only [Fin.sum_univ_three] at hcs ⊢
  have hD := Dmax_pos data
  have hS := SaMax_pos data
  have p0 : 0 ≤ nL2 f * nL2 g := mul_nonneg (nL2_nonneg _) (nL2_nonneg _)
  have p1 : 0 ≤ nL2 (wpartial 0 f) * nL2 (wpartial 0 g) := mul_nonneg (nL2_nonneg _) (nL2_nonneg _)
  have p2 : 0 ≤ nL2 (wpartial 1 f) * nL2 (wpartial 1 g) := mul_nonneg (nL2_nonneg _) (nL2_nonneg _)
  have p3 : 0 ≤ nL2 (wpartial 2 f) * nL2 (wpartial 2 g) := mul_nonneg (nL2_nonneg _) (nL2_nonneg _)
  have hA := h1 0
  have hB := h1 1
  have hC := h1 2
  calc _ ≤ |∫ x in Omega, data.D x * (wpartial 0 f x * wpartial 0 g x)| +
        |∫ x in Omega, data.D x * (wpartial 1 f x * wpartial 1 g x)| +
        |∫ x in Omega, data.D x * (wpartial 2 f x * wpartial 2 g x)| +
        |∫ x in Omega, data.Sa x * (f x * g x)| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ (data.Dmax + data.SaMax) * (nL2 f * nL2 g + (nL2 (wpartial 0 f) * nL2 (wpartial 0 g) +
        nL2 (wpartial 1 f) * nL2 (wpartial 1 g) + nL2 (wpartial 2 f) * nL2 (wpartial 2 g))) := by
        nlinarith
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hcs (by linarith)

lemma aForm_coercive (f : E3 → ℝ) (hf : MemW 1 2 Omega f) :
    min data.Dmin data.SaMin * normH1 f ^ 2 ≤ aForm data f f := by
  rw [aForm_split data f f hf hf, normH1_sq f hf]
  have hm1 : min data.Dmin data.SaMin ≤ data.Dmin := min_le_left _ _
  have hm2 : min data.Dmin data.SaMin ≤ data.SaMin := min_le_right _ _
  have h1 : ∀ i, data.Dmin * nL2 (wpartial i f) ^ 2 ≤
      ∫ x in Omega, data.D x * (wpartial i f x * wpartial i f x) := by
    intro i
    have hL := (memW_grad f hf i).2
    rw [nL2_sq _ hL, ← integral_const_mul]
    refine integral_mono_ae (hL.integrable_sq.const_mul _)
      (integ_wuv _ _ _ _ (D_aesm data) (D_absb data) hL hL)
      (ae_restrict_of_forall_mem measurableSet_Omega fun x hx => ?_)
    have := (D_bounds data x hx).1
    nlinarith [sq_nonneg (wpartial i f x)]
  have h0 : data.SaMin * nL2 f ^ 2 ≤ ∫ x in Omega, data.Sa x * (f x * f x) := by
    have hL := (memW_L2 f hf).2
    rw [nL2_sq _ hL, ← integral_const_mul]
    refine integral_mono_ae (hL.integrable_sq.const_mul _)
      (integ_wuv _ _ _ _ (Sa_aesm data) (Sa_absb data) hL hL)
      (ae_restrict_of_forall_mem measurableSet_Omega fun x hx => ?_)
    have := (Sa_bounds data x hx).1
    nlinarith [sq_nonneg (f x)]
  simp only [Fin.sum_univ_three] at h1 ⊢
  have a0 := h1 0
  have a1 := h1 1
  have a2 := h1 2
  have q0 := sq_nonneg (nL2 f)
  have q1 := sq_nonneg (nL2 (wpartial 0 f))
  have q2 := sq_nonneg (nL2 (wpartial 1 f))
  have q3 := sq_nonneg (nL2 (wpartial 2 f))
  nlinarith

lemma nL2_pos (g : E3 → ℝ) (hg : MemLp g 2 (volume.restrict Omega))
    (hne : ¬ g =ᵐ[volume.restrict Omega] 0) : 0 < nL2 g := by
  rcases (nL2_nonneg g).lt_or_eq with h | h
  · exact h
  exfalso; apply hne
  have h2 : ∫ x in Omega, g x ^ 2 = 0 := by rw [← nL2_sq g hg, ← h]; ring
  have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (g x)) hg.integrable_sq).mp h2
  filter_upwards [this] with x hx
  simpa using hx

lemma alpha_pos : 0 < min data.Dmin data.SaMin := lt_min (Dmin_pos data) (SaMin_pos data)

lemma aForm_pos (g : E3 → ℝ) (hg : MemW 1 2 Omega g) (hne : ¬ g =ᵐ[volume.restrict Omega] 0) :
    0 < |aForm data g g| := by
  have h1 := aForm_coercive data g hg
  have h2 := nL2_pos g (memW_L2 g hg).2 hne
  have h3 := nL2_le_normH1 g hg
  have h4 := alpha_pos data
  have : 0 < min data.Dmin data.SaMin * normH1 g ^ 2 := by
    apply mul_pos h4; apply pow_pos; linarith
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

lemma infsup (f : E3 → ℝ) (hf : MemW 1 2 Omega f) (h1 : normH1 f = 1) (t : ℝ)
    (ht : t < min data.Dmin data.SaMin) : t < |aForm data f f| := by
  have := aForm_coercive data f hf
  rw [h1, one_pow, mul_one] at this
  exact lt_of_lt_of_le ht (this.trans (le_abs_self _))

lemma bForm_bound (f g : E3 → ℝ) (hf : MemW 1 2 Omega f) (hg : MemW 1 2 Omega g) :
    |bForm data f g| ≤ (data.nuSfMax + 1) * nL2 f * normH1 g := by
  rw [bForm_eq]
  have h := abs_int_wuv _ _ _ _ (nuSf_aesm data) (nuSf_absb data) (memW_L2 f hf).2
    (memW_L2 g hg).2
  have h2 := nL2_le_normH1 g hg
  have h3 := nuSfMax_nonneg data
  have h4 := nL2_nonneg f
  have h5 := nL2_nonneg g
  calc _ ≤ data.nuSfMax * (nL2 f * nL2 g) := h
    _ ≤ (data.nuSfMax + 1) * (nL2 f * normH1 g) := by
        apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h2 h4) (by positivity)
          (by linarith)
    _ = _ := by ring

end

end T5E



namespace T5F

open HunterPDE.Regularity T5A T5B T5C T5D Filter Topology
open scoped Convolution

/-- The closed box `[a, 1-a]³`. -/
def box (a : ℝ) : Set E3 := {x | ∀ j, a ≤ x j ∧ x j ≤ 1 - a}

lemma box_eq (a : ℝ) : box a =
    (EuclideanSpace.equiv (Fin 3) ℝ).symm '' Set.pi Set.univ (fun _ => Set.Icc a (1 - a)) := by
  ext x
  simp only [box, Set.mem_setOf_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
    forall_const]
  constructor
  · intro h
    exact ⟨(EuclideanSpace.equiv (Fin 3) ℝ) x, fun j => h j, by simp⟩
  · rintro ⟨y, hy, rfl⟩ j
    exact hy j

lemma box_compact (a : ℝ) : IsCompact (box a) := by
  rw [box_eq]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous

lemma box_closed (a : ℝ) : IsClosed (box a) := (box_compact a).isClosed

lemma box_sub_Omega (a : ℝ) (ha : 0 < a) : box a ⊆ Omega := fun x hx j =>
  ⟨lt_of_lt_of_le ha (hx j).1, lt_of_le_of_lt (hx j).2 (by linarith)⟩

lemma box_mono (a b : ℝ) (hab : b ≤ a) : box a ⊆ box b := fun x hx j =>
  ⟨le_trans hab (hx j).1, le_trans (hx j).2 (by linarith)⟩

/-- A Lipschitz function supported in a box: the basic Sobolev facts. -/
lemma lip_facts (g : E3 → ℝ) (C : NNReal) (hg : LipschitzWith C g) (a : ℝ) (ha : 0 < a)
    (hsupp : Function.support g ⊆ box a) :
    HasCompactSupport g ∧ MemLp g 2 volume ∧
    (∀ i : Fin 3, ∀ x, x ∉ box a → lineDeriv ℝ g x (EuclideanSpace.single i 1) = 0) ∧
    (∀ i : Fin 3, MemLp (fun x => lineDeriv ℝ g x (EuclideanSpace.single i 1)) 2 volume) ∧
    MemW 1 2 Omega g := by
  have hgc : Continuous g := hg.continuous
  have hcs : HasCompactSupport g := HasCompactSupport.intro (box_compact a) fun x hx => by
    by_contra h; exact hx (hsupp h)
  have hgL2 : MemLp g 2 volume := hgc.memLp_of_hasCompactSupport hcs
  have hGs : ∀ i : Fin 3, ∀ x, x ∉ box a →
      lineDeriv ℝ g x (EuclideanSpace.single i 1) = 0 := by
    intro i x hx
    have hcont : Tendsto (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ)) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ)) := by fun_prop
      exact hc.tendsto' 0 x (by simp)
    have hopen : (box a)ᶜ ∈ 𝓝 x := (box_closed a).isOpen_compl.mem_nhds hx
    have hev : (fun t : ℝ => g (x + t • EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ) := by
      filter_upwards [hcont hopen] with t ht
      by_contra h; exact ht (hsupp h)
    unfold lineDeriv; rw [hev.deriv_eq]; simp
  have hGL2 : ∀ i : Fin 3, MemLp (fun x => lineDeriv ℝ g x (EuclideanSpace.single i 1)) 2 volume := by
    intro i
    have heq : (fun x => lineDeriv ℝ g x (EuclideanSpace.single i (1 : ℝ))) =
        (box a).indicator (fun x => lineDeriv ℝ g x (EuclideanSpace.single i (1 : ℝ))) := by
      funext x
      by_cases hx : x ∈ box a
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hGs i x hx]
    rw [heq, memLp_indicator_iff_restrict (box_closed a).measurableSet]
    have : IsFiniteMeasure (volume.restrict (box a)) :=
      isFiniteMeasure_restrict.mpr (box_compact a).measure_lt_top.ne
    refine MemLp.of_bound ((hg.locallyIntegrable_lineDeriv _).aestronglyMeasurable.restrict)
      (C * ‖EuclideanSpace.single i (1 : ℝ)‖) (Eventually.of_forall fun x => ?_)
    exact norm_lineDeriv_le_of_lipschitz ℝ hg
  refine ⟨hcs, hgL2, hGs, hGL2, ?_⟩
  intro α hα
  rw [mi31] at hα
  simp only [Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl | rfl
  · exact ⟨g, hasWeakDeriv_zero Omega g (hgc.locallyIntegrable.locallyIntegrableOn _),
      hgL2.restrict _⟩
  all_goals exact ⟨_, hasWeakDeriv_lip Omega g hg _, (hGL2 _).restrict _⟩

end T5F


namespace T5G

open HunterPDE.Regularity T5A T5B T5C T5D T5F Filter Topology ContinuousLinearMap
open scoped Convolution

lemma hwd_sub (f g u v : E3 → ℝ) (i : Fin 3) (hu : HasWeakDeriv Omega (Pi.single i 1) f u)
    (hv : HasWeakDeriv Omega (Pi.single i 1) g v) :
    HasWeakDeriv Omega (Pi.single i 1) (f - g) (u - v) := by
  have := hwd_add f ((-1 : ℝ) • g) u ((-1 : ℝ) • v) i hu (hwd_smul g v i (-1) hv)
  have e1 : f + (-1 : ℝ) • g = f - g := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  have e2 : u + (-1 : ℝ) • v = u - v := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  rwa [e1, e2] at this

/-- The derivative of a mollification of a Lipschitz function. -/
lemma grad_conv (ρ : E3 → ℝ) (hρ : IsTestFunction Set.univ ρ) (g : E3 → ℝ) (C : NNReal)
    (hg : LipschitzWith C g)
    (hψd : Differentiable ℝ (ρ ⋆[lsmul ℝ ℝ, volume] g)) (i : Fin 3) :
    (fun x => lineDeriv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] g) x (EuclideanSpace.single i 1)) =ᵐ[volume]
      (ρ ⋆[lsmul ℝ ℝ, volume] (fun x => lineDeriv ℝ g x (EuclideanSpace.single i 1))) := by
  have h := HunterPDE.Shared.gradient_convolution_ae g hg.continuous.locallyIntegrable
    (fun i x => lineDeriv ℝ g x (EuclideanSpace.single i 1))
    (fun i => hasWeakDeriv_lip Set.univ g hg i) ρ hρ
  filter_upwards [h] with x hx
  rw [(hψd x).lineDeriv_eq_fderiv]
  have e1 : fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] g) x (EuclideanSpace.single i 1) =
      (gradient (ρ ⋆[lsmul ℝ ℝ, volume] g) x) i := by
    unfold gradient
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), EuclideanSpace.inner_single_right]
    simp
  rw [e1, hx]
  have hint : ∀ j : Fin 3, Integrable (fun y => (ρ y • (WithLp.toLp 2
      (fun i => lineDeriv ℝ g (x - y) (EuclideanSpace.single i 1)) : E3)) j) volume := by
    intro j
    simp only [PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
    have hρi : Integrable ρ volume := hρ.1.continuous.integrable_of_hasCompactSupport hρ.2.1
    refine hρi.mul_bdd (c := C * ‖EuclideanSpace.single j (1 : ℝ)‖) ?_
      (Eventually.of_forall fun y => norm_lineDeriv_le_of_lipschitz ℝ hg)
    exact (hg.locallyIntegrable_lineDeriv _).aestronglyMeasurable.comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  rw [eval_integral_piLp hint, convolution_def]
  simp only [PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, lsmul_apply]

end T5G


namespace T5G

open HunterPDE.Regularity T5A T5B T5C T5D T5F Filter Topology ContinuousLinearMap
open scoped Convolution ContDiff

/-- Mollifier radii. -/
noncomputable def rad (a : ℝ) (m : ℕ) : ℝ := a / (4 * ((m : ℝ) + 1))

lemma rad_pos (a : ℝ) (ha : 0 < a) (m : ℕ) : 0 < rad a m := by unfold rad; positivity

lemma rad_le (a : ℝ) (ha : 0 < a) (m : ℕ) : rad a m ≤ a / 4 := by
  unfold rad
  apply div_le_div_of_nonneg_left ha.le (by norm_num)
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma rad_tendsto (a : ℝ) : Tendsto (rad a) atTop (𝓝 0) := by
  unfold rad
  have h : Tendsto (fun m : ℕ => 4 * ((m : ℝ) + 1)) atTop atTop := by
    apply Tendsto.const_mul_atTop (by norm_num)
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact h.const_div_atTop a |>.congr fun m => rfl

noncomputable def bump (a : ℝ) (ha : 0 < a) (m : ℕ) : ContDiffBump (0 : E3) :=
  ⟨rad a m / 2, rad a m, by have := rad_pos a ha m; positivity,
    by have := rad_pos a ha m; linarith⟩

lemma coord_le_norm (y : E3) (j : Fin 3) : |y j| ≤ ‖y‖ := by
  have := PiLp.norm_apply_le (p := 2) y j
  simpa [Real.norm_eq_abs] using this

lemma enn_tendsto (b0 : ℕ → ENNReal) (b : Fin 3 → ℕ → ENNReal) (h0 : Tendsto b0 atTop (𝓝 0))
    (h : ∀ i, Tendsto (b i) atTop (𝓝 0)) :
    Tendsto (fun m => (b0 m ^ (2 : ℝ) + ∑ i, b i m ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
  have hsq : ∀ (c : ℕ → ENNReal), Tendsto c atTop (𝓝 0) →
      Tendsto (fun m => c m ^ (2 : ℝ)) atTop (𝓝 0) := by
    intro c hc
    have := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0 |>.comp hc
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  have hs : Tendsto (fun m => b0 m ^ (2 : ℝ) + ∑ i, b i m ^ (2 : ℝ)) atTop (𝓝 0) := by
    have := (hsq b0 h0).add (tendsto_finset_sum Finset.univ fun i _ => hsq (b i) (h i))
    simpa using this
  have := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hs
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this

/-- A Lipschitz function supported in a box `[a,1-a]³` belongs to `H¹₀(Ω)`. -/
lemma h10_of_lip (g : E3 → ℝ) (C : NNReal) (hg : LipschitzWith C g) (a : ℝ) (ha : 0 < a)
    (hsupp : Function.support g ⊆ box a) : H10 g := by
  obtain ⟨hcs, hgL2, hGs, hGL2, hmem⟩ := lip_facts g C hg a ha hsupp
  refine ⟨hmem, fun ε hε => ?_⟩
  set G : Fin 3 → E3 → ℝ := fun i x => lineDeriv ℝ g x (EuclideanSpace.single i 1) with hG
  set ρ : ℕ → E3 → ℝ := fun m => (bump a ha m).normed volume with hρ
  set ψ : ℕ → E3 → ℝ := fun m => ρ m ⋆[lsmul ℝ ℝ, volume] g with hψ
  have hψs : ∀ m, ContDiff ℝ ∞ (ψ m) := fun m =>
    (bump a ha m).hasCompactSupport_normed.contDiff_convolution_left _
      (bump a ha m).contDiff_normed hg.continuous.locallyIntegrable
  have hψc : ∀ m, HasCompactSupport (ψ m) := fun m =>
    (bump a ha m).hasCompactSupport_normed.convolution _ hcs
  have hψsupp : ∀ m, Function.support (ψ m) ⊆ box (a / 2) := by
    intro m x hx
    have hx' := support_convolution_subset (L := lsmul ℝ ℝ) (μ := volume) hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx'
    rw [(bump a ha m).support_normed_eq] at hy
    have hyn : ‖y‖ < rad a m := by simpa [bump] using hy
    have hz' := hsupp hz
    have hr := rad_le a ha m
    intro j
    have hyj := coord_le_norm y j
    have h1 := (hz' j).1
    have h2 := (hz' j).2
    have h3 := abs_le.mp (hyj.trans hyn.le)
    simp only [PiLp.add_apply]
    constructor <;> linarith [h3.1, h3.2]
  have hψtest : ∀ m, IsTestFunction Omega (ψ m) := fun m =>
    ⟨hψs m, hψc m, (closure_minimal (hψsupp m) (box_closed _)).trans
      (box_sub_Omega _ (by linarith))⟩
  -- the difference `g - ψ m`
  have hdiff : ∀ m, ∃ K : NNReal, LipschitzWith K (g - ψ m) ∧
      Function.support (g - ψ m) ⊆ box (a / 2) := by
    intro m
    obtain ⟨K, hK⟩ := (hψs m).lipschitzWith_of_hasCompactSupport (hψc m) (by simp)
    refine ⟨C + K, hg.sub hK, fun x hx => ?_⟩
    by_cases h1 : g x = 0
    · have : ψ m x ≠ 0 := by
        intro h2; apply hx; simp [h1, h2]
      exact hψsupp m this
    · exact box_mono a (a / 2) (by linarith) (hsupp h1)
  have hmemd : ∀ m, MemW 1 2 Omega (g - ψ m) := fun m => by
    obtain ⟨K, hK, hs⟩ := hdiff m
    exact (lip_facts _ K hK (a / 2) (by linarith) hs).2.2.2.2
  -- bounds on the error terms
  have hb0 : ∀ m, eLpNorm (g - ψ m) 2 (volume.restrict Omega) ≤
      eLpNorm (g - ρ m ⋆[lsmul ℝ ℝ, volume] g) 2 volume := fun m =>
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hbi : ∀ m (i : Fin 3), eLpNorm (wpartial i (g - ψ m)) 2 (volume.restrict Omega) ≤
      eLpNorm (G i - ρ m ⋆[lsmul ℝ ℝ, volume] G i) 2 volume := by
    intro m i
    obtain ⟨K, hK⟩ := (hψs m).lipschitzWith_of_hasCompactSupport (hψc m) (by simp)
    have hw : HasWeakDeriv Omega (Pi.single i 1) (g - ψ m)
        (G i - fun x => lineDeriv ℝ (ψ m) x (EuclideanSpace.single i 1)) :=
      hwd_sub _ _ _ _ i (hasWeakDeriv_lip Omega g hg i) (hasWeakDeriv_lip Omega (ψ m) hK i)
    have e1 := weakDeriv_ae_eq Omega isOpen_Omega _ _ _ hw
    have hρt : IsTestFunction Set.univ (ρ m) :=
      ⟨(bump a ha m).contDiff_normed, (bump a ha m).hasCompactSupport_normed,
        Set.subset_univ _⟩
    have e2 := grad_conv (ρ m) hρt g C hg ((hψs m).differentiable (by simp)) i
    have e3 : wpartial i (g - ψ m) =ᵐ[volume.restrict Omega]
        G i - ρ m ⋆[lsmul ℝ ℝ, volume] G i := by
      filter_upwards [e1, ae_restrict_of_ae e2] with x hx1 hx2
      unfold wpartial
      rw [hx1, Pi.sub_apply, Pi.sub_apply, hx2]
    rw [eLpNorm_congr_ae e3]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  -- convergence
  have hrad : Tendsto (fun m => (bump a ha m).rOut) atTop (𝓝 0) := rad_tendsto a
  have t0 := MeasureTheory.tendsto_eLpNorm_sub_normed_convolution (p := 2) (by norm_num)
    (by norm_num) (bump a ha) hrad g hgL2
  have ti : ∀ i : Fin 3, Tendsto (fun m => eLpNorm (G i - ρ m ⋆[lsmul ℝ ℝ, volume] G i) 2
      volume) atTop (𝓝 0) := fun i =>
    MeasureTheory.tendsto_eLpNorm_sub_normed_convolution (p := 2) (by norm_num)
      (by norm_num) (bump a ha) hrad (G i) (hGL2 i)
  have tall := enn_tendsto _ _ t0 ti
  have hle : ∀ m, sobolevNorm 1 2 Omega (g - ψ m) ≤
      (eLpNorm (g - ρ m ⋆[lsmul ℝ ℝ, volume] g) 2 volume ^ (2 : ℝ) +
        ∑ i, eLpNorm (G i - ρ m ⋆[lsmul ℝ ℝ, volume] G i) 2 volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro m
    rw [sobolevNorm_eq _ (hmemd m)]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply add_le_add (ENNReal.rpow_le_rpow (hb0 m) (by norm_num))
    exact Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hbi m i) (by norm_num)
  have tlim : Tendsto (fun m => sobolevNorm 1 2 Omega (g - ψ m)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tall (fun m => zero_le) hle
  obtain ⟨m, hm⟩ := (tlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨ψ m, hψtest m, hm⟩

end T5G


namespace T5H

open HunterPDE.Regularity Filter Topology

/-- The hat function `hat n k` on the cell `[p/n, (p+1)/n]`. -/
noncomputable def lc (n p k : ℕ) (t : ℝ) : ℝ :=
  if k = p then (p : ℝ) + 1 - n * t else if k = p + 1 then n * t - p else 0

/-- Its slope. -/
noncomputable def dl (n p k : ℕ) : ℝ :=
  if k = p then -(n : ℝ) else if k = p + 1 then (n : ℝ) else 0

lemma hat_cell (n p k : ℕ) (t : ℝ) (h1 : (p : ℝ) ≤ n * t) (h2 : (n : ℝ) * t ≤ p + 1) :
    hat n k t = lc n p k t := by
  unfold hat lc
  split_ifs with hk1 hk2
  · subst hk1
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  · subst hk2
    push_cast
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  · apply max_eq_left
    have : (k : ℝ) + 1 ≤ p ∨ (p : ℝ) + 2 ≤ k := by
      rcases Nat.lt_or_ge k p with h | h
      · left; exact_mod_cast h
      · right
        have : p + 2 ≤ k := by omega
        exact_mod_cast this
    rcases this with h | h
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith

lemma hat_nonneg (n k : ℕ) (t : ℝ) : 0 ≤ hat n k t := le_max_left _ _

lemma hat_ne_zero (n k : ℕ) (t : ℝ) (h : hat n k t ≠ 0) : |(n : ℝ) * t - k| < 1 := by
  unfold hat at h
  by_contra hc
  push Not at hc
  apply h
  exact max_eq_left (by linarith)

lemma hat_le_one (n k : ℕ) (t : ℝ) : hat n k t ≤ 1 := by
  unfold hat; apply max_le (by norm_num); linarith [abs_nonneg ((n : ℝ) * t - k)]

/-- Cell index of a point of `[0,1]`. -/
lemma cell_exists (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ p : ℕ, p + 1 ≤ n ∧ (p : ℝ) ≤ n * t ∧ (n : ℝ) * t ≤ p + 1 := by
  by_cases ht : (n : ℝ) * t < n
  · refine ⟨⌊(n : ℝ) * t⌋₊, ?_, Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
    have : ⌊(n : ℝ) * t⌋₊ < n := (Nat.floor_lt (by positivity)).mpr ht
    omega
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · have : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
      rw [this]
      have : (n : ℝ) * t ≥ n := by linarith
      linarith
    · have : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
      rw [this]
      have : (n : ℝ) * t ≤ n := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      linarith

lemma two_terms (n p : ℕ) (hp : p + 1 ≤ n) (F : ℕ → ℝ) (hF : ∀ k, k ≠ p → k ≠ p + 1 → F k = 0) :
    ∑ k : Fin (n + 1), F k = F p + F (p + 1) := by
  rw [Finset.sum_eq_add (⟨p, by omega⟩ : Fin (n + 1)) ⟨p + 1, by omega⟩
    (by simp [Fin.ext_iff])]
  · intro c _ hc
    apply hF
    · intro h; apply hc.1; ext; simp [h]
    · intro h; apply hc.2; ext; simp [h]
  · simp
  · simp

lemma sum_hat (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∑ k : Fin (n + 1), hat n k t = 1 ∧ ∑ k : Fin (n + 1), hat n k t * (k : ℝ) = n * t := by
  obtain ⟨p, hp, hp1, hp2⟩ := cell_exists n hn t h0 h1
  have hc : ∀ k : ℕ, hat n k t = lc n p k t := fun k => hat_cell n p k t hp1 hp2
  constructor
  · simp only [hc]
    rw [two_terms n p hp (fun k => lc n p k t) (fun k h1 h2 => by simp [lc, h1, h2])]
    simp [lc]
    try ring
  · simp only [hc]
    rw [two_terms n p hp (fun k => lc n p k t * k) (fun k h1 h2 => by simp [lc, h1, h2])]
    simp [lc]
    try ring

lemma sum_dl (n p : ℕ) (hp : p + 1 ≤ n) :
    ∑ k : Fin (n + 1), dl n p k = 0 ∧ ∑ k : Fin (n + 1), dl n p k * (k : ℝ) = n ∧
      ∑ k : Fin (n + 1), |dl n p k| = 2 * n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [two_terms n p hp (fun k => dl n p k) (fun k h1 h2 => by simp [dl, h1, h2])]
    simp [dl]
  · rw [two_terms n p hp (fun k => dl n p k * k) (fun k h1 h2 => by simp [dl, h1, h2])]
    simp [dl]
    try ring
  · rw [two_terms n p hp (fun k => |dl n p k|) (fun k h1 h2 => by simp [dl, h1, h2])]
    simp [dl]; ring

lemma hasDerivAt_hat (n p k : ℕ) (t : ℝ) (h1 : (p : ℝ) < n * t) (h2 : (n : ℝ) * t < p + 1) :
    HasDerivAt (hat n k) (dl n p k) t := by
  have hev : hat n k =ᶠ[𝓝 t] lc n p k := by
    have ho : IsOpen {s : ℝ | (p : ℝ) < n * s ∧ (n : ℝ) * s < p + 1} := by
      have c : Continuous (fun s : ℝ => (n : ℝ) * s) := continuous_const.mul continuous_id
      exact (isOpen_lt continuous_const c).inter (isOpen_lt c continuous_const)
    filter_upwards [ho.mem_nhds ⟨h1, h2⟩] with s hs
    exact hat_cell n p k s hs.1.le hs.2.le
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  unfold lc dl
  split_ifs
  · simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).const_sub ((p : ℝ) + 1)
  · simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).sub_const (p : ℝ)
  · exact hasDerivAt_const t 0

lemma dl_ne_zero (n p k : ℕ) (t : ℝ) (h1 : (p : ℝ) < n * t) (h2 : (n : ℝ) * t < p + 1)
    (h : dl n p k ≠ 0) : |(n : ℝ) * t - k| < 1 := by
  unfold dl at h
  split_ifs at h with hk1 hk2
  · subst hk1; rw [abs_lt]; constructor <;> linarith
  · subst hk2; push_cast; rw [abs_lt]; constructor <;> linarith
  · exact absurd rfl h

end T5H


namespace T5I

open HunterPDE.Regularity T5A T5F T5H Filter Topology

/-- Grid points `k/n`. -/
noncomputable def gp (n : ℕ) (k : Fin 3 → Fin (n + 1)) : E3 :=
  WithLp.toLp 2 (fun j => ((k j : ℕ) : ℝ) / n)

/-- Tensor-product hat weights. -/
noncomputable def wt (n : ℕ) (k : Fin 3 → Fin (n + 1)) (x : E3) : ℝ := ∏ j, hat n (k j) (x j)

/-- The trilinear interpolant on all grid nodes. -/
noncomputable def J (n : ℕ) (φ : E3 → ℝ) (x : E3) : ℝ := ∑ k, φ (gp n k) * wt n k x

lemma hat_abs_le (n m : ℕ) (r : ℝ) : |hat n m r| ≤ 1 := by
  rw [abs_of_nonneg (hat_nonneg n m r)]; exact hat_le_one n m r

lemma coord_hat_lip (n k : ℕ) (j : Fin 3) :
    LipschitzWith (n : NNReal) (fun x : E3 => hat n k (x j)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  calc dist (hat n k (x j)) (hat n k (y j)) ≤ n * dist (x j) (y j) :=
        (hat_lip n k).dist_le_mul _ _
    _ ≤ n * dist x y := mul_le_mul_of_nonneg_left (PiLp.dist_apply_le x y j) (by positivity)

lemma wt_lip (n : ℕ) (k : Fin 3 → Fin (n + 1)) : ∃ C, LipschitzWith C (wt n k) := by
  have e : wt n k = fun x => (hat n (k 0) (x 0) * hat n (k 1) (x 1)) * hat n (k 2) (x 2) := by
    funext x; simp [wt, Fin.prod_univ_three]
  rw [e]
  have h01 := lip_mul _ _ _ _ (coord_hat_lip n (k 0) 0) (coord_hat_lip n (k 1) 1)
    (fun x => hat_abs_le _ _ _) (fun x => hat_abs_le _ _ _)
  refine ⟨_, lip_mul _ _ _ _ h01 (coord_hat_lip n (k 2) 2) (fun x => ?_)
    (fun x => hat_abs_le _ _ _)⟩
  rw [abs_mul]
  have := hat_abs_le n (k 0) (x 0)
  have := hat_abs_le n (k 1) (x 1)
  nlinarith [abs_nonneg (hat n (k 0) (x 0)), abs_nonneg (hat n (k 1) (x 1))]

lemma wt_nonneg (n : ℕ) (k : Fin 3 → Fin (n + 1)) (x : E3) : 0 ≤ wt n k x :=
  Finset.prod_nonneg fun j _ => hat_nonneg _ _ _

lemma lip_sum {ι : Type*} (s : Finset ι) (f : ι → E3 → ℝ) (K : ι → NNReal)
    (h : ∀ i, LipschitzWith (K i) (f i)) :
    LipschitzWith (∑ i ∈ s, K i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LipschitzWith.const (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

lemma J_lip (n : ℕ) (φ : E3 → ℝ) : ∃ C, LipschitzWith C (J n φ) := by
  choose C hC using wt_lip n
  have hterm : ∀ k, LipschitzWith (‖φ (gp n k)‖₊ * C k) (fun x => φ (gp n k) * wt n k x) := by
    intro k
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    have h1 := (hC k).dist_le_mul x y
    rw [Real.dist_eq] at h1
    push_cast
    rw [Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  exact ⟨_, lip_sum Finset.univ _ _ hterm⟩

/-- Partition of unity on the closed cube. -/
lemma sum_wt (n : ℕ) (hn : 1 ≤ n) (x : E3) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    ∑ k, wt n k x = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (fun j (a : Fin (n + 1)) => hat n a (x j))]
  exact Finset.prod_eq_one fun j _ => (sum_hat n hn (x j) (hx j).1 (hx j).2).1

lemma wt_ne_zero (n : ℕ) (hn : 1 ≤ n) (k : Fin 3 → Fin (n + 1)) (x : E3) (h : wt n k x ≠ 0)
    (j : Fin 3) : |x j - ((k j : ℕ) : ℝ) / n| < 1 / n := by
  have hj : hat n (k j) (x j) ≠ 0 := by
    intro h0; apply h; unfold wt; exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  have := hat_ne_zero n (k j) (x j) hj
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show x j - ((k j : ℕ) : ℝ) / n = ((n : ℝ) * x j - (k j : ℕ)) / n by field_simp,
    abs_div, abs_of_pos hnpos]
  exact div_lt_div_of_pos_right this hnpos

lemma norm_sub_gp (n : ℕ) (hn : 1 ≤ n) (k : Fin 3 → Fin (n + 1)) (x : E3)
    (h : ∀ j, |x j - ((k j : ℕ) : ℝ) / n| < 1 / n) : ‖x - gp n k‖ ≤ 2 / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [EuclideanSpace.norm_eq]
  have hb : ∀ j, ‖(x - gp n k) j‖ ^ 2 ≤ (1 / n) ^ 2 := by
    intro j
    simp only [gp, PiLp.sub_apply, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
    have := h j
    have h0 : 0 ≤ |x j - ((k j : ℕ) : ℝ) / n| := abs_nonneg _
    nlinarith [sq_abs (x j - ((k j : ℕ) : ℝ) / n)]
  calc Real.sqrt (∑ j, ‖(x - gp n k) j‖ ^ 2) ≤ Real.sqrt (∑ _j : Fin 3, (1 / (n : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hb j)
    _ = Real.sqrt 3 * (1 / n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
        norm_num
    _ ≤ 2 * (1 / n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
    _ = 2 / n := by ring

end T5I


namespace T5I

open HunterPDE.Regularity T5A T5F T5H Filter Topology

lemma test_box (φ : E3 → ℝ) (hφ : IsTestFunction Omega φ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ tsupport φ ⊆ box δ := by
  set d : E3 → ℝ := fun x => min (min (min (x 0) (1 - x 0)) (min (x 1) (1 - x 1)))
    (min (x 2) (1 - x 2)) with hd
  have hdc : Continuous d := by
    simp only [hd]
    fun_prop
  have hdpos : ∀ x ∈ Omega, 0 < d x := by
    intro x hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp only [hd, lt_min_iff]
    refine ⟨⟨⟨h0.1, by linarith [h0.2]⟩, ⟨h1.1, by linarith [h1.2]⟩⟩, ⟨h2.1, by linarith [h2.2]⟩⟩
  have hbox : ∀ δ x, δ ≤ d x → x ∈ box δ := by
    intro δ x h j
    simp only [hd, le_min_iff] at h
    fin_cases j
    · show δ ≤ x 0 ∧ x 0 ≤ 1 - δ
      exact ⟨h.1.1.1, by linarith [h.1.1.2]⟩
    · show δ ≤ x 1 ∧ x 1 ≤ 1 - δ
      exact ⟨h.1.2.1, by linarith [h.1.2.2]⟩
    · show δ ≤ x 2 ∧ x 2 ≤ 1 - δ
      exact ⟨h.2.1, by linarith [h.2.2]⟩
  rcases (tsupport φ).eq_empty_or_nonempty with he | hne
  · exact ⟨1 / 4, by norm_num, le_rfl, by rw [he]; exact Set.empty_subset _⟩
  · obtain ⟨x0, hx0, hmin⟩ := hφ.2.1.isCompact.exists_isMinOn hne hdc.continuousOn
    refine ⟨min (d x0) (1 / 4), lt_min (hdpos x0 (hφ.2.2 hx0)) (by norm_num), min_le_right _ _,
      fun x hx => hbox _ x ((min_le_left _ _).trans (hmin hx))⟩

lemma J_supp (n : ℕ) (hn : 1 ≤ n) (φ : E3 → ℝ) (δ : ℝ) (hδ : tsupport φ ⊆ box δ)
    (hnδ : 1 / (n : ℝ) ≤ δ / 2) : Function.support (J n φ) ⊆ box (δ / 2) := by
  intro x hx
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hφk : φ (gp n k) ≠ 0 := left_ne_zero_of_mul hk
  have hwk : wt n k x ≠ 0 := right_ne_zero_of_mul hk
  have hgk := hδ (subset_tsupport φ hφk)
  intro j
  have h1 := wt_ne_zero n hn k x hwk j
  have h2 := hgk j
  simp only [gp, PiLp.toLp_apply] at h2
  rw [abs_lt] at h1
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Coefficients of the local affine form of a hat function. -/
noncomputable def cf (n p k : ℕ) (e : Fin 2) : ℝ :=
  if (e : ℕ) = 0 then (if k = p then (p : ℝ) + 1 else if k = p + 1 then -(p : ℝ) else 0)
  else (if k = p then -(n : ℝ) else if k = p + 1 then (n : ℝ) else 0)

lemma lc_eq (n p k : ℕ) (t : ℝ) : lc n p k t = ∑ e : Fin 2, cf n p k e * t ^ (e : ℕ) := by
  rw [Fin.sum_univ_two]
  simp only [cf, lc, Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false, pow_zero,
    pow_one, mul_one]
  split_ifs <;> ring

lemma J_trilinear (n : ℕ) (hn : 1 ≤ n) (φ : E3 → ℝ) (p : Fin 3 → Fin n) :
    ∃ c : (Fin 3 → Fin 2) → ℝ, ∀ x ∈ closedCell n p,
      J n φ x = ∑ s, c s * ∏ i, (x i) ^ (s i : ℕ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun s => ∑ k, φ (gp n k) * ∏ j, cf n (p j) (k j) (s j), fun x hx => ?_⟩
  have hw : ∀ k, wt n k x = ∑ s : Fin 3 → Fin 2,
      (∏ j, cf n (p j) (k j) (s j)) * ∏ i, (x i) ^ (s i : ℕ) := by
    intro k
    unfold wt
    have : ∀ j, hat n (k j) (x j) = ∑ e : Fin 2, cf n (p j) (k j) e * (x j) ^ (e : ℕ) := by
      intro j
      have h1 := (hx j).1
      have h2 := (hx j).2
      rw [div_le_iff₀ hnpos] at h1
      rw [le_div_iff₀ hnpos] at h2
      rw [hat_cell n (p j) (k j) (x j) (by linarith) (by linarith), lc_eq]
    simp only [this]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib]
  simp only [J, hw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma J_val (n : ℕ) (hn : 1 ≤ n) (φ : E3 → ℝ) (L : NNReal) (hφ : LipschitzWith L φ) (x : E3)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) : |φ x - J n φ x| ≤ 2 * L / n := by
  have hsum := sum_wt n hn x hx
  have e : φ x - J n φ x = ∑ k, wt n k x * (φ x - φ (gp n k)) := by
    unfold J
    have : ∑ k, wt n k x * (φ x - φ (gp n k)) =
        φ x * ∑ k, wt n k x - ∑ k, φ (gp n k) * wt n k x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hsum, mul_one]
  rw [e]
  calc |∑ k, wt n k x * (φ x - φ (gp n k))| ≤ ∑ k, |wt n k x * (φ x - φ (gp n k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, wt n k x * (2 * L / n) := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_of_nonneg (wt_nonneg n k x)]
        by_cases hk : wt n k x = 0
        · rw [hk]; simp
        · apply mul_le_mul_of_nonneg_left _ (wt_nonneg n k x)
          have := norm_sub_gp n hn k x (wt_ne_zero n hn k x hk)
          calc |φ x - φ (gp n k)| = dist (φ x) (φ (gp n k)) := (Real.dist_eq _ _).symm
            _ ≤ L * dist x (gp n k) := hφ.dist_le_mul _ _
            _ = L * ‖x - gp n k‖ := by rw [dist_eq_norm]
            _ ≤ L * (2 / n) := mul_le_mul_of_nonneg_left this L.coe_nonneg
            _ = 2 * L / n := by ring
    _ = 2 * L / n := by rw [← Finset.sum_mul, hsum, one_mul]

end T5I


namespace T5J

open HunterPDE.Regularity T5A T5F T5H T5I Filter Topology

lemma taylor (φ : E3 → ℝ) (hd : Differentiable ℝ φ) (L₂ : NNReal)
    (hL : LipschitzWith L₂ (fderiv ℝ φ)) (x y : E3) :
    |φ y - φ x - fderiv ℝ φ x (y - x)| ≤ L₂ * ‖y - x‖ ^ 2 := by
  set h : E3 → ℝ := fun z => φ z - fderiv ℝ φ x z with hh
  have hhd : ∀ z, HasFDerivAt h (fderiv ℝ φ z - fderiv ℝ φ x) z := fun z =>
    (hd z).hasFDerivAt.sub (fderiv ℝ φ x).hasFDerivAt
  have hbound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ φ z - fderiv ℝ φ x‖ ≤ L₂ * ‖y - x‖ := by
    intro z hz
    have h1 := hL.dist_le_mul z x
    rw [dist_eq_norm] at h1
    rw [segment_eq_image'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ L₂.coe_nonneg)
    rw [dist_eq_norm]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have key := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hhd z).hasFDerivWithinAt) hbound (left_mem_segment ℝ x y)
    (right_mem_segment ℝ x y)
  have e : h y - h x = φ y - φ x - fderiv ℝ φ x (y - x) := by
    simp only [hh, map_sub]; ring
  rw [← e, ← Real.norm_eq_abs]
  calc ‖h y - h x‖ ≤ L₂ * ‖y - x‖ * ‖y - x‖ := key
    _ = L₂ * ‖y - x‖ ^ 2 := by ring

section
variable (n : ℕ) (x : E3) (p : Fin 3 → ℕ) (i : Fin 3)

/-- The `i`-th partial derivative weights on a cell. -/
noncomputable def Dw (k : Fin 3 → Fin (n + 1)) : ℝ :=
  ∏ j, (if j = i then dl n (p j) (k j) else hat n (k j) (x j))

lemma sum_prod_eq (F : Fin 3 → ℕ → ℝ) :
    ∑ k : Fin 3 → Fin (n + 1), ∏ j, F j (k j) = ∏ j, ∑ a : Fin (n + 1), F j a := by
  rw [Fintype.prod_sum]

variable (hn : 1 ≤ n) (hp : ∀ j, p j + 1 ≤ n) (hx1 : ∀ j, (p j : ℝ) < n * x j)
  (hx2 : ∀ j, (n : ℝ) * x j < p j + 1)
include hn hp hx1 hx2

lemma x_unit (j : Fin 3) : 0 ≤ x j ∧ x j ≤ 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have a1 := hx1 j
  have a2 := hx2 j
  have b : ((p j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hp j
  have c : (0 : ℝ) ≤ p j := Nat.cast_nonneg _
  constructor
  · by_contra h; push Not at h; nlinarith
  · by_contra h; push Not at h; nlinarith

lemma sum_Dw : ∑ k, Dw n x p i k = 0 := by
  unfold Dw
  rw [sum_prod_eq n (fun j a => if j = i then dl n (p j) a else hat n a (x j))]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [if_pos rfl]
  exact (sum_dl n (p i) (hp i)).1

lemma sum_abs_Dw : ∑ k, |Dw n x p i k| = 2 * n := by
  unfold Dw
  simp only [Finset.abs_prod]
  rw [sum_prod_eq n (fun j a => |if j = i then dl n (p j) a else hat n a (x j)|)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  rw [(sum_dl n (p i) (hp i)).2.2]
  rw [Finset.prod_eq_one, mul_one]
  intro j hj
  simp only [if_neg (Finset.ne_of_mem_erase hj)]
  simp only [abs_of_nonneg (hat_nonneg _ _ _)]
  exact (sum_hat n hn (x j) (x_unit n x p hn hp hx1 hx2 j).1
    (x_unit n x p hn hp hx1 hx2 j).2).1

lemma sum_Dw_gp : ∑ k, Dw n x p i k • gp n k = EuclideanSpace.single i 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  ext l
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, gp, smul_eq_mul]
  have e' : ∀ k : Fin 3 → Fin (n + 1), Dw n x p i k * (((k l : ℕ) : ℝ) / n) =
      ∏ j, ((if j = i then dl n (p j) (k j) else hat n (k j) (x j)) *
        (if j = l then ((k j : ℕ) : ℝ) / n else 1)) := by
    intro k
    unfold Dw
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ l, if_pos (Finset.mem_univ _)]
  simp only [e']
  rw [sum_prod_eq n (fun j a => (if j = i then dl n (p j) a else hat n a (x j)) *
    (if j = l then (a : ℝ) / n else 1))]
  by_cases hli : l = i
  · subst hli
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [↓reduceIte]
    have h1 : ∑ a : Fin (n + 1), dl n (p l) a * ((a : ℕ) / (n : ℝ)) = 1 := by
      have := (sum_dl n (p l) (hp l)).2.1
      rw [show ∑ a : Fin (n + 1), dl n (p l) a * ((a : ℕ) / (n : ℝ)) =
        (∑ a : Fin (n + 1), dl n (p l) a * (a : ℕ)) / n by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => by ring]
      rw [this]; field_simp
    rw [h1, one_mul, EuclideanSpace.single_apply, if_pos rfl]
    apply Finset.prod_eq_one
    intro j hj
    have hj' := Finset.ne_of_mem_erase hj
    simp only [if_neg hj', mul_one]
    exact (sum_hat n hn (x j) (x_unit n x p hn hp hx1 hx2 j).1
      (x_unit n x p hn hp hx1 hx2 j).2).1
  · rw [EuclideanSpace.single_apply, if_neg hli]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [↓reduceIte, if_neg (Ne.symm hli), mul_one]
    exact (sum_dl n (p i) (hp i)).1

end

end T5J


namespace T5J

open HunterPDE.Regularity T5A T5F T5H T5I Filter Topology

lemma near_of (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (k : ℕ) (h : |(n : ℝ) * t - k| < 1) :
    |t - (k : ℝ) / n| < 1 / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show t - (k : ℝ) / n = ((n : ℝ) * t - k) / n by field_simp, abs_div, abs_of_pos hnpos]
  exact div_lt_div_of_pos_right h hnpos

lemma J_hasDeriv (n : ℕ) (φ : E3 → ℝ) (x : E3) (p : Fin 3 → ℕ) (i : Fin 3)
    (hx1 : ∀ j, (p j : ℝ) < n * x j) (hx2 : ∀ j, (n : ℝ) * x j < p j + 1) :
    HasDerivAt (fun t : ℝ => J n φ (x + t • EuclideanSpace.single i 1))
      (∑ k, φ (gp n k) * Dw n x p i k) 0 := by
  unfold J
  apply HasDerivAt.fun_sum
  intro k _
  set C := ∏ j ∈ Finset.univ.erase i, hat n (k j) (x j) with hC
  have e : (fun t : ℝ => φ (gp n k) * wt n k (x + t • EuclideanSpace.single i 1)) =
      fun t => φ (gp n k) * (hat n (k i) (x i + t) * C) := by
    funext t
    congr 1
    unfold wt
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hji]
  rw [e]
  have hd : HasDerivAt (fun t => hat n (k i) (x i + t)) (dl n (p i) (k i)) 0 := by
    have := hasDerivAt_hat n (p i) (k i) (x i) (hx1 i) (hx2 i)
    rw [← add_zero (x i)] at this
    exact this.comp_const_add (x i) 0
  have hDw : Dw n x p i k = dl n (p i) (k i) * C := by
    unfold Dw
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [hDw]
  exact (hd.mul_const C).const_mul (φ (gp n k))

lemma J_der (n : ℕ) (hn : 1 ≤ n) (φ : E3 → ℝ) (hφd : Differentiable ℝ φ) (L₂ : NNReal)
    (hL : LipschitzWith L₂ (fderiv ℝ φ)) (x : E3) (p : Fin 3 → ℕ) (i : Fin 3)
    (hp : ∀ j, p j + 1 ≤ n) (hx1 : ∀ j, (p j : ℝ) < n * x j)
    (hx2 : ∀ j, (n : ℝ) * x j < p j + 1) :
    |lineDeriv ℝ (J n φ) x (EuclideanSpace.single i 1) -
      fderiv ℝ φ x (EuclideanSpace.single i 1)| ≤ 8 * L₂ / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hld : lineDeriv ℝ (J n φ) x (EuclideanSpace.single i 1) =
      ∑ k, φ (gp n k) * Dw n x p i k := by
    unfold lineDeriv; exact (J_hasDeriv n φ x p i hx1 hx2).deriv
  rw [hld]
  set L := fderiv ℝ φ x with hLdef
  have hLe : L (EuclideanSpace.single i 1) = ∑ k, Dw n x p i k * L (gp n k) := by
    rw [← sum_Dw_gp n x p i hn hp hx1 hx2, map_sum]
    simp only [map_smul, smul_eq_mul]
  have h0 : ∑ k, Dw n x p i k * (φ x - L x) = 0 := by
    rw [← Finset.sum_mul, sum_Dw n x p i hn hp hx1 hx2, zero_mul]
  have e : ∑ k, φ (gp n k) * Dw n x p i k - L (EuclideanSpace.single i 1) =
      ∑ k, Dw n x p i k * (φ (gp n k) - φ x - L (gp n k - x)) := by
    have : ∀ k, Dw n x p i k * (φ (gp n k) - φ x - L (gp n k - x)) =
        φ (gp n k) * Dw n x p i k - Dw n x p i k * (φ x - L x) - Dw n x p i k * L (gp n k) := by
      intro k; rw [map_sub]; ring
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      h0, hLe, sub_zero]
  rw [e]
  have hterm : ∀ k, |Dw n x p i k * (φ (gp n k) - φ x - L (gp n k - x))| ≤
      |Dw n x p i k| * (4 * L₂ / n ^ 2) := by
    intro k
    rw [abs_mul]
    by_cases hk : Dw n x p i k = 0
    · rw [hk]; simp
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hnear : ∀ j, |x j - ((k j : ℕ) : ℝ) / n| < 1 / n := by
      intro j
      have hf : (if j = i then dl n (p j) (k j) else hat n (k j) (x j)) ≠ 0 := by
        intro h0; apply hk; unfold Dw; exact Finset.prod_eq_zero (Finset.mem_univ j) h0
      apply near_of n hn
      by_cases hji : j = i
      · rw [if_pos hji] at hf
        exact dl_ne_zero n (p j) (k j) (x j) (hx1 j) (hx2 j) hf
      · rw [if_neg hji] at hf
        exact hat_ne_zero n (k j) (x j) hf
    have hdist := norm_sub_gp n hn k x hnear
    have ht := taylor φ hφd L₂ hL x (gp n k)
    rw [norm_sub_rev] at hdist
    calc |φ (gp n k) - φ x - L (gp n k - x)| ≤ L₂ * ‖gp n k - x‖ ^ 2 := ht
      _ ≤ L₂ * (2 / n) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ L₂.coe_nonneg
          exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
      _ = 4 * L₂ / n ^ 2 := by ring
  calc |∑ k, Dw n x p i k * (φ (gp n k) - φ x - L (gp n k - x))|
      ≤ ∑ k, |Dw n x p i k * (φ (gp n k) - φ x - L (gp n k - x))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |Dw n x p i k| * (4 * L₂ / n ^ 2) := Finset.sum_le_sum fun k _ => hterm k
    _ = 2 * n * (4 * L₂ / n ^ 2) := by
        rw [← Finset.sum_mul, sum_abs_Dw n x p i hn hp hx1 hx2]
    _ = 8 * L₂ / n := by field_simp; ring

end T5J


namespace T5K

open HunterPDE.Regularity T5A T5B T5C T5D T5F T5G T5H T5I T5J Filter Topology
open scoped ContDiff

lemma hyperplane_null (j : Fin 3) (c : ℝ) : volume {x : E3 | x j = c} = 0 := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : {x : E3 | x j = c} = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      {y : Fin 3 → ℝ | y j = c} := by
    ext x; simp
  rw [hs, hm.measure_preimage (MeasurableSet.nullMeasurableSet
    (measurableSet_eq_fun (measurable_pi_apply j) measurable_const))]
  rw [volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) j c

lemma good_ae (n : ℕ) (hn : 1 ≤ n) : ∀ᵐ x ∂(volume.restrict Omega), ∃ p : Fin 3 → ℕ,
    (∀ j, p j + 1 ≤ n) ∧ (∀ j, (p j : ℝ) < n * x j) ∧ (∀ j, (n : ℝ) * x j < p j + 1) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hae : ∀ᵐ x ∂(volume : Measure E3), ∀ j : Fin 3, ∀ k : Fin (n + 1),
      x j ≠ ((k : ℕ) : ℝ) / n := by
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro k
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact hyperplane_null j _
  rw [ae_restrict_iff' measurableSet_Omega]
  filter_upwards [hae] with x hx hxΩ
  refine ⟨fun j => ⌊(n : ℝ) * x j⌋₊, fun j => ?_, fun j => ?_, fun j => Nat.lt_floor_add_one _⟩
  · show ⌊(n : ℝ) * x j⌋₊ + 1 ≤ n
    have h1 : (n : ℝ) * x j < n := by
      have := (hxΩ j).2; nlinarith
    have : ⌊(n : ℝ) * x j⌋₊ < n := (Nat.floor_lt (by nlinarith [(hxΩ j).1])).mpr h1
    omega
  · have hle : (⌊(n : ℝ) * x j⌋₊ : ℝ) ≤ n * x j := Nat.floor_le (by nlinarith [(hxΩ j).1])
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 : (n : ℝ) * x j < n := by
        have := (hxΩ j).2; nlinarith
      have hlt : ⌊(n : ℝ) * x j⌋₊ < n + 1 := by
        have : ⌊(n : ℝ) * x j⌋₊ < n := (Nat.floor_lt (by nlinarith [(hxΩ j).1])).mpr h1
        omega
      apply hx j ⟨_, hlt⟩
      simp only
      rw [h]; field_simp

lemma eLp_bound (f : E3 → ℝ) (C : ℝ) (hf : ∀ᵐ x ∂(volume.restrict Omega), |f x| ≤ C) :
    eLpNorm f 2 (volume.restrict Omega) ≤
      (volume Omega) ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal C := by
  have := eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict Omega) (f := f) (C := C)
    (by filter_upwards [hf] with x hx; rwa [Real.norm_eq_abs])
  rwa [Measure.restrict_apply_univ] at this

lemma tendsto_bound (M : ENNReal) (hM : M ≠ ⊤) (c : ℝ) :
    Tendsto (fun n : ℕ => M * ENNReal.ofReal (c / n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (c / n)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at this
    exact this
  have := ENNReal.Tendsto.const_mul h2 (Or.inr hM)
  simpa using this

end T5K


namespace T5K

open HunterPDE.Regularity T5A T5B T5C T5D T5F T5G T5H T5I T5J Filter Topology
open scoped ContDiff

lemma test_lip (φ : E3 → ℝ) (hφ : IsTestFunction Omega φ) :
    (∃ L, LipschitzWith L φ) ∧ Differentiable ℝ φ ∧ ∃ L₂, LipschitzWith L₂ (fderiv ℝ φ) := by
  obtain ⟨hs, hc, -⟩ := hφ
  refine ⟨hs.lipschitzWith_of_hasCompactSupport hc (by simp), hs.differentiable (by simp), ?_⟩
  have hs' : ContDiff ℝ ∞ (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.mp hs).2
  exact hs'.lipschitzWith_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ)) (by simp)

lemma interp_conv (φ : E3 → ℝ) (hφ : IsTestFunction Omega φ) :
    (∀ᶠ n in atTop, J n φ ∈ FESpace n) ∧
      Tendsto (fun n => sobolevNorm 1 2 Omega (φ - J n φ)) atTop (𝓝 0) := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := test_box φ hφ
  obtain ⟨⟨Lφ, hLφ⟩, hφd, ⟨L₂, hL₂⟩⟩ := test_lip φ hφ
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 / (n : ℝ) ≤ δ / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
    refine ⟨hn1, ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have h2 : 2 / δ < n := lt_of_lt_of_le hN hnN
    rw [div_lt_iff₀ hδ0] at h2
    rw [div_le_iff₀ hnpos]
    linarith
  have hφsupp : Function.support φ ⊆ box (δ / 2) := fun x hx =>
    box_mono δ (δ / 2) (by linarith) (hδ (subset_tsupport φ hx))
  set M : ENNReal := (volume Omega) ^ (2 : ENNReal).toReal⁻¹ with hM
  have hMt : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) volume_Omega
  have key : ∀ n : ℕ, 1 ≤ n → 1 / (n : ℝ) ≤ δ / 2 → J n φ ∈ FESpace n ∧
      sobolevNorm 1 2 Omega (φ - J n φ) ≤
        ((M * ENNReal.ofReal (2 * Lφ / n)) ^ (2 : ℝ) +
          ∑ _i : Fin 3, (M * ENNReal.ofReal (8 * L₂ / n)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro n hn hnδ
    obtain ⟨CJ, hCJ⟩ := J_lip n φ
    have hsuppJ := J_supp n hn φ δ hδ hnδ
    have hH10 : H10 (J n φ) := h10_of_lip _ CJ hCJ (δ / 2) (by linarith) hsuppJ
    refine ⟨⟨hH10, J_trilinear n hn φ⟩, ?_⟩
    have hdl : LipschitzWith (Lφ + CJ) (φ - J n φ) := hLφ.sub hCJ
    have hds : Function.support (φ - J n φ) ⊆ box (δ / 2) := fun x hx => by
      by_cases h1 : φ x = 0
      · have : J n φ x ≠ 0 := by intro h2; apply hx; simp [h1, h2]
        exact hsuppJ this
      · exact hφsupp h1
    have hmem := (lip_facts _ _ hdl (δ / 2) (by linarith) hds).2.2.2.2
    rw [sobolevNorm_eq _ hmem]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply add_le_add
    · apply ENNReal.rpow_le_rpow _ (by norm_num)
      apply eLp_bound
      refine ae_restrict_of_forall_mem measurableSet_Omega fun x hx => ?_
      have := J_val n hn φ Lφ hLφ x fun j => ⟨(hx j).1.le, (hx j).2.le⟩
      simpa using this
    · refine Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow ?_ (by norm_num)
      have hw : HasWeakDeriv Omega (Pi.single i 1) (φ - J n φ)
          ((fun x => lineDeriv ℝ φ x (EuclideanSpace.single i 1)) -
            fun x => lineDeriv ℝ (J n φ) x (EuclideanSpace.single i 1)) :=
        hwd_sub _ _ _ _ i (hasWeakDeriv_lip Omega φ hLφ i) (hasWeakDeriv_lip Omega _ hCJ i)
      have e1 := weakDeriv_ae_eq Omega isOpen_Omega _ _ _ hw
      unfold wpartial
      rw [eLpNorm_congr_ae e1]
      apply eLp_bound
      filter_upwards [good_ae n hn] with x hx
      obtain ⟨p, hp, hx1, hx2⟩ := hx
      have := J_der n hn φ hφd L₂ hL₂ x p i hp hx1 hx2
      rw [Pi.sub_apply, (hφd x).lineDeriv_eq_fderiv, abs_sub_comm]
      exact this
  refine ⟨?_, ?_⟩
  · filter_upwards [hev] with n hn
    exact (key n hn.1 hn.2).1
  · have tb0 := tendsto_bound M hMt (2 * Lφ)
    have tb := fun _i : Fin 3 => tendsto_bound M hMt (8 * L₂)
    have tall := enn_tendsto _ _ tb0 tb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tall
      (Eventually.of_forall fun n => zero_le) ?_
    filter_upwards [hev] with n hn
    exact (key n hn.1 hn.2).2

end T5K


namespace T5L

open HunterPDE.Regularity T5A T5B T5C T5D T5E T5F T5G T5H T5I T5J T5K Filter Topology

lemma memW_sub (f g : E3 → ℝ) (hf : MemW 1 2 Omega f) (hg : MemW 1 2 Omega g) :
    MemW 1 2 Omega (f - g) := by
  have := hwd0_add f ((-1 : ℝ) • g) hf (hwd0_smul g (-1) hg)
  have e : f + (-1 : ℝ) • g = f - g := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  rwa [e] at this

lemma sobolevNorm_eq_ofReal (f : E3 → ℝ) (hf : MemW 1 2 Omega f) :
    sobolevNorm 1 2 Omega f = ENNReal.ofReal (normH1 f) := by
  unfold normH1
  rw [ENNReal.ofReal_toReal]
  rw [sobolevNorm_eq f hf]
  apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
  apply ENNReal.add_ne_top.mpr ⟨?_, ENNReal.sum_ne_top.mpr fun i _ => ?_⟩
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (memW_L2 f hf).2.2.ne
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (memW_grad f hf i).2.2.ne

lemma nL2_add (u v : E3 → ℝ) (hu : MemLp u 2 (volume.restrict Omega))
    (hv : MemLp v 2 (volume.restrict Omega)) : nL2 (u + v) ≤ nL2 u + nL2 v := by
  unfold nL2
  have h := eLpNorm_add_le hu.aestronglyMeasurable hv.aestronglyMeasurable
    (by norm_num : (1 : ENNReal) ≤ 2)
  rw [← ENNReal.toReal_add hu.2.ne hv.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.2.ne, hv.2.ne⟩) h

lemma mink4 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1)
    (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (h0 : c0 ≤ a0 + b0) (h1 : c1 ≤ a1 + b1) (h2 : c2 ≤ a2 + b2) (h3 : c3 ≤ a3 + b3) :
    Real.sqrt (c0 ^ 2 + (c1 ^ 2 + c2 ^ 2 + c3 ^ 2)) ≤
      Real.sqrt (a0 ^ 2 + (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) +
        Real.sqrt (b0 ^ 2 + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) := by
  have hcs := cs4 a0 a1 a2 a3 b0 b1 b2 b3 ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  set A := a0 ^ 2 + (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)
  set B := b0 ^ 2 + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e : (Real.sqrt A + Real.sqrt B) ^ 2 = A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
    rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
  rw [e]
  have q0 : c0 ^ 2 ≤ (a0 + b0) ^ 2 := pow_le_pow_left₀ hc0 h0 2
  have q1 : c1 ^ 2 ≤ (a1 + b1) ^ 2 := pow_le_pow_left₀ hc1 h1 2
  have q2 : c2 ^ 2 ≤ (a2 + b2) ^ 2 := pow_le_pow_left₀ hc2 h2 2
  have q3 : c3 ^ 2 ≤ (a3 + b3) ^ 2 := pow_le_pow_left₀ hc3 h3 2
  nlinarith

lemma normH1_add (F G : E3 → ℝ) (hF : MemW 1 2 Omega F) (hG : MemW 1 2 Omega G) :
    normH1 (F + G) ≤ normH1 F + normH1 G := by
  have hFG := hwd0_add F G hF hG
  rw [normH1_eq _ hFG, normH1_eq F hF, normH1_eq G hG]
  have h0 : nL2 (F + G) ≤ nL2 F + nL2 G := nL2_add F G (memW_L2 F hF).2 (memW_L2 G hG).2
  have hi : ∀ i, nL2 (wpartial i (F + G)) ≤ nL2 (wpartial i F) + nL2 (wpartial i G) := by
    intro i
    have e : nL2 (wpartial i (F + G)) = nL2 (wpartial i F + wpartial i G) := by
      unfold nL2; rw [eLpNorm_congr_ae (wp_add F G hF hG i)]
    rw [e]
    exact nL2_add _ _ (memW_grad F hF i).2 (memW_grad G hG i).2
  simp only [Fin.sum_univ_three]
  exact mink4 _ _ _ _ _ _ _ _ _ _ _ _ (nL2_nonneg _) (nL2_nonneg _) (nL2_nonneg _)
    (nL2_nonneg _) (nL2_nonneg _) (nL2_nonneg _) (nL2_nonneg _) (nL2_nonneg _) (nL2_nonneg _)
    (nL2_nonneg _) (nL2_nonneg _) (nL2_nonneg _) h0 (hi 0) (hi 1) (hi 2)

lemma sob_triangle (F G : E3 → ℝ) (hF : MemW 1 2 Omega F) (hG : MemW 1 2 Omega G) :
    sobolevNorm 1 2 Omega (F + G) ≤ sobolevNorm 1 2 Omega F + sobolevNorm 1 2 Omega G := by
  rw [sobolevNorm_eq_ofReal _ (hwd0_add F G hF hG), sobolevNorm_eq_ofReal F hF,
    sobolevNorm_eq_ofReal G hG, ← ENNReal.ofReal_add (normH1_nonneg _) (normH1_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (normH1_add F G hF hG)

lemma test_memW (φ : E3 → ℝ) (hφ : IsTestFunction Omega φ) : MemW 1 2 Omega φ := by
  obtain ⟨δ, hδ0, -, hδ⟩ := test_box φ hφ
  obtain ⟨⟨L, hL⟩, -, -⟩ := test_lip φ hφ
  exact (lip_facts φ L hL δ hδ0 fun x hx => hδ (subset_tsupport φ hx)).2.2.2.2

lemma approx (α : ℝ) (hα : 0 < α) (f : E3 → ℝ) (hf : H10 f) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal α)⁻¹ *
      ⨅ χ ∈ FESpace n, sobolevNorm 1 2 Omega (f - χ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => ⨅ χ ∈ FESpace n, sobolevNorm 1 2 Omega (f - χ))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨φ, hφ, hfφ⟩ := hf.2 (ε / 2) hε2
    obtain ⟨hfe, ht⟩ := interp_conv φ hφ
    have hφmem := test_memW φ hφ
    filter_upwards [hfe, ht.eventually (gt_mem_nhds hε2)] with n hn1 hn2
    calc ⨅ χ ∈ FESpace n, sobolevNorm 1 2 Omega (f - χ)
        ≤ sobolevNorm 1 2 Omega (f - J n φ) := iInf₂_le _ hn1
      _ = sobolevNorm 1 2 Omega ((f - φ) + (φ - J n φ)) := by rw [sub_add_sub_cancel]
      _ ≤ sobolevNorm 1 2 Omega (f - φ) + sobolevNorm 1 2 Omega (φ - J n φ) :=
          sob_triangle _ _ (memW_sub f φ hf.1 hφmem) (memW_sub φ (J n φ) hφmem hn1.1.1)
      _ ≤ ε / 2 + ε / 2 := add_le_add hfφ.le hn2.le
      _ = ε := ENNReal.add_halves ε
  have := ENNReal.Tendsto.const_mul h0
    (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hα).ne'))
  simpa using this

end T5L

open T5A T5D T5E T5L in
/-- **Theorem 5** (arXiv:2604.05098v2, p. 16). The weak eigenvalue problem (Problem 2), with the
bilinear forms `a`, `b` and the finite element spaces `V^h_0` of its discretization, satisfies
the Babuska-Osborn conditions (Definition 7). -/
theorem solution (data : NeutronData) : IsBabuskaOsborn (aForm data) (bForm data) := by
  have hα := alpha_pos data
  refine ⟨aForm_bilin data, ⟨data.Dmax + data.SaMax, by linarith [Dmax_pos data, SaMax_pos data],
    fun f g hf hg => aForm_bound data f g hf.1 hg.1⟩,
    ⟨min data.Dmin data.SaMin, hα, fun f hf h1 t ht => ⟨f, hf, h1, infsup data f hf.1 h1 t ht⟩⟩,
    fun g hg hne => ⟨g, hg, aForm_pos data g hg.1 hne⟩, bForm_bilin data,
    ⟨data.nuSfMax + 1, by linarith [nuSfMax_nonneg data],
      fun f g hf hg => bForm_bound data f g hf.1 hg.1⟩,
    fun _ => min data.Dmin data.SaMin, fun _ _ => hα, ?_, ?_, ?_⟩
  · intro n _ f hf h1 t ht
    exact ⟨f, hf, h1, infsup data f hf.1.1 h1 t ht⟩
  · intro n _ g hg hne
    exact ⟨g, hg, aForm_pos data g hg.1.1 hne⟩
  · intro f hf
    exact approx _ hα f hf
