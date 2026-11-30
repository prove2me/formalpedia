-- Prove2me | solution 1 for RGGThreshold.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:28:28.056227+00:00
-- url     : https://prove2.me/submissions/fefcbdf3-d2a9-4548-bc07-a1915df5300a

import Mathlib
import Definitions.hex_7c.hex_45.Def_RGGThreshold_eventF


open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBB

open RGGDetect

theorem unifSphere_isProb (d : ℕ) (hd : 1 ≤ d) : IsProbabilityMeasure (unifSphere d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  constructor
  unfold unifSphere
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun h => (Measure.toSphere_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)

noncomputable def rotS {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (y : Sph d) :
    Sph d :=
  ⟨A y, by simp⟩

theorem measurable_rotS {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Measurable (rotS A) :=
  (A.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable

theorem toSphere_rot {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.map (rotS A) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  ext s hs
  rw [Measure.map_apply (measurable_rotS A) hs, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ (measurable_rotS A hs)]
  congr 1
  have h1 : ((↑) '' (rotS A ⁻¹' s) : Set (EuclideanSpace ℝ (Fin d))) =
      A ⁻¹' ((↑) '' s) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨rotS A y, hy, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hAx : ‖A x‖ = 1 := by rw [← hyx]; simp
      have hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hAx
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have : rotS A ⟨x, hx⟩ = y := by
        apply Subtype.ext; simp [rotS, hyx]
      show rotS A ⟨x, hx⟩ ∈ s
      rw [this]; exact hy
  have h2 : Set.Ioo (0 : ℝ) 1 • (A ⁻¹' ((↑) '' s) : Set (EuclideanSpace ℝ (Fin d))) =
      A ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_preimage]
    constructor
    · rintro ⟨c, hc, z, hz, rfl⟩
      exact ⟨c, hc, A z, hz, by simp⟩
    · rintro ⟨c, hc, z, hz, hzx⟩
      refine ⟨c, hc, A.symm z, by simpa using hz, ?_⟩
      apply A.injective; simp [hzx]
  rw [h1, h2]
  exact (A.measurePreserving.measure_preimage_equiv (f := A.toMeasurableEquiv) _)

theorem unifSphere_rot {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (rotS A) (unifSphere d) (unifSphere d) := by
  refine ⟨measurable_rotS A, ?_⟩
  unfold unifSphere
  rw [Measure.map_smul, toSphere_rot]

end RGGThreshold.RBB

open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBB

open RGGDetect

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def nrmF {m : ℕ} (z : V (m + 1)) : V (m + 1) :=
  if z = 0 then EuclideanSpace.single 0 1 else ‖z‖⁻¹ • z

theorem norm_nrmF {m : ℕ} (z : V (m + 1)) : ‖nrmF z‖ = 1 := by
  unfold nrmF
  split_ifs with h
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

noncomputable def nrm {m : ℕ} (z : V (m + 1)) : Sph (m + 1) :=
  ⟨nrmF z, by simpa using norm_nrmF z⟩

theorem measurable_nrm (m : ℕ) : Measurable (nrm : V (m + 1) → Sph (m + 1)) := by
  apply Measurable.subtype_mk
  unfold nrmF
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (measurable_norm.inv).smul measurable_id

noncomputable def tl {m : ℕ} (x : V (m + 2)) : V (m + 1) :=
  WithLp.toLp 2 (fun j : Fin (m + 1) => x j.succ)

theorem measurable_tl (m : ℕ) : Measurable (tl : V (m + 2) → V (m + 1)) := by
  unfold tl
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp (PiLp.continuous_ofLp 2 _).measurable)

noncomputable def Xi {m : ℕ} (x : V (m + 2)) : ℝ × V (m + 1) := (x 0, tl x)

theorem Xi_mp (m : ℕ) : MeasurePreserving (Xi (m := m)) volume (volume.prod volume) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (m + 2))
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => (volume : Measure ℝ)) 0
  have h3 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (@WithLp.toLp 2 (Fin (m + 1) → ℝ)))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (V (m + 1)))) :=
    (MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp (Fin (m + 1)))
  have := h3.comp (h2.comp h1)
  convert this using 1
  · rfl
  · funext x
    simp only [Function.comp_apply, Prod.map_apply, id_eq, Xi, tl]
    rfl

theorem polar_slice (m : ℕ) {B : Set (Sph (m + 1))} (hB : MeasurableSet B) {R : Set ℝ}
    (hR : MeasurableSet R) :
    (volume : Measure (V (m + 1))) {z | z ≠ 0 ∧ ‖z‖ ∈ R ∧ nrm z ∈ B} =
      (volume : Measure (V (m + 1))).toSphere B *
        Measure.volumeIoiPow (Module.finrank ℝ (V (m + 1)) - 1) (Subtype.val ⁻¹' R) := by
  set H := homeomorphUnitSphereProd (V (m + 1))
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (V (m + 1)))
  have hX : MeasurableSet (B ×ˢ (Subtype.val ⁻¹' R : Set (Set.Ioi (0 : ℝ)))) :=
    hB.prod (measurable_subtype_coe hR)
  rw [← Measure.prod_prod, ← hmp.measure_preimage hX.nullMeasurableSet,
    comap_subtype_coe_apply (measurableSet_singleton _).compl]
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_preimage, Set.mem_prod]
  constructor
  · rintro ⟨hz, hzR, hzB⟩
    refine ⟨⟨z, hz⟩, ⟨?_, ?_⟩, rfl⟩
    · have : (H ⟨z, hz⟩).1 = nrm z := by
        apply Subtype.ext
        simp [H, nrm, nrmF, hz, homeomorphUnitSphereProd]
      rw [this]; exact hzB
    · simpa [H, homeomorphUnitSphereProd] using hzR
  · rintro ⟨⟨w, hw⟩, ⟨h1, h2⟩, rfl⟩
    have hw' : w ≠ 0 := hw
    refine ⟨hw', ?_, ?_⟩
    · simpa [H, homeomorphUnitSphereProd] using h2
    · have : (H ⟨w, hw⟩).1 = nrm w := by
        apply Subtype.ext
        simp [H, nrm, nrmF, hw', homeomorphUnitSphereProd]
      rw [← this]; exact h1

end RGGThreshold.RBB

open MeasureTheory

namespace RGGThreshold.RBL

open RGGDetect InnerProductSpace RGGThreshold.RBB

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem gs_congr {n d : ℕ} (f g : Fin n → E d) (k : Fin n) :
    (∀ j ≤ k, f j = g j) → gramSchmidt ℝ f k = gramSchmidt ℝ g k := by
  refine WellFoundedLT.induction
    (motive := fun k => (∀ j ≤ k, f j = g j) → gramSchmidt ℝ f k = gramSchmidt ℝ g k) k ?_
  intro k ih h
  rw [gramSchmidt_def, gramSchmidt_def ℝ g, h k le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_Iio.1 hj
  rw [ih j hj' (fun l hl => h l (hl.trans hj'.le))]

theorem gsN_congr {n d : ℕ} (f g : Fin n → E d) (k : Fin n) (h : ∀ j ≤ k, f j = g j) :
    gramSchmidtNormed ℝ f k = gramSchmidtNormed ℝ g k := by
  unfold gramSchmidtNormed; rw [gs_congr f g k h]

theorem measurable_gs {n d : ℕ} (k : Fin n) :
    Measurable (fun f : Fin n → E d => gramSchmidt ℝ f k) := by
  refine WellFoundedLT.induction
    (motive := fun k => Measurable (fun f : Fin n → E d => gramSchmidt ℝ f k)) k ?_
  intro k ih
  have : (fun f : Fin n → E d => gramSchmidt ℝ f k) = fun f => f k - ∑ j ∈ Finset.Iio k,
      ((inner ℝ (gramSchmidt ℝ f j) (f k) / (‖gramSchmidt ℝ f j‖ ^ 2 : ℝ)) • gramSchmidt ℝ f j) := by
    funext f
    rw [gramSchmidt_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.starProjection_singleton]
    rfl
  rw [this]
  refine (measurable_pi_apply k).sub (Finset.measurable_sum _ fun j hj => ?_)
  have hj := ih j (Finset.mem_Iio.1 hj)
  exact ((hj.inner (measurable_pi_apply k)).div (hj.norm.pow_const 2)).smul hj

theorem measurable_gsN {n d : ℕ} (k : Fin n) :
    Measurable (fun f : Fin n → E d => gramSchmidtNormed ℝ f k) := by
  have h := measurable_gs (d := d) k
  have : (fun f : Fin n → E d => gramSchmidtNormed ℝ f k) =
      fun f => (‖gramSchmidt ℝ f k‖⁻¹ : ℝ) • gramSchmidt ℝ f k := by
    funext f; rfl
  rw [this]
  exact (h.norm.inv).smul h

theorem measurable_coeCfg {n d : ℕ} : Measurable (fun x : Config n d => fun k => (x k : E d)) :=
  measurable_pi_lambda _ fun k => measurable_subtype_coe.comp (measurable_pi_apply k)

theorem measurable_gsCoord {n d : ℕ} (i k : Fin n) :
    Measurable (fun x : Config n d => gsCoord x i k) := by
  unfold gsCoord
  exact (measurable_subtype_coe.comp (measurable_pi_apply i)).inner
    ((measurable_gsN k).comp measurable_coeCfg)

theorem measurable_proj {d m : ℕ} (hmd : m ≤ d) :
    Measurable (fun y : Sph d => fun k : Fin m => (y : E d) ⟨k.val, lt_of_lt_of_le k.isLt hmd⟩) :=
  measurable_pi_lambda _ fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, lt_of_lt_of_le k.isLt hmd⟩ : Fin d)).continuous.measurable.comp
      measurable_subtype_coe

theorem rot_proj {d m : ℕ} (hmd : m ≤ d) (e : Fin m → E d) (he : Orthonormal ℝ e)
    (B : Set (Fin m → ℝ)) (hB : MeasurableSet B) :
    unifSphere d {y | (fun k => inner ℝ (y : E d) (e k)) ∈ B} =
      unifSphere d {y | (fun k : Fin m => (y : E d) ⟨k.val, lt_of_lt_of_le k.isLt hmd⟩) ∈ B} := by
  classical
  let v : Fin d → E d := fun j => if h : j.val < m then e ⟨j.val, h⟩ else 0
  let s : Set (Fin d) := {j | j.val < m}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    have : s.domRestrict v = e ∘ (fun j : s => (⟨j.1.val, j.2⟩ : Fin m)) := by
      funext j
      have hj : j.1.val < m := j.2
      simp [Set.domRestrict, v, hj]
    rw [this]
    refine he.comp _ (fun j1 j2 h => Subtype.ext (Fin.ext ?_))
    simpa using congrArg Fin.val h
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let A : E d ≃ₗᵢ[ℝ] E d := b.repr
  have hset : {y : Sph d | (fun k => inner ℝ (y : E d) (e k)) ∈ B} =
      rotS A ⁻¹' {y | (fun k : Fin m => (y : E d) ⟨k.val, lt_of_lt_of_le k.isLt hmd⟩) ∈ B} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    have : (fun k : Fin m => ((rotS A y : Sph d) : E d) ⟨k.val, lt_of_lt_of_le k.isLt hmd⟩) =
        fun k => inner ℝ (y : E d) (e k) := by
      funext k
      have hk : (⟨k.val, lt_of_lt_of_le k.isLt hmd⟩ : Fin d) ∈ s := k.isLt
      simp only [rotS, A, OrthonormalBasis.repr_apply_apply]
      rw [hb _ hk]
      simp [v, real_inner_comm]
    rw [this]
  rw [hset, (unifSphere_rot A).measure_preimage]
  exact (hB.preimage (measurable_proj hmd)).nullMeasurableSet

end RGGThreshold.RBL

open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBL

open RGGDetect InnerProductSpace RGGThreshold.RBB

theorem null_span {d n : ℕ} (hn : n < d) (a : Fin n → E d) :
    unifSphere d {y | (y : E d) ∈ Submodule.span ℝ (Set.range a)} = 0 := by
  set W := Submodule.span ℝ (Set.range a)
  have hW : W ≠ ⊤ := by
    intro h
    have h1 : Module.finrank ℝ W ≤ Fintype.card (Fin n) := finrank_range_le_card (R := ℝ) a
    rw [h, finrank_top, finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin] at h1
    omega
  have hS : MeasurableSet {y : Sph d | (y : E d) ∈ W} :=
    W.closed_of_finiteDimensional.measurableSet.preimage measurable_subtype_coe
  unfold unifSphere
  rw [Measure.smul_apply, Measure.toSphere_apply' _ hS]
  have hsub : Set.Ioo (0 : ℝ) 1 • ((↑) '' {y : Sph d | (y : E d) ∈ W} : Set (E d)) ⊆
      (W : Set (E d)) := by
    rintro _ ⟨r, _, _, ⟨y, hy, rfl⟩, rfl⟩
    exact W.smul_mem r hy
  have : (volume : Measure (E d)) (Set.Ioo (0 : ℝ) 1 •
      ((↑) '' {y : Sph d | (y : E d) ∈ W} : Set (E d))) = 0 :=
    measure_mono_null hsub (Measure.addHaar_submodule _ W hW)
  rw [this]; simp

theorem measurableSet_notLI (n d : ℕ) :
    MeasurableSet {x : Config n d | ¬ LinearIndependent ℝ (fun k => (x k : E d))} :=
  (isOpen_setOfPred_linearIndependent.preimage (continuous_pi fun k =>
    continuous_subtype_val.comp (continuous_apply k))).measurableSet.compl

theorem ae_li : ∀ n d : ℕ, n ≤ d → ∀ᵐ x ∂(prior n d), LinearIndependent ℝ (fun k => (x k : E d))
  | 0, d, _ => Filter.Eventually.of_forall fun _ => linearIndependent_empty_type
  | n + 1, d, h => by
    have hP := unifSphere_isProb d (by omega)
    have ih := ae_li n d (by omega)
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Sph d) 0
    have hmp : MeasurePreserving e.symm ((unifSphere d).prod (prior n d)) (prior (n + 1) d) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unifSphere d) 0).symm
    have hS := measurableSet_notLI (n + 1) d
    rw [ae_iff]
    rw [← hmp.measure_preimage hS.nullMeasurableSet,
      Measure.prod_apply_symm (hS.preimage e.symm.measurable)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ih] with a ha
    refine measure_mono_null ?_ (null_span (by omega) (fun k => (a k : E d)))
    intro y hy
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hy
    by_contra hy'
    apply hy
    have : (fun k => ((e.symm (y, a)) k : E d)) = Fin.cons (y : E d) (fun k => (a k : E d)) := by
      have h1 : e.symm (y, a) = Fin.insertNth 0 y a := rfl
      rw [h1, Fin.insertNth_zero']
      funext k
      refine Fin.cases ?_ (fun j => ?_) k <;> simp
    rw [this, linearIndependent_finCons]
    exact ⟨ha, hy'⟩

theorem ae_section {n d : ℕ} (hnd : n + 1 ≤ d) (i : Fin (n + 1)) :
    ∀ᵐ a ∂(prior n d), ∃ y : Sph d,
      LinearIndependent ℝ (fun k => ((Fin.insertNth i y a : Config (n + 1) d) k : E d)) := by
  have hP := unifSphere_isProb d (by omega)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Sph d) i
  have hmp : MeasurePreserving e.symm ((unifSphere d).prod (prior n d)) (prior (n + 1) d) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unifSphere d) i).symm
  have hS := measurableSet_notLI (n + 1) d
  have h0 := ae_iff.1 (ae_li (n + 1) d hnd)
  rw [← hmp.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply_symm (hS.preimage e.symm.measurable)] at h0
  have h1 := (lintegral_eq_zero_iff
    (measurable_measure_prodMk_right (hS.preimage e.symm.measurable))).1 h0
  filter_upwards [h1] with a ha
  by_contra hne
  push_neg at hne
  have : (fun y => (y, a)) ⁻¹' (e.symm ⁻¹' {x : Config (n + 1) d |
      ¬ LinearIndependent ℝ (fun k => (x k : E d))}) = Set.univ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ, iff_true, Set.mem_setOf_eq]
    exact hne y
  simp only [Pi.zero_apply] at ha
  rw [this, measure_univ] at ha
  exact one_ne_zero ha

theorem claim2 (n d : ℕ) (hnd : n ≤ d) (i : Fin n) :
    (prior n d).map (fun x : Config n d =>
        fun k : Fin i.val => gsCoord x i ⟨k.val, k.isLt.trans i.isLt⟩) =
      (unifSphere d).map (fun y : Sph d =>
        fun k : Fin i.val => (y : E d) ⟨k.val, lt_of_lt_of_le (k.isLt.trans i.isLt) hnd⟩) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have hP := unifSphere_isProb d (by omega)
  haveI : IsProbabilityMeasure (prior n d) := by unfold prior; infer_instance
  set G := fun x : Config (n + 1) d =>
    fun k : Fin i.val => gsCoord x i ⟨k.val, k.isLt.trans i.isLt⟩ with hGdef
  have hG : Measurable G := measurable_pi_lambda _ fun k => measurable_gsCoord _ _
  have hproj := measurable_proj (d := d) (m := i.val) (by omega)
  ext B hB
  rw [Measure.map_apply hG hB, Measure.map_apply hproj hB]
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Sph d) i
  have hmp : MeasurePreserving e.symm ((unifSphere d).prod (prior n d)) (prior (n + 1) d) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unifSphere d) i).symm
  have hGB : MeasurableSet (G ⁻¹' B) := hG hB
  rw [← hmp.measure_preimage hGB.nullMeasurableSet,
    Measure.prod_apply_symm (hGB.preimage e.symm.measurable)]
  have hae : ∀ᵐ a ∂(prior n d), unifSphere d ((fun y => (y, a)) ⁻¹' (e.symm ⁻¹' (G ⁻¹' B))) =
      unifSphere d ((fun y : Sph d => fun k : Fin i.val =>
        (y : E d) ⟨k.val, lt_of_lt_of_le k.isLt (by omega)⟩) ⁻¹' B) := by
    filter_upwards [ae_section (by omega) i] with a ha
    obtain ⟨y1, hy1⟩ := ha
    let eh : Fin i.val → E d := fun k => gramSchmidtNormed ℝ
      (fun j => ((Fin.insertNth i y1 a : Config (n + 1) d) j : E d)) ⟨k.val, k.isLt.trans i.isLt⟩
    have heh : Orthonormal ℝ eh := (gramSchmidtNormed_orthonormal hy1).comp _
      (fun k1 k2 h => Fin.ext (by simpa using congrArg Fin.val h))
    have hset : (fun y => (y, a)) ⁻¹' (e.symm ⁻¹' (G ⁻¹' B)) =
        {y : Sph d | (fun k => inner ℝ (y : E d) (eh k)) ∈ B} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq]
      have h1 : e.symm (y, a) = Fin.insertNth i y a := rfl
      have : G (e.symm (y, a)) = fun k => inner ℝ (y : E d) (eh k) := by
        rw [h1]
        funext k
        rw [hGdef]
        simp only [gsCoord, Fin.insertNth_apply_same]
        congr 1
        apply gsN_congr
        intro j hj
        have hji : j ≠ i :=
          Fin.ne_of_lt (lt_of_le_of_lt hj (Fin.lt_iff_val_lt_val.2 k.isLt))
        obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hji
        simp only [Fin.insertNth_apply_succAbove]
      rw [this]
    rw [hset, rot_proj (by omega) eh heh B hB]
    rfl
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

end RGGThreshold.RBL
open MeasureTheory
namespace RGGThreshold.RBL

theorem sum_fin_ite (n k : ℕ) (hk : k ≤ n) (g : ℕ → ℝ) :
    ∑ l : Fin n, (if l.val < k then g l.val else 0) = ∑ l ∈ Finset.range k, g l := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < k then g l else 0), ← Finset.sum_filter]
  congr 1
  ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega

end RGGThreshold.RBL


open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBL2

open RGGDetect RGGThreshold.RBB

theorem norm_sq_V {D : ℕ} (z : V D) : ‖z‖ ^ 2 = ∑ k, z k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

theorem gauss_prod {D : ℕ} (b : Fin D → ℝ) :
    ∫ z : V D, Real.exp (-∑ k, b k * z k ^ 2) = ∏ k, Real.sqrt (Real.pi / b k) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin D)
  have h1 : (fun z : V D => Real.exp (-∑ k, b k * z k ^ 2)) =
      fun z => (fun v : Fin D → ℝ => ∏ k, Real.exp (-b k * v k ^ 2))
        ((MeasurableEquiv.toLp 2 (Fin D → ℝ)).symm z) := by
    funext z
    simp only [← Finset.sum_neg_distrib, Real.exp_sum, neg_mul]
    rfl
  rw [h1, hmp.integral_comp' (g := fun v : Fin D → ℝ => ∏ k, Real.exp (-b k * v k ^ 2))]
  rw [volume_pi, integral_fintype_prod_eq_prod (f := fun k (x : ℝ) => Real.exp (-b k * x ^ 2))]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact integral_gaussian (b k)

theorem gauss_integrable {D : ℕ} (b : Fin D → ℝ) (hb : ∀ k, 0 < b k) :
    Integrable (fun z : V D => Real.exp (-∑ k, b k * z k ^ 2)) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin D)
  have h1 : (fun z : V D => Real.exp (-∑ k, b k * z k ^ 2)) =
      (fun v : Fin D → ℝ => ∏ k, Real.exp (-b k * v k ^ 2)) ∘
        ((MeasurableEquiv.toLp 2 (Fin D → ℝ)).symm) := by
    funext z
    simp only [Function.comp_apply, ← Finset.sum_neg_distrib, Real.exp_sum, neg_mul]
    rfl
  rw [h1, hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _), volume_pi]
  exact Integrable.fintype_prod (f := fun k (x : ℝ) => Real.exp (-b k * x ^ 2))
    (fun k => integrable_exp_neg_mul_sq (hb k))

theorem polar_int (m : ℕ) {B : Set (Sph (m + 1))} (hB : MeasurableSet B) :
    ∫⁻ z in {z : V (m + 1) | z ≠ 0 ∧ nrm z ∈ B}, ENNReal.ofReal (Real.exp (-(‖z‖ ^ 2) / 2)) =
      (volume : Measure (V (m + 1))).toSphere B *
        ∫⁻ r, ENNReal.ofReal (Real.exp (-(r ^ 2) / 2)) ∂((Measure.volumeIoiPow
          (Module.finrank ℝ (V (m + 1)) - 1)).map Subtype.val) := by
  have hS : MeasurableSet {z : V (m + 1) | z ≠ 0 ∧ nrm z ∈ B} :=
    (measurableSet_singleton 0).compl.inter (hB.preimage (measurable_nrm m))
  have hg : Measurable fun r : ℝ => ENNReal.ofReal (Real.exp (-(r ^ 2) / 2)) := by fun_prop
  have h1 : ∫⁻ z in {z : V (m + 1) | z ≠ 0 ∧ nrm z ∈ B},
      ENNReal.ofReal (Real.exp (-(‖z‖ ^ 2) / 2)) =
      ∫⁻ r, ENNReal.ofReal (Real.exp (-(r ^ 2) / 2)) ∂((volume.restrict
        {z : V (m + 1) | z ≠ 0 ∧ nrm z ∈ B}).map (fun z => ‖z‖)) := by
    rw [lintegral_map hg measurable_norm]
  have h2 : (volume.restrict {z : V (m + 1) | z ≠ 0 ∧ nrm z ∈ B}).map (fun z => ‖z‖) =
      (volume : Measure (V (m + 1))).toSphere B • ((Measure.volumeIoiPow
          (Module.finrank ℝ (V (m + 1)) - 1)).map Subtype.val) := by
    ext R hR
    rw [Measure.map_apply measurable_norm hR, Measure.restrict_apply (measurable_norm hR),
      Measure.smul_apply, Measure.map_apply measurable_subtype_coe hR, smul_eq_mul,
      ← polar_slice m hB hR]
    congr 1
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
    tauto
  rw [h1, h2, lintegral_smul_measure, smul_eq_mul]

theorem log_lower {x : ℝ} (hx : |x| ≤ 1 / 2) : -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by linarith) 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
    div_one] at h
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have h2 : |x| ^ 2 / (1 - |x|) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith), sq_abs]
    nlinarith [sq_nonneg x]
  have := (abs_le.1 (h.trans h2)).1
  linarith

theorem factor_le (l c : ℝ) (hlc : |l * c| ≤ 1 / 4) :
    Real.sqrt (Real.pi / (1 / 2 - l * c)) / Real.sqrt (Real.pi / (1 / 2)) ≤
      Real.exp (l * c + 4 * l ^ 2 * c ^ 2) := by
  set x := 2 * (l * c) with hx
  have hxa : |x| ≤ 1 / 2 := by
    have : |x| = 2 * |l * c| := by rw [hx, abs_mul]; norm_num
    linarith
  have hx1 : x < 1 := by have := (abs_le.1 hxa).2; linarith
  have hpos : 0 < 1 / 2 - l * c := by have := (abs_le.1 hlc).2; linarith
  have e1 : Real.sqrt (Real.pi / (1 / 2 - l * c)) / Real.sqrt (Real.pi / (1 / 2)) =
      Real.sqrt (1 / (1 - x)) := by
    rw [← Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ Real.pi / (1 / 2))]
    congr 1
    rw [hx]; field_simp
  rw [e1]
  have hl := log_lower hxa
  have h3 : 1 / (1 - x) ≤ Real.exp (x + 2 * x ^ 2) := by
    have hlt : 0 < 1 - x := by linarith
    have : Real.exp (-x - 2 * x ^ 2) ≤ 1 - x := by
      calc Real.exp (-x - 2 * x ^ 2) ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.2 hl
        _ = 1 - x := Real.exp_log hlt
    rw [div_le_iff₀ hlt]
    calc 1 = Real.exp (x + 2 * x ^ 2) * Real.exp (-x - 2 * x ^ 2) := by
          rw [← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp (x + 2 * x ^ 2) * (1 - x) := by gcongr
  rw [Real.sqrt_le_left (by positivity)]
  calc 1 / (1 - x) ≤ Real.exp (x + 2 * x ^ 2) := h3
    _ = Real.exp (l * c + 4 * l ^ 2 * c ^ 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; rw [hx]; push_cast; ring

theorem sph_quad {m : ℕ} (c : Fin (m + 1) → ℝ) (l : ℝ) (hl : 0 ≤ l)
    (hc : ∀ k, l * |c k| ≤ 1 / 4) :
    unifSphere (m + 1) {y | 0 ≤ ∑ k, c k * (y : V (m + 1)) k ^ 2} ≤
      ENNReal.ofReal (Real.exp (l * ∑ k, c k + 4 * l ^ 2 * ∑ k, c k ^ 2)) := by
  set B := {y : Sph (m + 1) | 0 ≤ ∑ k, c k * (y : V (m + 1)) k ^ 2}
  have hB : MeasurableSet B := by
    refine measurableSet_le measurable_const (Finset.measurable_sum _ fun k _ => ?_)
    exact measurable_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp
      measurable_subtype_coe).pow_const 2)
  have hpB := polar_int m hB
  have hpU := polar_int m MeasurableSet.univ
  set K := ∫⁻ r, ENNReal.ofReal (Real.exp (-(r ^ 2) / 2)) ∂((Measure.volumeIoiPow
          (Module.finrank ℝ (V (m + 1)) - 1)).map Subtype.val) with hK
  set T := (volume : Measure (V (m + 1))).toSphere with hT
  set b0 : Fin (m + 1) → ℝ := fun _ => 1 / 2
  set bl : Fin (m + 1) → ℝ := fun k => 1 / 2 - l * c k
  have hbl : ∀ k, 0 < bl k := by
    intro k
    have h1 := hc k
    have : l * c k ≤ 1 / 4 := by
      calc l * c k ≤ l * |c k| := mul_le_mul_of_nonneg_left (le_abs_self _) hl
        _ ≤ 1 / 4 := h1
    simp only [bl]; linarith
  have hb0 : ∀ k, 0 < b0 k := fun _ => by norm_num [b0]
  have eU : ∫⁻ z in {z : V (m + 1) | z ≠ 0 ∧ nrm z ∈ Set.univ},
      ENNReal.ofReal (Real.exp (-(‖z‖ ^ 2) / 2)) =
      ENNReal.ofReal (∏ k, Real.sqrt (Real.pi / b0 k)) := by
    have hs : {z : V (m + 1) | z ≠ 0 ∧ nrm z ∈ Set.univ} = {0}ᶜ := by
      ext z; simp
    rw [hs, restrict_compl_singleton, ← gauss_prod b0,
      ofReal_integral_eq_lintegral_ofReal (gauss_integrable b0 hb0)
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    refine lintegral_congr fun z => ?_
    congr 2
    rw [norm_sq_V, neg_div, Finset.sum_div]
    simp only [b0]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have eB : ∫⁻ z in {z : V (m + 1) | z ≠ 0 ∧ nrm z ∈ B},
      ENNReal.ofReal (Real.exp (-(‖z‖ ^ 2) / 2)) ≤
      ENNReal.ofReal (∏ k, Real.sqrt (Real.pi / bl k)) := by
    rw [← gauss_prod bl, ofReal_integral_eq_lintegral_ofReal (gauss_integrable bl hbl)
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    refine le_trans ?_ (setLIntegral_le_lintegral {z : V (m + 1) | z ≠ 0 ∧ nrm z ∈ B} _)
    refine setLIntegral_mono' (by
      exact (measurableSet_singleton 0).compl.inter (hB.preimage (measurable_nrm m))) ?_
    intro z hz
    obtain ⟨hz0, hzB⟩ := hz
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    have hnrm : ∀ k, ((nrm z : Sph (m + 1)) : V (m + 1)) k = ‖z‖⁻¹ * z k := by
      intro k
      simp [nrm, nrmF, hz0]
    have hq : 0 ≤ ∑ k, c k * z k ^ 2 := by
      have hB' : 0 ≤ ∑ k, c k * ((nrm z : Sph (m + 1)) : V (m + 1)) k ^ 2 := hzB
      simp only [hnrm, mul_pow] at hB'
      have : ∑ k, c k * z k ^ 2 = ‖z‖ ^ 2 * ∑ k, c k * ((‖z‖⁻¹) ^ 2 * z k ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
      rw [this]
      exact mul_nonneg (sq_nonneg _) hB'
    have : -∑ k, bl k * z k ^ 2 = -(‖z‖ ^ 2) / 2 + l * ∑ k, c k * z k ^ 2 := by
      rw [norm_sq_V, Finset.mul_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [bl]; ring
    rw [this]
    nlinarith [mul_nonneg hl hq]
  have hJ0 : 0 < ∏ k, Real.sqrt (Real.pi / b0 k) :=
    Finset.prod_pos fun k _ => Real.sqrt_pos.2 (div_pos Real.pi_pos (hb0 k))
  have hTU : T Set.univ ≠ 0 := by
    intro h
    have : Nontrivial (V (m + 1)) := by
      have : Nonempty (Fin (m + 1)) := ⟨0⟩
      infer_instance
    exact (Measure.toSphere_ne_zero (volume : Measure (V (m + 1))))
      (Measure.measure_univ_eq_zero.mp h)
  have hTUt : T Set.univ ≠ ⊤ := measure_ne_top _ _
  rw [eU] at hpU
  have hK0 : K ≠ 0 := by
    intro h; rw [h, mul_zero] at hpU
    exact (ENNReal.ofReal_pos.2 hJ0).ne' hpU
  have hKt : K ≠ ⊤ := by
    intro h; rw [h, ENNReal.mul_top hTU] at hpU
    exact ENNReal.ofReal_ne_top hpU
  have hunif : unifSphere (m + 1) B = (T Set.univ * K)⁻¹ * (T B * K) := by
    unfold unifSphere
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.mul_inv (Or.inl hTU) (Or.inl hTUt)]
    rw [show (T Set.univ)⁻¹ * K⁻¹ * (T B * K) = (T Set.univ)⁻¹ * T B * (K⁻¹ * K) by ring,
      ENNReal.inv_mul_cancel hK0 hKt, mul_one]
  rw [hunif, ← hpU, ← hpB]
  calc (ENNReal.ofReal (∏ k, Real.sqrt (Real.pi / b0 k)))⁻¹ *
        ∫⁻ z in {z : V (m + 1) | z ≠ 0 ∧ nrm z ∈ B}, ENNReal.ofReal (Real.exp (-(‖z‖ ^ 2) / 2))
      ≤ (ENNReal.ofReal (∏ k, Real.sqrt (Real.pi / b0 k)))⁻¹ *
          ENNReal.ofReal (∏ k, Real.sqrt (Real.pi / bl k)) := by gcongr
    _ = ENNReal.ofReal ((∏ k, Real.sqrt (Real.pi / bl k)) / ∏ k, Real.sqrt (Real.pi / b0 k)) := by
      rw [ENNReal.ofReal_div_of_pos hJ0, div_eq_mul_inv, mul_comm]
    _ ≤ ENNReal.ofReal (Real.exp (l * ∑ k, c k + 4 * l ^ 2 * ∑ k, c k ^ 2)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Finset.prod_div_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        Real.exp_sum]
      refine Finset.prod_le_prod (fun k _ => by positivity) fun k _ => ?_
      have hlc : |l * c k| ≤ 1 / 4 := by rw [abs_mul, abs_of_nonneg hl]; exact hc k
      have := factor_le l (c k) hlc
      simp only [bl, b0]
      calc Real.sqrt (Real.pi / (1 / 2 - l * c k)) / Real.sqrt (Real.pi / (1 / 2))
          ≤ Real.exp (l * c k + 4 * l ^ 2 * c k ^ 2) := this
        _ = Real.exp (l * c k + 4 * l ^ 2 * c k ^ 2) := rfl

end RGGThreshold.RBL2

open MeasureTheory

namespace RGGThreshold.RBL2

open RGGDetect RGGThreshold.RBB

theorem sum_sq_one {D : ℕ} (y : Sph D) : ∑ k, (y : V D) k ^ 2 = 1 := by
  rw [← norm_sq_V]; simp

theorem count_lt (D s : ℕ) (hs : s ≤ D) :
    ∑ k : Fin D, (if k.val < s then (1 : ℝ) else 0) = s := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < s then (1 : ℝ) else 0), ← Finset.sum_filter]
  have : (Finset.range D).filter (fun l => l < s) = Finset.range s := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this]; simp

theorem half_tail {m : ℕ} (s : ℕ) (hs : s ≤ m + 1) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (e : ℝ) (he : e = 1 ∨ e = -1) (l : ℝ) (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) :
    unifSphere (m + 1) {y | 0 ≤ e * ((∑ k : Fin (m + 1),
        if k.val < s then (y : V (m + 1)) k ^ 2 else 0) - θ)} ≤
      ENNReal.ofReal (Real.exp (l * (e * (s - (m + 1) * θ)) +
        4 * l ^ 2 * (s - 2 * θ * s + (m + 1) * θ ^ 2))) := by
  set c : Fin (m + 1) → ℝ := fun k => e * ((if k.val < s then 1 else 0) - θ)
  have hset : {y : Sph (m + 1) | 0 ≤ e * ((∑ k : Fin (m + 1),
        if k.val < s then (y : V (m + 1)) k ^ 2 else 0) - θ)} =
      {y : Sph (m + 1) | 0 ≤ ∑ k, c k * (y : V (m + 1)) k ^ 2} := by
    ext y
    simp only [Set.mem_setOf_eq]
    have : ∑ k, c k * (y : V (m + 1)) k ^ 2 =
        e * ((∑ k : Fin (m + 1), if k.val < s then (y : V (m + 1)) k ^ 2 else 0) - θ) := by
      have h1 := sum_sq_one y
      have h2 : ∑ k, c k * (y : V (m + 1)) k ^ 2 =
          e * ((∑ k : Fin (m + 1), if k.val < s then (y : V (m + 1)) k ^ 2 else 0) -
            θ * ∑ k, (y : V (m + 1)) k ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [c]
        split_ifs <;> ring
      rw [h2, h1, mul_one]
    rw [this]
  rw [hset]
  have he2 : e ^ 2 = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have hea : |e| = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  refine (sph_quad c l hl0 ?_).trans (le_of_eq ?_)
  · intro k
    have : |c k| ≤ 1 := by
      simp only [c, abs_mul, hea, one_mul]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    nlinarith
  · have hc1 : ∑ k, c k = e * (s - (m + 1) * θ) := by
      simp only [c, ← Finset.mul_sum, Finset.sum_sub_distrib, count_lt (m + 1) s hs]
      simp
    have hc2 : ∑ k, c k ^ 2 = s - 2 * θ * s + (m + 1) * θ ^ 2 := by
      have : ∀ k : Fin (m + 1), c k ^ 2 =
          (1 - 2 * θ) * (if k.val < s then 1 else 0) + θ ^ 2 := by
        intro k
        simp only [c, mul_pow, he2, one_mul]
        split_ifs <;> ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, count_lt (m + 1) s hs]
      simp; ring
    rw [hc1, hc2]

theorem part_le_one {m : ℕ} (s : ℕ) (y : Sph (m + 1)) :
    (∑ k : Fin (m + 1), if k.val < s then (y : V (m + 1)) k ^ 2 else 0) ≤ 1 := by
  calc (∑ k : Fin (m + 1), if k.val < s then (y : V (m + 1)) k ^ 2 else 0)
      ≤ ∑ k : Fin (m + 1), (y : V (m + 1)) k ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _
    _ = 1 := sum_sq_one y

theorem part_nonneg {m : ℕ} (s : ℕ) (y : Sph (m + 1)) :
    0 ≤ (∑ k : Fin (m + 1), if k.val < s then (y : V (m + 1)) k ^ 2 else 0) :=
  Finset.sum_nonneg fun k _ => by split_ifs <;> positivity

theorem diag_tail {m : ℕ} (s : ℕ) (hs : s ≤ m + 1) (τ l : ℝ) (hτ : 0 < τ) (hl0 : 0 ≤ l)
    (hl : l ≤ 1 / 4) :
    unifSphere (m + 1) {y | τ < |(∑ k : Fin (m + 1),
        if k.val < s then (y : V (m + 1)) k ^ 2 else 0) - s / (m + 1)|} ≤
      2 * ENNReal.ofReal (Real.exp (-(l * (m + 1) * τ) + 4 * l ^ 2 * (s + (m + 1) * τ ^ 2))) := by
  set X := fun y : Sph (m + 1) =>
    (∑ k : Fin (m + 1), if k.val < s then (y : V (m + 1)) k ^ 2 else 0)
  have hD : (0 : ℝ) < m + 1 := by positivity
  set R := ENNReal.ofReal (Real.exp (-(l * (m + 1) * τ) + 4 * l ^ 2 * (s + (m + 1) * τ ^ 2)))
  have hsub : {y : Sph (m + 1) | τ < |X y - s / (m + 1)|} ⊆
      {y | 0 ≤ 1 * (X y - (s / (m + 1) + τ))} ∪ {y | 0 ≤ (-1) * (X y - (s / (m + 1) - τ))} := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy
    rcases lt_abs.1 hy with h | h
    · left; simp only [Set.mem_setOf_eq]; linarith
    · right; simp only [Set.mem_setOf_eq]; linarith
  have hU : unifSphere (m + 1) {y | 0 ≤ 1 * (X y - (s / (m + 1) + τ))} ≤ R := by
    by_cases hθ : s / (m + 1 : ℝ) + τ ≤ 1
    · refine (half_tail s hs _ (by positivity) hθ 1 (Or.inl rfl) l hl0 hl).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      have e1 : (s : ℝ) - (m + 1) * (s / (m + 1) + τ) = -((m + 1) * τ) := by field_simp; ring
      have e2 : (s : ℝ) - 2 * (s / (m + 1) + τ) * s + (m + 1) * (s / (m + 1) + τ) ^ 2 =
          s - s ^ 2 / (m + 1) + (m + 1) * τ ^ 2 := by field_simp; ring
      rw [e1, e2]
      have : 0 ≤ (s : ℝ) ^ 2 / (m + 1) := by positivity
      nlinarith [sq_nonneg l]
    · have : {y : Sph (m + 1) | 0 ≤ 1 * (X y - (s / (m + 1) + τ))} = ∅ := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le, one_mul]
        have := part_le_one s y
        simp only [X]; linarith
      rw [this, measure_empty]; exact bot_le
  have hL : unifSphere (m + 1) {y | 0 ≤ (-1) * (X y - (s / (m + 1) - τ))} ≤ R := by
    by_cases hθ : 0 ≤ s / (m + 1 : ℝ) - τ
    · have hθ1 : s / (m + 1 : ℝ) - τ ≤ 1 := by
        have : s / (m + 1 : ℝ) ≤ 1 := by
          rw [div_le_one hD]; exact_mod_cast hs
        linarith
      refine (half_tail s hs _ hθ hθ1 (-1) (Or.inr rfl) l hl0 hl).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      have e1 : (-1) * ((s : ℝ) - (m + 1) * (s / (m + 1) - τ)) = -((m + 1) * τ) := by
        field_simp; ring
      have e2 : (s : ℝ) - 2 * (s / (m + 1) - τ) * s + (m + 1) * (s / (m + 1) - τ) ^ 2 =
          s - s ^ 2 / (m + 1) + (m + 1) * τ ^ 2 := by field_simp; ring
      rw [e1, e2]
      have : 0 ≤ (s : ℝ) ^ 2 / (m + 1) := by positivity
      nlinarith [sq_nonneg l]
    · have : {y : Sph (m + 1) | 0 ≤ (-1) * (X y - (s / (m + 1) - τ))} = ∅ := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have := part_nonneg s y
        simp only [X]; linarith
      rw [this, measure_empty]; exact bot_le
  calc unifSphere (m + 1) {y | τ < |X y - s / (m + 1)|}
      ≤ unifSphere (m + 1) ({y | 0 ≤ 1 * (X y - (s / (m + 1) + τ))} ∪
          {y | 0 ≤ (-1) * (X y - (s / (m + 1) - τ))}) := measure_mono hsub
    _ ≤ R + R := (measure_union_le _ _).trans (add_le_add hU hL)
    _ = 2 * R := by ring

theorem coord_tail {m : ℕ} (k : Fin (m + 1)) (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ (m + 1 : ℝ) / 2) :
    unifSphere (m + 1) {y | a / (m + 1) ≤ (y : V (m + 1)) k ^ 2} ≤
      ENNReal.ofReal (Real.exp (1 / 2 - a / 8)) := by
  have hD : (0 : ℝ) < m + 1 := by positivity
  set t : ℝ := a / (m + 1)
  have ht0 : 0 ≤ t := div_nonneg ha0 hD.le
  have ht1 : t ≤ 1 / 2 := by rw [div_le_iff₀ hD]; linarith
  set c : Fin (m + 1) → ℝ := fun j => (if j = k then 1 else 0) - t
  have hset : {y : Sph (m + 1) | t ≤ (y : V (m + 1)) k ^ 2} =
      {y : Sph (m + 1) | 0 ≤ ∑ j, c j * (y : V (m + 1)) j ^ 2} := by
    ext y
    simp only [Set.mem_setOf_eq]
    have : ∑ j, c j * (y : V (m + 1)) j ^ 2 = (y : V (m + 1)) k ^ 2 - t := by
      have h1 := sum_sq_one y
      simp only [c, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, h1, mul_one]
    rw [this]; constructor <;> intro h <;> linarith
  rw [hset]
  refine (sph_quad c (1 / 4) (by norm_num) ?_).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  · intro j
    have : |c j| ≤ 1 := by
      simp only [c]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    linarith
  · have hc1 : ∑ j, c j = 1 - a := by
      simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, t]
      push_cast
      field_simp
    have hc2 : ∑ j, c j ^ 2 = 1 - 2 * t + a * t := by
      have : ∀ j, c j ^ 2 = (1 - 2 * t) * (if j = k then 1 else 0) + t ^ 2 := by
        intro j; simp only [c]; split_ifs <;> ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [t]; push_cast; field_simp
    rw [hc1, hc2]
    nlinarith

theorem unit_tail {m : ℕ} (w : V (m + 1)) (hw : ‖w‖ = 1) (a : ℝ) (ha0 : 0 ≤ a)
    (ha : a ≤ (m + 1 : ℝ) / 2) :
    unifSphere (m + 1) {y | a / (m + 1) ≤ inner ℝ (y : V (m + 1)) w ^ 2} ≤
      ENNReal.ofReal (Real.exp (1 / 2 - a / 8)) := by
  have hon : Orthonormal ℝ (fun _ : Fin 1 => w) := by
    rw [orthonormal_iff_ite]
    intro i j
    have : i = j := Subsingleton.elim i j
    subst this
    simp [real_inner_self_eq_norm_sq, hw]
  have hB : MeasurableSet {v : Fin 1 → ℝ | a / (m + 1) ≤ v 0 ^ 2} :=
    measurableSet_le measurable_const ((measurable_pi_apply 0).pow_const 2)
  have h := RGGThreshold.RBL.rot_proj (d := m + 1) (m := 1) (by omega) (fun _ => w) hon _ hB
  have e1 : {y : Sph (m + 1) | a / (m + 1) ≤ inner ℝ (y : V (m + 1)) w ^ 2} =
      {y : Sph (m + 1) | (fun k : Fin 1 => inner ℝ (y : RGGThreshold.RBL.E (m + 1)) w) ∈
        {v : Fin 1 → ℝ | a / (m + 1) ≤ v 0 ^ 2}} := rfl
  rw [e1, h]
  exact coord_tail ⟨0, by omega⟩ a ha0 ha

end RGGThreshold.RBL2

open MeasureTheory

namespace RGGThreshold.RBL2

open RGGDetect RGGThreshold.RBB RGGThreshold.RBL InnerProductSpace

theorem law_G (n d : ℕ) (hnd : n ≤ d) (i : Fin n) (S : Set (Fin i.val → ℝ))
    (hS : MeasurableSet S) :
    prior n d {x | (fun k : Fin i.val => gsCoord x i ⟨k.val, k.isLt.trans i.isLt⟩) ∈ S} =
      unifSphere d {y | (fun k : Fin i.val =>
        (y : E d) ⟨k.val, lt_of_lt_of_le (k.isLt.trans i.isLt) hnd⟩) ∈ S} := by
  have h := claim2 n d hnd i
  have hG : Measurable (fun x : Config n d =>
      fun k : Fin i.val => gsCoord x i ⟨k.val, k.isLt.trans i.isLt⟩) :=
    measurable_pi_lambda _ fun k => measurable_gsCoord _ _
  have hP := measurable_proj (d := d) (m := i.val) (lt_of_lt_of_le i.isLt hnd).le
  have := congrArg (fun μ : Measure (Fin i.val → ℝ) => μ S) h
  simp only at this
  rwa [Measure.map_apply hG hS, Measure.map_apply hP hS] at this

theorem sum_restrict {N M : ℕ} (s : ℕ) (hN : s ≤ N) (hM : s ≤ M) (f : Fin N → ℝ) (g : Fin M → ℝ)
    (h : ∀ k (h1 : k < N) (h2 : k < M), k < s → f ⟨k, h1⟩ = g ⟨k, h2⟩) :
    ∑ k : Fin N, (if k.val < s then f k else 0) = ∑ k : Fin M, (if k.val < s then g k else 0) := by
  let F : ℕ → ℝ := fun l => if hl : l < N then f ⟨l, hl⟩ else 0
  have e1 : ∑ k : Fin N, (if k.val < s then f k else 0) =
      ∑ k : Fin N, (if k.val < s then F k.val else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [F, k.isLt]
  have e2 : ∑ k : Fin M, (if k.val < s then g k else 0) =
      ∑ k : Fin M, (if k.val < s then F k.val else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < s
    · have hkN : k.val < N := lt_of_lt_of_le hk hN
      simp only [hk, if_true, F, hkN, dif_pos]
      exact (h k.val hkN k.isLt hk).symm
    · simp [hk]
  rw [e1, e2, sum_fin_ite N s hN, sum_fin_ite M s hM]

theorem prob_T (m n : ℕ) (hnd : n ≤ m + 1) (i k : Fin n) (hki : k < i) (a : ℝ) (ha0 : 0 ≤ a)
    (ha : a ≤ (m + 1 : ℝ) / 2) (T : ℝ) (hT0 : 0 ≤ T) (hT : T ^ 2 = a / (m + 1)) :
    prior n (m + 1) {x | T < |gsCoord x i k|} ≤ ENNReal.ofReal (Real.exp (1 / 2 - a / 8)) := by
  have hki' : k.val < i.val := hki
  set S : Set (Fin i.val → ℝ) := {v | T < |v ⟨k.val, hki'⟩|}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const ((measurable_pi_apply _).abs)
  have e1 : {x : Config n (m + 1) | T < |gsCoord x i k|} =
      {x | (fun k : Fin i.val => gsCoord x i ⟨k.val, k.isLt.trans i.isLt⟩) ∈ S} := rfl
  rw [e1, law_G n (m + 1) hnd i S hS]
  refine (measure_mono ?_).trans (coord_tail ⟨k.val, by omega⟩ a ha0 ha)
  intro y hy
  simp only [S, Set.mem_setOf_eq] at hy ⊢
  rw [← hT]
  have := pow_le_pow_left₀ hT0 hy.le 2
  rwa [sq_abs] at this

theorem measurable_partsum (N s : ℕ) (c : ℝ) :
    Measurable (fun v : Fin N → ℝ => |(∑ k : Fin N, if k.val < s then v k ^ 2 else 0) - c|) := by
  refine ((Finset.measurable_sum _ fun k _ => ?_).sub measurable_const).abs
  by_cases hk : k.val < s
  · simp only [hk, if_true]; exact (measurable_pi_apply k).pow_const 2
  · simp only [hk, if_false]; exact measurable_const

theorem prob_D (m n : ℕ) (hnd : n ≤ m + 1) (s : ℕ) (i : Fin n) (hs : s ≤ i.val) (τ l : ℝ)
    (hτ : 0 < τ) (hl0 : 0 ≤ l) (hl : l ≤ 1 / 4) :
    prior n (m + 1) {x | τ < |ipUpTo s (gsCoord x) i i - s / (m + 1)|} ≤
      2 * ENNReal.ofReal (Real.exp (-(l * (m + 1) * τ) + 4 * l ^ 2 * (s + (m + 1) * τ ^ 2))) := by
  have hi : i.val ≤ m + 1 := (lt_of_lt_of_le i.isLt hnd).le
  set S : Set (Fin i.val → ℝ) :=
    {v | τ < |(∑ k : Fin i.val, if k.val < s then v k ^ 2 else 0) - s / (m + 1)|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_partsum _ _ _)
  have e1 : {x : Config n (m + 1) | τ < |ipUpTo s (gsCoord x) i i - s / (m + 1)|} =
      {x | (fun k : Fin i.val => gsCoord x i ⟨k.val, k.isLt.trans i.isLt⟩) ∈ S} := by
    ext x
    simp only [S, Set.mem_setOf_eq, ipUpTo]
    rw [sum_restrict s (hs.trans i.isLt.le) hs (fun k => gsCoord x i k * gsCoord x i k)
      (fun k : Fin i.val => gsCoord x i ⟨k.val, k.isLt.trans i.isLt⟩ ^ 2)
      (fun k h1 h2 _ => by simp [sq])]
  rw [e1, law_G n (m + 1) hnd i S hS]
  refine (le_of_eq ?_).trans (diag_tail s (hs.trans hi) τ l hτ hl0 hl)
  congr 1
  ext y
  simp only [S, Set.mem_setOf_eq]
  rw [sum_restrict s hs (hs.trans hi)
    (fun k : Fin i.val => (y : V (m + 1)) ⟨k.val, lt_of_lt_of_le (k.isLt.trans i.isLt) hnd⟩ ^ 2)
    (fun k => (y : V (m + 1)) k ^ 2) (fun k h1 h2 _ => rfl)]

theorem fub_pivot {n d : ℕ} (hnd : n + 1 ≤ d) (j : Fin (n + 1)) (S : Set (Config (n + 1) d))
    (hS : MeasurableSet S) (b : ENNReal)
    (hb : ∀ (a : Fin n → Sph d) (y1 : Sph d),
      LinearIndependent ℝ (fun k => ((Fin.insertNth j y1 a : Config (n + 1) d) k : E d)) →
      unifSphere d {y | (Fin.insertNth j y a : Config (n + 1) d) ∈ S} ≤ b) :
    prior (n + 1) d S ≤ b := by
  have hP := unifSphere_isProb d (by omega)
  haveI : IsProbabilityMeasure (prior n d) := by unfold prior; infer_instance
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Sph d) j
  have hmp : MeasurePreserving e.symm ((unifSphere d).prod (prior n d)) (prior (n + 1) d) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unifSphere d) j).symm
  rw [← hmp.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply_symm (hS.preimage e.symm.measurable)]
  calc ∫⁻ a, unifSphere d ((fun y => (y, a)) ⁻¹' (e.symm ⁻¹' S)) ∂prior n d
      ≤ ∫⁻ _, b ∂prior n d := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_section hnd j] with a ha
        obtain ⟨y1, hy1⟩ := ha
        exact hb a y1 hy1
    _ = b := by rw [lintegral_const, measure_univ, mul_one]

theorem insertNth_ne {n : ℕ} {α : Type*} (j : Fin (n + 1)) (y y1 : α) (a : Fin n → α)
    (l : Fin (n + 1)) (hl : l ≠ j) :
    (Fin.insertNth j y a : Fin (n + 1) → α) l = (Fin.insertNth j y1 a : Fin (n + 1) → α) l := by
  obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hl
  simp only [Fin.insertNth_apply_succAbove]

theorem prob_O (m n : ℕ) (hnd : n + 1 ≤ m + 1) (s : ℕ) (i j : Fin (n + 1)) (hs : s ≤ i.val)
    (hij : i < j) (τ A M : ℝ) (hτ : 0 < τ) (hA0 : 0 ≤ A) (hA : A ≤ (m + 1 : ℝ) / 2)
    (hM : s / (m + 1 : ℝ) + τ ≤ M) (hAM : A / (m + 1) * M ≤ τ ^ 2) :
    prior (n + 1) (m + 1) {x | |ipUpTo s (gsCoord x) i i - s / (m + 1)| ≤ τ ∧
        τ < |ipUpTo s (gsCoord x) i j|} ≤ ENNReal.ofReal (Real.exp (1 / 2 - A / 8)) := by
  have hmeas : MeasurableSet {x : Config (n + 1) (m + 1) |
      |ipUpTo s (gsCoord x) i i - s / (m + 1)| ≤ τ ∧ τ < |ipUpTo s (gsCoord x) i j|} := by
    have hW : ∀ a b : Fin (n + 1), Measurable fun x : Config (n + 1) (m + 1) =>
        ipUpTo s (gsCoord x) a b := by
      intro a b
      unfold ipUpTo
      refine Finset.measurable_sum _ fun k _ => ?_
      by_cases hk : k.val < s
      · simp only [hk, if_true]
        exact (measurable_gsCoord a k).mul (measurable_gsCoord b k)
      · simp only [hk, if_false]; exact measurable_const
    exact (measurableSet_le ((hW i i).sub measurable_const).abs measurable_const).inter
      (measurableSet_lt measurable_const (hW i j).abs)
  refine fub_pivot hnd j _ hmeas _ ?_
  intro a y1 hy1
  set x1 : Config (n + 1) (m + 1) := Fin.insertNth j y1 a
  set eh := gramSchmidtNormed ℝ (fun k => (x1 k : E (m + 1)))
  have heh : Orthonormal ℝ eh := gramSchmidtNormed_orthonormal hy1
  set r : Fin (n + 1) → ℝ := fun k => gsCoord x1 i k
  set α : Fin (n + 1) → ℝ := fun k => if k.val < s then r k else 0
  set w : E (m + 1) := ∑ k, α k • eh k
  have hij' : i ≠ j := ne_of_lt hij
  have hcongr : ∀ (y : Sph (m + 1)) (k : Fin (n + 1)), k < j →
      gramSchmidtNormed ℝ (fun l => ((Fin.insertNth j y a : Config (n + 1) (m + 1)) l : E (m + 1))) k
        = eh k := by
    intro y k hk
    apply gsN_congr
    intro l hl
    have hlj : l ≠ j := Fin.ne_of_lt (lt_of_le_of_lt hl hk)
    rw [insertNth_ne j y y1 a l hlj]
  have hrow_i : ∀ (y : Sph (m + 1)) (k : Fin (n + 1)), k.val < s →
      gsCoord (Fin.insertNth j y a : Config (n + 1) (m + 1)) i k = r k := by
    intro y k hk
    have hkj : k < j := lt_of_lt_of_le (Fin.lt_def.2 (lt_of_lt_of_le hk hs)) hij.le
    simp only [gsCoord, r]
    rw [hcongr y k hkj, insertNth_ne j y y1 a i hij']
  have hrow_j : ∀ (y : Sph (m + 1)) (k : Fin (n + 1)), k.val < s →
      gsCoord (Fin.insertNth j y a : Config (n + 1) (m + 1)) j k = inner ℝ (y : E (m + 1)) (eh k) := by
    intro y k hk
    have hkj : k < j := lt_of_lt_of_le (Fin.lt_def.2 (lt_of_lt_of_le hk hs)) hij.le
    simp only [gsCoord]
    rw [hcongr y k hkj, Fin.insertNth_apply_same]
  have hii : ∀ y : Sph (m + 1),
      ipUpTo s (gsCoord (Fin.insertNth j y a : Config (n + 1) (m + 1))) i i = ‖w‖ ^ 2 := by
    intro y
    rw [← real_inner_self_eq_norm_sq, heh.inner_sum α α Finset.univ]
    unfold ipUpTo
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < s
    · simp only [hk, if_true, α, hrow_i y k hk, starRingEnd_apply, star_trivial]
    · simp [hk, α]
  have hij2 : ∀ y : Sph (m + 1),
      ipUpTo s (gsCoord (Fin.insertNth j y a : Config (n + 1) (m + 1))) i j =
        inner ℝ (y : E (m + 1)) w := by
    intro y
    rw [inner_sum]
    unfold ipUpTo
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < s
    · simp only [hk, if_true, α, hrow_i y k hk, hrow_j y k hk, real_inner_smul_right]
    · simp [hk, α]
  by_cases hw : w = 0
  · have : {y : Sph (m + 1) | (Fin.insertNth j y a : Config (n + 1) (m + 1)) ∈
        {x : Config (n + 1) (m + 1) | |ipUpTo s (gsCoord x) i i - s / (m + 1)| ≤ τ ∧
          τ < |ipUpTo s (gsCoord x) i j|}} = ∅ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      rw [hij2 y, hw, inner_zero_right, abs_zero]; exact hτ.le
    rw [this, measure_empty]; exact bot_le
  · have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    set u : E (m + 1) := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, norm_norm]; field_simp
    refine (measure_mono ?_).trans (unit_tail u hu A hA0 hA)
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    obtain ⟨h1, h2⟩ := hy
    rw [hii y] at h1
    rw [hij2 y] at h2
    have hw2 : ‖w‖ ^ 2 ≤ M := by
      have := (abs_le.1 h1).2; linarith
    have hyu : inner ℝ (y : E (m + 1)) w = ‖w‖ * inner ℝ (y : E (m + 1)) u := by
      simp only [u, real_inner_smul_right]; field_simp
    rw [hyu, abs_mul, abs_of_pos hwn] at h2
    have h3 : τ ^ 2 < ‖w‖ ^ 2 * inner ℝ (y : E (m + 1)) u ^ 2 := by
      have := mul_self_lt_mul_self hτ.le h2
      rw [← sq_abs (inner ℝ (y : E (m + 1)) u)]
      nlinarith
    have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hw2
    have h4 : τ ^ 2 < M * inner ℝ (y : E (m + 1)) u ^ 2 :=
      lt_of_lt_of_le h3 (mul_le_mul_of_nonneg_right hw2 (sq_nonneg _))
    by_contra hcon
    push_neg at hcon
    have : A / (m + 1) * M ≥ M * inner ℝ (y : E (m + 1)) u ^ 2 := by nlinarith
    linarith

end RGGThreshold.RBL2

open MeasureTheory

namespace RGGThreshold.RBL2

open RGGDetect RGGThreshold.RBB RGGThreshold.RBL

theorem log_small (x : ℝ) (hx : 640000 ≤ x) : 400 * Real.log x ≤ x := by
  have h1 := Real.log_le_rpow_div (x := x) (ε := 1 / 2) (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have hs : 800 ≤ Real.sqrt x := by
    rw [show (800 : ℝ) = Real.sqrt 640000 by
      rw [show (640000 : ℝ) = 800 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  nlinarith

theorem facts (n d : ℕ) (hn : 640000 ≤ n) (hd : 2 * n ≤ d) :
    1 ≤ Real.log n ∧ 100 * Real.log n ≤ n ∧ 400 * Real.log d ≤ d ∧ Real.log n ≤ Real.log d := by
  have hnR : (640000 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (2 * n : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨?_, ?_, log_small d (by linarith), Real.log_le_log hn0 (by linarith)⟩
  · rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    linarith
  · have := log_small n hnR
    have h0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    linarith

theorem exp_four (n : ℕ) (hn : 0 < n) : Real.exp (-4 * Real.log n) = 1 / (n : ℝ) ^ 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show -4 * Real.log n = -(Real.log ((n : ℝ) ^ 4)) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_neg, Real.exp_log (by positivity), one_div]

theorem bnd_T (n d : ℕ) (hn : 640000 ≤ n) (hd : 2 * n ≤ d) (i k : Fin n) (hki : k < i) :
    prior n d {x | 10 * Real.sqrt (Real.log d / d) < |gsCoord x i k|} ≤
      ENNReal.ofReal (Real.exp (-4 * Real.log n)) := by
  obtain ⟨h1, h2, h3, h4⟩ := facts n d hn hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hdR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hL0 : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) := by linarith
  have h := prob_T m n (by omega) i k hki (100 * Real.log ((m + 1 : ℕ) : ℝ)) (by positivity)
    (by push_cast at h3 ⊢; linarith)
    (10 * Real.sqrt (Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) (by positivity)
    (by rw [mul_pow, Real.sq_sqrt (div_nonneg hL0 hdR.le)]; push_cast; ring)
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  linarith

theorem bnd_D (n d : ℕ) (hn : 640000 ≤ n) (hd : 2 * n ≤ d) (s : ℕ) (i : Fin n)
    (hs : s ≤ i.val) :
    prior n d {x | 10 * Real.sqrt (n * Real.log d) / d <
        |ipUpTo s (gsCoord x) i i - (s : ℝ) / d|} ≤
      2 * ENNReal.ofReal (Real.exp (-4 * Real.log n)) := by
  obtain ⟨h1, h2, h3, h4⟩ := facts n d hn hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  set D : ℝ := ((m + 1 : ℕ) : ℝ) with hDdef
  have hD : (0 : ℝ) < D := by positivity
  have hDc : D = (m : ℝ) + 1 := by rw [hDdef]; push_cast; ring
  set Ld := Real.log D
  have hnR : (640000 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : (s : ℝ) ≤ n := by exact_mod_cast (hs.trans i.isLt.le)
  set L := 10 * Real.sqrt (n * Ld) with hLdef
  set τ := L / D with hτdef
  have hL2 : L ^ 2 = 100 * (n * Ld) := by
    rw [hLdef, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hLpos : 0 < L := by
    rw [hLdef]; have : 0 < (n : ℝ) * Ld := by nlinarith
    positivity
  have hτ : 0 < τ := div_pos hLpos hD
  set Q : ℝ := n + L ^ 2 / D
  have hQ : 0 < Q := by positivity
  have hQle : Q ≤ 5 / 4 * n := by
    have : L ^ 2 / D ≤ n / 4 := by
      rw [div_le_iff₀ hD, hL2]
      nlinarith
    linarith
  have hsQ : (s : ℝ) + D * τ ^ 2 ≤ Q := by
    have : D * τ ^ 2 = L ^ 2 / D := by rw [hτdef]; field_simp
    linarith
  have hDτ : D * τ = L := by rw [hτdef]; field_simp
  have key : ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 / 4 ∧
      -(l * D * τ) + 4 * l ^ 2 * (s + D * τ ^ 2) ≤ -4 * Real.log n := by
    by_cases hc : L / (8 * Q) ≤ 1 / 4
    · refine ⟨L / (8 * Q), by positivity, hc, ?_⟩
      have e1 : -(L / (8 * Q) * D * τ) + 4 * (L / (8 * Q)) ^ 2 * Q = -(L ^ 2 / (16 * Q)) := by
        rw [mul_assoc, hDτ]; field_simp; ring
      have e2 : 4 * (L / (8 * Q)) ^ 2 * (s + D * τ ^ 2) ≤ 4 * (L / (8 * Q)) ^ 2 * Q :=
        mul_le_mul_of_nonneg_left hsQ (by positivity)
      have e3 : 4 * Real.log n ≤ L ^ 2 / (16 * Q) := by
        rw [le_div_iff₀ (by positivity), hL2]
        nlinarith
      linarith
    · push_neg at hc
      refine ⟨1 / 4, by norm_num, le_rfl, ?_⟩
      have hQL : Q < L / 2 := by
        rw [lt_div_iff₀ (by positivity)] at hc; linarith
      have e2 : 4 * (1 / 4 : ℝ) ^ 2 * (s + D * τ ^ 2) ≤ Q / 4 := by nlinarith
      have hLb : 32 * Real.log n ≤ L := by
        have hsq : Real.sqrt (n * Real.log n) ≤ Real.sqrt (n * Ld) :=
          Real.sqrt_le_sqrt (by nlinarith)
        have h5 : 3.2 * Real.log n ≤ Real.sqrt (n * Real.log n) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          nlinarith
        rw [hLdef]; linarith
      have : -(1 / 4 * D * τ) = -(L / 4) := by rw [mul_assoc, hDτ]; ring
      linarith
  obtain ⟨l, hl0, hl, hE⟩ := key
  have h := prob_D m n (by omega) s i hs τ l hτ hl0 hl
  have hset : {x : Config n (m + 1) | 10 * Real.sqrt (n * Real.log ((m + 1 : ℕ) : ℝ)) /
      ((m + 1 : ℕ) : ℝ) < |ipUpTo s (gsCoord x) i i - (s : ℝ) / ((m + 1 : ℕ) : ℝ)|} =
      {x | τ < |ipUpTo s (gsCoord x) i i - s / ((m : ℝ) + 1)|} := by
    rw [← hDc]
  rw [hset]
  refine h.trans ?_
  gcongr
  rw [← hDc]
  exact hE

theorem bnd_O (n d : ℕ) (hn : 640000 ≤ n) (hd : 2 * n ≤ d) (s : ℕ)
    (i j : Fin n) (hs : s ≤ i.val) (hij : i < j) :
    prior n d {x | |ipUpTo s (gsCoord x) i i - (s : ℝ) / d| ≤
        10 * Real.sqrt (n * Real.log d) / d ∧
        10 * Real.sqrt (n * Real.log d) / d < |ipUpTo s (gsCoord x) i j|} ≤
      ENNReal.ofReal (Real.exp (-4 * Real.log n)) := by
  obtain ⟨h1, h2, h3, h4⟩ := facts n d hn hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  set D : ℝ := ((m + 1 : ℕ) : ℝ) with hDdef
  have hD : (0 : ℝ) < D := by positivity
  have hDc : D = (m : ℝ) + 1 := by rw [hDdef]; push_cast; ring
  set Ld := Real.log D
  have hNR : (640000 : ℝ) ≤ n := by exact_mod_cast hn
  have hND : 2 * (n : ℝ) ≤ D := by rw [hDdef]; exact_mod_cast hd
  have hsn : (s : ℝ) ≤ n := by exact_mod_cast (hs.trans i.isLt.le)
  set L := 10 * Real.sqrt (n * Ld) with hLdef
  set τ := L / D with hτdef
  have hL2 : L ^ 2 = 100 * (n * Ld) := by
    rw [hLdef, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hLpos : 0 < L := by
    rw [hLdef]; have : 0 < (n : ℝ) * Ld := by nlinarith
    positivity
  have hτ : 0 < τ := div_pos hLpos hD
  have hLb : 100 * Real.log n ≤ L := by
    have hsq : Real.sqrt (n * Real.log n) ≤ Real.sqrt (n * Ld) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have h5 : 10 * Real.log n ≤ Real.sqrt (n * Real.log n) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith
    rw [hLdef]; linarith
  set A : ℝ := 50 * Real.log n
  set M : ℝ := n / D + τ
  have hA0 : 0 ≤ A := by positivity
  have hA : A ≤ D / 2 := by linarith
  have hM : s / D + τ ≤ M := by
    have : s / D ≤ n / D := div_le_div_of_nonneg_right hsn hD.le
    linarith
  have hAM : A / D * M ≤ τ ^ 2 := by
    have e : A / D * M = A * (n + L) / D ^ 2 := by
      simp only [M, hτdef]; field_simp
    have e' : τ ^ 2 = L ^ 2 / D ^ 2 := by rw [hτdef, div_pow]
    rw [e, e']
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 100 * (n * Real.log n) ≤ L ^ 2 := by rw [hL2]; nlinarith
    nlinarith
  have hset : {x : Config n (m + 1) | |ipUpTo s (gsCoord x) i i - (s : ℝ) /
        ((m + 1 : ℕ) : ℝ)| ≤ 10 * Real.sqrt (n * Real.log ((m + 1 : ℕ) : ℝ)) /
        ((m + 1 : ℕ) : ℝ) ∧ 10 * Real.sqrt (n * Real.log ((m + 1 : ℕ) : ℝ)) /
        ((m + 1 : ℕ) : ℝ) < |ipUpTo s (gsCoord x) i j|} =
      {x | |ipUpTo s (gsCoord x) i i - s / ((m : ℝ) + 1)| ≤ τ ∧
        τ < |ipUpTo s (gsCoord x) i j|} := by
    rw [← hDc]
  rw [hset]
  have hfin : -4 * Real.log n ≥ 1 / 2 - A / 8 := by simp only [A]; linarith
  clear_value A M τ L Ld D
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h := prob_O m n' (by omega) s i j hs hij τ A M hτ hA0 (by rw [← hDc]; exact hA)
    (by rw [← hDc]; exact hM) (by rw [← hDc]; exact hAM)
  exact h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hfin))

end RGGThreshold.RBL2

open MeasureTheory

namespace RGGThreshold.RBL2

open RGGDetect RGGThreshold.RBB RGGThreshold.RBL

theorem card_sum_le {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : ι → Set α) (b : ℝ) (hb0 : 0 ≤ b) (hS : ∀ p, μ (S p) ≤ ENNReal.ofReal b) :
    μ (⋃ p, S p) ≤ ENNReal.ofReal (Fintype.card ι * b) := by
  calc μ (⋃ p, S p) ≤ ∑ p, μ (S p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : ι, ENNReal.ofReal b := Finset.sum_le_sum fun p _ => hS p
    _ = ENNReal.ofReal (Fintype.card ι * b) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast]

theorem main_bound (n d : ℕ) (hn : 640000 ≤ n) (hd : 2 * n ≤ d) :
    prior n d (eventF n d)ᶜ ≤ ENNReal.ofReal (4 / n) := by
  set T := 10 * Real.sqrt (Real.log d / d)
  set τ := 10 * Real.sqrt (n * Real.log d) / d
  set β := Real.exp (-4 * Real.log n) with hβdef
  have hβ0 : 0 ≤ β := (Real.exp_pos _).le
  let ST : Fin n × Fin n → Set (Config n d) := fun p =>
    {x | p.2 < p.1 ∧ T < |gsCoord x p.1 p.2|}
  let SD : Fin (n + 1) × Fin n → Set (Config n d) := fun p =>
    {x | p.1.val ≤ p.2.val ∧ τ < |ipUpTo p.1.val (gsCoord x) p.2 p.2 - (p.1.val : ℝ) / d|}
  let SO : Fin (n + 1) × Fin n × Fin n → Set (Config n d) := fun p =>
    {x | p.1.val ≤ p.2.1.val ∧ p.2.1 < p.2.2 ∧
      |ipUpTo p.1.val (gsCoord x) p.2.1 p.2.1 - (p.1.val : ℝ) / d| ≤ τ ∧
      τ < |ipUpTo p.1.val (gsCoord x) p.2.1 p.2.2|}
  have hsub : (eventF n d)ᶜ ⊆ (⋃ p, ST p) ∪ (⋃ p, SD p) ∪ (⋃ p, SO p) := by
    intro x hx
    simp only [eventF, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hx
    obtain ⟨s, hs1, hsn, hbad⟩ := hx
    rw [not_and_or] at hbad
    rcases hbad with hT | hP
    · simp only [truncW, not_forall] at hT
      obtain ⟨i, j, hj, hsi, hlt⟩ := hT
      left; left
      refine Set.mem_iUnion.2 ⟨(i, j), ?_, ?_⟩
      · show j < i
        rw [Fin.lt_def]; omega
      · exact lt_of_not_ge hlt
    · simp only [projW, not_and_or, not_forall] at hP
      rcases hP with ⟨i, hsi, hlt⟩ | ⟨i, j, hsi, hij, hlt⟩
      · left; right
        refine Set.mem_iUnion.2 ⟨(⟨s, by omega⟩, i), ?_, ?_⟩
        · show s ≤ i.val; omega
        · exact lt_of_not_ge hlt
      · by_cases hD : |ipUpTo s (gsCoord x) i i - (s : ℝ) / d| ≤ τ
        · right
          refine Set.mem_iUnion.2 ⟨(⟨s, by omega⟩, i, j), ?_, hij, hD, lt_of_not_ge hlt⟩
          show s ≤ i.val; omega
        · left; right
          refine Set.mem_iUnion.2 ⟨(⟨s, by omega⟩, i), ?_, lt_of_not_ge hD⟩
          show s ≤ i.val; omega
  have bT : ∀ p, prior n d (ST p) ≤ ENNReal.ofReal β := by
    intro p
    by_cases h : p.2 < p.1
    · exact (measure_mono fun x hx => hx.2).trans (bnd_T n d hn hd p.1 p.2 h)
    · have : ST p = ∅ := by
        ext x; simp only [ST, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h'; exact absurd h' h
      rw [this, measure_empty]; exact bot_le
  have bD : ∀ p, prior n d (SD p) ≤ ENNReal.ofReal (2 * β) := by
    intro p
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    by_cases h : p.1.val ≤ p.2.val
    · exact (measure_mono fun x hx => hx.2).trans (bnd_D n d hn hd p.1.val p.2 h)
    · have : SD p = ∅ := by
        ext x; simp only [SD, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h'; exact absurd h' h
      rw [this, measure_empty]; exact bot_le
  have bO : ∀ p, prior n d (SO p) ≤ ENNReal.ofReal β := by
    intro p
    by_cases h : p.1.val ≤ p.2.1.val ∧ p.2.1 < p.2.2
    · exact (measure_mono fun x hx => hx.2.2).trans
        (bnd_O n d hn hd p.1.val p.2.1 p.2.2 h.1 h.2)
    · have : SO p = ∅ := by
        ext x; simp only [SO, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; exact absurd ⟨h1, h2⟩ h
      rw [this, measure_empty]; exact bot_le
  have hnR : (640000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hβ : β = 1 / (n : ℝ) ^ 4 := exp_four n hn0
  calc prior n d (eventF n d)ᶜ
      ≤ prior n d ((⋃ p, ST p) ∪ (⋃ p, SD p) ∪ (⋃ p, SO p)) := measure_mono hsub
    _ ≤ prior n d (⋃ p, ST p) + prior n d (⋃ p, SD p) + prior n d (⋃ p, SO p) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (Fintype.card (Fin n × Fin n) * β) +
          ENNReal.ofReal (Fintype.card (Fin (n + 1) × Fin n) * (2 * β)) +
          ENNReal.ofReal (Fintype.card (Fin (n + 1) × Fin n × Fin n) * β) := by
        gcongr
        · exact card_sum_le _ _ _ hβ0 bT
        · exact card_sum_le _ _ _ (by positivity) bD
        · exact card_sum_le _ _ _ hβ0 bO
    _ ≤ ENNReal.ofReal (4 / n) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        simp only [Fintype.card_prod, Fintype.card_fin]
        push_cast
        rw [hβ]
        have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
        have e : (n : ℝ) * n * (1 / (n : ℝ) ^ 4) + (n + 1) * n * (2 * (1 / (n : ℝ) ^ 4)) +
            (n + 1) * (n * n) * (1 / (n : ℝ) ^ 4) =
            ((n : ℝ) * n + 2 * ((n + 1) * n) + (n + 1) * (n * n)) / (n : ℝ) ^ 4 := by
          field_simp
        rw [e, div_le_div_iff₀ hn4 (by positivity)]
        nlinarith [sq_nonneg (n : ℝ)]

theorem lemma25 :
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ, 2 * n ≤ d →
    1 - η ≤ (RGGDetect.prior n d).real (eventF n d) := by
  intro η hη
  obtain ⟨N1, hN1⟩ := exists_nat_gt (4 / η)
  refine ⟨max N1 640000, fun n hn d hd => ?_⟩
  have hn1 : 640000 ≤ n := le_of_max_le_right hn
  have hnη : 4 / η < n := lt_of_lt_of_le hN1 (by exact_mod_cast le_of_max_le_left hn)
  have hP := unifSphere_isProb d (by omega)
  haveI : IsProbabilityMeasure (prior n d) := by unfold prior; infer_instance
  have hb := main_bound n d hn1 hd
  have h1 : (prior n d).real (eventF n d)ᶜ ≤ 4 / n :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hb
  have hU : (prior n d).real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have h2 : 1 ≤ (prior n d).real (eventF n d) + (prior n d).real (eventF n d)ᶜ := by
    calc (1 : ℝ) = (prior n d).real (eventF n d ∪ (eventF n d)ᶜ) := by
          rw [Set.union_compl_self]; exact hU.symm
      _ ≤ _ := measureReal_union_le _ _
  have h3 : 4 / (n : ℝ) ≤ η := by
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hnη
    rw [div_le_iff₀ hn0]
    rw [div_lt_iff₀ hη] at hnη
    linarith
  linarith

end RGGThreshold.RBL2

open RGGThreshold in
theorem solution :
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ, 2 * n ≤ d →
    1 - η ≤ (RGGDetect.prior n d).real (eventF n d) :=
  RGGThreshold.RBL2.lemma25
