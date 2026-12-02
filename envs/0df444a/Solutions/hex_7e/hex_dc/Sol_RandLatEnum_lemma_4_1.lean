-- Prove2me | solution 1 for RandLatEnum.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:33:44.217938+00:00
-- url     : https://prove2.me/submissions/d6e66116-e94b-46e8-a5f6-9ff0808a3cef

import Mathlib
import Definitions.hex_49.hex_e5.Def_KannanLattice_Core_Lattice
import Definitions.hex_dd.hex_07.Def_KannanLattice_Core_IsReduced
import Definitions.hex_21.hex_5f.Def_RandLatEnum_prefixLogDet
import Definitions.hex_b0.hex_c4.Def_RandLatEnum_pH
import Theorems.hex_49.hex_ac.Thm_RandLatEnum_lemma_2_1

section
namespace RandLatEnum.Dev.L41

open KannanLattice.Core InnerProductSpace Submodule Set

lemma gs_unique {d k : ℕ} (f : Fin d → EuclideanSpace ℝ (Fin k)) (n : Fin d)
    (x : EuclideanSpace ℝ (Fin k))
    (h1 : f n - x ∈ span ℝ (f '' Iio n))
    (h2 : x ∈ (span ℝ (f '' Iio n))ᗮ) : x = gramSchmidt ℝ f n := by
  have hS : span ℝ (gramSchmidt ℝ f '' Iio n) = span ℝ (f '' Iio n) := span_gramSchmidt_Iio ℝ f n
  have hg1 : f n - gramSchmidt ℝ f n ∈ span ℝ (f '' Iio n) := by
    rw [← hS]
    have e : f n - gramSchmidt ℝ f n =
        ∑ i ∈ Finset.Iio n, (ℝ ∙ gramSchmidt ℝ f i).starProjection (f n) := by
      rw [sub_eq_iff_eq_add']; exact gramSchmidt_def' ℝ f n
    rw [e]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i < n := Finset.mem_Iio.1 hi
    have hmem : (ℝ ∙ gramSchmidt ℝ f i).starProjection (f n) ∈ ℝ ∙ gramSchmidt ℝ f i :=
      starProjection_apply_mem _ _
    have hle : (ℝ ∙ gramSchmidt ℝ f i) ≤ span ℝ (gramSchmidt ℝ f '' Iio n) :=
      span_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ hi'))
    exact hle hmem
  have hg2 : gramSchmidt ℝ f n ∈ (span ℝ (f '' Iio n))ᗮ := by
    rw [← hS, Submodule.mem_orthogonal']
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨l, hl, rfl⟩
      exact gramSchmidt_orthogonal ℝ f (ne_of_gt (Set.mem_Iio.1 hl))
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro a x _ hx; rw [inner_smul_right, hx, mul_zero]
  have hm : x - gramSchmidt ℝ f n ∈ span ℝ (f '' Iio n) := by
    have := Submodule.sub_mem _ h1 hg1
    have e : f n - x - (f n - gramSchmidt ℝ f n) = gramSchmidt ℝ f n - x := by abel
    rw [e] at this
    have := Submodule.neg_mem _ this
    simpa using this
  have ho : x - gramSchmidt ℝ f n ∈ (span ℝ (f '' Iio n))ᗮ := Submodule.sub_mem _ h2 hg2
  have := Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint (span ℝ (f '' Iio n))) _ hm ho
  exact sub_eq_zero.1 this


lemma gs_sub_mem {d k : ℕ} (f : Fin d → EuclideanSpace ℝ (Fin k)) (n : Fin d) :
    f n - gramSchmidt ℝ f n ∈ span ℝ (f '' Iio n) := by
  have hS : span ℝ (gramSchmidt ℝ f '' Iio n) = span ℝ (f '' Iio n) := span_gramSchmidt_Iio ℝ f n
  rw [← hS]
  have e : f n - gramSchmidt ℝ f n =
      ∑ i ∈ Finset.Iio n, (ℝ ∙ gramSchmidt ℝ f i).starProjection (f n) := by
    rw [sub_eq_iff_eq_add']; exact gramSchmidt_def' ℝ f n
  rw [e]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i < n := Finset.mem_Iio.1 hi
  have hmem : (ℝ ∙ gramSchmidt ℝ f i).starProjection (f n) ∈ ℝ ∙ gramSchmidt ℝ f i :=
    starProjection_apply_mem _ _
  have hle : (ℝ ∙ gramSchmidt ℝ f i) ≤ span ℝ (gramSchmidt ℝ f '' Iio n) :=
    span_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ hi'))
  exact hle hmem

lemma gs_orth_mem {d k : ℕ} (f : Fin d → EuclideanSpace ℝ (Fin k)) (n : Fin d) :
    gramSchmidt ℝ f n ∈ (span ℝ (f '' Iio n))ᗮ := by
  have hS : span ℝ (gramSchmidt ℝ f '' Iio n) = span ℝ (f '' Iio n) := span_gramSchmidt_Iio ℝ f n
  rw [← hS, Submodule.mem_orthogonal']
  intro u hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨l, hl, rfl⟩
    exact gramSchmidt_orthogonal ℝ f (ne_of_gt (Set.mem_Iio.1 hl))
  · simp
  · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
  · intro a x _ hx; rw [inner_smul_right, hx, mul_zero]

/-- The tail of the basis from index `i`, projected orthogonally to the first `i` vectors. -/
noncomputable def tail {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k)) (i : Fin d) (m : ℕ)
    (hm : (i : ℕ) + m = d) : Fin m → EuclideanSpace ℝ (Fin k) :=
  fun j => projOrth b i (b ⟨i + j, by have := j.isLt; omega⟩)

lemma projOrth_eq {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k)) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin k)) :
    projOrth b i x = x - (span ℝ (b '' Iio i)).starProjection x := by
  unfold projOrth
  rw [starProjection_orthogonal_val]

lemma projOrth_of_lt {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k)) (i l : Fin d)
    (h : l < i) : projOrth b i (b l) = 0 := by
  rw [projOrth_eq, sub_eq_zero]
  symm
  rw [starProjection_eq_self_iff]
  exact subset_span ⟨l, h, rfl⟩

lemma tail_gs {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k)) (i : Fin d) (m : ℕ)
    (hm : (i : ℕ) + m = d) (j : Fin m) :
    gramSchmidt ℝ (tail b i m hm) j = gramSchmidt ℝ b ⟨i + j, by have := j.isLt; omega⟩ := by
  set σ : Fin d := ⟨i + j, by have := j.isLt; omega⟩ with hσ
  have hiσ : i ≤ σ := by rw [Fin.le_def]; simp [hσ]
  have hV : span ℝ (b '' Iio i) ≤ span ℝ (b '' Iio σ) :=
    span_mono (Set.image_mono (Set.Iio_subset_Iio hiσ))
  have hg := gs_orth_mem b σ
  have hPg : projOrth b i (gramSchmidt ℝ b σ) = gramSchmidt ℝ b σ := by
    have : gramSchmidt ℝ b σ ∈ (span ℝ (b '' Iio i))ᗮ := Submodule.orthogonal_le hV hg
    unfold projOrth
    exact starProjection_eq_self_iff.2 this
  -- tail elements lie in span(b '' Iio σ)
  have htail : ∀ l : Fin m, l < j → tail b i m hm l ∈ span ℝ (b '' Iio σ) := by
    intro l hl
    unfold tail
    rw [projOrth_eq]
    refine Submodule.sub_mem _ (subset_span ⟨_, ?_, rfl⟩) (hV (starProjection_apply_mem _ _))
    show (⟨i + l, _⟩ : Fin d) < σ
    rw [Fin.lt_def]; simp [hσ]; exact hl
  symm
  apply gs_unique
  · have hmap : ∀ y ∈ span ℝ (b '' Iio σ),
        projOrth b i y ∈ span ℝ (tail b i m hm '' Iio j) := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨l, hl, rfl⟩
        by_cases hli : l < i
        · rw [projOrth_of_lt b i l hli]; exact Submodule.zero_mem _
        · have hli' : (i : ℕ) ≤ l := not_lt.1 hli
          have hlσ : (l : ℕ) < i + j := hl
          refine subset_span ⟨⟨l - i, by omega⟩, ?_, ?_⟩
          · show (⟨(l:ℕ) - i, _⟩ : Fin m) < j
            rw [Fin.lt_def]; simp; omega
          · unfold tail
            congr 2
            ext; simp; omega
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
    have := hmap _ (gs_sub_mem b σ)
    rw [map_sub, hPg] at this
    exact this
  · have hle : span ℝ (tail b i m hm '' Iio j) ≤ span ℝ (b '' Iio σ) := by
      rw [Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      exact htail l hl
    exact Submodule.orthogonal_le hle hg


lemma tail_li {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k)) (hb : LinearIndependent ℝ b)
    (i : Fin d) (m : ℕ) (hm : (i : ℕ) + m = d) : LinearIndependent ℝ (tail b i m hm) := by
  set σ : Fin m → Fin d := fun j => ⟨i + j, by have := j.isLt; omega⟩ with hσ
  have hσi : Function.Injective σ := by
    intro a c h
    simp only [hσ, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  have h1 : LinearIndependent ℝ (b ∘ σ) := hb.comp σ hσi
  have h2 : Disjoint (span ℝ (range (b ∘ σ)))
      (LinearMap.ker (projOrth b i : EuclideanSpace ℝ (Fin k) →L[ℝ] _).toLinearMap) := by
    have hd : Disjoint (span ℝ (b '' Iio i)) (span ℝ (b '' range σ)) := by
      refine hb.disjoint_span_image ?_
      rw [Set.disjoint_left]
      rintro x hx ⟨j, rfl⟩
      have := Set.mem_Iio.1 hx
      rw [Fin.lt_def] at this
      simp [hσ] at this
    have hker : LinearMap.ker (projOrth b i : EuclideanSpace ℝ (Fin k) →L[ℝ] _).toLinearMap
        ≤ span ℝ (b '' Iio i) := by
      intro x hx
      have hx' : projOrth b i x = 0 := hx
      rw [projOrth_eq, sub_eq_zero] at hx'
      rw [hx']
      exact starProjection_apply_mem _ _
    rw [Set.range_comp] at *
    exact (hd.symm).mono_right hker
  have := h1.map h2
  exact this

lemma tail_lattice {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k)) (i : Fin d) (m : ℕ)
    (hm : (i : ℕ) + m = d) :
    (lattice (tail b i m hm) : Set (EuclideanSpace ℝ (Fin k))) = projLattice b i := by
  set f : EuclideanSpace ℝ (Fin k) →ₗ[ℤ] EuclideanSpace ℝ (Fin k) :=
    (projOrth b i : EuclideanSpace ℝ (Fin k) →L[ℝ] _).toLinearMap.restrictScalars ℤ with hf
  have hproj : (projLattice b i : Set (EuclideanSpace ℝ (Fin k))) =
      (Submodule.map f (lattice b) : Set _) := by
    rw [Submodule.map_coe]; rfl
  rw [hproj]
  congr 1
  apply le_antisymm
  · unfold lattice
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨b ⟨i + j, by have := j.isLt; omega⟩, subset_span ⟨_, rfl⟩, rfl⟩
  · rw [Submodule.map_le_iff_le_comap]
    unfold lattice
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    show projOrth b i (b l) ∈ _
    by_cases hli : l < i
    · rw [projOrth_of_lt b i l hli]; exact Submodule.zero_mem _
    · have hli' : (i : ℕ) ≤ l := not_lt.1 hli
      refine subset_span ⟨⟨l - i, by have := l.isLt; omega⟩, ?_⟩
      unfold tail
      congr 2
      ext; simp; omega


/-- `ln a_n` as a function on `ℕ` (junk value `0` out of range). -/
noncomputable def lgf {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k)) (n : ℕ) : ℝ :=
  if h : n < d then Real.log (gsLen b ⟨n, h⟩) else 0

lemma gsLen_pos {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k)) (hb : LinearIndependent ℝ b)
    (l : Fin d) : 0 < gsLen b l := by
  unfold gsLen
  exact norm_pos_iff.2 (gramSchmidt_ne_zero l hb)

lemma prefix_eq_range {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k)) (j : ℕ) (hj : j ≤ d) :
    prefixLogDet b j = ∑ n ∈ Finset.range j, lgf b n := by
  unfold prefixLogDet
  rw [Finset.sum_filter]
  have h1 : ∀ l : Fin d, (if (l : ℕ) < j then Real.log (gsLen b l) else 0) =
      (fun n : ℕ => if n < j then lgf b n else 0) l := by
    intro l
    simp [lgf, l.isLt]
  rw [Finset.sum_congr rfl (fun l _ => h1 l)]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => if n < j then lgf b n else 0) d]
  rw [← Finset.sum_filter]
  congr 1
  ext n; simp; omega

lemma logdet_eq {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k)) (hb : LinearIndependent ℝ b) :
    Real.log (latticeDet b) = ∑ n ∈ Finset.range d, lgf b n := by
  unfold latticeDet
  rw [Real.log_prod (fun l _ => (gsLen_pos b hb l).ne')]
  rw [← Fin.sum_univ_eq_sum_range (lgf b) d]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [lgf, l.isLt]

lemma gsLen_tail {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k)) (i : Fin d) (m : ℕ)
    (hm : (i : ℕ) + m = d) (j : Fin m) :
    gsLen (tail b i m hm) j = gsLen b ⟨i + j, by have := j.isLt; omega⟩ := by
  unfold gsLen
  rw [tail_gs]

lemma key {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k)) (hb : LinearIndependent ℝ b)
    (hdet : latticeDet b = 1) (hred : IsReduced b) (i : ℕ) (hi : i < d) :
    lgf b i ≤ 1 / 2 * Real.log ((d : ℝ) - i) - (∑ n ∈ Finset.range i, lgf b n) / ((d : ℝ) - i) := by
  obtain ⟨m, hm⟩ : ∃ m, i + m = d := ⟨d - i, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hmR : ((d : ℝ) - i) = m := by rw [← hm]; push_cast; ring
  rw [hmR]
  set b' := tail b ⟨i, hi⟩ m hm with hb'
  have hli : LinearIndependent ℝ b' := tail_li b hb ⟨i, hi⟩ m hm
  have h21 := (RandLatEnum.lemma_2_1.1 m k b' hm1 hli)
  have hlam : lambdaOne (lattice b' : Set (EuclideanSpace ℝ (Fin k))) = gsLen b ⟨i, hi⟩ := by
    rw [hb', tail_lattice]
    exact (hred.1 ⟨i, hi⟩).symm
  -- determinant of the tail
  have hDpos : 0 < latticeDet b' :=
    Finset.prod_pos (fun j _ => gsLen_pos b' hli j)
  have hlogD : Real.log (latticeDet b') = - ∑ n ∈ Finset.range i, lgf b n := by
    rw [logdet_eq b' hli]
    have h0 := logdet_eq b hb
    rw [hdet, Real.log_one] at h0
    have h3 := Finset.sum_range_add (lgf b) i m
    rw [hm] at h3
    have : ∑ n ∈ Finset.range m, lgf b' n = ∑ x ∈ Finset.range m, lgf b (i + x) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_range.1 hn
      have h2 : i + n < d := by omega
      simp only [lgf, hn', h2, dif_pos]
      rw [hb', gsLen_tail]
    rw [this]
    linarith
  have hD1 : 0 < latticeDet b' ^ ((1 : ℝ) / m) := Real.rpow_pos_of_pos hDpos _
  have hle : gsLen b ⟨i, hi⟩ ≤ Real.sqrt m * latticeDet b' ^ ((1 : ℝ) / m) := by
    have := h21.1.trans h21.2
    rw [hlam, div_le_iff₀ hD1] at this
    exact this
  have hapos := gsLen_pos b hb ⟨i, hi⟩
  have hlog := Real.log_le_log hapos hle
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  rw [Real.log_mul (Real.sqrt_pos.2 hmpos).ne' hD1.ne', Real.log_sqrt hmpos.le,
    Real.log_rpow hDpos, hlogD] at hlog
  have e : lgf b i = Real.log (gsLen b ⟨i, hi⟩) := by simp [lgf, hi]
  rw [e]
  calc _ ≤ _ := hlog
    _ = _ := by field_simp; ring


lemma log_sub_one_ge (n : ℝ) (hn : 2 ≤ n) :
    1 / n ≤ Real.log n - Real.log (n - 1) := by
  have h1 : 0 < n - 1 := by linarith
  have h0 : 0 < n := by linarith
  have := Real.log_le_sub_one_of_pos (show 0 < (n - 1) / n by positivity)
  rw [Real.log_div h1.ne' h0.ne'] at this
  have e : (n - 1) / n - 1 = -(1 / n) := by field_simp; ring
  rw [e] at this
  linarith

lemma recur (d : ℕ) (P : ℕ → ℝ) (hP0 : P 0 = 0)
    (hstep : ∀ i, i < d →
      P (i + 1) ≤ P i + 1 / 2 * Real.log ((d : ℝ) - i) - P i / ((d : ℝ) - i)) :
    ∀ i, i < d → P i ≤ 1 / 2 * Real.log d *
      (1 + ((d : ℝ) - i) * (Real.log d - Real.log ((d : ℝ) - i))) := by
  intro i
  induction i with
  | zero =>
    intro hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 ≤ Real.log d := Real.log_nonneg hd1
    simp [hP0]
    linarith
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have hst := hstep i (by omega)
    set n : ℝ := (d : ℝ) - i with hn
    have hn2 : (2 : ℝ) ≤ n := by
      have : (i : ℝ) + 2 ≤ d := by exact_mod_cast hi
      rw [hn]; linarith
    have hn0 : 0 < n := by linarith
    set L := Real.log d with hL
    have hnd : n ≤ d := by rw [hn]; have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith
    have hlogn : Real.log n ≤ L := Real.log_le_log hn0 hnd
    have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have hL0 : 0 ≤ L := hlogn0.trans hlogn
    have hk := log_sub_one_ge n hn2
    have hu : n * (1 / n) = 1 := by field_simp
    have hu0 : 0 ≤ 1 / n := by positivity
    have e1 : ((d : ℝ) - ((i + 1 : ℕ) : ℝ)) = n - 1 := by rw [hn]; push_cast; ring
    rw [e1]
    have hPi : P i / n = P i * (1 / n) := by ring
    rw [hPi] at hst
    have h1 : P i * (1 - 1 / n) ≤ (1 / 2 * L * (1 + n * (L - Real.log n))) * (1 - 1 / n) := by
      apply mul_le_mul_of_nonneg_right ih'
      have : 1 / n ≤ 1 := by rw [div_le_one hn0]; linarith
      linarith
    have h2 : 0 ≤ L * (n - 1) * (Real.log n - Real.log (n - 1) - 1 / n) :=
      mul_nonneg (mul_nonneg hL0 (by linarith)) (by linarith)
    have hnu : n * (1 - 1 / n) = n - 1 := by linarith
    have hnu2 : (n - 1) * (1 / n) = 1 - 1 / n := by linarith
    have h4 : (1 / 2 * L * (1 + n * (L - Real.log n))) * (1 - 1 / n) =
        1 / 2 * L * (1 - 1 / n) + 1 / 2 * L * (L - Real.log n) * (n - 1) := by
      rw [← hnu]; ring
    have h5 : L * (n - 1) * (1 / n) = L * (1 - 1 / n) := by rw [mul_assoc, hnu2]
    have h6 : L * (n - 1) * (Real.log n - Real.log (n - 1) - 1 / n) =
        L * (n - 1) * (Real.log n - Real.log (n - 1)) - L * (1 - 1 / n) := by
      rw [mul_sub, h5]
    rw [h6] at h2
    rw [h4] at h1
    have hu1 : 1 / n * L ≤ L := by
      have : 1 / n ≤ 1 := by rw [div_le_one hn0]; linarith
      nlinarith
    nlinarith [h1, h2, hst, hlogn, hu1]


lemma prefix_bound {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k))
    (hb : LinearIndependent ℝ b) (hdet : latticeDet b = 1) (hred : IsReduced b)
    (hd : 2 ≤ d) (j : ℕ) (hj : j ≤ d) :
    prefixLogDet b j / (d * Real.log d) ≤ 1 / (2 * d) + pH ((j : ℝ) / d) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL : 0 < Real.log d := Real.log_pos (by linarith)
  rw [prefix_eq_range b j hj]
  rcases Nat.lt_or_eq_of_le hj with hjd | hjd
  · set P : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, lgf b i with hP
    have hrec := recur d P (by simp [hP]) (by
      intro i hi
      have := key b hb hdet hred i hi
      have e : P (i + 1) = P i + lgf b i := by simp [hP, Finset.sum_range_succ]
      rw [e]
      linarith) j hjd
    have hn : (0 : ℝ) < (d : ℝ) - j := by
      have : (j : ℝ) + 1 ≤ d := by exact_mod_cast hjd
      linarith
    have hpH : pH ((j : ℝ) / d) = (((d : ℝ) - j) / d) / 2 * (Real.log d - Real.log ((d : ℝ) - j)) := by
      unfold pH
      have e : 1 - (j : ℝ) / d = ((d : ℝ) - j) / d := by field_simp
      rw [e, Real.log_div hn.ne' hd0.ne']
      ring
    rw [hpH, div_le_iff₀ (by positivity)]
    have e2 : (1 / (2 * (d : ℝ)) + (((d : ℝ) - j) / d) / 2 * (Real.log d - Real.log ((d : ℝ) - j))) *
        (d * Real.log d) =
        1 / 2 * Real.log d * (1 + ((d : ℝ) - j) * (Real.log d - Real.log ((d : ℝ) - j))) := by
      field_simp
    rw [e2]
    exact hrec
  · subst hjd
    have h0 : ∑ i ∈ Finset.range j, lgf b i = 0 := by
      rw [← logdet_eq b hb, hdet, Real.log_one]
    rw [h0]
    have hj0 : (j : ℝ) ≠ 0 := hd0.ne'
    simp [pH, div_self hj0]

lemma pH_unif (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist s t < δ → pH s < pH t + ε := by
  have hc : Continuous pH := by
    have : Continuous fun t : ℝ => -(1 / 2) * ((1 - t) * Real.log (1 - t)) :=
      continuous_const.mul (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
    convert this using 1
    ext t; unfold pH; ring
  have hu := (isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  refine ⟨δ, hδ, fun s hs t ht hst => ?_⟩
  have := h s hs t ht hst
  rw [Real.dist_eq] at this
  have := (abs_lt.1 this).2
  linarith

theorem main (ε : ℝ) (hε : 0 < ε) : ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ (k : ℕ)
    (b : Fin d → EuclideanSpace ℝ (Fin k)),
      LinearIndependent ℝ b → latticeDet b = 1 → IsReduced b →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        prefixLogDet b ⌊t * d⌋₊ / (d * Real.log d) ≤ pH t + ε := by
  obtain ⟨δ, hδ, hu⟩ := pH_unif (ε / 2) (by linarith)
  refine ⟨⌈1 / ε + 1 / δ⌉₊ + 2, fun d hd k b hb hdet hred t ht0 ht1 => ?_⟩
  have hdR : (⌈1 / ε + 1 / δ⌉₊ : ℝ) + 2 ≤ d := by exact_mod_cast hd
  have hceil := Nat.le_ceil (1 / ε + 1 / δ)
  have hd2 : 2 ≤ d := by omega
  have hd2R : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hd0 : (0 : ℝ) < d := by linarith
  have h1ε : 1 / ε > 0 := by positivity
  have h1δ : 1 / δ > 0 := by positivity
  have hdε : 1 / ε ≤ d := by linarith
  have hdδ : 1 / δ < d := by linarith
  set j := ⌊t * d⌋₊ with hj
  have hjle : (j : ℝ) ≤ t * d := Nat.floor_le (by positivity)
  have hjlt : t * d < j + 1 := Nat.lt_floor_add_one _
  have hjd : j ≤ d := by
    have : (j : ℝ) ≤ d := by nlinarith
    exact_mod_cast this
  have hpb := prefix_bound b hb hdet hred hd2 j hjd
  have hs0 : 0 ≤ (j : ℝ) / d := by positivity
  have hs1 : (j : ℝ) / d ≤ 1 := by rw [div_le_one hd0]; exact_mod_cast hjd
  have hst : (j : ℝ) / d ≤ t := by rw [div_le_iff₀ hd0]; exact hjle
  have hts : t - (j : ℝ) / d < δ := by
    have : t - (j : ℝ) / d < 1 / d := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hd0]
      linarith
    refine this.trans ?_
    rw [div_lt_iff₀ hd0]
    rw [div_lt_iff₀ hδ] at hdδ
    linarith
  have hpH := hu _ ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩ (by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
  have h12 : 1 / (2 * (d : ℝ)) ≤ ε / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ hε] at hdε
    nlinarith
  linarith

end RandLatEnum.Dev.L41

namespace RandLatEnum

open KannanLattice.Core

theorem chk_lemma_4_1 :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ (k : ℕ) (b : Fin d → EuclideanSpace ℝ (Fin k)),
      LinearIndependent ℝ b → latticeDet b = 1 → IsReduced b →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        prefixLogDet b ⌊t * d⌋₊ / (d * Real.log d) ≤ pH t + ε := Dev.L41.main

end RandLatEnum

end

theorem solution : type_of% @RandLatEnum.chk_lemma_4_1 := @RandLatEnum.chk_lemma_4_1
