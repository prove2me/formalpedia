-- Prove2me | solution 1 for BilatMatch.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T14:23:53.412667+00:00
-- url     : https://prove2.me/submissions/215c0953-ab61-4a50-a27a-46f1aafa579c

import Mathlib
import Definitions.hex_90.hex_38.Def_BilatMatch_reconLaw
import Definitions.hex_f0.hex_78.Def_BilatMatch_envelope

section
open MeasureTheory
open scoped ENNReal
namespace BilatMatch

theorem bm_atoms_subset {μ : Measure ℝ} {D : Set ℝ} (hD : μ Dᶜ = 0) :
    atoms μ ⊆ D := by
  intro x hx
  by_contra h
  exact hx.ne' (measure_mono_null (Set.singleton_subset_iff.mpr h) hD)

theorem bm_finite_atoms {μ : Measure ℝ} (hμ : IsFiniteSupport μ) :
    (atoms μ).Finite ∧ (∀ᵐ t ∂μ, t ∈ atoms μ) := by
  classical
  obtain ⟨hprob,s,hs⟩ := hμ
  refine ⟨s.finite_toSet.subset (bm_atoms_subset hs), ?_⟩
  have ha (x : s) : ∀ᵐ t ∂μ, t = x.val → x.val ∈ atoms μ := by
    by_cases h : μ {x.val} = 0
    · have hne : ∀ᵐ t ∂μ, t ≠ x.val := by simpa [ae_iff] using h
      exact hne.mono fun _ ht h' => (ht h').elim
    · exact ae_of_all _ (fun _ _ => pos_of_ne_zero h)
  filter_upwards [mem_ae_iff.mpr hs, ae_all_iff.mpr ha] with t ht hall
  exact hall ⟨t,ht⟩ rfl

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm37_sorted {F : Measure ℝ} (hF : IsFiniteSupport F) :
    StrictMono (fun k : Fin (nAtoms F) => sortedAtom F k) ∧
    range (fun k : Fin (nAtoms F) => sortedAtom F k) = atoms F := by
  classical
  let h := (bm_finite_atoms hF).1
  let T := h.toFinset
  have he : T.card = nAtoms F := by simp [nAtoms,sortedAtoms,h,T]
  have hv : (fun k : Fin (nAtoms F) => sortedAtom F k) = T.orderEmbOfFin he := by
    funext k
    rw [Finset.orderEmbOfFin_apply]
    have ht : (T.sort (· ≤ ·)).length = nAtoms F := (T.length_sort (· ≤ ·)).trans he
    have hk : k.val < (T.sort (· ≤ ·)).length := ht.symm ▸ k.2
    simp only [sortedAtom,sortedAtoms,dif_pos h,List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hk]
    rfl
  rw [hv]
  exact ⟨(T.orderEmbOfFin he).strictMono,(T.range_orderEmbOfFin he).trans h.coe_toFinset⟩

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bmB3_mass_pos {F : Measure ℝ} (hf : IsFiniteSupport F) {k : ℕ} (hk : k < nAtoms F) :
    0 < atomMass F k := by
  let : IsProbabilityMeasure F := hf.1
  have hr := (bm37_sorted hf).2
  have hm : sortedAtom F k ∈ atoms F := hr ▸ mem_range_self (f:=fun i : Fin (nAtoms F) => sortedAtom F i) ⟨k,hk⟩
  exact ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)

theorem bmB3_cumulative {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (ha : 0 ≤ α)
    (hknot : ∀ k < nAtoms F, minorantAt α F k ≤
      (∑ i ∈ Finset.range (k+1),atomMass F i * sortedAtom F i) + α*atomCum F k*sortedAtom F k) :
    ∀ k ≤ nAtoms F, reconCum α F k ≤ ∑ i ∈ Finset.range k, atomMass F i * sortedAtom F i := by
  intro k
  induction k with
  | zero => simp [reconCum]
  | succ k ih =>
    intro hn
    have hk : k < nAtoms F := hn
    have hp := bmB3_mass_pos hf hk
    have hc : 0 ≤ atomCum F k := ENNReal.toReal_nonneg
    let m := atomMass F k
    let b := α*atomCum F k
    let z := sortedAtom F k
    let d := reconCost α F k
    let c := ∑ i ∈ Finset.range k, atomMass F i*sortedAtom F i
    let r := reconCum α F k
    have hb : 0 ≤ b := mul_nonneg ha hc
    have hs : 0 < m+b := add_pos_of_pos_of_nonneg hp hb
    have hv := hknot k hk
    rw [Finset.sum_range_succ] at hv
    change minorantAt α F k ≤ c+m*z+b*z at hv
    have h1 : (m+b)*d = minorantAt α F k-r := by
      dsimp [d,reconCost,m,b,r]
      field_simp [(show atomMass F k + α*atomCum F k ≠ 0 from hs.ne')]
    have h2 : r ≤ c := ih hk.le
    rw [Finset.sum_range_succ]
    change r + m*d ≤ c+m*z
    apply (le_of_mul_le_mul_left _ hs)
    nlinarith [mul_le_mul_of_nonneg_left hv hp.le, mul_le_mul_of_nonneg_left h2 hb,
      congrArg (fun x : ℝ => m*x) h1]

theorem bmB3_recon_sum (F : Measure ℝ) (α : ℝ) (k : ℕ) :
    reconCum α F k = ∑ i ∈ Finset.range k, atomMass F i * reconCost α F i := by
  induction k with
  | zero => simp [reconCum]
  | succ k ih =>
    change reconCum α F k + atomMass F k*reconCost α F k = _
    rw [ih,Finset.sum_range_succ]
end BilatMatch
end

section
namespace BilatMatch

theorem bmB3_hinge_compare {n : ℕ} (p c d : ℕ → ℝ) (hp : ∀ k < n, 0 ≤ p k)
    (hc : ∀ i j, i ≤ j → j < n → c i ≤ c j)
    (hprefix : ∀ k ≤ n, ∑ i ∈ Finset.range k, p i*d i ≤ ∑ i ∈ Finset.range k, p i*c i)
    (x : ℝ) :
    ∑ i ∈ Finset.range n, p i*max (x-c i) 0 ≤ ∑ i ∈ Finset.range n, p i*max (x-d i) 0 := by
  classical
  let P := (Finset.range n).filter (fun k => c k < x)
  have ho : (∑ i ∈ Finset.range n, p i*max (x-c i) 0) = ∑ i ∈ P, p i*(x-c i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : c i < x
    · simp [h,max_eq_left (sub_nonneg.mpr h.le)]
    · simp [h,max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
  rw [ho]
  by_cases hne : P.Nonempty
  · let k := P.max' hne
    have hkt : k < n ∧ c k < x := by
      have h := (Finset.mem_filter.mp (P.max'_mem hne))
      exact ⟨Finset.mem_range.mp h.1,h.2⟩
    have he : P = Finset.range (k+1) := by
      ext i
      constructor
      · intro h
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (P.le_max' i h))
      · intro hi
        have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hik.trans_lt hkt.1),(hc i k hik hkt.1).trans_lt hkt.2⟩
    rw [he]
    have hkn : k+1 ≤ n := hkt.1
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), p i*(x-d i) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        exact sub_le_sub_left (hprefix _ hkn) _
      _ ≤ ∑ i ∈ Finset.range (k+1), p i*max (x-d i) 0 := by
        exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_max_left _ _)
          (hp i ((Finset.mem_range.mp hi).trans_le hkn))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn) (fun i hi _ =>
        mul_nonneg (hp i (Finset.mem_range.mp hi)) (le_max_right _ _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hp _ (Finset.mem_range.mp hi)) (le_max_right _ _)
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm37_enum_sum {F : Measure ℝ} (hF : IsFiniteSupport F) :
    F = ∑ i : Fin (nAtoms F), F {sortedAtom F i} • Measure.dirac (sortedAtom F i) := by
  classical
  let M := (bm_finite_atoms hF).1.toFinset
  have h := bm37_sorted hF
  have hs : F = ∑ x ∈ M, F {x} • Measure.dirac x := Measure.ae_mem_finset_iff.mp
    (by simpa [M] using (bm_finite_atoms hF).2)
  apply hs.trans
  symm
  apply Finset.sum_bij (fun (i : Fin (nAtoms F)) _ => sortedAtom F i)
  · intro i _
    exact (bm_finite_atoms hF).1.mem_toFinset.mpr (h.2 ▸ mem_range_self i)
  · exact fun _ _ _ _ he => h.1.injective he
  · intro x hx
    have : x ∈ range (fun i : Fin (nAtoms F) => sortedAtom F i) := h.2 ▸ (bm_finite_atoms hF).1.mem_toFinset.mp hx
    obtain ⟨i,rfl⟩ := this
    exact ⟨i,Finset.mem_univ _,rfl⟩
  · intros; rfl

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bmB3_eval (F : Measure ℝ) (hf : IsFiniteSupport F) (v : ℕ → ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂(∑ i ∈ Finset.range (nAtoms F), F {sortedAtom F i} • Measure.dirac (v i))) =
      ∑ i ∈ Finset.range (nAtoms F), atomMass F i * f (v i) := by
  let : IsProbabilityMeasure F := hf.1
  rw [integral_finsetSum_measure (fun i _ => (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _))]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,atomMass]

theorem bmB3_compare {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (ha : 0 ≤ α)
    (hknot : ∀ k < nAtoms F, minorantAt α F k ≤
      (∑ i ∈ Finset.range (k+1),atomMass F i * sortedAtom F i) + α*atomCum F k*sortedAtom F k)
    (x : ℝ) : ∫ c, max (x-c) 0 ∂F ≤ ∫ c, max (x-c) 0 ∂reconLaw α F := by
  classical
  let v := sortedAtom F
  have hF : F = ∑ i ∈ Finset.range (nAtoms F), F {sortedAtom F i} • Measure.dirac (v i) := by
    exact (bm37_enum_sum hf).trans (Fin.sum_univ_eq_sum_range (fun i => F {sortedAtom F i} • Measure.dirac (v i)) _)
  calc
    _ = ∑ i ∈ Finset.range (nAtoms F), atomMass F i * max (x-v i) 0 := by
      conv_lhs => rw [hF]
      exact bmB3_eval F hf v _
    _ ≤ ∑ i ∈ Finset.range (nAtoms F), atomMass F i * max (x-reconCost α F i) 0 := by
      apply bmB3_hinge_compare
      · intro k hk
        exact (bmB3_mass_pos hf hk).le
      · intro i j hij hj
        exact (bm37_sorted hf).1.monotone (show (⟨i,hij.trans_lt hj⟩ : Fin (nAtoms F)) ≤ ⟨j,hj⟩ from hij)
      · intro k hk
        rw [←bmB3_recon_sum]
        exact bmB3_cumulative hf ha hknot k hk
    _ = _ := (bmB3_eval F hf (reconCost α F) (fun t => max (x-t) 0)).symm
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm38_int_atoms {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
    (hfull : ∀ᵐ t ∂μ, t ∈ D) (f : ℝ → ℝ) :
    ∫ t, f t ∂μ = ∑ t ∈ D, μ.real {t} * f t := by
  simpa only [Measure.restrict_eq_self_of_ae_mem hfull, smul_eq_mul] using
    (setIntegral_finset (μ := μ) D (IntegrableOn.finset (f := f)))

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

private theorem bm37_cdf_width {F : Measure ℝ} [IsFiniteMeasure F] (x : ℝ) :
    F.real {x} = F.real (Iic x) - F.real (Iio x) := by
  simpa [Iic_sdiff_Iio_same] using
    measureReal_sdiff (μ := F) (s₁ := Iic x) (s₂ := Iio x) Iio_subset_Iic_self measurableSet_Iio

def bm37Part (F : Measure ℝ) (q x : ℝ) : ℝ :=
  min (F.real {x}) (max 0 (q - F.real (Iio x)))

theorem bm37_part_below {F : Measure ℝ} [IsFiniteMeasure F] {q x : ℝ} (hq : F.real (Iic x) ≤ q) :
    bm37Part F q x = F.real {x} := by
  unfold bm37Part
  apply min_eq_left
  exact (by linarith [bm37_cdf_width (F:=F) x] : F.real {x} ≤ q - F.real (Iio x)).trans (le_max_right _ _)

theorem bm37_part_above {F : Measure ℝ} [IsFiniteMeasure F] {q x : ℝ} (hq : q ≤ F.real (Iio x)) :
    bm37Part F q x = 0 := by simp [bm37Part,max_eq_left (sub_nonpos.mpr hq),measureReal_nonneg]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm37_curve_cut {F : Measure ℝ} (hf : IsFiniteSupport F) {U : Set ℝ} (hm : MeasurableSet U)
    (hU : ∀ a ∈ atoms F, ∀ b ∈ atoms F, a ≤ b → b ∈ U → a ∈ U) (s : ℝ → ℝ) :
    cumCurve F s (F.real U) = ∫ t in U, s t ∂F := by
  classical
  let : IsProbabilityMeasure F := hf.1
  let D := (bm_finite_atoms hf).1.toFinset
  have hd : ∀ᵐ t ∂F, t ∈ D := by simpa [D] using (bm_finite_atoms hf).2
  rw [← integral_indicator hm,bm38_int_atoms hd,cumCurve,finsum_mem_eq_finite_toFinset_sum _ (bm_finite_atoms hf).1]
  change ∑ t ∈ D, s t * bm37Part F (F.real U) t = _
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := (bm_finite_atoms hf).1.mem_toFinset.mp ht
  by_cases h : t ∈ U
  · have hle : F.real (Iic t) ≤ F.real U :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ((bm_finite_atoms hf).2.mono fun a ha hle => hU a ha t ht' hle h))
    rw [bm37_part_below hle,indicator_of_mem h];ring
  · have hle : F.real U ≤ F.real (Iio t) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ((bm_finite_atoms hf).2.mono fun a ha hU' => lt_of_not_ge
        (fun hle => h (hU t ht' a ha hle hU'))))
    rw [bm37_part_above hle,indicator_of_notMem h];simp
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm2_int_enum {F : Measure ℝ} (hf : IsFiniteSupport F) (f : ℝ → ℝ) :
    (∫ t, f t ∂F) = ∑ i : Fin (nAtoms F), atomMass F i * f (sortedAtom F i) := by
  classical
  let : IsProbabilityMeasure F := hf.1
  let D := (bm_finite_atoms hf).1.toFinset
  have h := bm37_sorted hf
  rw [bm38_int_atoms (D:=D) (by simpa [D] using (bm_finite_atoms hf).2)]
  symm
  apply Finset.sum_bij (fun (i : Fin (nAtoms F)) _ => sortedAtom F i)
  · intro i _
    exact (bm_finite_atoms hf).1.mem_toFinset.mpr (h.2 ▸ mem_range_self i)
  · exact fun _ _ _ _ he => h.1.injective he
  · intro x hx
    have : x ∈ range (fun i : Fin (nAtoms F) => sortedAtom F i) := h.2 ▸ (bm_finite_atoms hf).1.mem_toFinset.mp hx
    obtain ⟨i,rfl⟩ := this
    exact ⟨i,Finset.mem_univ _,rfl⟩
  · intros; rfl

theorem bm2_prefix {F : Measure ℝ} (hf : IsFiniteSupport F) (f : ℝ → ℝ) {k : ℕ} (hk : k<nAtoms F) :
    (∫ t in Iic (sortedAtom F k), f t ∂F) = ∑ i ∈ Finset.range (k+1), atomMass F i * f (sortedAtom F i) := by
  classical
  rw [← integral_indicator measurableSet_Iic,bm2_int_enum hf]
  let v (i : ℕ) := atomMass F i * f (sortedAtom F i)
  let j : Fin (nAtoms F) := ⟨k,hk⟩
  have hh (i : Fin (nAtoms F)) : sortedAtom F i ≤ sortedAtom F k ↔ i.val < k+1 :=
    ((bm37_sorted hf).1.le_iff_le (a:=i) (b:=j)).trans (show i.val ≤ k ↔ i.val < k+1 by omega)
  change _ = ∑ i ∈ Finset.range (k+1), v i
  calc
    _ = ∑ i : Fin (nAtoms F), (if i.val<k+1 then v i else 0) := by
      apply Finset.sum_congr rfl; intro i _
      by_cases h : i.val<k+1
      · simp [h,v,(hh i).mpr h]
      · simp [h,v,mt (hh i).mp h]
    _ = ∑ i ∈ Finset.range (nAtoms F), (if i<k+1 then v i else 0) := Fin.sum_univ_eq_sum_range (fun i => if i<k+1 then v i else 0) (nAtoms F)
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext i; simp; omega

theorem bm2_cum {F : Measure ℝ} (hf : IsFiniteSupport F) {k : ℕ} (hk : k<nAtoms F) :
    atomCum F k = ∑ i ∈ Finset.range (k+1), atomMass F i := by
  let : IsProbabilityMeasure F := hf.1
  simpa [atomCum,measureReal_def] using bm2_prefix hf (fun _ => 1) hk

theorem bm2_mass_pos {F : Measure ℝ} (hf : IsFiniteSupport F) {k : ℕ} (hk : k<nAtoms F) :
    0 < atomMass F k := by
  let : IsProbabilityMeasure F := hf.1
  have h : sortedAtom F k ∈ atoms F := (bm37_sorted hf).2 ▸ mem_range_self (⟨k,hk⟩ : Fin (nAtoms F))
  exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)

theorem bm2_no_lower {F : Measure ℝ} (hf : IsFiniteSupport F) (hn : 0<nAtoms F) :
    ¬∃ y ∈ atoms F, y < sortedAtom F 0 := by
  rintro ⟨y,hy,hh⟩
  obtain ⟨i,rfl⟩ := (bm37_sorted hf).2 ▸ hy
  exact (not_lt_of_ge (show (⟨0,hn⟩ : Fin (nAtoms F)) ≤ i from Nat.zero_le _)) ((bm37_sorted hf).1.lt_iff_lt.mp hh)

theorem bm2_pred {F : Measure ℝ} (hf : IsFiniteSupport F) {k : ℕ} (hk : k+1<nAtoms F) :
    IsGreatest {y | y ∈ atoms F ∧ y < sortedAtom F (k+1)} (sortedAtom F k) ∧
      F.real (Iio (sortedAtom F (k+1))) = atomCum F k := by
  have h := bm37_sorted hf
  let i : Fin (nAtoms F) := ⟨k,by omega⟩
  let j : Fin (nAtoms F) := ⟨k+1,hk⟩
  have hh (l : Fin (nAtoms F)) : (sortedAtom F l < sortedAtom F (k+1)) ↔ sortedAtom F l ≤ sortedAtom F k := by
    exact (h.1.lt_iff_lt (a:=l) (b:=j)).trans ((show l.val < k+1 ↔ l.val ≤ k by omega).trans (h.1.le_iff_le (a:=l) (b:=i)).symm)
  refine ⟨⟨⟨h.2 ▸ mem_range_self i,h.1 (show i<j from Nat.lt_succ_self _)⟩,?_⟩,?_⟩
  · intro y ⟨hy,hlt⟩
    obtain ⟨l,rfl⟩ := h.2 ▸ hy
    exact (hh l).mp hlt
  · apply measureReal_congr
    filter_upwards [(bm_finite_atoms hf).2] with y hy
    obtain ⟨l,rfl⟩ := h.2 ▸ hy
    exact propext (hh l)
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm2_virtual_zero {F : Measure ℝ} (hf : IsFiniteSupport F) (α : ℝ) (hn : 0<nAtoms F) :
    alphaVirtualCost α F (sortedAtom F 0) = (1+α)*sortedAtom F 0 := by
  simp [alphaVirtualCost,virtualCost,bm2_no_lower hf hn];ring

theorem bm2_virtual_step {F : Measure ℝ} (hf : IsFiniteSupport F) (α : ℝ) {k : ℕ} (hk : k+1<nAtoms F) :
    atomMass F (k+1) * alphaVirtualCost α F (sortedAtom F (k+1)) =
      (1+α)*atomMass F (k+1)*sortedAtom F (k+1) +
      α*atomCum F k*(sortedAtom F (k+1)-sortedAtom F k) := by
  have h := bm2_pred hf hk
  have hne : ∃ y ∈ atoms F, y < sortedAtom F (k+1) := ⟨_, h.1.1⟩
  rw [alphaVirtualCost,virtualCost,if_pos hne,h.1.csSup_eq]
  rw [show (F (Iio (sortedAtom F (k+1)))).toReal = atomCum F k from h.2]
  change atomMass F (k+1) * (_ + α * (_ + _ / atomMass F (k+1))) = _
  field_simp [(bm2_mass_pos hf hk).ne'];ring

theorem bm2_raw_knot {F : Measure ℝ} (hf : IsFiniteSupport F) (α : ℝ) {k : ℕ} (hk : k<nAtoms F) :
    cumCurve F (alphaVirtualCost α F) (atomCum F k) =
      (∑ i ∈ Finset.range (k+1), atomMass F i * sortedAtom F i) + α * atomCum F k * sortedAtom F k := by
  have he (k) (hk : k<nAtoms F) : cumCurve F (alphaVirtualCost α F) (atomCum F k) =
      ∑ i ∈ Finset.range (k+1), atomMass F i * alphaVirtualCost α F (sortedAtom F i) := by
    rw [← bm2_prefix hf _ hk]
    exact bm37_curve_cut hf measurableSet_Iic (fun _ _ _ _ hl hu => hl.trans hu) _
  rw [he k hk]
  induction k with
  | zero =>
    simp [bm2_virtual_zero hf α hk,bm2_cum hf hk]
    ring
  | succ k ih =>
    have hprev := ih (by omega)
    have heP : atomCum F (k+1) = atomCum F k + atomMass F (k+1) := by
      rw [bm2_cum hf hk,bm2_cum hf (show k<nAtoms F by omega),Finset.sum_range_succ]
    rw [Finset.sum_range_succ,Finset.sum_range_succ (f := fun i => atomMass F i * sortedAtom F i),
      hprev,bm2_virtual_step hf α hk,heP]
    ring

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bmB3_minorant_le_raw {F : Measure ℝ} (hf : IsFiniteSupport F) (α : ℝ) {k : ℕ} (hk : k < nAtoms F) :
    minorantAt α F k ≤ (∑ i ∈ Finset.range (k+1), atomMass F i * sortedAtom F i) +
      α * atomCum F k * sortedAtom F k := by
  classical
  let : IsProbabilityMeasure F := hf.1
  rw [← bm2_raw_knot hf α hk]
  let g := cumCurve F (alphaVirtualCost α F)
  have hc : Continuous g := by
    unfold g cumCurve
    simp_rw [finsum_mem_eq_finite_toFinset_sum _ (bm_finite_atoms hf).1]
    fun_prop
  obtain ⟨b,hb⟩ := isCompact_Icc.bddBelow_image (K:=Icc (0:ℝ) 1) hc.continuousOn
  have hq : atomCum F k ∈ Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,by simpa [atomCum] using ENNReal.toReal_mono (b:=1) (by simp) (prob_le_one (μ:=F) (s:=Iic (sortedAtom F k)))⟩
  unfold minorantAt gcm
  apply csSup_le
  · exact ⟨b,fun _ => b,convexOn_const _ (convex_Icc 0 1),fun u hu => hb (mem_image_of_mem _ hu),rfl⟩
  · exact fun _ ⟨f,_,hm,he⟩ => he ▸ hm _ hq
end BilatMatch
end

section
open MeasureTheory Set BilatMatch

theorem solution (α : ℝ) (hα : 0 ≤ α) (μ : Measure ℝ) (hμ : IsFiniteSupport μ) (x : ℝ) :
    ∫ c, max (x - c) 0 ∂μ ≤ ∫ c, max (x - c) 0 ∂(reconLaw α μ) :=
  bmB3_compare hμ hα (fun _ hk => bmB3_minorant_le_raw hμ α hk) x
end
