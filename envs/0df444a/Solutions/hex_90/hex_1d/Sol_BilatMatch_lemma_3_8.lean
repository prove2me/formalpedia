-- Prove2me | solution 1 for BilatMatch.lemma_3_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T14:24:21.878967+00:00
-- url     : https://prove2.me/submissions/6927ca02-80d3-4c09-b29e-99a12cc0aec6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d1.hex_d2.Thm_BilatMatch_theorem_3_2
import Theorems.hex_85.hex_97.Thm_BilatMatch_theorem_3_5
import Theorems.hex_18.hex_d6.Thm_BilatMatch_proposition_3_7
import Mathlib
import Definitions.hex_76.hex_10.Def_BilatMatch_rounding
import Definitions.hex_f7.hex_06.Def_BilatMatch_FB
import Definitions.hex_08.hex_d3.Def_BilatMatch_ValphaOn
import Definitions.hex_8f.hex_3f.Def_BilatMatch_bilateral
import Definitions.hex_1d.hex_5c.Def_BilatMatch_priorClasses
import Definitions.hex_d8.hex_1b.Def_BilatMatch_canonicalMax
import Definitions.hex_af.hex_14.Def_BilatMatch_typewise
import Definitions.hex_c4.hex_71.Def_BilatMatch_massLagrangian

section
open Set
open scoped BigOperators RealInnerProductSpace

namespace BilatMatch
/-- A weighted projection onto the cone of nondecreasing score vectors on a finite report domain. -/
theorem bm38_isotonic_projection {ι : Type*} [Fintype ι] [Preorder ι]
    (p s : ι → ℝ) (hp : ∀ i, 0 < p i) :
    ∃ z : ι → ℝ, Monotone z ∧
      ∀ w : ι → ℝ, Monotone w → ∑ i, p i*(s i-z i)*(w i-z i) ≤ 0 := by
  classical
  let d (i : ι) := Real.sqrt (p i)
  have hd (i) : 0 < d i := Real.sqrt_pos.mpr (hp i)
  let cone : Set (EuclideanSpace ℝ ι) := {v | Monotone fun i => v i / d i}
  have hclosed : IsClosed cone := by
    have he : cone = ⋂ i : ι, ⋂ j : ι, ⋂ _ : i ≤ j, {v : EuclideanSpace ℝ ι | v i / d i ≤ v j / d j} := by
      ext v
      simp only [cone,mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i j hij => h hij,fun h _ _ hij => h _ _ hij⟩
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((PiLp.continuous_apply _ _ i).div_const _) ((PiLp.continuous_apply _ _ j).div_const _)
  have hconvex : Convex ℝ cone := by
    intro a ha b hb x y hx hy hsum i j hij
    have he (k) : (x • a + y • b) k / d k = x*(a k/d k) + y*(b k/d k) := by
      change (x*a k + y*b k)/d k = _
      ring
    change (x • a + y • b) i / d i ≤ (x • a + y • b) j / d j
    rw [he,he]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha hij) hx) (mul_le_mul_of_nonneg_left (hb hij) hy)
  have hne : cone.Nonempty := ⟨0,fun i j hij => by simp⟩
  let vec (f : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => d i * f i)
  obtain ⟨v,hv,hn⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconvex (vec s)
  let z (i : ι) := v i / d i
  have hvz (i) : v i = d i * z i := by
    dsimp [z]
    field_simp [(hd i).ne']
  refine ⟨z,hv,fun w hw => ?_⟩
  have hw' : vec w ∈ cone := by
    intro i j hij
    change d i * w i / d i ≤ d j * w j / d j
    simpa [mul_div_cancel_left₀ _ (hd _).ne'] using hw hij
  have h := (norm_eq_iInf_iff_real_inner_le_zero hconvex hv).mp hn (vec w) hw'
  rw [PiLp.inner_apply] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  change p i*(s i-z i)*(w i-z i) = (d i*w i-v i)*(d i*s i-v i)
  rw [hvz i]
  have hd2 : (d i)^2 = p i := Real.sq_sqrt (hp i).le
  rw [← hd2]
  ring
end BilatMatch
end

section
open Set Filter
open scoped Topology

namespace BilatMatch
variable {ι : Type*} [Fintype ι] [Preorder ι] {p s z : ι → ℝ}
def BM38Projection (p s z : ι → ℝ) : Prop :=
  Monotone z ∧ ∀ w : ι → ℝ, Monotone w → ∑ i, p i*(s i-z i)*(w i-z i) ≤ 0

theorem bm38_ironing_le (hp : BM38Projection p s z) {q : ι → ℝ} (hq : Monotone q) :
    ∑ i, (p i*s i)*q i ≤ ∑ i, (p i*z i)*q i := by
  have h := hp.2 (fun i => z i+q i) (hp.1.add hq)
  rw [← sub_nonpos,← Finset.sum_sub_distrib]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bm38_ironing_eq (hp : BM38Projection p s z) {q : ι → ℝ}
    (hflat : ∀ i j, z i = z j → q i = q j) :
    ∑ i, (p i*s i)*q i = ∑ i, (p i*z i)*q i := by
  let P := ∑ i, p i*(s i-z i)*q i
  have hgood (i j : ι) : ∀ᶠ t : ℝ in 𝓝 0, i ≤ j → z i+t*q i ≤ z j+t*q j := by
    by_cases hij : i ≤ j
    · rcases (hp.1 hij).lt_or_eq with hlt|heq
      · have hi : ContinuousAt (fun t : ℝ => z i+t*q i) 0 := by fun_prop
        have hj : ContinuousAt (fun t : ℝ => z j+t*q j) 0 := by fun_prop
        exact (hi.eventually_lt hj (by simpa using hlt)).mono (fun _ h _ => h.le)
      · exact Eventually.of_forall (fun _ _ => by rw [heq,hflat i j heq])
    · exact Eventually.of_forall (fun _ h => (hij h).elim)
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i ≤ j → z i+t*q i ≤ z j+t*q j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hgood i j
  have hmax : IsLocalMax (fun t : ℝ => t*P) 0 := by
    filter_upwards [hall] with t ht
    have hh := hp.2 (fun i => z i+t*q i) (fun _ _ hij => ht _ _ hij)
    change t*P ≤ 0*P
    rw [zero_mul]
    convert hh using 1
    dsimp [P]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hd : deriv (fun t : ℝ => t*P) 0 = 1 * P := ((hasDerivAt_id (0 : ℝ)).mul_const P).deriv
  have h0 : P = 0 := by linarith [hmax.deriv_eq_zero]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  convert h0 using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bm38_ironing_upper (h : BM38Projection p s z) (hp : ∀ i, 0 < p i) {b : ι → ℝ} (hb : Monotone b)
    (hraw : ∀ i, s i ≤ b i) : ∀ i, z i ≤ b i := by
  classical
  have hk := h.2 (fun i => min (z i) (b i)) (h.1.min hb)
  let T := fun i => p i*(s i-z i)*(min (z i) (b i)-z i)
  have hn (i : ι) : 0 ≤ T i := by
    dsimp [T]
    by_cases hi : z i ≤ b i
    · simp [min_eq_left hi]
    · rw [min_eq_right (le_of_not_ge hi)]
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (hp i).le (sub_nonpos.mpr ((hraw i).trans (le_of_not_ge hi))))
        (sub_nonpos.mpr (le_of_not_ge hi))
  intro i
  by_contra! hi
  have ht : 0 < T i := by
    dsimp [T]
    rw [min_eq_right hi.le]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (hp i) (sub_neg.mpr ((hraw i).trans_lt hi))) (sub_neg.mpr hi)
  have hsum : T i ≤ ∑ i, T i := Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ i)
  exact (not_lt_of_ge hk) (ht.trans_le hsum)

theorem bm38_ironing_lower (h : BM38Projection p s z) (hp : ∀ i, 0 < p i) {b : ι → ℝ} (hb : Monotone b)
    (hraw : ∀ i, b i ≤ s i) : ∀ i, b i ≤ z i := by
  classical
  have hk := h.2 (fun i => max (z i) (b i)) (h.1.max hb)
  let T := fun i => p i*(s i-z i)*(max (z i) (b i)-z i)
  have hn (i : ι) : 0 ≤ T i := by
    dsimp [T]
    by_cases hi : b i ≤ z i
    · simp [max_eq_left hi]
    · rw [max_eq_right (le_of_not_ge hi)]
      exact mul_nonneg (mul_nonneg (hp i).le (sub_nonneg.mpr ((le_of_not_ge hi).trans (hraw i))))
        (sub_nonneg.mpr (le_of_not_ge hi))
  intro i
  by_contra! hi
  have ht : 0 < T i := by
    dsimp [T]
    rw [max_eq_right hi.le]
    exact mul_pos (mul_pos (hp i) (sub_pos.mpr (hi.trans_le (hraw i)))) (sub_pos.mpr hi)
  have hsum : T i ≤ ∑ i, T i := Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ i)
  exact (not_lt_of_ge hk) (ht.trans_le hsum)
end BilatMatch
end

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

theorem bm_not_regular_finite {μ : Measure ℝ} (hμ : IsFiniteSupport μ) {l u : ℝ} {f : ℝ → ℝ}
    (hr : IsRegularIntervalLaw μ l u f) : False := by
  obtain ⟨_,s,hs⟩ := hμ
  obtain ⟨hlu,hf,_,hpos,hμeq⟩ := hr
  rw [hμeq, Measure.add_apply] at hs
  let ν := (volume : Measure ℝ).restrict (Set.Ioo l u)
  have hnull : (ν.withDensity (fun t => ENNReal.ofReal (f t))) (s : Set ℝ)ᶜ = 0 := (add_eq_zero.mp hs).2
  have hsae := (ae_withDensity_iff hf.ennreal_ofReal).mp (mem_ae_iff.mpr hnull)
  have hseq : ν (s : Set ℝ) = 0 := by
    rw [Measure.restrict_apply s.finite_toSet.measurableSet]
    exact measure_mono_null Set.inter_subset_left (s.finite_toSet.countable.measure_zero volume)
  have hns : ∀ᵐ t ∂ν, t ∉ s := by
    exact (show (s : Set ℝ)ᶜ ∈ ae ν from mem_ae_iff.mpr (by simpa using hseq))
  have hv : ν ≠ 0 := by
    dsimp only [ν]
    rw [Ne, Measure.restrict_eq_zero]
    simp [Real.volume_Ioo, hlu]
  have : NeZero ν := ⟨hv⟩
  have hfalse : ∀ᵐ _ ∂ν, False := by
    filter_upwards [hsae,hpos,hns] with t hx hp hn
    exact hn (hx (ENNReal.ofReal_pos.mpr hp).ne')
  exact hfalse.exists.elim fun _ hf => hf

theorem bm_buyer_atoms_domain {μ : Measure ℝ} {D : Set ℝ}
    (hμ : IsFiniteSupport μ) (hD : IsNaturalDomain μ D) : D = atoms μ := by
  rcases hD with ⟨_,hd⟩ | ⟨_,_,_,hr,_⟩
  · exact hd
  · exact (bm_not_regular_finite hμ hr).elim

theorem bm_interval_ae {μ : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hr : IsRegularIntervalLaw μ l u f) : ∀ᵐ t ∂μ, t ∈ Set.Icc l u := by
  obtain ⟨hlu,_,_,_,heq⟩ := hr
  rw [heq, ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure _ _
    simp [hlu.le]
  · apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ h => ⟨h.1.le,h.2.le⟩)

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

private theorem bm38_rightReal {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
    (hfull : ∀ᵐ t ∂μ, t ∈ D) (x : ℝ) :
    μ.real (Ioi x) = ∑ y ∈ D, if x < y then μ.real {y} else 0 := by
  classical
  let P := D.filter (x < ·)
  have he : Ioi x =ᵐ[μ] (P : Set ℝ) := by
    filter_upwards [hfull] with t ht
    apply propext
    change x < t ↔ t ∈ D.filter (x < ·)
    simp [ht]
  rw [measureReal_congr he, ← sum_measureReal_singleton]
  simp [P, Finset.sum_filter]

theorem bm38_finite_buyer_rent {μ : Measure ℝ} (hf : IsFiniteSupport μ) (q : ℝ → ℝ) :
    ∫ c, buyerRent (atoms μ) q c ∂μ = ∫ c, (c - virtualValue μ c) * q c ∂μ := by
  classical
  have : IsProbabilityMeasure μ := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  let D := hs.toFinset
  have hD : (D : Set ℝ) = atoms μ := hs.coe_toFinset
  have hfull : ∀ᵐ t ∂μ, t ∈ D := by simpa [D] using ha
  let Δ := fun x => (succIn (atoms μ) x - x) * q x
  have hrep (c : ℝ) : buyerRent (atoms μ) q c = ∑ z ∈ D, if z < c then Δ z else 0 := by
    unfold buyerRent
    rw [if_pos hs]
    let P := D.filter (· < c)
    have he : {z | z ∈ atoms μ ∧ z < c} = (P : Set ℝ) := by ext t; simp [P,D]
    rw [he, finsum_mem_eq_finite_toFinset_sum _ P.finite_toSet]
    rw [Finset.finite_toSet_toFinset]
    exact Finset.sum_filter _ _
  have hcoef (c : ℝ) (hc : c ∈ D) :
      μ.real (Ioi c) * Δ c = μ.real {c} * ((c - virtualValue μ c) * q c) := by
    have hcm : 0 < μ {c} := ((show c ∈ atoms μ from (hD ▸ hc)) : _)
    have hprob : (μ {c}).toReal ≠ 0 := (ENNReal.toReal_pos hcm.ne' (measure_ne_top _ _)).ne'
    by_cases hlow : ∃ y ∈ atoms μ, c < y
    · simp only [virtualValue, if_pos hlow, sub_sub_cancel, Δ, succIn, measureReal_def]
      field_simp
    · have hz : μ.real (Ioi c) = 0 := by
        rw [bm38_rightReal hfull]
        apply Finset.sum_eq_zero
        intro y hy
        exact if_neg fun hyc => hlow ⟨y,hD ▸ hy,hyc⟩
      simp [virtualValue, hlow, hz]
  rw [bm38_int_atoms hfull, bm38_int_atoms hfull]
  simp_rw [hrep, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [←hcoef c hc, bm38_rightReal hfull, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c < i <;> simp [h]

theorem bm38_finite_buyer_virtual {μ : Measure ℝ} (hf : IsFiniteSupport μ)
    (α : ℝ) (q : ℝ → ℝ) :
    ∫ c, ((1+α)*c*q c - α*buyerRent (atoms μ) q c) ∂μ =
      ∫ c, alphaVirtualValue α μ c * q c ∂μ := by
  have : IsProbabilityMeasure μ := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  have hd : ∀ᵐ t ∂μ, t ∈ hs.toFinset := by simpa using ha
  have hint (f : ℝ → ℝ) : Integrable f μ := by
    have h := IntegrableOn.finset (μ := μ) (s := hs.toFinset) (f := f)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hd] at h
  rw [integral_sub (hint _) (hint _), integral_const_mul, bm38_finite_buyer_rent hf q,
    ←integral_const_mul, ←integral_sub (hint _) (hint _)]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by unfold alphaVirtualValue; ring

theorem bm38_virtual_value_bound {μ : Measure ℝ}
    {α : ℝ} (hα : 0 ≤ α) (c : ℝ) : alphaVirtualValue α μ c ≤ (1+α)*c := by
  have h : virtualValue μ c ≤ c := by
    unfold virtualValue
    split
    · rename_i hn
      exact sub_le_self _ (div_nonneg (mul_nonneg
        (sub_nonneg.mpr (le_csInf hn (fun _ ht => ht.2.le))) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
    · exact le_rfl
  unfold alphaVirtualValue
  linarith [mul_le_mul_of_nonneg_left h hα]

theorem bm38_virtual_cost_bound {μ : Measure ℝ}
    {α : ℝ} (hα : 0 ≤ α) (c : ℝ) : (1+α)*c ≤ alphaVirtualCost α μ c := by
  have h : c ≤ virtualCost μ c := by
    unfold virtualCost
    split
    · rename_i hn
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg
        (sub_nonneg.mpr (csSup_le hn (fun _ ht => ht.2.le))) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
    · exact le_rfl
  unfold alphaVirtualCost
  linarith [mul_le_mul_of_nonneg_left h hα]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

structure BM38Iron (F : Measure ℝ) (s z : ℝ → ℝ) : Prop where
  measurable : Measurable z
  monotone : MonotoneOn z (atoms F)
  ironing : ∀ q : ℝ → ℝ, MonotoneOn q (atoms F) →
    (∫ c, s c * q c ∂F) ≤ ∫ c, z c * q c ∂F
  exactAt : ∀ q : ℝ → ℝ, (∀ i ∈ atoms F, ∀ j ∈ atoms F, z i = z j → q i = q j) →
    (∫ c, s c * q c ∂F) = ∫ c, z c * q c ∂F
  upper : ∀ b : ℝ → ℝ, MonotoneOn b (atoms F) → (∀ t ∈ atoms F, s t ≤ b t) → ∀ t ∈ atoms F, z t ≤ b t
  lower : ∀ b : ℝ → ℝ, MonotoneOn b (atoms F) → (∀ t ∈ atoms F, b t ≤ s t) → ∀ t ∈ atoms F, b t ≤ z t

theorem bm38_finite_iron {F : Measure ℝ} (hf : IsFiniteSupport F) (s : ℝ → ℝ) :
    ∃ z : ℝ → ℝ, BM38Iron F s z := by
  classical
  let : IsProbabilityMeasure F := hf.1
  obtain ⟨hf',ha⟩ := bm_finite_atoms hf
  let D := hf'.toFinset
  have hmem (t : ℝ) : t ∈ D ↔ t ∈ atoms F := hf'.mem_toFinset
  have hfull : ∀ᵐ t ∂F, t ∈ D := ha.mono (fun t h => (hmem t).mpr h)
  let p (i : D) := F.real {(i : ℝ)}
  have hp (i : D) : 0 < p i := ENNReal.toReal_pos ((hmem i).mp i.prop).ne' (measure_ne_top _ _)
  obtain ⟨v,hv⟩ := bm38_isotonic_projection p (fun i : D => s i) hp
  change BM38Projection p (fun i : D => s i) v at hv
  let z (t : ℝ) := if h : t ∈ D then v ⟨t,h⟩ else 0
  have hz (i : D) : z i = v i := dif_pos i.prop
  have hsum (g q : ℝ → ℝ) :
      (∫ t, g t*q t ∂F) = ∑ i : D, (p i*g i)*q i := by
    rw [bm38_int_atoms hfull,← Finset.sum_attach,Finset.attach_eq_univ]
    apply Finset.sum_congr rfl
    intro i _
    change F.real {i.val} * (g i * q i) = (F.real {i.val} * g i) * q i
    ring
  refine ⟨z,?_,?_,?_,?_,?_,?_⟩
  · apply measurable_of_measurable_on_compl_finite _ D.finite_toSet
    have he : ((D : Set ℝ)ᶜ).domRestrict z = fun _ => 0 := by
      funext x
      exact dif_neg x.prop
    rw [he]
    exact measurable_const
  · intro i hi j hj hij
    let a : D := ⟨i,(hmem i).mpr hi⟩
    let b : D := ⟨j,(hmem j).mpr hj⟩
    change z a ≤ z b
    rw [hz,hz]
    exact hv.1 (show a ≤ b from hij)
  · intro q hq
    rw [hsum,hsum]
    simp_rw [hz]
    exact bm38_ironing_le hv (fun (i j : D) hij => hq ((hmem i).mp i.prop) ((hmem j).mp j.prop) hij)
  · intro q hq
    rw [hsum,hsum]
    simp_rw [hz]
    exact bm38_ironing_eq hv (fun i j h => hq i ((hmem i).mp i.prop) j ((hmem j).mp j.prop) ((hz i).trans (h.trans (hz j).symm)))
  · intro b hm hb t ht
    let i : D := ⟨t,(hmem _).mpr ht⟩
    change z i ≤ b i
    rw [hz]
    exact bm38_ironing_upper hv hp (fun (i j : D) hij => hm ((hmem i).mp i.prop) ((hmem j).mp j.prop) hij)
      (fun i => hb i ((hmem i).mp i.prop)) i
  · intro b hm hb t ht
    let i : D := ⟨t,(hmem _).mpr ht⟩
    change b i ≤ z i
    rw [hz]
    exact bm38_ironing_lower hv hp (fun (i j : D) hij => hm ((hmem i).mp i.prop) ((hmem j).mp j.prop) hij)
      (fun i => hb i ((hmem i).mp i.prop)) i
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

theorem bm6_buyer_rent_le (D : Set ℝ) (hD : D.Finite) (q u : ℝ → ℝ)
    (hu : ∀ v ∈ D, 0 ≤ u v)
    (hic : ∀ v ∈ D, ∀ w ∈ D, w ≤ v → u w + (v-w)*q w ≤ u v) (v : ℝ) (hv : v ∈ D) :
    buyerRent D q v ≤ u v := by
  classical
  let P (v : ℝ) := hD.toFinset.filter (· < v)
  have hp (v d : ℝ) : d ∈ P v ↔ d ∈ D ∧ d < v := by simp [P]
  have hrep (v : ℝ) : buyerRent D q v = ∑ r ∈ P v, (succIn D r-r)*q r := by
    unfold buyerRent
    rw [if_pos hD]
    have he : {r | r ∈ D ∧ r < v} = (P v : Set ℝ) := by ext r; exact (hp v r).symm
    rw [he, finsum_mem_eq_finite_toFinset_sum _ (P v).finite_toSet]
    rw [Finset.finite_toSet_toFinset]
  rw [hrep]
  suffices h : ∀ n v, (P v).card = n → v ∈ D → ∑ r ∈ P v, (succIn D r-r)*q r ≤ u v from
    h _ _ rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hcard hv
    by_cases hn : (P v).Nonempty
    · let d := (P v).max' hn
      have hdmem : d ∈ P v := Finset.max'_mem _ _
      have hd := (hp v d).mp hdmem
      have hle (r) (hr : r ∈ D ∧ r < v) : r ≤ d := Finset.le_max' _ _ ((hp v r).mpr hr)
      have hs : succIn D d = v := by
        unfold succIn
        apply IsLeast.csInf_eq
        refine ⟨⟨hv,hd.2⟩,?_⟩
        intro r hr
        by_contra! h
        exact (not_lt_of_ge (hle r ⟨hr.1,h⟩)) hr.2
      have hnot : d ∉ P d := by simp [hp]
      have hdecomp : P v = insert d (P d) := by
        ext r
        simp only [Finset.mem_insert,hp]
        constructor
        · intro hr
          rcases (hle r hr).lt_or_eq with h|h
          · exact .inr ⟨hr.1,h⟩
          · exact .inl h
        · rintro (rfl|hr)
          · exact hd
          · exact ⟨hr.1, hr.2.trans hd.2⟩
      have hlt : (P d).card < n := by rw [← hcard,hdecomp,Finset.card_insert_of_notMem hnot]; omega
      have hpre := ih _ hlt d rfl hd.1
      rw [hdecomp,Finset.sum_insert hnot,hs]
      linarith [hic v hv d hd.1 hd.2.le]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simpa using hu v hv

theorem bm6_seller_rent_le (D : Set ℝ) (hD : D.Finite) (q u : ℝ → ℝ)
    (hu : ∀ v ∈ D, 0 ≤ u v)
    (hic : ∀ v ∈ D, ∀ w ∈ D, v ≤ w → u w + (w-v)*q w ≤ u v) (v : ℝ) (hv : v ∈ D) :
    sellerRent D q v ≤ u v := by
  classical
  let P (v : ℝ) := hD.toFinset.filter (v < ·)
  have hp (v d : ℝ) : d ∈ P v ↔ d ∈ D ∧ v < d := by simp [P]
  have hrep (v : ℝ) : sellerRent D q v = ∑ r ∈ P v, (r-predIn D r)*q r := by
    unfold sellerRent
    rw [if_pos hD]
    have he : {r | r ∈ D ∧ v < r} = (P v : Set ℝ) := by ext r; exact (hp v r).symm
    rw [he, finsum_mem_eq_finite_toFinset_sum _ (P v).finite_toSet]
    rw [Finset.finite_toSet_toFinset]
  rw [hrep]
  suffices h : ∀ n v, (P v).card = n → v ∈ D → ∑ r ∈ P v, (r-predIn D r)*q r ≤ u v from
    h _ _ rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hcard hv
    by_cases hn : (P v).Nonempty
    · let d := (P v).min' hn
      have hdmem : d ∈ P v := Finset.min'_mem _ _
      have hd := (hp v d).mp hdmem
      have hle (r) (hr : r ∈ D ∧ v < r) : d ≤ r := Finset.min'_le _ _ ((hp v r).mpr hr)
      have hs : predIn D d = v := by
        unfold predIn
        apply IsGreatest.csSup_eq
        refine ⟨⟨hv,hd.2⟩,?_⟩
        intro r hr
        by_contra! h
        exact (not_lt_of_ge (hle r ⟨hr.1,h⟩)) hr.2
      have hnot : d ∉ P d := by simp [hp]
      have hdecomp : P v = insert d (P d) := by
        ext r
        simp only [Finset.mem_insert,hp]
        constructor
        · intro hr
          rcases (hle r hr).lt_or_eq with h|h
          · exact .inr ⟨hr.1,h⟩
          · exact .inl h.symm
        · rintro (rfl|hr)
          · exact hd
          · exact ⟨hr.1, hd.2.trans hr.2⟩
      have hlt : (P d).card < n := by rw [← hcard,hdecomp,Finset.card_insert_of_notMem hnot]; omega
      have hpre := ih _ hlt d rfl hd.1
      rw [hdecomp,Finset.sum_insert hnot,hs]
      linarith [hic v hv d hd.1 hd.2.le]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simpa using hu v hv

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm35_int_atoms {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
    (hfull : ∀ᵐ t ∂μ, t ∈ D) (f : ℝ → ℝ) :
    ∫ t, f t ∂μ = ∑ t ∈ D, μ.real {t} * f t := by
  simpa only [Measure.restrict_eq_self_of_ae_mem hfull, smul_eq_mul] using
    (setIntegral_finset (μ := μ) D (IntegrableOn.finset (f := f)))

private theorem bm35_leftReal {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
    (hfull : ∀ᵐ t ∂μ, t ∈ D) (x : ℝ) :
    μ.real (Iio x) = ∑ y ∈ D, if y < x then μ.real {y} else 0 := by
  classical
  let P := D.filter (· < x)
  have he : Iio x =ᵐ[μ] (P : Set ℝ) := by
    filter_upwards [hfull] with t ht
    apply propext
    change t < x ↔ t ∈ D.filter (· < x)
    simp [ht]
  rw [measureReal_congr he, ← sum_measureReal_singleton]
  simp [P, Finset.sum_filter]

theorem bm35_finite_seller_rent {μ : Measure ℝ} (hf : IsFiniteSupport μ) (q : ℝ → ℝ) :
    ∫ c, sellerRent (atoms μ) q c ∂μ = ∫ c, (virtualCost μ c - c) * q c ∂μ := by
  classical
  have : IsProbabilityMeasure μ := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  let D := hs.toFinset
  have hD : (D : Set ℝ) = atoms μ := hs.coe_toFinset
  have hfull : ∀ᵐ t ∂μ, t ∈ D := by simpa [D] using ha
  let Δ := fun x => (x - predIn (atoms μ) x) * q x
  have hrep (c : ℝ) : sellerRent (atoms μ) q c = ∑ z ∈ D, if c < z then Δ z else 0 := by
    unfold sellerRent
    rw [if_pos hs]
    let P := D.filter (c < ·)
    have he : {z | z ∈ atoms μ ∧ c < z} = (P : Set ℝ) := by ext t; simp [P,D]
    rw [he, finsum_mem_eq_finite_toFinset_sum _ P.finite_toSet]
    rw [Finset.finite_toSet_toFinset]
    exact Finset.sum_filter _ _
  have hcoef (c : ℝ) (hc : c ∈ D) :
      μ.real (Iio c) * Δ c = μ.real {c} * ((virtualCost μ c - c) * q c) := by
    have hcm : 0 < μ {c} := ((show c ∈ atoms μ from (hD ▸ hc)) : _)
    have hprob : (μ {c}).toReal ≠ 0 := (ENNReal.toReal_pos hcm.ne' (measure_ne_top _ _)).ne'
    by_cases hlow : ∃ y ∈ atoms μ, y < c
    · simp only [virtualCost, if_pos hlow, add_sub_cancel_left, Δ, predIn, measureReal_def]
      field_simp
    · have hz : μ.real (Iio c) = 0 := by
        rw [bm35_leftReal hfull]
        apply Finset.sum_eq_zero
        intro y hy
        exact if_neg fun hyc => hlow ⟨y,hD ▸ hy,hyc⟩
      simp [virtualCost, hlow, hz]
  rw [bm35_int_atoms hfull, bm35_int_atoms hfull]
  simp_rw [hrep, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [←hcoef c hc, bm35_leftReal hfull, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i < c <;> simp [h]

theorem bm35_finite_seller_virtual {μ : Measure ℝ} (hf : IsFiniteSupport μ)
    (α : ℝ) (q : ℝ → ℝ) :
    ∫ c, ((1+α)*c*q c + α*sellerRent (atoms μ) q c) ∂μ =
      ∫ c, alphaVirtualCost α μ c * q c ∂μ := by
  have : IsProbabilityMeasure μ := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  have hd : ∀ᵐ t ∂μ, t ∈ hs.toFinset := by simpa using ha
  have hint (f : ℝ → ℝ) : Integrable f μ := by
    have h := IntegrableOn.finset (μ := μ) (s := hs.toFinset) (f := f)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hd] at h
  rw [integral_add (hint _) (hint _), integral_const_mul, bm35_finite_seller_rent hf q,
    ←integral_const_mul, ←integral_add (hint _) (hint _)]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by unfold alphaVirtualCost; ring

end BilatMatch
end

section
open MeasureTheory Set
open scoped ENNReal

namespace BilatMatch

theorem bm38_interval_pos_sample {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) {a b : ℝ}
    (hla : l ≤ a) (hab : a < b) (hbu : b ≤ u) :
    ∃ t ∈ Ioo a b, 0 < f t := by
  have hsub : Ioo a b ⊆ Ioo l u := fun t ht => ⟨hla.trans_lt ht.1, ht.2.trans_le hbu⟩
  let μ := (volume : Measure ℝ).restrict (Ioo l u)
  have hz : μ {t | ¬ 0 < f t} = 0 := ae_iff.mp hF.2.2.2.1
  by_contra! h
  have hs : Ioo a b ⊆ {t | ¬ 0 < f t} := fun t ht => not_lt.mpr (h t ht)
  have hh := measure_mono_null hs hz
  change (volume.restrict (Ioo l u)) (Ioo a b) = 0 at hh
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo,
    ENNReal.ofReal_eq_zero] at hh
  linarith

theorem bm38_interval_cost_ge {F : Measure ℝ} {α l u : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α) (hF : IsRegularIntervalLaw F l u f)
    (hm : MonotoneOn (intervalAlphaCost α F l f) (Ico l u)) {c : ℝ} (hc : c ∈ Ico l u) :
    (1 + α) * c ≤ intervalAlphaCost α F l f c := by
  by_cases hc0 : c ≤ l
  · simp [intervalAlphaCost,hc0]
  by_contra! h
  let v := intervalAlphaCost α F l f c
  have ha : 0 < 1 + α := by linarith
  have hv : v / (1 + α) < c := (div_lt_iff₀ ha).mpr (by simpa [v,mul_comm] using h)
  obtain ⟨t,ht,hf⟩ := bm38_interval_pos_sample hF (le_max_left l (v / (1 + α)))
    (max_lt (not_le.mp hc0) hv) hc.2.le
  have hlt := (le_max_left l (v / (1 + α))).trans_lt ht.1
  have hvg := (le_max_right l (v / (1 + α))).trans_lt ht.1
  have htc := hm (show t ∈ Ico l u from ⟨hlt.le,ht.2.trans hc.2⟩) hc ht.2.le
  have hscore : (1 + α) * t ≤ intervalAlphaCost α F l f t := by
    simp only [intervalAlphaCost,if_neg (not_le.mpr hlt),le_add_iff_nonneg_right]
    exact div_nonneg (mul_nonneg hα ENNReal.toReal_nonneg) hf.le
  have hv' := (div_lt_iff₀ ha).mp hvg
  change _ ≤ v at htc
  linarith [hscore.trans htc, mul_comm t (1 + α)]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm38_interval_of_full_closed {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) {D : Set ℝ} (hd : IsClosed D) (hfull : F Dᶜ = 0) :
    Icc l u ⊆ D := by
  let ν := (volume : Measure ℝ).restrict (Ioo l u)
  let ρ := fun c => ENNReal.ofReal (f c)
  have hz : (ν.withDensity ρ) Dᶜ = 0 := by
    rw [hF.2.2.2.2, Measure.add_apply] at hfull
    exact (add_eq_zero.mp hfull).2
  have hν := withDensity_absolutelyContinuous' (μ:=ν) hF.2.1.ennreal_ofReal.aemeasurable
    (hF.2.2.2.1.mono (fun _ ht => (ENNReal.ofReal_pos.mpr ht).ne'))
  have hvol : volume (Dᶜ ∩ Ioo l u) = 0 := by
    simpa [ν,Measure.restrict_apply hd.measurableSet.compl] using hν hz
  have hempty := (hd.isOpen_compl.inter isOpen_Ioo).eq_empty_of_measure_zero hvol
  rw [← closure_Ioo hF.1.ne]
  apply hd.closure_subset_iff.mpr
  intro x hx
  by_contra hn
  have := (show x ∈ Dᶜ ∩ Ioo l u from ⟨hn,hx⟩)
  simpa [hempty] using this

theorem bm38_interval_witness {F : Measure ℝ} {α : ℝ} {D : Set ℝ}
    (hF : IsRegularIntervalSeller α F) (hD : IsNaturalDomain F D) :
    ∃ l u f, IsRegularIntervalLaw F l u f ∧ D = Icc l u ∧
      MonotoneOn (intervalAlphaCost α F l f) (Ico l u) := by
  obtain ⟨l,u,f,hF,hm⟩ := hF
  rcases hD with ⟨hf,_⟩ | ⟨a,b,g,hg,rfl⟩
  · exact (bm_not_regular_finite hf hF).elim
  · exact ⟨l,u,f,hF,Set.Subset.antisymm
      (bm38_interval_of_full_closed hg isClosed_Icc (mem_ae_iff.mp (bm_interval_ae hF)))
      (bm38_interval_of_full_closed hF isClosed_Icc (mem_ae_iff.mp (bm_interval_ae hg))),hm⟩

theorem bm38_interval_ae_Ico {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) : ∀ᵐ c ∂F, c ∈ Ico l u := by
  rw [hF.2.2.2.2,ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure _ _
    simp [hF.1]
  · apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ h => ⟨h.1.le,h.2⟩)

theorem bm38_interval_cost_measurable {F : Measure ℝ} {l u α : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) : Measurable (intervalAlphaCost α F l f) := by
  let : IsProbabilityMeasure F := hF.2.2.1
  have hC : Monotone (fun t : ℝ => (F (Iic t)).toReal) := fun _ _ h => ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Iic_subset_Iic.mpr h))
  apply Measurable.ite measurableSet_Iic
  · exact measurable_const.mul measurable_id
  · exact (measurable_const.mul measurable_id).add ((measurable_const.mul hC.measurable).div hF.2.1)
end BilatMatch
end

section
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace BilatMatch

theorem bm38_seller_IC_envelope {l u : ℝ} (hlu : l < u) {U q : ℝ → ℝ}
    {K : ℝ≥0} (hK : ∀ x ∈ Icc l u, |q x| ≤ K)
    (hic : ∀ t ∈ Icc l u, ∀ r ∈ Icc l u, U r + (r-t) * q r ≤ U t)
    {c : ℝ} (hc : c ∈ Icc l u) :
    U c = U u + sellerRent (Icc l u) q c := by
  have diffBound {x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
      U x - U y ≤ K * |x-y| := by
    have h := hic y hy x hx
    have h' := neg_le_abs ((x-y)*q x)
    rw [abs_mul] at h'
    have h'' := mul_le_mul_of_nonneg_left (hK x hx) (abs_nonneg (x-y))
    linarith [mul_comm (K : ℝ) |x-y|]
  have hlip : LipschitzOnWith K U (uIcc c u) := by
    rw [uIcc_of_le hc.2, lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    have hx' : x ∈ Icc l u := ⟨hc.1.trans hx.1,hx.2⟩
    have hy' : y ∈ Icc l u := ⟨hc.1.trans hy.1,hy.2⟩
    refine abs_le.mpr ⟨?_,diffBound hx' hy'⟩
    have h := diffBound hy' hx'
    rw [abs_sub_comm y x] at h
    linarith
  have hac := hlip.absolutelyContinuousOnInterval
  have he : ∫ t in c..u, deriv U t = ∫ t in c..u, -q t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hac.ae_differentiableAt, volume.ae_ne u] with x hd hxu hx
    rw [uIoc_of_le hc.2] at hx
    have hxd : x ∈ Icc l u := ⟨hc.1.trans hx.1.le,hx.2⟩
    have hh : DifferentiableAt ℝ U x := hd (by simpa [uIcc_of_le hc.2] using (show x ∈ Icc c u from ⟨hx.1.le,hx.2⟩))
    have hmin : IsLocalMin (fun y => U y + y * q x) x := by
      filter_upwards [Icc_mem_nhds (hc.1.trans_lt hx.1) (lt_of_le_of_ne hx.2 hxu)] with y hy
      linarith [hic y hy x hxd]
    have hd' := hh.hasDerivAt.add ((hasDerivAt_id x).mul_const (q x))
    have h0 := hmin.deriv_eq_zero
    have heq : deriv (fun y => U y + y * q x) x = deriv U x + 1 * q x := hd'.deriv
    linarith
  have hs := hac.integral_deriv_eq_sub
  rw [he, intervalIntegral.integral_neg] at hs
  rw [sellerRent, if_neg (Icc_infinite hlu).not_finite, csSup_Icc hlu.le]
  linarith
end BilatMatch
end

section
open MeasureTheory Set
open scoped ENNReal

namespace BilatMatch

theorem bm38_expected_interval_rent {F : Measure ℝ} [IsFiniteMeasure F] {l u : ℝ} (hlu : l < u)
    (hsupp : ∀ᵐ c ∂F, c ∈ Icc l u) {q : ℝ → ℝ} (hq : Measurable q)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ c, |q c| ≤ K) :
    Integrable (sellerRent (Icc l u) q) F ∧
    ∫ c, sellerRent (Icc l u) q c ∂F =
    ∫ t in Icc l u, (F (Iic t)).toReal * q t := by
  classical
  let ν := (volume : Measure ℝ).restrict (Icc l u)
  let g (c t : ℝ) := if c ≤ t then q t else 0
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then q p.2 else 0)
    exact (hq.comp measurable_snd).ite (measurableSet_le measurable_fst measurable_snd) measurable_const
  have hg : Integrable (Function.uncurry g) (F.prod ν) := by
    let : IsFiniteMeasure ν := show IsFiniteMeasure (volume.restrict (Icc l u)) from inferInstance
    exact (integrable_const K).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun p => by
      change |if p.1 ≤ p.2 then q p.2 else 0| ≤ K
      split <;> simp_all)
  have hrow : sellerRent (Icc l u) q =ᵐ[F] fun c => ∫ t, g c t ∂ν := by
      filter_upwards [hsupp] with c hc
      rw [sellerRent,if_neg (Set.Icc_infinite hlu).not_finite,csSup_Icc hlu.le,
        intervalIntegral.integral_of_le hc.2, ← integral_Icc_eq_integral_Ioc]
      change _ = ∫ t, (Ici c).indicator q t ∂volume.restrict (Icc l u)
      rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      congr 2
      ext t
      constructor
      · intro ht
        exact ⟨ht.1,hc.1.trans ht.1,ht.2⟩
      · intro ht
        exact ⟨ht.1,ht.2.2⟩
  refine ⟨hg.integral_prod_left.congr hrow.symm, ?_⟩
  calc
    _ = ∫ c, ∫ t, g c t ∂ν ∂F := integral_congr_ae hrow
    _ = ∫ t, ∫ c, g c t ∂F ∂ν := integral_integral_swap hg
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change (∫ c, (Iic t).indicator (fun _ => q t) c ∂F) = _
        rw [integral_indicator_const _ measurableSet_Iic]
        rfl

end BilatMatch
end

section
open MeasureTheory Set
open scoped ENNReal

namespace BilatMatch

theorem bm38_virtual_premium {F : Measure ℝ} {l u α : ℝ} {f q : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) (hq : Measurable q) {K : ℝ} (hb : ∀ c, |q c| ≤ K) :
    let premium := fun c => (intervalAlphaCost α F l f c - (1 + α)*c) * q c
    Integrable premium F ∧
    ∫ c, premium c ∂F = α * ∫ t in Icc l u, (F (Iic t)).toReal * q t := by
  classical
  let : IsProbabilityMeasure F := hF.2.2.1
  let C (t : ℝ) := (F (Iic t)).toReal
  have hC : Monotone C := fun a b h => ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Iic_subset_Iic.mpr h))
  have hC1 (t : ℝ) : C t ≤ 1 := by
    change (F (Iic t)).toReal ≤ 1
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr (prob_le_one)
  let p := fun c => (intervalAlphaCost α F l f c - (1 + α)*c) * q c
  let ν := (volume : Measure ℝ).restrict (Ioo l u)
  let ρ := fun x => ENNReal.ofReal (f x)
  have hρ : Measurable ρ := hF.2.1.ennreal_ofReal
  have hfin : ∀ᵐ t ∂ν, ρ t < ⊤ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  let : IsFiniteMeasure ν := show IsFiniteMeasure (volume.restrict (Ioo l u)) from inferInstance
  have hCint : Integrable (fun t => C t * q t) ν := by
    refine (integrable_const K).mono' (hC.measurable.mul hq).aestronglyMeasurable (ae_of_all _ ?_)
    intro t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ C t from ENNReal.toReal_nonneg)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hC1 t)).trans (hb t)
  have heq : (fun t => (ρ t).toReal • p t) =ᵐ[ν] (fun t => α * (C t * q t)) := by
    filter_upwards [hF.2.2.2.1, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht hti
    dsimp [p,ρ,C]
    rw [ENNReal.toReal_ofReal ht.le,intervalAlphaCost,if_neg (not_le.mpr hti.1)]
    field_simp [ht.ne']
    <;> ring
  have hintD : Integrable p (ν.withDensity ρ) :=
    (integrable_withDensity_iff_integrable_smul₀' hρ.aemeasurable hfin).mpr
      ((hCint.const_mul α).congr heq.symm)
  have hintA : Integrable p (F {l} • Measure.dirac l) :=
    (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)
  have hFce : F = F {l} • Measure.dirac l + ν.withDensity ρ := hF.2.2.2.2
  change Integrable p F ∧ _
  refine ⟨(hFce.symm ▸ (hintA.add_measure hintD) : Integrable p F), ?_⟩
  change (∫ c, p c ∂F) = _
  calc
    _ = ∫ c, p c ∂(F {l} • Measure.dirac l + ν.withDensity ρ) :=
      congrArg (fun μ : Measure ℝ => ∫ c, p c ∂μ) hFce
    _ = ∫ t, (ρ t).toReal • p t ∂ν := by
      rw [integral_add_measure hintA hintD, integral_smul_measure, integral_dirac,
        integral_withDensity_eq_integral_toReal_smul hρ hfin]
      simp [p,intervalAlphaCost]
    _ = ∫ t, α * (C t * q t) ∂ν := integral_congr_ae heq
    _ = _ := by rw [integral_const_mul]; dsimp only [ν,C]; rw [restrict_Ioo_eq_restrict_Icc]
end BilatMatch
end

section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace BilatMatch

/-- The contribution of an arbitrary truthful seller equals her negative virtual cost,
less the multiplier times the truthful utility of her highest type. -/
theorem bm38_interval_seller_score {F : Measure ℝ} {α l u : ℝ} {f q p : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) (hq : Measurable q) {K : ℝ≥0}
    (hb : ∀ c, |q c| ≤ K)
    (hic : ∀ t ∈ Icc l u, ∀ r ∈ Icc l u, -(t*q r) - p r ≤ -(t*q t) - p t) :
    Integrable (fun t => intervalAlphaCost α F l f t * q t) F ∧
    (∫ t, -(t*q t) + α*p t ∂F) =
      -(∫ t, intervalAlphaCost α F l f t * q t ∂F) - α * (-(u*q u)-p u) := by
  let : IsProbabilityMeasure F := hF.2.2.1
  have hsupp : ∀ᵐ t ∂F, t ∈ Icc l u := by
    have he := hF.2.2.2.2
    rw [he, ae_add_measure_iff]
    constructor
    · apply Measure.ae_smul_measure _ _
      simp [hF.1.le]
    · apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
      exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ h => ⟨h.1.le,h.2.le⟩)
  let base := fun t => t*q t
  let rent := sellerRent (Icc l u) q
  let prem := fun t => (intervalAlphaCost α F l f t - (1 + α)*t)*q t
  let topU := -(u*q u)-p u
  have hbase : Integrable base F := by
    apply (integrable_const ((|l| + |u|)*(K : ℝ))).mono' (measurable_id.mul hq).aestronglyMeasurable
    filter_upwards [hsupp] with t ht
    change |t*q t| ≤ _
    rw [abs_mul]
    apply mul_le_mul _ (hb t) (abs_nonneg _) (by positivity)
    exact abs_le.mpr ⟨by linarith [ht.1,neg_le_abs l,abs_nonneg u],
      by linarith [ht.2,le_abs_self u,abs_nonneg l]⟩
  have ⟨hrent,hrent_eq⟩ := bm38_expected_interval_rent hF.1 hsupp hq K.coe_nonneg hb
  have ⟨hprem,hprem_eq⟩ := bm38_virtual_premium (α:=α) hF hq hb
  have hsum : (fun t => (1+α) * base t + prem t) = (fun t => intervalAlphaCost α F l f t * q t) := by
    ext t
    simp [base,prem]
    ring
  have hps (t : ℝ) (ht : t ∈ Icc l u) : p t = -base t - rent t - topU := by
    have hu := bm38_seller_IC_envelope hF.1 (U:= fun c => -(c*q c)-p c) (q:=q) (K:=K)
      (fun c _ => hb c) (fun t ht r hr => by linarith [hic t ht r hr]) ht
    dsimp [base,rent,topU] at *
    linarith
  refine ⟨hsum ▸ (hbase.const_mul (1 + α)).add hprem, ?_⟩
  have horig : (fun t => -(t*q t) + α*p t) =ᵐ[F]
      (fun t => -((1+α)*base t) - α*rent t - α*topU) := by
    filter_upwards [hsupp] with t ht
    rw [hps t ht]
    dsimp [base]
    ring
  rw [integral_congr_ae horig,← hsum]
  change Integrable rent F at hrent
  change Integrable prem F at hprem
  have h1 : Integrable (fun t => -((1+α)*base t)) F := (hbase.const_mul (1+α)).neg
  have h2 : Integrable (fun t => α*rent t) F := hrent.const_mul α
  have h12 : Integrable (fun t => -((1+α)*base t) - α*rent t) F := h1.sub h2
  rw [integral_sub h12 (integrable_const (α*topU)), integral_sub h1 h2, integral_neg,
    integral_add (hbase.const_mul (1+α)) hprem, integral_const,probReal_univ,one_smul]
  simp only [integral_const_mul]
  change (∫ t, prem t ∂F) = _ at hprem_eq
  change (∫ t, rent t ∂F) = _ at hrent_eq
  rw [hprem_eq,hrent_eq]
  dsimp [topU]
  ring
end BilatMatch
end

section
open MeasureTheory Set
open scoped NNReal
namespace BilatMatch

def BM38Flat (D : Set ℝ) (z q : ℝ → ℝ) : Prop :=
  ∀ t ∈ D, ∀ r ∈ D, z t = z r → q t = q r

structure BM38Buyer (α : ℝ) (F : Measure ℝ) (D : Set ℝ) (z : ℝ → ℝ) : Prop where
  meas : Measurable z
  int : Integrable z F
  mono : MonotoneOn z D
  bound : ∀ t ∈ D, z t ≤ (1+α)*t
  comp : ∀ q p : ℝ → ℝ, MonotoneOn q D →
    (∀ t ∈ D, ∀ r ∈ D, t*q r - p r ≤ t*q t - p t) → (∀ t ∈ D, 0 ≤ t*q t-p t) →
    (∫ t, t*q t + α*p t ∂F) ≤ ∫ t, z t*q t ∂F
  eqAt : ∀ q : ℝ → ℝ, BM38Flat D z q →
    (∫ t, t*q t + α*buyerEnvelopePay D q t ∂F) = ∫ t, z t*q t ∂F

structure BM38Seller (α H : ℝ) (F : Measure ℝ) (D : Set ℝ) (z : ℝ → ℝ) : Prop where
  meas : Measurable z
  int : Integrable z F
  mono : MonotoneOn z D
  bound : ∀ t ∈ D, (1+α)*t ≤ z t
  comp : ∀ (q p : ℝ → ℝ) (K : ℝ≥0), Measurable q → (∀ t, |q t| ≤ K) → (∀ t, 0 ≤ q t) → AntitoneOn q D →
    (∀ t ∈ D, ∀ r ∈ D, -(t*q r)-p r ≤ -(t*q t)-p t) → (∀ t ∈ D, 0 ≤ -(t*q t)-p t) →
    (∫ t, -(t*q t) + α*p t ∂F) ≤ -(∫ t, z t*q t ∂F)
  eqAt : ∀ (q : ℝ → ℝ) (K : ℝ≥0), Measurable q → (∀ t, |q t| ≤ K) → AntitoneOn q D →
    BM38Flat D z q → (∀ t ∈ D, z t = H → q t = 0) →
    (∫ t, -(t*q t) + α*sellerEnvelopePay D q t ∂F) = -(∫ t, z t*q t ∂F)

theorem bm38_int_finite {F : Measure ℝ} (hf : IsFiniteSupport F) (g : ℝ → ℝ) : Integrable g F := by
  let : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  have hd : ∀ᵐ t ∂F, t ∈ hs.toFinset := by simpa using ha
  have h := IntegrableOn.finset (μ := F) (s := hs.toFinset) (f := g)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hd] at h

theorem bm38_make_buyer {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (ha : 0 ≤ α) :
    ∃ z : ℝ → ℝ, BM38Buyer α F (atoms F) z := by
  obtain ⟨z,hz⟩ := bm38_finite_iron hf (alphaVirtualValue α F)
  have hmono : Monotone fun t : ℝ => (1+α)*t := fun _ _ hab => mul_le_mul_of_nonneg_left hab (by linarith)
  have henv (q : ℝ → ℝ) : (∫ t, t*q t + α*buyerEnvelopePay (atoms F) q t ∂F) =
      ∫ t, alphaVirtualValue α F t*q t ∂F := by
    rw [← bm38_finite_buyer_virtual hf α]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by unfold buyerEnvelopePay; ring
  refine ⟨z,hz.measurable,bm38_int_finite hf _, hz.monotone,
    hz.upper _ (hmono.monotoneOn _) (fun t _ => bm38_virtual_value_bound ha t), ?_,?_⟩
  · intro q p hqm hic hir
    apply le_trans _ (hz.ironing q hqm)
    rw [← henv]
    apply integral_mono_ae (bm38_int_finite hf _) (bm38_int_finite hf _)
    filter_upwards [(bm_finite_atoms hf).2] with t ht
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ ha
    have hu := bm6_buyer_rent_le _ (bm_finite_atoms hf).1 q (fun v => v*q v-p v) hir
      (fun v hv r hr _ => by linarith [hic v hv r hr]) t ht
    unfold buyerEnvelopePay
    linarith
  · intro q hflat
    exact (henv q).trans (hz.exactAt q hflat)

theorem bm38_make_finite_seller {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (ha : 0 ≤ α) (H : ℝ) :
    ∃ z : ℝ → ℝ, BM38Seller α H F (atoms F) z := by
  obtain ⟨z,hz⟩ := bm38_finite_iron hf (alphaVirtualCost α F)
  have hmono : Monotone fun t : ℝ => (1+α)*t := fun _ _ hab => mul_le_mul_of_nonneg_left hab (by linarith)
  have henv (q : ℝ → ℝ) : (∫ t, -(t*q t) + α*sellerEnvelopePay (atoms F) q t ∂F) =
      -(∫ t, alphaVirtualCost α F t*q t ∂F) := by
    rw [← bm35_finite_seller_virtual hf α,← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by unfold sellerEnvelopePay; ring
  refine ⟨z,hz.measurable,bm38_int_finite hf _, hz.monotone,
    hz.lower _ (hmono.monotoneOn _) (fun t _ => bm38_virtual_cost_bound ha t), ?_,?_⟩
  · intro q p K hq hk hn hqm hic hir
    have him := hz.ironing (fun t => -q t) (fun i hi j hj hij => neg_le_neg (hqm hi hj hij))
    simp_rw [mul_neg,integral_neg] at him
    apply le_trans _ him
    rw [← henv]
    apply integral_mono_ae (bm38_int_finite hf _) (bm38_int_finite hf _)
    filter_upwards [(bm_finite_atoms hf).2] with t ht
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ ha
    have hu := bm6_seller_rent_le _ (bm_finite_atoms hf).1 q (fun v => -(v*q v)-p v) hir
      (fun v hv r hr _ => by linarith [hic v hv r hr]) t ht
    unfold sellerEnvelopePay
    linarith
  · intro q _ _ _ _ hflat _
    exact (henv q).trans (congrArg Neg.neg (hz.exactAt q hflat))
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

noncomputable def bmBuyUtil (D : Finset ℝ) (q : ℝ → ℝ) (t r : ℝ) : ℝ :=
  t * q r - buyerEnvelopePay (D : Set ℝ) q r

/-- On adjacent grid points, the envelope makes the buyer indifferent at the upper endpoint. -/
theorem bm_buyer_adjacent (D : Finset ℝ) (q : ℝ → ℝ) {d s : ℝ}
    (hd : d ∈ D) (hs : s ∈ D) (hds : d < s) (hnext : ∀ z ∈ D, d < z → s ≤ z) :
    bmBuyUtil D q s d = bmBuyUtil D q s s := by
  classical
  have hsuc : succIn (D : Set ℝ) d = s :=
    (show IsLeast {z : ℝ | z ∈ D ∧ d < z} s from ⟨⟨hs,hds⟩,fun z hz => hnext z hz.1 hz.2⟩).csInf_eq
  let small : Set ℝ := {z | z ∈ D ∧ z < d}
  have hsets : {z : ℝ | z ∈ D ∧ z < s} = insert d small := by
    ext z
    change (z ∈ D ∧ z < s) ↔ z = d ∨ (z ∈ D ∧ z < d)
    constructor
    · rintro ⟨hz,hzs⟩
      by_cases h : z = d
      · exact Or.inl h
      · exact Or.inr ⟨hz, lt_of_not_ge fun hdz => (not_le_of_gt hzs) (hnext z hz (lt_of_le_of_ne hdz (Ne.symm h)))⟩
    · rintro (rfl|⟨hz,hzd⟩)
      · exact ⟨hd,hds⟩
      · exact ⟨hz,hzd.trans hds⟩
  have hnot : d ∉ small := fun h => lt_irrefl d h.2
  have hfin : small.Finite := D.finite_toSet.subset fun _ hz => hz.1
  have hr : buyerRent (D : Set ℝ) q s = (s-d)*q d + buyerRent (D : Set ℝ) q d := by
    simp only [buyerRent, if_pos D.finite_toSet]
    change (∑ᶠ z ∈ {z : ℝ | z ∈ D ∧ z < s}, (succIn (D : Set ℝ) z - z)*q z) = _
    rw [hsets, finsum_mem_insert _ hnot hfin, hsuc]
    rfl
  unfold bmBuyUtil buyerEnvelopePay
  linarith only [hr]

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

noncomputable def bmSellUtil (D : Finset ℝ) (q : ℝ → ℝ) (t r : ℝ) : ℝ :=
  -(t * q r) - sellerEnvelopePay (D : Set ℝ) q r

/-- For adjacent costs, reporting the upper endpoint or the lower gives the same utility at the lower endpoint. -/
theorem bm_seller_adjacent (D : Finset ℝ) (q : ℝ → ℝ) {d s : ℝ}
    (hd : d ∈ D) (hs : s ∈ D) (hds : d < s) (hprev : ∀ z ∈ D, z < s → z ≤ d) :
    bmSellUtil D q d s = bmSellUtil D q d d := by
  classical
  have hpred : predIn (D : Set ℝ) s = d :=
    (show IsGreatest {z : ℝ | z ∈ D ∧ z < s} d from ⟨⟨hd,hds⟩,fun z hz => hprev z hz.1 hz.2⟩).csSup_eq
  let upper : Set ℝ := {z | z ∈ D ∧ s < z}
  have hsets : {z : ℝ | z ∈ D ∧ d < z} = insert s upper := by
    ext z
    change (z ∈ D ∧ d < z) ↔ z = s ∨ (z ∈ D ∧ s < z)
    constructor
    · rintro ⟨hz,hdz⟩
      by_cases h : z = s
      · exact Or.inl h
      · exact Or.inr ⟨hz, lt_of_not_ge fun hzs => (not_le_of_gt hdz) (hprev z hz (lt_of_le_of_ne hzs h))⟩
    · rintro (rfl|⟨hz,hsz⟩)
      · exact ⟨hs,hds⟩
      · exact ⟨hz,hds.trans hsz⟩
  have hnot : s ∉ upper := fun h => lt_irrefl s h.2
  have hfin : upper.Finite := D.finite_toSet.subset fun _ hz => hz.1
  have hr : sellerRent (D : Set ℝ) q d = (s-d)*q s + sellerRent (D : Set ℝ) q s := by
    simp only [sellerRent, if_pos D.finite_toSet]
    change (∑ᶠ z ∈ {z : ℝ | z ∈ D ∧ d < z}, (z - predIn (D : Set ℝ) z)*q z) = _
    rw [hsets, finsum_mem_insert _ hnot hfin, hpred]
    rfl
  unfold bmSellUtil sellerEnvelopePay
  linarith only [hr]

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

private theorem bm_chord_bounds (D : Finset ℝ) (q u : ℝ → ℝ)
    (hm : MonotoneOn q (D : Set ℝ))
    (hadj : ∀ a ∈ D, ∀ b ∈ D, a < b → (∀ k ∈ D, a < k → b ≤ k) →
      (b-a)*q a ≤ u b-u a ∧ u b-u a ≤ (b-a)*q b)
    (a : ℝ) (ha : a ∈ D) (b : ℝ) (hb : b ∈ D) (hab : a ≤ b) :
    (b-a)*q a ≤ u b-u a ∧ u b-u a ≤ (b-a)*q b := by
  classical
  let P (t : ℝ) := D.filter (· < t)
  suffices h : ∀ n t, (P t).card = n → t ∈ D → a ≤ t →
      (t-a)*q a ≤ u t-u a ∧ u t-u a ≤ (t-a)*q t from h _ _ rfl hb hab
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht hD hat
    rcases hat.lt_or_eq with hlt|rfl
    · have hP : (P t).Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hlt⟩⟩
      let k := (P t).max' hP
      have hk : k ∈ P t := Finset.max'_mem _ _
      have hkD := Finset.mem_filter.mp hk
      have hak : a ≤ k := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ha,hlt⟩)
      have hnext : ∀ z ∈ D, k < z → t ≤ z := by
        intro z hz hkz
        by_contra! hzt
        exact hkz.not_ge (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hz,hzt⟩))
      have hc : (P k).card < n := by
        rw [← ht]
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_of_subset (fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
          (Finset.mem_filter.mp hz).2.trans hkD.2⟩) |>.mpr
        exact ⟨k,hk,by simp [P]⟩
      obtain ⟨hl,hu⟩ := ih _ hc k rfl hkD.1 hak
      obtain ⟨hl',hu'⟩ := hadj k hkD.1 t hD hkD.2 hnext
      have hqa := mul_le_mul_of_nonneg_left (hm ha hkD.1 hak) (sub_nonneg.mpr hkD.2.le)
      have hqb := mul_le_mul_of_nonneg_left (hm hkD.1 hD hkD.2.le) (sub_nonneg.mpr hak)
      exact ⟨by nlinarith only [hl,hl',hqa],by nlinarith only [hu,hu',hqb]⟩
    · simp

theorem bm_finite_buyer_ic (D : Finset ℝ) (q : ℝ → ℝ) (hm : MonotoneOn q (D : Set ℝ))
    (t : ℝ) (ht : t ∈ D) (r : ℝ) (hr : r ∈ D) :
    bmBuyUtil D q t r ≤ bmBuyUtil D q t t := by
  let u (v : ℝ) := bmBuyUtil D q v v
  have ha (a) (ha : a ∈ D) (b) (hb : b ∈ D) (lt : a < b) (h : ∀ k ∈ D, a < k → b ≤ k) :
      (b-a)*q a ≤ u b-u a ∧ u b-u a ≤ (b-a)*q b := by
    have h1 := bm_buyer_adjacent D q ha hb lt h
    have h2 := mul_le_mul_of_nonneg_left (hm ha hb lt.le) (sub_nonneg.mpr lt.le)
    unfold u bmBuyUtil at *
    constructor <;> nlinarith only [h1,h2]
  rcases le_total r t with h|h
  · have h1 := (bm_chord_bounds D q u hm ha r hr t ht h).1
    unfold u bmBuyUtil at *
    nlinarith only [h1]
  · have h1 := (bm_chord_bounds D q u hm ha t ht r hr h).2
    unfold u bmBuyUtil at *
    nlinarith only [h1]

theorem bm_finite_seller_ic (D : Finset ℝ) (q : ℝ → ℝ) (hm : AntitoneOn q (D : Set ℝ))
    (t : ℝ) (ht : t ∈ D) (r : ℝ) (hr : r ∈ D) :
    bmSellUtil D q t r ≤ bmSellUtil D q t t := by
  let u (v : ℝ) := bmSellUtil D q v v
  let g (v : ℝ) := -q v
  have hg : MonotoneOn g (D : Set ℝ) := fun _ ha _ hb h => neg_le_neg (hm ha hb h)
  have ha (a) (ha : a ∈ D) (b) (hb : b ∈ D) (lt : a < b) (h : ∀ k ∈ D, a < k → b ≤ k) :
      (b-a)*g a ≤ u b-u a ∧ u b-u a ≤ (b-a)*g b := by
    have hp : ∀ z ∈ D, z < b → z ≤ a := by
      intro z hz hz'
      exact le_of_not_gt (fun haz => hz'.not_ge (h z hz haz))
    have h1 := bm_seller_adjacent D q ha hb lt hp
    have h2 := mul_le_mul_of_nonneg_left (hg ha hb lt.le) (sub_nonneg.mpr lt.le)
    unfold u g bmSellUtil at *
    constructor <;> nlinarith only [h1,h2]
  rcases le_total r t with h|h
  · have h1 := (bm_chord_bounds D g u hg ha r hr t ht h).1
    unfold u g bmSellUtil at *
    nlinarith only [h1]
  · have h1 := (bm_chord_bounds D g u hg ha t ht r hr h).2
    unfold u g bmSellUtil at *
    nlinarith only [h1]

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

theorem bm_interimXB_nonneg (A : Mechanism J) (i : B) (r : ℝ) : 0 ≤ A.interimXB i r :=
  integral_nonneg fun _ => tsum_nonneg fun _ => ENNReal.toReal_nonneg

theorem bm_interimXS_nonneg (A : Mechanism J) (j : S) (r : ℝ) : 0 ≤ A.interimXS j r :=
  integral_nonneg fun _ => tsum_nonneg fun _ => ENNReal.toReal_nonneg

theorem bm_ic_monoB (A : Mechanism J) (D : B ⊕ S → Set ℝ) (hic : A.IsBICOn D) (i : B) :
    MonotoneOn (A.interimXB i) (D (.inl i)) := by
  intro d hd r hr h
  rcases h.eq_or_lt with h|h
  · simp [h]
  by_contra! hq
  have a := hic.1 i d hd r hr
  have b := hic.1 i r hr d hd
  unfold Mechanism.utilB at a b
  nlinarith only [a,b,mul_pos (sub_pos.mpr h) (sub_pos.mpr hq)]

theorem bm_ic_antiS (A : Mechanism J) (D : B ⊕ S → Set ℝ) (hic : A.IsBICOn D) (j : S) :
    AntitoneOn (A.interimXS j) (D (.inr j)) := by
  intro d hd r hr h
  rcases h.eq_or_lt with h|h
  · simp [h]
  by_contra! hq
  have a := hic.2 j d hd r hr
  have b := hic.2 j r hr d hd
  unfold Mechanism.utilS at a b
  nlinarith only [a,b,mul_pos (sub_pos.mpr h) (sub_pos.mpr hq)]

theorem bm_intpayB (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (i : B)
    (r : ℝ) (hr : r ∈ D (.inl i)) :
    A.interimPayB i r = buyerEnvelopePay (D (.inl i)) (A.interimXB i) r := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (J.sellerLaw j) := hJ.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have hupdate : ∀ᵐ θ ∂typeMeasure J, updateBuyer θ i r ∈ domainProfiles D := by
    filter_upwards [hdom] with θ varθ
    refine ⟨?_,varθ.2⟩
    intro k
    by_cases h : k = i
    · subst k
      simpa [updateBuyer] using hr
    · simpa [updateBuyer,Function.update_of_ne h] using varθ.1 k
  unfold Mechanism.interimPayB
  calc
    _ = ∫ _ : Profile B S, buyerEnvelopePay (D (.inl i)) (A.interimXB i) r ∂typeMeasure J := by
      apply integral_congr_ae
      filter_upwards [hupdate] with θ hθ
      simpa [updateBuyer] using (henv _ hθ).1 i
    _ = _ := by simp

theorem bm_intpayS (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (i : S)
    (r : ℝ) (hr : r ∈ D (.inr i)) :
    A.interimPayS i r = sellerEnvelopePay (D (.inr i)) (A.interimXS i) r := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (J.sellerLaw j) := hJ.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have hupdate : ∀ᵐ θ ∂typeMeasure J, updateSeller θ i r ∈ domainProfiles D := by
    filter_upwards [hdom] with θ varθ
    refine ⟨varθ.1,?_⟩
    intro k
    by_cases h : k = i
    · subst k
      simpa [updateSeller] using hr
    · simpa [updateSeller,Function.update_of_ne h] using varθ.2 k
  unfold Mechanism.interimPayS
  calc
    _ = ∫ _ : Profile B S, sellerEnvelopePay (D (.inr i)) (A.interimXS i) r ∂typeMeasure J := by
      apply integral_congr_ae
      filter_upwards [hupdate] with θ hθ
      simpa [updateSeller] using (henv _ hθ).2 i
    _ = _ := by simp

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

theorem bm_finite_buyer_ir (D : Finset ℝ) (q : ℝ → ℝ) (hm : MonotoneOn q (D : Set ℝ))
    (hn : ∀ t, 0 ≤ q t) (t : ℝ) (ht : t ∈ D) : 0 ≤ bmBuyUtil D q t t := by
  classical
  let a := D.min' ⟨t,ht⟩
  have ha : a ∈ D := D.min'_mem _
  have hl : a ≤ t := D.min'_le t ht
  have he : {x : ℝ | x ∈ D ∧ x < a} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge (D.min'_le x h.1))
  have hbase : buyerRent (D : Set ℝ) q a = 0 := by simp [buyerRent,D.finite_toSet,he]
  have hbest := bm_finite_buyer_ic D q hm t ht a ha
  unfold bmBuyUtil buyerEnvelopePay at *
  nlinarith only [hbest,hbase,mul_nonneg (sub_nonneg.mpr hl) (hn a)]

theorem bm_finite_seller_ir (D : Finset ℝ) (q : ℝ → ℝ) (hm : AntitoneOn q (D : Set ℝ))
    (hn : ∀ t, 0 ≤ q t) (t : ℝ) (ht : t ∈ D) : 0 ≤ bmSellUtil D q t t := by
  classical
  let a := D.max' ⟨t,ht⟩
  have ha : a ∈ D := D.max'_mem _
  have hl : t ≤ a := D.le_max' t ht
  have he : {x : ℝ | x ∈ D ∧ a < x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge (D.le_max' x h.1))
  have hbase : sellerRent (D : Set ℝ) q a = 0 := by simp [sellerRent,D.finite_toSet,he]
  have hbest := bm_finite_seller_ic D q hm t ht a ha
  unfold bmSellUtil sellerEnvelopePay at *
  nlinarith only [hbest,hbase,mul_nonneg (sub_nonneg.mpr hl) (hn a)]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

private theorem bmIntervalChord {l u : ℝ} {q : ℝ → ℝ} (hm : MonotoneOn q (Icc l u))
    {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a ≤ b) :
    (b-a) * q a ≤ ∫ t in a..b, q t ∧ (∫ t in a..b, q t) ≤ (b-a) * q b := by
  have hInt := (hm.mono (uIcc_subset_Icc ha hb)).intervalIntegrable (μ:=volume)
  have h₁ := intervalIntegral.integral_mono_on (f := fun _ => q a) (g := q) hab intervalIntegrable_const hInt
    (fun t ht => hm ha ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ ht.1)
  have h₂ := intervalIntegral.integral_mono_on (f := q) (g := fun _ => q b) hab hInt intervalIntegrable_const
    (fun t ht => hm ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ hb ht.2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using And.intro h₁ h₂

private theorem bmIntervalAntiChord {l u : ℝ} {q : ℝ → ℝ} (hm : AntitoneOn q (Icc l u))
    {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a ≤ b) :
    (b-a) * q b ≤ ∫ t in a..b, q t ∧ (∫ t in a..b, q t) ≤ (b-a) * q a := by
  have h := bmIntervalChord (q:=fun t => -q t) (fun _ ha _ hb h => neg_le_neg (hm ha hb h)) ha hb hab
  simp only [intervalIntegral.integral_neg] at h
  exact ⟨by nlinarith only [h.2], by nlinarith only [h.1]⟩

theorem bm_interval_buyer_ic {l u : ℝ} (hlu : l < u) (q : ℝ → ℝ) (hm : MonotoneOn q (Icc l u))
    (t r : ℝ) (ht : t ∈ Icc l u) (hr : r ∈ Icc l u) :
    t*q r - buyerEnvelopePay (Icc l u) q r ≤ t*q t - buyerEnvelopePay (Icc l u) q t := by
  simp only [buyerEnvelopePay,buyerRent,if_neg (Icc_infinite hlu).not_finite,csInf_Icc hlu.le]
  have hInt {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
      IntervalIntegrable q volume a b := (hm.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hl : l ∈ Icc l u := left_mem_Icc.mpr hlu.le
  rcases le_total r t with h|h
  · have hc := (bmIntervalChord hm hr ht h).1
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt hl hr) (hInt hr ht)
    nlinarith only [hc,hadd]
  · have hc := (bmIntervalChord hm ht hr h).2
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt hl ht) (hInt ht hr)
    nlinarith only [hc,hadd]

theorem bm_interval_seller_ic {l u : ℝ} (hlu : l < u) (q : ℝ → ℝ) (hm : AntitoneOn q (Icc l u))
    (t r : ℝ) (ht : t ∈ Icc l u) (hr : r ∈ Icc l u) :
    -(t*q r) - sellerEnvelopePay (Icc l u) q r ≤ -(t*q t) - sellerEnvelopePay (Icc l u) q t := by
  simp only [sellerEnvelopePay,sellerRent,if_neg (Icc_infinite hlu).not_finite,csSup_Icc hlu.le]
  have hInt {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
      IntervalIntegrable q volume a b := (hm.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hu : u ∈ Icc l u := right_mem_Icc.mpr hlu.le
  rcases le_total r t with h|h
  · have hc := (bmIntervalAntiChord hm hr ht h).2
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt hr ht) (hInt ht hu)
    nlinarith only [hc,hadd]
  · have hc := (bmIntervalAntiChord hm ht hr h).1
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt ht hr) (hInt hr hu)
    nlinarith only [hc,hadd]

end BilatMatch
end

section
open MeasureTheory Set
open scoped NNReal
namespace BilatMatch

theorem bm38_make_interval_seller {F : Measure ℝ} {l u α H : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) (ha : 0 ≤ α)
    (hm : MonotoneOn (intervalAlphaCost α F l f) (Ico l u)) (hH : (1+α)*u ≤ H) :
    ∃ z : ℝ → ℝ, BM38Seller α H F (Icc l u) z := by
  let : IsProbabilityMeasure F := hF.2.2.1
  let τ := intervalAlphaCost α F l f
  let z (t : ℝ) := if t < u then min H (τ t) else H
  have hz (t : ℝ) (ht : t ∈ Ico l u) : z t = min H (τ t) := if_pos ht.2
  have hze (t : ℝ) : z t ≤ H := by
    by_cases ht : t < u <;> simp [z,ht]
  have hraw (t : ℝ) (ht : t ∈ Icc l u) : (1+α)*t ≤ z t := by
    by_cases h : t < u
    · rw [hz t ⟨ht.1,h⟩]
      apply le_min
      · exact (mul_le_mul_of_nonneg_left ht.2 (by linarith)).trans hH
      · exact bm38_interval_cost_ge ha hF hm ⟨ht.1,h⟩
    · rw [show z t = H from if_neg h]
      exact (mul_le_mul_of_nonneg_left ht.2 (by linarith)).trans hH
  have hzm : Measurable z := (measurable_const.min (bm38_interval_cost_measurable hF)).ite measurableSet_Iio measurable_const
  have hbound (t : ℝ) (ht : t ∈ Icc l u) : |z t| ≤ |H|+|(1+α)*l| := by
    have hl := (mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ 1+α)).trans (hraw t ht)
    exact abs_le.mpr ⟨by linarith [neg_le_abs ((1+α)*l),abs_nonneg H],
      by linarith [hze t,le_abs_self H,abs_nonneg ((1+α)*l)]⟩
  have hzi : Integrable z F := Integrable.of_bound hzm.aestronglyMeasurable _
    ((bm_interval_ae hF).mono fun t ht => hbound t ht)
  have hziq {q : ℝ → ℝ} {K : ℝ≥0} (hq : Measurable q) (hK : ∀ t, |q t| ≤ K) :
      Integrable (fun t => z t*q t) F := by
    apply Integrable.of_bound (hzm.mul hq).aestronglyMeasurable ((|H|+|(1+α)*l|)*K)
    filter_upwards [bm_interval_ae hF] with t ht
    change |z t*q t| ≤ (|H|+|(1+α)*l|)*K
    rw [abs_mul]
    exact mul_le_mul (hbound t ht) (hK t) (abs_nonneg _) (by positivity)
  refine ⟨z,hzm,hzi,?_,hraw,?_,?_⟩
  · intro t ht r hr htr
    by_cases h : r < u
    · rw [hz t ⟨ht.1,htr.trans_lt h⟩, hz r ⟨hr.1,h⟩]
      exact min_le_min_left H (hm ⟨ht.1,htr.trans_lt h⟩ ⟨hr.1,h⟩ htr)
    · change z t ≤ ite _ _ _
      rw [if_neg h]
      exact hze t
  · intro q p K hq hK hn _ hic hir
    have h := bm38_interval_seller_score (α:=α) hF hq hK hic
    rw [h.2]
    apply le_trans (sub_le_self _ (mul_nonneg ha (hir u ⟨hF.1.le,le_rfl⟩)))
    apply neg_le_neg
    apply integral_mono_ae (hziq hq hK) h.1
    filter_upwards [bm38_interval_ae_Ico hF] with t ht
    exact mul_le_mul_of_nonneg_right ((hz t ht).trans_le (min_le_right _ _)) (hn t)
  · intro q K hq hK hanti _ hquit
    have hic := bm_interval_seller_ic hF.1 q hanti
    have h := bm38_interval_seller_score (α:=α) hF hq hK (fun t ht r hr => hic t r ht hr)
    rw [h.2]
    have hut : -(u*q u) - sellerEnvelopePay (Icc l u) q u = 0 := by
      simp [sellerEnvelopePay,sellerRent,if_neg (Icc_infinite hF.1).not_finite,csSup_Icc hF.1.le]
    rw [hut,mul_zero,sub_zero]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [bm38_interval_ae_Ico hF] with t ht
    by_cases ht' : τ t ≤ H
    · change τ t*q t = z t*q t
      rw [hz t ht,min_eq_right ht']
    · have htop := (hz t ht).trans (min_eq_left (le_of_not_ge ht'))
      rw [hquit t ⟨ht.1,ht.2.le⟩ htop]
      simp
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm38_canonical_spec (J : Market B S) (hJ : J.IsValid) (rank : Set (B × S) → ℕ)
    (w : Set (B × S) → ℝ) : IsCanonicalMax J rank w (canonicalMax J rank w) := by
  classical
  let F := J.family.toFinset
  have hF : F.Nonempty := by simpa [F] using hJ.family_nonempty
  obtain ⟨P,hP,hw⟩ := F.exists_max_image w hF
  let T := F.filter (fun M => w M = w P)
  have hT : T.Nonempty := ⟨P,Finset.mem_filter.mpr ⟨hP,rfl⟩⟩
  obtain ⟨Q,hQ,hc⟩ := T.exists_min_image Set.ncard hT
  let V := T.filter (fun M => M.ncard = Q.ncard)
  have hV : V.Nonempty := ⟨Q,Finset.mem_filter.mpr ⟨hQ,rfl⟩⟩
  obtain ⟨R,hR,hr⟩ := V.exists_min_image rank hV
  have hRT := (Finset.mem_filter.mp hR).1
  have hRF := (Finset.mem_filter.mp hRT).1
  have hwR := (Finset.mem_filter.mp hRT).2
  have hcR := (Finset.mem_filter.mp hR).2
  apply Classical.epsilon_spec (p := IsCanonicalMax J rank w)
  refine ⟨R,by simpa [F] using hRF, ?_, ?_, ?_⟩
  · intro M hM
    simpa [hwR] using hw M (by simpa [F] using hM)
  · intro M hM hwt
    rw [hcR]
    exact hc M (Finset.mem_filter.mpr ⟨by simpa [F] using hM,hwt.trans hwR⟩)
  · intro M hM hwt hct
    exact hr M (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simpa [F] using hM,hwt.trans hwR⟩,hct.trans hcR⟩)

omit [Fintype B] [Fintype S] in
theorem bm38_canonical_unique (I : Market B S) (rank : Set (B×S) → ℕ) (hr : IsTieOrder I rank)
    {w : Set (B×S) → ℝ} {M N : Set (B×S)}
    (hm : IsCanonicalMax I rank w M) (hn : IsCanonicalMax I rank w N) : M = N := by
  have hw := le_antisymm (hm.2.1 N hn.1) (hn.2.1 M hm.1)
  have hc := le_antisymm (hm.2.2.1 N hn.1 hw) (hn.2.2.1 M hm.1 hw.symm)
  exact hr hm.1 hn.1 (le_antisymm (hm.2.2.2 N hn.1 hw hc.symm) (hn.2.2.2 M hm.1 hw.symm hc))

theorem bm38_canonical_positive (I : Market B S) (hI : I.IsValid) (rank : Set (B×S) → ℕ)
    (g : B × S → ℝ) {e : B × S} (he : e ∈ canonicalMax I rank (fun M => ∑ᶠ a ∈ M, g a)) : 0 < g e := by
  classical
  let w := fun M : Set (B × S) => ∑ᶠ a ∈ M, g a
  let M := canonicalMax I rank w
  have hm := bm38_canonical_spec I hI rank w
  let N := M \ {e}
  have hsub : N ⊂ M := Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset,fun heq => by
    have hne : e ∉ N := by simp [N]
    exact hne (heq ▸ he)⟩
  have hn := hI.family_downward M hm.1 N hsub.le
  have hsum : w M = w N + g e := by
    simp only [w,finsum_mem_eq_toFinset_sum]
    have hset : M.toFinset = insert e N.toFinset := by
      ext a
      by_cases ha : a = e
      · simpa [ha] using he
      · simp [N,ha]
    rw [hset,Finset.sum_insert (by simp [N]),add_comm]
    congr 2
    ext a
    simp
  have hw := hm.2.1 N hn
  by_contra! h
  have heq : w N = w M := by linarith
  exact (Set.ncard_lt_ncard hsub).not_ge (hm.2.2.1 N hn heq)

theorem bm38_canonical_fiber {X : Type*} [MeasurableSpace X] (I : Market B S) (hI : I.IsValid)
    (rank : Set (B×S) → ℕ) (hr : IsTieOrder I rank) (w : X → Set (B×S) → ℝ)
    (hw : ∀ M, Measurable (fun θ => w θ M)) (M : Set (B×S)) :
    MeasurableSet {θ | canonicalMax I rank (w θ) = M} := by
  classical
  let good (N : Set (B×S)) (θ : X) := w θ N ≤ w θ M ∧
    (w θ N = w θ M → M.ncard ≤ N.ncard) ∧ (w θ N = w θ M → N.ncard = M.ncard → rank M ≤ rank N)
  have he : {θ | canonicalMax I rank (w θ) = M} =
      {θ | M ∈ I.family} ∩ ⋂ N : I.family, {θ | good N θ} := by
    ext θ
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · intro heq
      have hh := bm38_canonical_spec I hI rank (w θ)
      rw [heq] at hh
      exact ⟨hh.1,fun N => ⟨hh.2.1 N N.prop,hh.2.2.1 N N.prop,hh.2.2.2 N N.prop⟩⟩
    · rintro ⟨hM,hg⟩
      exact bm38_canonical_unique I rank hr (bm38_canonical_spec I hI rank _) ⟨hM,
        fun N hN => (hg ⟨N,hN⟩).1,fun N hN => (hg ⟨N,hN⟩).2.1,fun N hN => (hg ⟨N,hN⟩).2.2⟩
  rw [he]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun N => ?_)
  have heq := measurableSet_eq_fun (hw N) (hw M)
  have hle := measurableSet_le (hw N) (hw M)
  have himp (P : Prop) : MeasurableSet {θ | w θ N = w θ M → P} := by
    by_cases hh : P
    · simp [hh]
    · have he : {θ | w θ N = w θ M → P} = {θ | w θ N = w θ M}ᶜ := by
        ext θ
        simp [hh]
      rw [he]
      exact heq.compl
  exact hle.inter ((himp _).inter (himp _))

theorem bm38_canonical_edge_meas {X : Type*} [MeasurableSpace X] (I : Market B S) (hI : I.IsValid)
    (rank : Set (B×S) → ℕ) (hr : IsTieOrder I rank) (w : X → Set (B×S) → ℝ)
    (hw : ∀ M, Measurable (fun θ => w θ M)) (e : B × S) :
    MeasurableSet {θ | e ∈ canonicalMax I rank (w θ)} := by
  classical
  have he : {θ | e ∈ canonicalMax I rank (w θ)} =
      ⋃ N : {N : Set (B×S) // e ∈ N}, {θ | canonicalMax I rank (w θ) = N.val} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun he => ⟨⟨_,he⟩,rfl⟩,fun ⟨N,hN⟩ => hN ▸ N.prop⟩
  rw [he]
  exact MeasurableSet.iUnion fun N => bm38_canonical_fiber I hI rank hr w hw N
end BilatMatch
end

section
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
/-- If the old winner gets the largest possible weight increment, it still wins, even on ties. -/
private theorem stable_winner (I : Market B S) (hI : I.IsValid) (rank : Set (B×S) → ℕ)
    (hi : IsTieOrder I rank) (f g : Set (B×S) → ℝ) (δ : ℝ)
    (hall : ∀ N ∈ I.family, g N ≤ f N + δ)
    (hwin : g (canonicalMax I rank f) = f (canonicalMax I rank f) + δ) :
    canonicalMax I rank f = canonicalMax I rank g := by
  let M := canonicalMax I rank f
  let N := canonicalMax I rank g
  have hm := bm38_canonical_spec I hI rank f
  have hn := bm38_canonical_spec I hI rank g
  have hf : f N = f M := by
    have h₁ : g M ≤ g N := hn.2.1 M hm.1
    have h₂ := hall N hn.1
    have h₃ : f N ≤ f M := hm.2.1 N hn.1
    change g M = f M + δ at hwin
    linarith
  have hg : g M = g N := by
    apply le_antisymm (hn.2.1 M hm.1)
    change g M = f M + δ at hwin
    linarith only [hf,hwin,hall N hn.1]
  have hc : M.ncard = N.ncard := le_antisymm (hm.2.2.1 N hn.1 hf) (hn.2.2.1 M hm.1 hg)
  exact hi hm.1 hn.1 (le_antisymm (hm.2.2.2 N hn.1 hf hc.symm) (hn.2.2.2 M hm.1 hg hc))

open Classical in
private theorem increment_formula {K : Type*} (M : Set (B×S)) (k : B×S → K) (i : K)
    (hunique : ∀ e ∈ M, ∀ e' ∈ M, k e = k e' → e = e')
    (θ θ' : Profile B S) (δ : ℝ)
    (hdiff : ∀ e : B×S, θ'.1 e.1 - θ'.2 e.2 =
      (θ.1 e.1 - θ.2 e.2) + (if k e = i then δ else 0)) :
    matchingGFT M θ' = matchingGFT M θ + if ∃ e ∈ M, k e = i then δ else 0 := by
  classical
  simp only [matchingGFT,finsum_mem_eq_toFinset_sum]
  simp_rw [hdiff]
  rw [Finset.sum_add_distrib]
  congr 1
  split_ifs with he
  · obtain ⟨a,ha,hka⟩ := he
    rw [Finset.sum_eq_single a,if_pos hka]
    · intro b hb hba
      exact if_neg fun h => hba (hunique b (by simpa using hb) a ha (h.trans hka.symm))
    · intro hn
      exact (hn (by simpa using ha)).elim
  · apply Finset.sum_eq_zero
    intro a ha
    exact if_neg fun h => he ⟨a,by simpa using ha,h⟩

open Classical in
theorem bm38_keep_edge (I : Market B S) (hI : I.IsValid) (rank : Set (B×S) → ℕ) (hi : IsTieOrder I rank)
    (e : B×S) (θ θ' : Profile B S) {K : Type*} (k : B×S → K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hunique : ∀ M ∈ I.family, ∀ a ∈ M, ∀ b ∈ M, k a = k b → a = b)
    (hdiff : ∀ a : B×S, θ'.1 a.1 - θ'.2 a.2 =
      (θ.1 a.1 - θ.2 a.2) + (if k a = k e then δ else 0))
    (he : e ∈ firstBestMatching I rank θ) : e ∈ firstBestMatching I rank θ' := by
  let f := fun M => matchingGFT M θ
  let g := fun M => matchingGFT M θ'
  change e ∈ canonicalMax I rank f at he
  change e ∈ canonicalMax I rank g
  rw [← stable_winner I hI rank hi f g δ]
  · exact he
  · intro M hM
    change matchingGFT M θ' ≤ matchingGFT M θ + _
    rw [increment_formula M k (k e) (hunique M hM) θ θ' δ hdiff]
    split_ifs <;> linarith
  · let M := canonicalMax I rank f
    have hM := (bm38_canonical_spec I hI rank f).1
    change matchingGFT M θ' = matchingGFT M θ + _
    rw [increment_formula M k (k e) (hunique M hM) θ θ' δ hdiff, if_pos ⟨e, he, rfl⟩]

end BilatMatch
end

section
open MeasureTheory

namespace BilatMatch
variable {B S : Type*}

def bmMapProfile (f : B → ℝ → ℝ) (g : S → ℝ → ℝ) (θ : Profile B S) : Profile B S :=
  (fun i => f i (θ.1 i), fun j => g j (θ.2 j))

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

variable {B S : Type*} [Fintype B] [Fintype S]

/-- A choice of active real reports and a report translation for every agent. -/
structure ReportTranslation (B S : Type*) where
  f : B → ℝ → ℝ
  g : S → ℝ → ℝ
  mf : ∀ i, Measurable (f i)
  mg : ∀ j, Measurable (g j)
  P : B → Set ℝ
  Q : S → Set ℝ
  mP : ∀ i, MeasurableSet (P i)
  mQ : ∀ j, MeasurableSet (Q j)

namespace ReportTranslation
variable (T : ReportTranslation B S)

def active : Set (Profile B S) := fun θ => (∀ i, θ.1 i ∈ T.P i) ∧ ∀ j, θ.2 j ∈ T.Q j

theorem active_meas : MeasurableSet T.active := by
  change MeasurableSet ({θ : Profile B S | ∀ i, θ.1 i ∈ T.P i} ∩ {θ | ∀ j, θ.2 j ∈ T.Q j})
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => (T.mP i).preimage ((measurable_pi_apply i).comp measurable_fst))
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j => (T.mQ j).preimage ((measurable_pi_apply j).comp measurable_snd))

omit [Fintype B] [Fintype S] in
theorem profile_meas : Measurable (bmMapProfile T.f T.g) := by
  unfold bmMapProfile
  exact (measurable_pi_lambda _ (fun i => (T.mf i).comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
    (measurable_pi_lambda _ (fun j => (T.mg j).comp ((measurable_pi_apply j).comp measurable_snd)))

omit [Fintype B] [Fintype S] in
private theorem empty_mem {I : Market B S} (hI : I.IsValid) : (∅ : Set (B × S)) ∈ I.family := by
  obtain ⟨M, hM⟩ := hI.family_nonempty
  exact hI.family_downward M hM _ (Set.empty_subset _)

open Classical in
noncomputable def lift (I J : Market B S) (hI : I.IsValid) (hF : J.family = I.family)
    (A : Mechanism J) : Mechanism I where
  alloc := fun θ ω => if θ ∈ T.active then A.alloc (bmMapProfile T.f T.g θ) ω else ∅
  alloc_mem := by
    intro θ ω
    split_ifs
    · exact hF ▸ A.alloc_mem _ _
    · exact empty_mem hI
  alloc_meas := by
    intro e
    have h := (A.alloc_meas e).preimage ((T.profile_meas.comp measurable_fst).prodMk measurable_snd)
    have hact : MeasurableSet {p : Profile B S × unitInterval | p.1 ∈ T.active} := T.active_meas.preimage measurable_fst
    convert hact.inter h using 1
    ext ⟨θ,ω⟩
    by_cases ht : θ ∈ T.active <;> simp [ht]
  pay := fun θ u => if θ ∈ T.active then A.pay (bmMapProfile T.f T.g θ) u else 0
  pay_meas := fun u => Measurable.ite T.active_meas ((A.pay_meas u).comp T.profile_meas) measurable_const

variable {I J : Market B S} (hI : I.IsValid) (hF : J.family = I.family) (A : Mechanism J)

open Classical in
theorem pay_eq (θ : Profile B S) (u : B ⊕ S) :
    (T.lift I J hI hF A).pay θ u =
      if θ ∈ T.active then A.pay (bmMapProfile T.f T.g θ) u else 0 := rfl

open Classical in
theorem x_eq (θ : Profile B S) (e : B × S) :
    (T.lift I J hI hF A).x e θ =
      if θ ∈ T.active then A.x e (bmMapProfile T.f T.g θ) else 0 := by
  by_cases ht : θ ∈ T.active <;> simp [Mechanism.x, lift, ht]

open Classical in
theorem xB_eq (θ : Profile B S) (i : B) :
    (T.lift I J hI hF A).xB i θ =
      if θ ∈ T.active then A.xB i (bmMapProfile T.f T.g θ) else 0 := by
  by_cases ht : θ ∈ T.active <;> simp [Mechanism.xB, x_eq, ht]

open Classical in
theorem xS_eq (θ : Profile B S) (j : S) :
    (T.lift I J hI hF A).xS j θ =
      if θ ∈ T.active then A.xS j (bmMapProfile T.f T.g θ) else 0 := by
  by_cases ht : θ ∈ T.active <;> simp [Mechanism.xS, x_eq, ht]

omit [Fintype B] [Fintype S] in
theorem updateB_active {θ : Profile B S} (hθ : θ ∈ T.active) (i : B) (r : ℝ) :
    updateBuyer θ i r ∈ T.active ↔ r ∈ T.P i := by
  classical
  constructor
  · rintro ⟨h,_⟩
    simpa [updateBuyer] using h i
  · intro hr
    refine ⟨?_,hθ.2⟩
    intro k
    by_cases h : k = i
    · subst k
      simpa [updateBuyer] using hr
    · simpa [updateBuyer,Function.update_of_ne h] using hθ.1 k

omit [Fintype B] [Fintype S] in
theorem updateS_active {θ : Profile B S} (hθ : θ ∈ T.active) (j : S) (r : ℝ) :
    updateSeller θ j r ∈ T.active ↔ r ∈ T.Q j := by
  classical
  constructor
  · rintro ⟨_,h⟩
    simpa [updateSeller] using h j
  · intro hr
    refine ⟨hθ.1,?_⟩
    intro k
    by_cases h : k = j
    · subst k
      simpa [updateSeller] using hr
    · simpa [updateSeller,Function.update_of_ne h] using hθ.2 k

omit [Fintype B] [Fintype S] in
theorem map_updateB (θ : Profile B S) (i : B) (r : ℝ) :
    bmMapProfile T.f T.g (updateBuyer θ i r) =
      updateBuyer (bmMapProfile T.f T.g θ) i (T.f i r) := by
  classical
  apply Prod.ext
  · funext k
    by_cases h : k = i
    · subst k
      simp [bmMapProfile, updateBuyer]
    · simp [bmMapProfile, updateBuyer, Function.update_of_ne h]
  · rfl

omit [Fintype B] [Fintype S] in
theorem map_updateS (θ : Profile B S) (j : S) (r : ℝ) :
    bmMapProfile T.f T.g (updateSeller θ j r) =
      updateSeller (bmMapProfile T.f T.g θ) j (T.g j r) := by
  classical
  apply Prod.ext
  · rfl
  · funext k
    by_cases h : k = j
    · subst k
      simp [bmMapProfile, updateSeller]
    · simp [bmMapProfile, updateSeller, Function.update_of_ne h]

end ReportTranslation
end BilatMatch
end

section
open MeasureTheory

namespace BilatMatch
variable {B S : Type*}

theorem bm_meas_x {I : Market B S} (A : Mechanism I) (e : B × S) : Measurable (A.x e) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (A.alloc_meas e)).ennreal_toReal

theorem bm_meas_xB [Countable S] {I : Market B S} (A : Mechanism I) (i : B) : Measurable (A.xB i) :=
  Measurable.tsum (fun j => bm_meas_x A (i,j))

theorem bm_meas_xS [Countable B] {I : Market B S} (A : Mechanism I) (j : S) : Measurable (A.xS j) :=
  Measurable.tsum (fun i => bm_meas_x A (i,j))

theorem bm_meas_updateB (i : B) (r : ℝ) : Measurable (fun θ : Profile B S => updateBuyer θ i r) := by
  classical
  unfold updateBuyer
  fun_prop

theorem bm_meas_updateS (j : S) (r : ℝ) : Measurable (fun θ : Profile B S => updateSeller θ j r) := by
  classical
  unfold updateSeller
  fun_prop

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

structure BM38Rule (I : Market B S) where
  valid : I.IsValid
  rank : Set (B × S) → ℕ
  ranked : IsTieOrder I rank
  buy : B → ℝ → ℝ
  sell : S → ℝ → ℝ
  mb : ∀ i, Measurable (buy i)
  ms : ∀ j, Measurable (sell j)
namespace BM38Rule
variable {I : Market B S} (R : BM38Rule I)
def score (θ : Profile B S) : Profile B S := bmMapProfile R.buy R.sell θ
noncomputable def matched (θ : Profile B S) := firstBestMatching I R.rank (R.score θ)
noncomputable def mech : Mechanism I where
  alloc := fun θ _ => R.matched θ
  alloc_mem := fun θ _ => (bm38_canonical_spec I R.valid R.rank _).1
  alloc_meas := by
    intro e
    have hm (M : Set (B × S)) : Measurable fun θ => matchingGFT M (R.score θ) := by
      classical
      simp only [matchingGFT,finsum_mem_eq_toFinset_sum]
      exact Finset.measurable_sum _ fun a _ => ((R.mb a.1).comp ((measurable_pi_apply _).comp measurable_fst)).sub
        ((R.ms a.2).comp ((measurable_pi_apply _).comp measurable_snd))
    exact (bm38_canonical_edge_meas I R.valid R.rank R.ranked _ hm e).preimage measurable_fst
  pay := fun _ _ => 0
  pay_meas := fun _ => measurable_const
open Classical in
theorem edge (θ : Profile B S) (e : B × S) : R.mech.x e θ = if e ∈ R.matched θ then 1 else 0 := by
  by_cases he : e ∈ R.matched θ <;> simp [Mechanism.x,mech,he]

theorem positive (θ : Profile B S) {e : B × S} (he : e ∈ R.matched θ) :
    R.sell e.2 (θ.2 e.2) < R.buy e.1 (θ.1 e.1) :=
  sub_pos.mp (bm38_canonical_positive I R.valid R.rank
    (fun a => R.buy a.1 (θ.1 a.1) - R.sell a.2 (θ.2 a.2)) he)

theorem edge_buy (θ : Profile B S) (i : B) (j : S) {t r : ℝ} (h : R.buy i t ≤ R.buy i r)
    (he : (i,j) ∈ R.matched (updateBuyer θ i t)) : (i,j) ∈ R.matched (updateBuyer θ i r) := by
  classical
  apply bm38_keep_edge I R.valid R.rank R.ranked (i,j) _ _ Prod.fst (R.buy i r-R.buy i t) (sub_nonneg.mpr h)
    (fun M hM a ha b hb eq => (R.valid.family_matching M hM).2 a ha b hb (.inl eq)) _ he
  intro a
  by_cases h' : a.1 = i
  · obtain ⟨k,s⟩ := a
    dsimp at h'
    subst k
    simp [score, bmMapProfile, updateBuyer]
  · simp [score,bmMapProfile,updateBuyer,h']

theorem edge_sell (θ : Profile B S) (i : B) (j : S) {t r : ℝ} (h : R.sell j t ≤ R.sell j r)
    (he : (i,j) ∈ R.matched (updateSeller θ j r)) : (i,j) ∈ R.matched (updateSeller θ j t) := by
  classical
  apply bm38_keep_edge I R.valid R.rank R.ranked (i,j) _ _ Prod.snd (R.sell j r-R.sell j t) (sub_nonneg.mpr h)
    (fun M hM a ha b hb eq => (R.valid.family_matching M hM).2 a ha b hb (.inr eq)) _ he
  intro a
  by_cases h' : a.2 = j
  · obtain ⟨b,s⟩ := a
    dsimp at h'
    subst s
    simp [score, bmMapProfile, updateSeller]
  · simp [score,bmMapProfile,updateSeller,h']

theorem xB_mono (θ : Profile B S) (i : B) {t r : ℝ} (h : R.buy i t ≤ R.buy i r) :
    R.mech.xB i (updateBuyer θ i t) ≤ R.mech.xB i (updateBuyer θ i r) := by
  classical
  simp only [Mechanism.xB,tsum_fintype,R.edge]
  apply Finset.sum_le_sum
  intro j _
  by_cases he : (i,j) ∈ R.matched (updateBuyer θ i t)
  · simp [he,R.edge_buy θ i j h he]
  · rw [if_neg he]
    split <;> norm_num

theorem xS_mono (θ : Profile B S) (j : S) {t r : ℝ} (h : R.sell j t ≤ R.sell j r) :
    R.mech.xS j (updateSeller θ j r) ≤ R.mech.xS j (updateSeller θ j t) := by
  classical
  simp only [Mechanism.xS,tsum_fintype,R.edge]
  apply Finset.sum_le_sum
  intro i _
  by_cases he : (i,j) ∈ R.matched (updateSeller θ j r)
  · simp [he,R.edge_sell θ i j h he]
  · rw [if_neg he]
    split <;> norm_num

theorem raw_pos {α : ℝ} (ha : 0 ≤ α) (D : B⊕S → Set ℝ)
    (hb : ∀ i t, t ∈ D (.inl i) → R.buy i t ≤ (1+α)*t)
    (hs : ∀ j t, t ∈ D (.inr j) → (1+α)*t ≤ R.sell j t) :
    R.mech.PosSurplusOn (domainProfiles D) := by
  intro θ ht ω e he
  have h := (hs _ _ (ht.2 e.2)).trans_lt ((R.positive θ he).trans_le (hb _ _ (ht.1 e.1)))
  exact (mul_lt_mul_iff_right₀ (by linarith : 0 < 1+α)).mp h

end BM38Rule
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}

theorem bm38_prob_type (hI : I.IsValid) : IsProbabilityMeasure (typeMeasure I) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  unfold typeMeasure
  infer_instance

theorem bm38_x_abs (A : Mechanism I) (e : B × S) (θ : Profile B S) : |A.x e θ| ≤ 1 := by
  unfold Mechanism.x
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr (prob_le_one)

theorem bm38_xB_abs (A : Mechanism I) (i : B) (θ : Profile B S) : |A.xB i θ| ≤ Fintype.card S := by
  simp only [Mechanism.xB,tsum_fintype]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset S)) (fun j _ => bm38_x_abs A (i,j) θ))

theorem bm38_xS_abs (A : Mechanism I) (j : S) (θ : Profile B S) : |A.xS j θ| ≤ Fintype.card B := by
  simp only [Mechanism.xS,tsum_fintype]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun i _ => bm38_x_abs A (i,j) θ))

theorem bm38_interimB_meas (A : Mechanism I) (hI : I.IsValid) (i : B) : Measurable (A.interimXB i) := by
  classical
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  have hm : Measurable fun p : ℝ × Profile B S => updateBuyer p.2 i p.1 := by
    unfold updateBuyer
    fun_prop
  exact ((bm_meas_xB A i).comp hm).stronglyMeasurable.integral_prod_right'.measurable

theorem bm38_interimS_meas (A : Mechanism I) (hI : I.IsValid) (j : S) : Measurable (A.interimXS j) := by
  classical
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  have hm : Measurable fun p : ℝ × Profile B S => updateSeller p.2 j p.1 := by
    unfold updateSeller
    fun_prop
  exact ((bm_meas_xS A j).comp hm).stronglyMeasurable.integral_prod_right'.measurable

theorem bm38_interimB_abs (A : Mechanism I) (hI : I.IsValid) (i : B) (t : ℝ) :
    |A.interimXB i t| ≤ Fintype.card S := by
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  simpa only [Mechanism.interimXB,Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=typeMeasure I) (f:=fun θ => A.xB i (updateBuyer θ i t))
      (ae_of_all _ fun θ => bm38_xB_abs A i _)

theorem bm38_interimS_abs (A : Mechanism I) (hI : I.IsValid) (j : S) (t : ℝ) :
    |A.interimXS j t| ≤ Fintype.card B := by
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  simpa only [Mechanism.interimXS,Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=typeMeasure I) (f:=fun θ => A.xS j (updateSeller θ j t))
      (ae_of_all _ fun θ => bm38_xS_abs A j _)

theorem bm38_updateB_int (A : Mechanism I) (hI : I.IsValid) (i : B) (t : ℝ) :
    Integrable (fun θ => A.xB i (updateBuyer θ i t)) (typeMeasure I) := by
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  apply Integrable.of_bound ((bm_meas_xB A i).comp (bm_meas_updateB i t)).aestronglyMeasurable (Fintype.card S)
  exact ae_of_all _ fun θ => bm38_xB_abs A i _

theorem bm38_updateS_int (A : Mechanism I) (hI : I.IsValid) (j : S) (t : ℝ) :
    Integrable (fun θ => A.xS j (updateSeller θ j t)) (typeMeasure I) := by
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  apply Integrable.of_bound ((bm_meas_xS A j).comp (bm_meas_updateS j t)).aestronglyMeasurable (Fintype.card B)
  exact ae_of_all _ fun θ => bm38_xS_abs A j _
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
namespace BM38Rule
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S} (R : BM38Rule I)

theorem qB (i : B) {t r : ℝ} (h : R.buy i t ≤ R.buy i r) :
    R.mech.interimXB i t ≤ R.mech.interimXB i r := integral_mono
  (bm38_updateB_int _ R.valid _ _) (bm38_updateB_int _ R.valid _ _) (fun θ => R.xB_mono θ i h)

theorem qS (j : S) {t r : ℝ} (h : R.sell j t ≤ R.sell j r) :
    R.mech.interimXS j r ≤ R.mech.interimXS j t := integral_mono
  (bm38_updateS_int _ R.valid _ _) (bm38_updateS_int _ R.valid _ _) (fun θ => R.xS_mono θ j h)

theorem qB_flat (D : Set ℝ) (i : B) : BM38Flat D (R.buy i) (R.mech.interimXB i) :=
  fun _ _ _ _ h => le_antisymm (R.qB i h.le) (R.qB i h.ge)

theorem qS_flat (D : Set ℝ) (j : S) : BM38Flat D (R.sell j) (R.mech.interimXS j) :=
  fun _ _ _ _ h => le_antisymm (R.qS j h.ge) (R.qS j h.le)

theorem qS_quit {D : B ⊕ S → Set ℝ} {H : ℝ} (hdom : ∀ᵐ θ ∂typeMeasure I, θ ∈ domainProfiles D)
    (hb : ∀ i t, t ∈ D (.inl i) → R.buy i t < H) (j : S) (r : ℝ) (hr : R.sell j r = H) :
    R.mech.interimXS j r = 0 := by
  classical
  apply integral_eq_zero_of_ae
  filter_upwards [hdom] with θ hθ
  unfold Mechanism.xS
  rw [tsum_fintype]
  apply Finset.sum_eq_zero
  intro i _
  rw [R.edge,if_neg]
  intro ht
  have hh := R.positive (updateSeller θ j r) ht
  simp only [updateSeller,Function.update_self,hr] at hh
  exact (hb i (θ.1 i) (hθ.1 i)).not_ge hh.le

end BM38Rule
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Countable B] [Countable S] {I J : Market B S}

/-- Countable intersections of coordinatewise almost-sure facts hold for a random profile. -/
theorem bm_joint_ae (I : Market B S) (hI : I.IsValid) (P : B → ℝ → Prop) (Q : S → ℝ → Prop)
    (hp : ∀ i, ∀ᵐ t ∂I.buyerLaw i, P i t) (hq : ∀ j, ∀ᵐ t ∂I.sellerLaw j, Q j t) :
    ∀ᵐ θ ∂typeMeasure I, (∀ i, P i (θ.1 i)) ∧ ∀ j, Q j (θ.2 j) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  apply Filter.Eventually.and <;> rw [ae_all_iff]
  · intro i
    have h : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    exact h.quasiMeasurePreserving.tendsto_ae (hp i)
  · intro j
    have h : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    exact h.quasiMeasurePreserving.tendsto_ae (hq j)

theorem bmDomain_ae (J : Market B S) (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, ∀ᵐ t ∂J.law u, t ∈ D u) : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D :=
  bm_joint_ae J hJ (fun i t => t ∈ D (.inl i)) (fun j t => t ∈ D (.inr j))
    (fun i => hD (.inl i)) (fun j => hD (.inr j))

namespace ReportTranslation
variable (T : ReportTranslation B S)

theorem active_ae (hI : I.IsValid) (hP : ∀ i, ∀ᵐ t ∂I.buyerLaw i, t ∈ T.P i)
    (hQ : ∀ j, ∀ᵐ t ∂I.sellerLaw j, t ∈ T.Q j) : ∀ᵐ θ ∂typeMeasure I, θ ∈ T.active :=
  bm_joint_ae I hI (fun i t => t ∈ T.P i) (fun j t => t ∈ T.Q j) hP hQ

end ReportTranslation
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
theorem bm38_market_data (I : Market B S) (hI : I.IsValid) {α : ℝ} (hα : 0 ≤ α)
    (D : B ⊕ S → Set ℝ) (hD : ∀ u, IsNaturalDomain (I.law u) (D u))
    (hb : ∀ i, IsFiniteSupport (I.buyerLaw i))
    (hs : ∀ j, IsFiniteSupport (I.sellerLaw j) ∨ IsRegularIntervalSeller α (I.sellerLaw j)) :
    ∃ H : ℝ, ∃ R : BM38Rule I, (∀ i, BM38Buyer α (I.buyerLaw i) (D (.inl i)) (R.buy i)) ∧
      (∀ j, BM38Seller α H (I.sellerLaw j) (D (.inr j)) (R.sell j)) ∧
      (∀ i t, t ∈ D (.inl i) → R.buy i t < H) := by
  classical
  have hbd (z) : BddAbove (D z) := by
    rcases hD z with ⟨hf,he⟩ | ⟨l,u,f,hr,he⟩
    · exact he ▸ (bm_finite_atoms hf).1.bddAbove
    · exact he ▸ bddAbove_Icc
  choose k hk using hbd
  let H : ℝ := 1+ ∑ z : B⊕S, |(1+α)*k z|
  have hbound z t (ht : t ∈ D z) : (1+α)*t < H := by
    have hle := mul_le_mul_of_nonneg_left (hk z ht) (by linarith : 0 ≤ 1+α)
    have hsum : |(1+α)*k z| ≤ ∑ v : B⊕S, |(1+α)*k v| :=
      Finset.single_le_sum (f:=fun v : B⊕S => |(1+α)*k v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ z)
    dsimp [H]
    linarith [le_abs_self ((1+α)*k z)]
  have hBi (i : B) : ∃ z, BM38Buyer α (I.buyerLaw i) (D (.inl i)) z := by
    rw [bm_buyer_atoms_domain (hb i) (hD (.inl i))]
    exact bm38_make_buyer (hb i) hα
  have hSj (j : S) : ∃ z, BM38Seller α H (I.sellerLaw j) (D (.inr j)) z := by
    rcases hs j with hf|hr
    · rw [bm_buyer_atoms_domain hf (hD (.inr j))]
      exact bm38_make_finite_seller hf hα H
    · obtain ⟨l,u,f,hr,he,hm⟩ := bm38_interval_witness hr (hD (.inr j))
      rw [he]
      apply bm38_make_interval_seller hr hα hm
      exact (hbound (.inr j) u (he ▸ (right_mem_Icc.mpr hr.1.le))).le
  choose b hB using hBi
  choose s hS using hSj
  let rank (M : Set (B×S)) : ℕ := (Fintype.equivFin _ M).val
  have hin : IsTieOrder I rank := (Fin.val_injective.comp (Fintype.equivFin _).injective).injOn
  let R : BM38Rule I := ⟨hI,rank,hin,b,s,fun i => (hB i).meas,fun j => (hS j).meas⟩
  exact ⟨H,R,hB,hS,fun i t ht => ((hB i).bound t ht).trans_lt (hbound (.inl i) t ht)⟩

theorem bm38_natural_all (I : Market B S) (hI : I.IsValid) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, IsNaturalDomain (I.law u) (D u)) : ∀ᵐ θ ∂typeMeasure I, θ ∈ domainProfiles D := by
  apply bm_joint_ae I hI (fun i t => t ∈ D (.inl i)) (fun j t => t ∈ D (.inr j))
  all_goals
    intro z
    first | have he := hD (.inl z) | have he := hD (.inr z)
    rcases he with ⟨hf,he⟩ | ⟨l,u,f,hr,he⟩
    · exact he ▸ (bm_finite_atoms hf).2
    · exact he ▸ (bm_interval_ae hr)

theorem bm38_natural_int {F : Measure ℝ} {D : Set ℝ} (hD : IsNaturalDomain F D) :
    Integrable (id : ℝ → ℝ) F := by
  rcases hD with ⟨hf,_⟩|⟨l,u,f,hr,_⟩
  · exact bm38_int_finite hf _
  · let : IsProbabilityMeasure F := hr.2.2.1
    apply Integrable.of_bound measurable_id.aestronglyMeasurable (|l|+|u|)
    filter_upwards [bm_interval_ae hr] with t ht
    change |t| ≤ |l|+|u|
    exact abs_le.mpr ⟨by linarith [ht.1,neg_le_abs l,abs_nonneg u],
      by linarith [ht.2,le_abs_self u,abs_nonneg l]⟩
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
namespace BM38Rule
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S} (R : BM38Rule I)

open Classical in
theorem incidence_sum (θ : Profile B S) {M : Set (B×S)} (hm : M ∈ I.family) :
    (∑ e : I.edges, if e.val ∈ M then R.buy e.1.1 (θ.1 e.1.1) - R.sell e.1.2 (θ.2 e.1.2) else 0) =
      matchingGFT M (R.score θ) := by
  classical
  let g := fun e : B×S => R.buy e.1 (θ.1 e.1)-R.sell e.2 (θ.2 e.2)
  change (∑ e : I.edges, if e.val ∈ M then g e else 0) = ∑ᶠ a ∈ M, g a
  rw [← Finset.sum_subtype I.edges.toFinset (p := fun e => e ∈ I.edges) (by simp) (fun e => if e ∈ M then g e else 0),
    ← Finset.sum_filter, finsum_mem_eq_toFinset_sum]
  congr 1
  ext a
  simp only [Finset.mem_filter,Set.mem_toFinset]
  exact ⟨And.right,fun ha => ⟨(R.valid.family_matching M hm).1 ha,ha⟩⟩

open Classical in
theorem payoff_max (A : Mechanism I) (θ : Profile B S) :
    (∑ e : I.edges, (R.buy e.1.1 (θ.1 e.1.1) - R.sell e.1.2 (θ.2 e.1.2))*A.x e θ) ≤
    ∑ e : I.edges, (R.buy e.1.1 (θ.1 e.1.1) - R.sell e.1.2 (θ.2 e.1.2))*R.mech.x e θ := by
  classical
  let g := fun e : I.edges => R.buy e.1.1 (θ.1 e.1.1) - R.sell e.1.2 (θ.2 e.1.2)
  let E := fun e : I.edges => {ω | e.val ∈ A.alloc θ ω}
  let F := fun e : I.edges => (E e).indicator (fun _ : unitInterval => g e)
  have hm (e : I.edges) : MeasurableSet (E e) := (A.alloc_meas e).preimage (measurable_const.prodMk measurable_id)
  have hint (e : I.edges) : Integrable (F e) := (integrable_const (g e)).indicator (hm e)
  have he (e : I.edges) : g e*A.x e θ = ∫ ω, F e ω := by
    rw [integral_indicator_const _ (hm e)]
    exact mul_comm _ _
  have hspec := bm38_canonical_spec I R.valid R.rank (fun M => matchingGFT M (R.score θ))
  have hr (ω : unitInterval) : ∑ e : I.edges, F e ω ≤ matchingGFT (R.matched θ) (R.score θ) := by
    change (∑ e : I.edges, if e.val ∈ A.alloc θ ω then _ else 0) ≤ _
    rw [R.incidence_sum θ (A.alloc_mem θ ω)]
    exact hspec.2.1 _ (A.alloc_mem θ ω)
  have hw : (∑ e : I.edges, g e * R.mech.x e θ) = matchingGFT (R.matched θ) (R.score θ) := by
    simp_rw [R.edge, mul_ite, mul_one, mul_zero]
    exact R.incidence_sum _ hspec.1
  change (∑ e : I.edges, g e*A.x e θ) ≤ ∑ e : I.edges, g e*R.mech.x e θ
  simp_rw [he]
  rw [←integral_finsetSum Finset.univ (fun i _ => hint i), hw]
  exact (integral_mono (integrable_finsetSum _ (fun i _ => hint i)) (integrable_const _) hr).trans_eq (by simp)
end BM38Rule
end BilatMatch
end

section
open MeasureTheory

namespace BilatMatch

private theorem bm_shuffle {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : (X × Y) × (X × Y) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  have stage₁ := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have mid := ((measurePreserving_prodAssoc μ ν ν).comp
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id ν))).comp
      (measurePreserving_prodAssoc ν μ ν).symm
  exact ((measurePreserving_prodAssoc μ μ (ν.prod ν)).symm.comp
    ((MeasurePreserving.id μ).prod mid)).comp stage₁

open Classical in
private theorem bm_select {X : Type*} [Fintype X] (μ : X → Measure ℝ)
    [∀ x, IsProbabilityMeasure (μ x)] (i : X) :
    MeasurePreserving (fun p : (X → ℝ) × (X → ℝ) => Function.update p.2 i (p.1 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  classical
  let sel (j : X) (x : ℝ × ℝ) := if j = i then x.1 else x.2
  have each (j : X) : MeasurePreserving (sel j) ((μ j).prod (μ j)) (μ j) := by
    by_cases h : j = i
    · simpa [sel,h] using (measurePreserving_fst (μ := μ j) (ν := μ j))
    · simpa [sel,h] using (measurePreserving_snd (μ := μ j) (ν := μ j))
  have H := (measurePreserving_pi _ _ each).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ X μ μ).symm
  rw [Measure.infinitePi_eq_pi]
  convert H using 1
  funext p j
  by_cases h : j = i
  · subst j
    simp [sel]
    rfl
  · simp [sel,Function.update_of_ne h,h]
    rfl

variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm_resampleB (J : Market B S) (hJ : J.IsValid) (i : B) :
    MeasurePreserving (fun p : Profile B S × Profile B S => updateBuyer p.2 i (p.1.1 i))
      ((typeMeasure J).prod (typeMeasure J)) (typeMeasure J) := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ i, IsProbabilityMeasure (J.sellerLaw i) := hJ.sellerLaw_prob
  let μ := Measure.infinitePi J.buyerLaw
  let ν := Measure.infinitePi J.sellerLaw
  exact ((bm_select J.buyerLaw i).prod (measurePreserving_snd (μ := ν) (ν := ν))).comp (bm_shuffle μ ν)

theorem bm_resampleS (J : Market B S) (hJ : J.IsValid) (j : S) :
    MeasurePreserving (fun p : Profile B S × Profile B S => updateSeller p.2 j (p.1.2 j))
      ((typeMeasure J).prod (typeMeasure J)) (typeMeasure J) := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ i, IsProbabilityMeasure (J.sellerLaw i) := hJ.sellerLaw_prob
  let μ := Measure.infinitePi J.buyerLaw
  let ν := Measure.infinitePi J.sellerLaw
  exact ((measurePreserving_snd (μ := μ) (ν := μ)).prod (bm_select J.sellerLaw j)).comp (bm_shuffle μ ν)

theorem bm6_rev_interim (J : Market B S) (hJ : J.IsValid) (A : Mechanism J) (had : A.Admissible) :
    A.Rev = (∑ i, ∫ θ, A.interimPayB i (θ.1 i) ∂typeMeasure J) +
      (∑ j, ∫ θ, A.interimPayS j (θ.2 j) ∂typeMeasure J) := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ i, IsProbabilityMeasure (J.sellerLaw i) := hJ.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have int (u : B ⊕ S) : Integrable (fun θ => A.pay θ u) (typeMeasure J) := by
    refine ⟨(A.pay_meas u).aestronglyMeasurable, ?_⟩
    apply lt_of_le_of_lt _ had.1
    apply lintegral_mono
    intro θ
    change ‖A.pay θ u‖ₑ ≤ _
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.le_tsum (f := fun v => ENNReal.ofReal |A.pay θ v|) u
  have step {f : Profile B S × Profile B S → Profile B S}
      (hh : MeasurePreserving f ((typeMeasure J).prod (typeMeasure J)) (typeMeasure J))
      (u : B ⊕ S) :
      (∫ θ, A.pay θ u ∂typeMeasure J) = ∫ x, ∫ y, A.pay (f (x,y)) u ∂typeMeasure J ∂typeMeasure J := by
    have hi := (hh.integrable_comp (A.pay_meas u).aestronglyMeasurable).mpr (int u)
    calc
      _ = ∫ p, A.pay (f p) u ∂(typeMeasure J).prod (typeMeasure J) := by
        have hh' := integral_map (μ := (typeMeasure J).prod (typeMeasure J)) hh.measurable.aemeasurable (f := fun θ => A.pay θ u) (A.pay_meas u).aestronglyMeasurable
        rwa [hh.map_eq] at hh'
      _ = _ := integral_prod _ hi
  unfold Mechanism.Rev
  rw [show (fun θ => ∑' u : B ⊕ S, A.pay θ u) = (fun θ => ∑ u : B ⊕ S, A.pay θ u) by
    funext θ; exact tsum_fintype _]
  rw [integral_finsetSum _ fun u _ => int u,Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => step (bm_resampleB J hJ i) (.inl i)
  · exact Finset.sum_congr rfl fun j _ => step (bm_resampleS J hJ j) (.inr j)
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm38_resample_marginal {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (eval : X → ℝ) (upd : ℝ × X → X)
    (ev : MeasurePreserving eval μ ν) (mu : Measurable upd)
    (sel : MeasurePreserving (fun p : X × X => upd (eval p.1,p.2)) (μ.prod μ) μ) :
    MeasurePreserving upd (ν.prod μ) μ := by
  have step := ev.prod (MeasurePreserving.id μ)
  refine ⟨mu,?_⟩
  rw [← step.map_eq,Measure.map_map mu step.measurable]
  exact sel.map_eq

theorem bm38_weighted_interim_one {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (eval : X → ℝ) (upd : ℝ × X → X)
    (ev : MeasurePreserving eval μ ν) (mu : Measurable upd)
    (sel : MeasurePreserving (fun p : X × X => upd (eval p.1,p.2)) (μ.prod μ) μ)
    (fixval : ∀ t θ, eval (upd (t,θ)) = t) (g : ℝ → ℝ) (hg : Measurable g) (q : X → ℝ)
    (hq : Measurable q) (hi : Integrable (fun θ => g (eval θ) * q θ) μ) :
    ∫ θ, g (eval θ) * q θ ∂μ = ∫ t, g t * (∫ θ, q (upd (t,θ)) ∂μ) ∂ν := by
  have h := bm38_resample_marginal eval upd ev mu sel
  let f (x : X) := g (eval x)*q x
  have m : Measurable f := (hg.comp ev.measurable).mul hq
  have hi' := (h.integrable_comp m.aestronglyMeasurable).mpr hi
  change (∫ θ, f θ ∂μ) = _
  calc
    _ = ∫ p, f (upd p) ∂ν.prod μ := by
      conv_lhs => rw [← h.map_eq]
      exact integral_map h.measurable.aemeasurable m.aestronglyMeasurable
    _ = ∫ t, ∫ θ, f (upd (t,θ)) ∂μ ∂ν := integral_prod _ hi'
    _ = _ := by simp_rw [f,fixval,integral_const_mul]

private theorem no_edge {B S : Type*} {I : Market B S} (hI : I.IsValid) (A : Mechanism I) (θ : Profile B S)
    {e : B × S} (he : e ∉ I.edges) : A.x e θ = 0 := by
  have hh : {ω : unitInterval | e ∈ A.alloc θ ω} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ω h => he ((hI.family_matching _ (A.alloc_mem θ ω)).1 h)
  simp [Mechanism.x,hh]
open Classical in
theorem bm38_weight_split {B S : Type*} [Fintype B] [Fintype S] {I : Market B S} (hI : I.IsValid)
    (A : Mechanism I) (θ : Profile B S) (b : B → ℝ) (s : S → ℝ) :
    ∑ e : I.edges, (b e.1.1 - s e.1.2)*A.x e θ = (∑ i, b i * A.xB i θ) - ∑ j, s j * A.xS j θ := by
  classical
  let f (e : B × S) := (b e.1-s e.2)*A.x e θ
  have sub : Function.support f ⊆ I.edges := by
    intro e h
    by_contra hn
    exact h (by simp [f,no_edge hI A θ hn])
  calc
    _ = ∑ e : B × S, f e := by
      simpa only [tsum_fintype] using (tsum_subtype_eq_of_support_subset sub)
    _ = _ := by
      simp only [f,sub_mul,Fintype.sum_prod_type,Finset.sum_sub_distrib,Mechanism.xB,Mechanism.xS,
        tsum_fintype,Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j => s j * A.x (i,j) θ)]

open Classical in
theorem bm38_weight_interim {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (A : Mechanism I) (gB : B → ℝ → ℝ) (gS : S → ℝ → ℝ) (mb : ∀ i, Measurable (gB i)) (ms : ∀ j, Measurable (gS j))
    (ib : ∀ i, Integrable (gB i) (I.buyerLaw i)) (is : ∀ j, Integrable (gS j) (I.sellerLaw j)) :
    Integrable (fun θ : Profile B S => ∑ e : I.edges, (gB e.1.1 (θ.1 e.1.1) - gS e.1.2 (θ.2 e.1.2))*A.x e θ) (typeMeasure I) ∧
    (∫ θ : Profile B S, ∑ e : I.edges, (gB e.1.1 (θ.1 e.1.1) - gS e.1.2 (θ.2 e.1.2))*A.x e θ ∂typeMeasure I) =
    (∑ i, ∫ t, gB i t * A.interimXB i t ∂I.buyerLaw i) - ∑ j, ∫ t, gS j t * A.interimXS j t ∂I.sellerLaw j := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  have margB (i) : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
    (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
  have margS (j) : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
    (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
  have bound (e) (θ) : ‖A.x e θ‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ A.x e θ from ENNReal.toReal_nonneg)]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hb (i) : Integrable (fun θ : Profile B S => gB i (θ.1 i)*A.xB i θ) (typeMeasure I) := by
    simp_rw [Mechanism.xB,tsum_fintype,Finset.mul_sum]
    apply integrable_finsetSum; intro j _
    apply (((margB i).integrable_comp (mb i).aestronglyMeasurable).mpr (ib i)).mul_bdd (bm_meas_x A _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (bound _)
  have hs (j) : Integrable (fun θ : Profile B S => gS j (θ.2 j)*A.xS j θ) (typeMeasure I) := by
    simp_rw [Mechanism.xS,tsum_fintype,Finset.mul_sum]
    apply integrable_finsetSum; intro i _
    apply (((margS j).integrable_comp (ms j).aestronglyMeasurable).mpr (is j)).mul_bdd (bm_meas_x A _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (bound _)
  have eq : (fun θ : Profile B S => ∑ e : I.edges, (gB e.1.1 (θ.1 e.1.1) - gS e.1.2 (θ.2 e.1.2))*A.x e θ) =
      fun θ => (∑ i, gB i (θ.1 i)*A.xB i θ) - ∑ j, gS j (θ.2 j)*A.xS j θ :=
    funext fun θ => bm38_weight_split hI A θ (fun i => gB i (θ.1 i)) (fun j => gS j (θ.2 j))
  rw [eq]
  have h1 := integrable_finsetSum Finset.univ (fun i _ => hb i)
  have h2 := integrable_finsetSum Finset.univ (fun j _ => hs j)
  refine ⟨h1.sub h2,?_⟩
  rw [integral_sub h1 h2,integral_finsetSum _ (fun i _ => hb i),integral_finsetSum _ (fun j _ => hs j)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply bm38_weighted_interim_one _ (fun p => updateBuyer p.2 i p.1) (margB i) _ (bm_resampleB I hI i)
      _ _ (mb i) _ (bm_meas_xB A i) (hb i)
    · unfold updateBuyer; fun_prop
    · intro t θ; simp [updateBuyer]
  · apply Finset.sum_congr rfl
    intro j _
    apply bm38_weighted_interim_one _ (fun p => updateSeller p.2 j p.1) (margS j) _ (bm_resampleS I hI j)
      _ _ (ms j) _ (bm_meas_xS A j) (hs j)
    · unfold updateSeller; fun_prop
    · intro t θ; simp [updateSeller]
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm38_rev_marginal {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (A : Mechanism I) (ha : A.Admissible) :
    A.Rev = (∑ i, ∫ t, A.interimPayB i t ∂I.buyerLaw i) + ∑ j, ∫ t, A.interimPayS j t ∂I.sellerLaw j := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  rw [bm6_rev_interim I hI A ha]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have ev : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    have upd : Measurable (fun p : ℝ × Profile B S => updateBuyer p.2 i p.1) := by unfold updateBuyer; fun_prop
    have mf : StronglyMeasurable (A.interimPayB i) :=
      ((A.pay_meas (.inl i)).comp upd).stronglyMeasurable.integral_prod_right'
    conv_rhs => rw [← ev.map_eq]
    exact (integral_map ev.measurable.aemeasurable mf.aestronglyMeasurable).symm
  · apply Finset.sum_congr rfl
    intro j _
    have ev : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    have upd : Measurable (fun p : ℝ × Profile B S => updateSeller p.2 j p.1) := by unfold updateSeller; fun_prop
    have mf : StronglyMeasurable (A.interimPayS j) :=
      ((A.pay_meas (.inr j)).comp upd).stronglyMeasurable.integral_prod_right'
    conv_rhs => rw [← ev.map_eq]
    exact (integral_map ev.measurable.aemeasurable mf.aestronglyMeasurable).symm
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}
theorem bm38_int_pay (hI : I.IsValid) (A : Mechanism I) (ha : A.Admissible) :
    (∀ i, Integrable (A.interimPayB i) (I.buyerLaw i)) ∧ ∀ j, Integrable (A.interimPayS j) (I.sellerLaw j) := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  have hi (u : B ⊕ S) : Integrable (fun θ => A.pay θ u) (typeMeasure I) := by
    refine ⟨(A.pay_meas u).aestronglyMeasurable,lt_of_le_of_lt (lintegral_mono ?_) ha.1⟩
    intro θ; change ‖A.pay θ u‖ₑ ≤ ∑' z, ENNReal.ofReal |A.pay θ z|
    simp_rw [← Real.enorm_eq_ofReal_abs]; exact ENNReal.le_tsum u
  constructor
  · intro i
    have ev : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    have hp := bm38_resample_marginal _ (fun p => updateBuyer p.2 i p.1) ev
      (by unfold updateBuyer; fun_prop) (bm_resampleB I hI i)
    exact ((hp.integrable_comp (A.pay_meas _).aestronglyMeasurable).mpr (hi (.inl i))).integral_prod_left
  · intro j
    have ev : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    have hp := bm38_resample_marginal _ (fun p => updateSeller p.2 j p.1) ev
      (by unfold updateSeller; fun_prop) (bm_resampleS I hI j)
    exact ((hp.integrable_comp (A.pay_meas _).aestronglyMeasurable).mpr (hi (.inr j))).integral_prod_left

theorem bm38_lag_account (hI : I.IsValid) (A : Mechanism I) (ha : A.Admissible) (α : ℝ)
    (ib : ∀ i, Integrable (fun t : ℝ => t) (I.buyerLaw i)) (is : ∀ j, Integrable (fun t : ℝ => t) (I.sellerLaw j)) :
    A.GFT + α*A.Rev = (∑ i, ∫ t, t*A.interimXB i t + α*A.interimPayB i t ∂I.buyerLaw i) +
      ∑ j, ∫ t, -(t*A.interimXS j t) + α*A.interimPayS j t ∂I.sellerLaw j := by
  classical
  obtain ⟨pb,ps⟩ := bm38_int_pay hI A ha
  have hb (i) : Integrable (fun t => t*A.interimXB i t) (I.buyerLaw i) :=
    (ib i).mul_bdd (bm38_interimB_meas A hI i).aestronglyMeasurable (ae_of_all _ fun t => bm38_interimB_abs A hI i t)
  have hs (j) : Integrable (fun t => t*A.interimXS j t) (I.sellerLaw j) :=
    (is j).mul_bdd (bm38_interimS_meas A hI j).aestronglyMeasurable (ae_of_all _ fun t => bm38_interimS_abs A hI j t)
  have g := (bm38_weight_interim I hI A (fun _ t => t) (fun _ t => t) (fun _ => measurable_id) (fun _ => measurable_id) ib is).2
  have g' : A.GFT = (∑ i, ∫ t, t*A.interimXB i t ∂I.buyerLaw i) - ∑ j, ∫ t, t*A.interimXS j t ∂I.sellerLaw j := by simpa only [Mechanism.GFT,Mechanism.gftIntegrand,tsum_fintype] using g
  have bb i : (∫ t, t*A.interimXB i t + α*A.interimPayB i t ∂I.buyerLaw i) =
      (∫ t, t*A.interimXB i t ∂I.buyerLaw i) + α*∫ t, A.interimPayB i t ∂I.buyerLaw i := by
    rw [integral_add (hb i) ((pb i).const_mul α), integral_const_mul]
  have ss j : (∫ t, -(t*A.interimXS j t) + α*A.interimPayS j t ∂I.sellerLaw j) =
      -(∫ t, t*A.interimXS j t ∂I.sellerLaw j) + α*∫ t, A.interimPayS j t ∂I.sellerLaw j := by
    rw [integral_add (f := fun t => -(t*A.interimXS j t)) (g := fun t => α*A.interimPayS j t) (hs j).neg ((ps j).const_mul α),
      integral_neg, integral_const_mul]
  rw [g',bm38_rev_marginal I hI A ha]
  simp only [bb,ss,Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
  ring
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

theorem bm38_cap_mem {α : ℝ} {𝔖 : Set (Measure ℝ)} (h𝔖 : IsSellerClass α 𝔖)
    {G : Measure ℝ} (hG : G ∈ 𝔖) {D κ : Set ℝ}
    (hD : ∀ᵐ c ∂regularize α G, c ∈ D) (hκ : IsCap D κ) (hp : 0 < regularize α G κ) :
    ProbabilityTheory.cond (regularize α G) κ ∈ 𝔖 := by
  let L := {x : ℝ | ∃ y ∈ κ, x ≤ y}
  have hlow : IsLowerSet L := by
    rintro x y hy ⟨z,hz,h⟩
    exact ⟨z,hz,hy.trans h⟩
  have heq : κ =ᵐ[regularize α G] L := by
    filter_upwards [hD] with t ht
    change (t ∈ κ) = (t ∈ L)
    apply propext
    exact ⟨fun h => ⟨t,h,le_rfl⟩,fun ⟨z,hz,hle⟩ => hκ.2 z hz t ht hle⟩
  have hm := measure_congr heq
  have hc : ProbabilityTheory.cond (regularize α G) κ = ProbabilityTheory.cond (regularize α G) L := by
    simp only [ProbabilityTheory.cond,hm,Measure.restrict_congr_set heq]
  rw [hc]
  exact (h𝔖 G hG).2.2 L hlow (hm ▸ hp)

theorem bm38_weights {n : ℕ} (v w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) :
    IsFiniteSupport (finiteLaw v w) ∧ atoms (finiteLaw v w) = Set.range v := by
  classical
  let X := Finset.univ.image v
  have hr : (X : Set ℝ) = Set.range v := by simp [X]
  have hmass : (finiteLaw v w) (X : Set ℝ)ᶜ = 0 := by
    rw [finiteLaw, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    simp [Measure.smul_apply,X]
  have hprob : IsProbabilityMeasure (finiteLaw v w) := by
    constructor
    simp only [finiteLaw,Measure.finsetSum_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hw i).le),hs,ENNReal.ofReal_one]
  refine ⟨⟨hprob,X,hmass⟩,Set.Subset.antisymm (hr ▸ bm_atoms_subset hmass) ?_⟩
  rintro _ ⟨i,rfl⟩
  unfold atoms
  change 0 < finiteLaw v w {v i}
  rw [finiteLaw,Measure.finsetSum_apply]
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ i))
  simpa [Measure.smul_apply] using ENNReal.ofReal_pos.mpr (hw i)

theorem bm38_natural_aux {μ : Measure ℝ} {D : Set ℝ} (hD : IsNaturalDomain μ D) :
    IsAuxDomain μ D := by
  rcases hD with ⟨hf,rfl⟩ | ⟨l,u,f,hr,rfl⟩
  · letI := hf.1
    have h := bm_finite_atoms hf
    exact ⟨Or.inl ⟨h.1,h.2.exists⟩, mem_ae_iff.mp h.2⟩
  · exact ⟨Or.inr ⟨l,u,hr.1.le,rfl⟩,mem_ae_iff.mp (bm_interval_ae hr)⟩

end BilatMatch
namespace BilatMatch
open MeasureTheory
theorem bm38_interval_weak {α l u : ℝ} {F : Measure ℝ} {f : ℝ → ℝ}
    (hr : IsRegularIntervalLaw F l u f)
    (hmono : MonotoneOn (intervalAlphaCost α F l f) (Set.Ico l u)) :
    IsAlphaWeaklyRegular α F (Set.Icc l u) (intervalAlphaCost α F l f) := by
  refine ⟨Or.inr ⟨l,u,f,hr,rfl,rfl⟩, hmono.mono ?_⟩
  intro t ht
  refine ⟨ht.1.1,lt_of_le_of_ne ht.1.2 ?_⟩
  rintro rfl
  have hm : F (Set.Ici t) = 0 := by
    rw [hr.2.2.2.2,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ici]
    have hn : l ∉ Set.Ici t := not_le.mpr hr.1
    have hnull : (volume.restrict (Set.Ioo l t)) (Set.Ici t) = 0 := by
      rw [Measure.restrict_apply measurableSet_Ici]
      have he : Set.Ici t ∩ Set.Ioo l t = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => (not_lt_of_ge h.1) h.2.2)
      rw [he,measure_empty]
    simp only [Set.indicator_of_notMem hn, smul_zero, zero_add]
    exact (withDensity_absolutelyContinuous _ _) hnull
  exact ht.2.ne' hm

theorem bm38_seller_domain {α : ℝ} {F : Measure ℝ}
    (hs : IsFiniteSupport F ∨ IsRegularIntervalSeller α F)
    (hr : IsFiniteSupport F → IsAlphaWeaklyRegular α (reconLaw α F) (atoms (reconLaw α F))
        (alphaVirtualCost α (reconLaw α F))) :
    ∃ D τ, IsNaturalDomain (regularize α F) D ∧ IsAlphaWeaklyRegular α (regularize α F) D τ := by
  classical
  by_cases hf : IsFiniteSupport F
  · rw [regularize,if_pos hf]
    have h := hr hf
    refine ⟨_,_,?_,h⟩
    rcases h.1 with ⟨hf',_,_⟩ | ⟨l,u,f,hf',hd,_⟩
    · exact Or.inl ⟨hf',rfl⟩
    · exact Or.inr ⟨l,u,f,hf',hd⟩
  · rw [regularize,if_neg hf]
    obtain ⟨l,u,f,hl,hmon⟩ := hs.resolve_left hf
    exact ⟨_,_,Or.inr ⟨l,u,f,hl,rfl⟩,bm38_interval_weak hl hmon⟩
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
private theorem bm38_finite_charge {D : Set ℝ} (hD : D.Finite) (p : ℝ → ℝ) :
    Measurable (D.indicator p) ∧ ∃ K : ℝ, ∀ t, |D.indicator p t| ≤ K := by
  classical
  constructor
  · apply measurable_of_measurable_on_compl_finite D hD
    have h : Dᶜ.domRestrict (D.indicator p) = fun _ => 0 := by
      funext x; exact indicator_of_notMem x.property _
    rw [h];exact measurable_const
  · obtain ⟨C,hC⟩ := (hD.image fun t => |p t|).bddAbove
    refine ⟨max C 0,fun t => ?_⟩
    by_cases h : t ∈ D
    · rw [indicator_of_mem h]; exact (hC ⟨t,h,rfl⟩).trans (le_max_left _ _)
    · simp [indicator_of_notMem h,le_max_right]

private theorem bm38_interval_charge {l u : ℝ} (p φ : ℝ → ℝ) (hm : Measurable p) (hc : Continuous φ)
    (C : ℝ) (hp : ∀ t, |p t| ≤ |t| * C) :
    Measurable ((Icc l u).indicator (fun t => p t - φ t)) ∧
      ∃ K : ℝ, ∀ t, |(Icc l u).indicator (fun t => p t - φ t) t| ≤ K := by
  refine ⟨(hm.sub hc.measurable).indicator measurableSet_Icc,?_⟩
  have hb := (isCompact_Icc (a:=l) (b:=u)).bddAbove_image (f:= fun t => |t| * C + |φ t|)
    ((continuous_abs.mul continuous_const).add hc.abs).continuousOn
  obtain ⟨K,hK⟩ := hb
  refine ⟨max K 0, fun t => ?_⟩
  by_cases ht : t ∈ Icc l u
  · rw [indicator_of_mem ht]
    exact (abs_sub _ _).trans ((add_le_add (hp t) (le_refl |φ t|)).trans ((hK ⟨t,ht,rfl⟩).trans (le_max_left _ _)))
  · simp [indicator_of_notMem ht,le_max_right]

theorem bm38_pay_functions {μ : Measure ℝ} {D : Set ℝ} (hD : IsAuxDomain μ D)
    (q : ℝ → ℝ) (hm : Measurable q) (C : ℝ) (hc : ∀ t, |q t| ≤ C) :
    (Measurable (D.indicator (buyerEnvelopePay D q)) ∧ ∃ K : ℝ, ∀ t, |D.indicator (buyerEnvelopePay D q) t| ≤ K) ∧
    (Measurable (D.indicator (sellerEnvelopePay D q)) ∧ ∃ K : ℝ, ∀ t, |D.indicator (sellerEnvelopePay D q) t| ≤ K) := by
  by_cases hf : D.Finite
  · exact ⟨bm38_finite_charge hf _,bm38_finite_charge hf _⟩
  obtain ⟨l,u,hl,rfl⟩ := hD.1.resolve_left (fun h => hf h.1)
  have hq : ∀ a b, IntervalIntegrable q volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    let : IsFiniteMeasure (volume.restrict (uIoc a b)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun t => hc t)
  have hb := intervalIntegral.continuous_primitive hq l
  have hs : Continuous (fun t => ∫ x in t..u, q x) := by
    apply (intervalIntegral.continuous_primitive hq u).neg.congr
    intro t; exact (intervalIntegral.integral_symm u t).symm
  have eb : buyerEnvelopePay (Icc l u) q = fun t => t*q t - ∫ x in l..t, q x := by
    funext t;simp [buyerEnvelopePay,buyerRent,hf,csInf_Icc hl]
  have es : sellerEnvelopePay (Icc l u) q = fun t => -(t*q t) - ∫ x in t..u, q x := by
    funext t;simp [sellerEnvelopePay,sellerRent,hf,csSup_Icc hl]
  rw [eb,es]
  exact ⟨bm38_interval_charge (fun t => t*q t) _ (measurable_id.mul hm) hb C
      (fun t => (abs_mul t _).le.trans (mul_le_mul_of_nonneg_left (hc t) (abs_nonneg t))),
    bm38_interval_charge (fun t => -(t*q t)) _ (measurable_id.mul hm).neg hs C
      (fun t => by rw [abs_neg,abs_mul];gcongr; exact hc t)⟩
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

/-- On each auxiliary domain, normalized envelope transfers and monotone interim allocations
implement truthfulness and nonnegative truthful utility. -/
theorem bm38_normalized_ic_ir (hJ : J.IsValid) 
    (D : B ⊕ S → Set ℝ) (hD : ∀ z, IsAuxDomain (J.law z) (D z))
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D)
    (hmB : ∀ i, MonotoneOn (A.interimXB i) (D (.inl i)))
    (hmS : ∀ j, AntitoneOn (A.interimXS j) (D (.inr j))) :
    A.IsBICOn D ∧ A.IsIIROn D := by
  classical
  have hb (i : B) (t r : ℝ) (ht : t ∈ D (.inl i)) (hr : r ∈ D (.inl i)) :
      A.utilB i t r ≤ A.utilB i t t ∧ 0 ≤ A.utilB i t t := by
    simp only [Mechanism.utilB,bm_intpayB hJ D hdom A henv i r hr,bm_intpayB hJ D hdom A henv i t ht]
    by_cases hf : (D (.inl i)).Finite
    · let G := hf.toFinset
      have he : D (.inl i) = (G : Set ℝ) := hf.coe_toFinset.symm
      have ht' : t ∈ G := hf.mem_toFinset.mpr ht
      have hr' : r ∈ G := hf.mem_toFinset.mpr hr
      rw [he]
      exact ⟨bm_finite_buyer_ic G _ (he ▸ hmB i) t ht' r hr',
        bm_finite_buyer_ir G _ (he ▸ hmB i) (bm_interimXB_nonneg A i) t ht'⟩
    · obtain ⟨l,u,hlu,he⟩ := (hD (.inl i)).1.resolve_left (fun h => hf h.1)
      have lt : l < u := hlu.lt_of_ne (fun h => hf (by simpa [he,h] using (Set.finite_singleton u)))
      rw [he]
      refine ⟨bm_interval_buyer_ic lt _ (he ▸ hmB i) t r (he ▸ ht) (he ▸ hr),?_⟩
      simp only [buyerEnvelopePay,buyerRent,if_neg (Icc_infinite lt).not_finite,csInf_Icc hlu,sub_sub_cancel]
      exact intervalIntegral.integral_nonneg_of_forall (show t ∈ Icc l u from he ▸ ht).1 (bm_interimXB_nonneg A i)
  have hs (j : S) (t r : ℝ) (ht : t ∈ D (.inr j)) (hr : r ∈ D (.inr j)) :
      A.utilS j t r ≤ A.utilS j t t ∧ 0 ≤ A.utilS j t t := by
    simp only [Mechanism.utilS,bm_intpayS hJ D hdom A henv j r hr,bm_intpayS hJ D hdom A henv j t ht]
    by_cases hf : (D (.inr j)).Finite
    · let G := hf.toFinset
      have he : D (.inr j) = (G : Set ℝ) := hf.coe_toFinset.symm
      have ht' : t ∈ G := hf.mem_toFinset.mpr ht
      have hr' : r ∈ G := hf.mem_toFinset.mpr hr
      rw [he]
      exact ⟨bm_finite_seller_ic G _ (he ▸ hmS j) t ht' r hr',
        bm_finite_seller_ir G _ (he ▸ hmS j) (bm_interimXS_nonneg A j) t ht'⟩
    · obtain ⟨l,u,hlu,he⟩ := (hD (.inr j)).1.resolve_left (fun h => hf h.1)
      have lt : l < u := hlu.lt_of_ne (fun h => hf (by simpa [he,h] using (Set.finite_singleton u)))
      rw [he]
      refine ⟨bm_interval_seller_ic lt _ (he ▸ hmS j) t r (he ▸ ht) (he ▸ hr),?_⟩
      simp only [sellerEnvelopePay,sellerRent,if_neg (Icc_infinite lt).not_finite,csSup_Icc hlu,sub_sub_cancel]
      exact intervalIntegral.integral_nonneg_of_forall (show t ∈ Icc l u from he ▸ ht).2 (bm_interimXS_nonneg A j)
  exact ⟨⟨fun i t ht r hr => (hb i t r ht hr).1,fun j t ht r hr => (hs j t r ht hr).1⟩,
    fun i t ht => (hb i t t ht ht).2,fun j t ht => (hs j t t ht ht).2⟩
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
theorem bm38_bounded {μ : Measure ℝ} {D : Set ℝ} (hD : IsAuxDomain μ D) :
    ∃ k : ℝ, μ (Set.Icc (-k) k)ᶜ = 0 := by
  obtain ⟨hs,hd⟩ := hD
  have hb : BddBelow D ∧ BddAbove D := by
    rcases hs with ⟨hf,_⟩ | ⟨l,u,_,rfl⟩
    · exact ⟨hf.bddBelow,hf.bddAbove⟩
    · exact ⟨bddBelow_Icc,bddAbove_Icc⟩
  obtain ⟨⟨l,hl⟩,⟨u,hu⟩⟩ := hb
  refine ⟨max (-l) u,measure_mono_null (Set.compl_subset_compl.mpr ?_) hd⟩
  intro x hx
  exact ⟨(neg_le_iff_add_nonneg.mpr (by linarith [le_max_left (-l) u,hl hx])),(hu hx).trans (le_max_right _ _)⟩

theorem bm38_fb_finite {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    {D : B ⊕ S → Set ℝ} (hD : ∀ z, IsAuxDomain (I.law z) (D z)) : FB I < ⊤ := by
  classical
  choose k hk using fun u => bm38_bounded (hD u)
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  let c (e : B × S) := ENNReal.ofReal (k (.inl e.1) + k (.inr e.2))
  have h := bm_joint_ae I hI (fun i t => t ∈ Set.Icc (-k (.inl i)) (k (.inl i)))
    (fun j t => t ∈ Set.Icc (-k (.inr j)) (k (.inr j)))
    (fun i => mem_ae_iff.mpr (hk (.inl i))) (fun j => mem_ae_iff.mpr (hk (.inr j)))
  unfold FB
  apply lt_of_le_of_lt (b := ∫⁻ _θ : Profile B S, ∑' e, c e ∂typeMeasure I)
  · apply lintegral_mono_ae
    filter_upwards [h] with θ ⟨hb,hs⟩
    refine iSup₂_le fun M hM => ?_
    apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (f := ((↑) : M → B × S)) Subtype.val_injective c)
    apply ENNReal.tsum_le_tsum
    intro e
    apply ENNReal.ofReal_le_ofReal
    linarith [(hb e.val.1).2,(hs e.val.2).1]
  · simp [tsum_fintype,ENNReal.sum_lt_top,c]

theorem bm38_whole_le_on {B S : Type*} (I : Market B S) (D : B ⊕ S → Set ℝ) (α : ℝ) :
    Valpha I α ≤ ValphaOn I D α := by
  apply iSup_le; intro A
  apply iSup_le; rintro ⟨ha,⟨hb,hs⟩,⟨hi,hj⟩⟩
  exact le_iSup₂_of_le A ⟨ha,⟨fun i t _ r _ => hb i t trivial r trivial,
    fun j t _ r _ => hs j t trivial r trivial⟩,
    ⟨fun i t _ => hi i t trivial,fun j t _ => hj j t trivial⟩⟩ le_rfl

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
theorem bm38_normalize (J : Market B S) (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hd : ∀ u, IsNaturalDomain (J.law u) (D u)) (A : Mechanism J)
    (hmB : ∀ i, MonotoneOn (A.interimXB i) (D (.inl i)))
    (hmS : ∀ j, AntitoneOn (A.interimXS j) (D (.inr j))) :
    ∃ R : Mechanism J, R.alloc = A.alloc ∧ R.Admissible ∧ R.IsBICOn D ∧ R.IsIIROn D ∧
      R.IsNormalizedEnvelope D ∧ ∃ K : ℝ, ∀ θ ∈ domainProfiles D, ∀ u, |R.pay θ u| ≤ K := by
  classical
  let : IsProbabilityMeasure (typeMeasure J) := bm38_prob_type hJ
  have hd' u := bm38_natural_aux (hd u)
  have hdom := bmDomain_ae J hJ D (fun u => mem_ae_iff.mpr (hd' u).2)
  let p : B ⊕ S → ℝ → ℝ := Sum.elim
    (fun i => (D (.inl i)).indicator (buyerEnvelopePay (D (.inl i)) (A.interimXB i)))
    (fun j => (D (.inr j)).indicator (sellerEnvelopePay (D (.inr j)) (A.interimXS j)))
  have hp (u) : Measurable (p u) ∧ ∃ k : ℝ, ∀ t, |p u t| ≤ k := by
    cases u with
    | inl i => exact (bm38_pay_functions (hd' _) _ (bm38_interimB_meas A hJ i) _ (bm38_interimB_abs A hJ i)).1
    | inr j => exact (bm38_pay_functions (hd' _) _ (bm38_interimS_meas A hJ j) _ (bm38_interimS_abs A hJ j)).2
  let R : Mechanism J := { A with
    pay := fun θ u => p u (Sum.elim θ.1 θ.2 u)
    pay_meas := fun u => by cases u with
                            | inl i => exact (hp (.inl i)).1.comp ((measurable_pi_apply i).comp measurable_fst)
                            | inr j => exact (hp (.inr j)).1.comp ((measurable_pi_apply j).comp measurable_snd) }
  have henv : R.IsNormalizedEnvelope D := by
    intro θ hθ
    exact ⟨fun i => indicator_of_mem (hθ.1 i) _,fun j => indicator_of_mem (hθ.2 j) _⟩
  have hIC := bm38_normalized_ic_ir hJ D hd' hdom R henv hmB hmS
  choose K hK using fun u => (hp u).2
  have hpay (θ : Profile B S) (u) : |R.pay θ u| ≤ K u := hK _ _
  have hK0 u : 0 ≤ K u := (abs_nonneg _).trans (hK u 0)
  refine ⟨R,rfl,?_,hIC.1,hIC.2,henv,∑ u, K u,fun θ _ u => (hpay θ u).trans
    (Finset.single_le_sum (fun d _ => hK0 d) (Finset.mem_univ u))⟩
  refine ⟨?_,?_,?_,?_⟩
  · apply lt_of_le_of_lt (b := ∫⁻ _θ : Profile B S, ∑' u, ENNReal.ofReal (K u) ∂typeMeasure J)
    · exact lintegral_mono fun θ => ENNReal.tsum_le_tsum fun u => ENNReal.ofReal_le_ofReal (hpay θ u)
    · simp [tsum_fintype,ENNReal.sum_lt_top]
  · choose k hk using fun u => bm38_bounded (hd' u)
    have h := bm_joint_ae J hJ (fun i t => t ∈ Set.Icc (-k (.inl i)) (k (.inl i)))
      (fun j t => t ∈ Set.Icc (-k (.inr j)) (k (.inr j)))
      (fun i => mem_ae_iff.mpr (hk (.inl i))) (fun j => mem_ae_iff.mpr (hk (.inr j)))
    let b (e : J.edges) := ENNReal.ofReal (k (.inl e.val.1) + k (.inr e.val.2))
    apply lt_of_le_of_lt (b := ∫⁻ _θ : Profile B S, ∑' e, b e ∂typeMeasure J)
    · apply lintegral_mono_ae
      filter_upwards [h] with θ ⟨hb,hs⟩
      apply ENNReal.tsum_le_tsum
      intro e
      apply ENNReal.ofReal_le_ofReal
      rw [abs_mul]
      calc
        _ ≤ |θ.1 e.val.1 - θ.2 e.val.2| * 1 := mul_le_mul_of_nonneg_left (bm38_x_abs R e.val θ) (abs_nonneg _)
        _ ≤ _ := by rw [mul_one];exact (abs_sub _ _).trans (add_le_add (abs_le.mpr (hb _)) (abs_le.mpr (hs _)))
    · simp [b,tsum_fintype,ENNReal.sum_lt_top]
  · intro i r
    simpa [R,updateBuyer] using (integrable_const (μ:=typeMeasure J) (p (.inl i) r))
  · intro j r
    simpa [R,updateSeller] using (integrable_const (μ:=typeMeasure J) (p (.inr j) r))
end BilatMatch
end

section
open MeasureTheory Set
open scoped NNReal
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm38_mixed_optimum (I : Market B S) (hI : I.IsValid) {α : ℝ} (hα : 0 ≤ α)
    (D : B ⊕ S → Set ℝ) (hD : ∀ u, IsNaturalDomain (I.law u) (D u))
    (hb : ∀ i, IsFiniteSupport (I.buyerLaw i))
    (hs : ∀ j, IsFiniteSupport (I.sellerLaw j) ∨ IsRegularIntervalSeller α (I.sellerLaw j)) :
    ∃ N : Mechanism I, N.Admissible ∧ N.IsBICOn D ∧ N.IsIIROn D ∧
      ((N.GFT + α*N.Rev : ℝ) : EReal) = ValphaOn I D α ∧
      N.PosSurplusOn (domainProfiles D) ∧ N.IsNormalizedEnvelope D ∧
      ∃ K : ℝ, ∀ θ ∈ domainProfiles D, ∀ u, |N.pay θ u| ≤ K := by
  classical
  obtain ⟨H,R,hB,hS,hhi⟩ := bm38_market_data I hI hα D hD hb hs
  have hmB (i : B) : MonotoneOn (R.mech.interimXB i) (D (.inl i)) :=
    fun t ht r hr h => R.qB i ((hB i).mono ht hr h)
  have hmS (j : S) : AntitoneOn (R.mech.interimXS j) (D (.inr j)) :=
    fun t ht r hr h => R.qS j ((hS j).mono ht hr h)
  obtain ⟨N,halloc,had,hic,hir,henv,hK⟩ := bm38_normalize I hI D hD R.mech hmB hmS
  have hpos := R.raw_pos hα D (fun i => (hB i).bound) (fun j => (hS j).bound)
  have hpN : N.PosSurplusOn (domainProfiles D) := by
    intro θ ht ω e he
    rw [halloc] at he
    exact hpos θ ht ω e he
  refine ⟨N,had,hic,hir,?_,hpN,henv,hK⟩
  unfold ValphaOn
  apply le_antisymm
  · exact le_iSup₂_of_le N ⟨had,hic,hir⟩ le_rfl
  apply iSup_le; intro A
  apply iSup_le; rintro ⟨ad,ic,ir⟩
  apply EReal.coe_le_coe_iff.mpr
  have hdom := bm38_natural_all I hI D hD
  have hda (u) : ∀ᵐ t ∂I.law u, t ∈ D u := mem_ae_iff.mpr (bm38_natural_aux (hD u)).2
  have hiB (i : B) := bm38_natural_int (hD (.inl i))
  have hiS (j : S) := bm38_natural_int (hD (.inr j))
  have lag (M : Mechanism I) (hadM : M.Admissible) := bm38_lag_account hI M hadM α hiB hiS
  let weight (M : Mechanism I) (θ : Profile B S) :=
    ∑ e : I.edges, (R.buy e.1.1 (θ.1 e.1.1)-R.sell e.1.2 (θ.2 e.1.2))*M.x e θ
  let buySum (M : Mechanism I) := ∑ i, ∫ t, R.buy i t * M.interimXB i t ∂I.buyerLaw i
  let sellSum (M : Mechanism I) := ∑ j, ∫ t, R.sell j t * M.interimXS j t ∂I.sellerLaw j
  have hweight (M : Mechanism I) : Integrable (weight M) (typeMeasure I) ∧
      (∫ θ, weight M θ ∂typeMeasure I) = buySum M - sellSum M :=
    bm38_weight_interim I hI M R.buy R.sell R.mb R.ms (fun i => (hB i).int) (fun j => (hS j).int)
  have hx (e : B × S) (θ : Profile B S) : N.x e θ = R.mech.x e θ := by
    simp only [Mechanism.x,halloc]
  have hxB i : N.interimXB i = R.mech.interimXB i := by
    funext t; simp only [Mechanism.interimXB,Mechanism.xB,hx]
  have hxS j : N.interimXS j = R.mech.interimXS j := by
    funext t; simp only [Mechanism.interimXS,Mechanism.xS,hx]
  have hmax : (∫ θ, weight A θ ∂typeMeasure I) ≤ ∫ θ, weight N θ ∂typeMeasure I := by
    apply integral_mono (hweight A).1 (hweight N).1
    intro θ
    simp only [weight,hx]
    exact R.payoff_max A θ
  have hub : A.GFT + α*A.Rev ≤ buySum A - sellSum A := by
    rw [lag A ad,sub_eq_add_neg]
    dsimp only [buySum,sellSum]
    rw [←Finset.sum_neg_distrib]
    apply add_le_add <;> apply Finset.sum_le_sum
    · intro i _
      exact (hB i).comp (A.interimXB i) (A.interimPayB i) (bm_ic_monoB A D ic i) (ic.1 i) (ir.1 i)
    · intro j _
      exact (hS j).comp (A.interimXS j) (A.interimPayS j) (Fintype.card B)
        (bm38_interimS_meas A hI j) (bm38_interimS_abs A hI j) (bm_interimXS_nonneg A j)
        (bm_ic_antiS A D ic j) (ic.2 j) (ir.2 j)
  have heq : N.GFT + α*N.Rev = buySum N - sellSum N := by
    rw [lag N had,sub_eq_add_neg]
    dsimp only [buySum,sellSum]
    rw [←Finset.sum_neg_distrib]
    congr 1 <;> apply Finset.sum_congr rfl
    · intro i _
      calc
        _ = ∫ t, t*N.interimXB i t + α*buyerEnvelopePay (D (.inl i)) (N.interimXB i) t ∂I.buyerLaw i := by
          apply integral_congr_ae
          filter_upwards [hda (.inl i)] with t ht
          rw [bm_intpayB hI D hdom N henv i t ht]
        _ = _ := (hB i).eqAt _ (hxB i ▸ R.qB_flat _ i)
    · intro j _
      calc
        _ = ∫ t, -(t*N.interimXS j t) + α*sellerEnvelopePay (D (.inr j)) (N.interimXS j) t ∂I.sellerLaw j := by
          apply integral_congr_ae
          filter_upwards [hda (.inr j)] with t ht
          rw [bm_intpayS hI D hdom N henv j t ht]
        _ = _ := (hS j).eqAt _ (Fintype.card B) (bm38_interimS_meas N hI j) (bm38_interimS_abs N hI j)
          (bm_ic_antiS N D hic j) (hxS j ▸ R.qS_flat _ j)
          (fun t ht he => by rw [hxS]; exact R.qS_quit hdom hhi j t he)
  rw [(hweight A).2,(hweight N).2] at hmax
  exact (hub.trans hmax).trans_eq heq.symm

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

open Classical in
/-- A translated one-agent menu, including the opt-out outcome with zero utility. -/
structure ReportRule (μ : Measure ℝ) (truth : ℝ → ℝ) (util : ℝ → ℝ → ℝ) where
  map : ℝ → ℝ
  active : Set ℝ
  map_meas : Measurable map
  active_meas : MeasurableSet active
  ae_active : ∀ᵐ t ∂μ, t ∈ active
  ae_map : map =ᵐ[μ] truth
  ic : ∀ t r, (if r ∈ active then util t (map r) else 0) ≤
    if t ∈ active then util t (map t) else 0
  ir : ∀ t, 0 ≤ if t ∈ active then util t (map t) else 0

end BilatMatch

namespace BilatMatch
open Classical in
noncomputable def makeRule {μ : Measure ℝ} {truth : ℝ → ℝ} {util : ℝ → ℝ → ℝ}
    (f : ℝ → ℝ) (P D : Set ℝ) (mf : Measurable f) (mP : MeasurableSet P)
    (pa : ∀ᵐ t ∂μ, t ∈ P) (fa : f =ᵐ[μ] truth) (hd : ∀ t ∈ P, f t ∈ D)
    (hu : ∀ t, (t ∈ P → 0 ≤ util t (f t) ∧ ∀ r ∈ D, util t r ≤ util t (f t)) ∧
      (t ∉ P → ∀ r ∈ D, util t r ≤ 0)) : ReportRule μ truth util where
  map := f
  active := P
  map_meas := mf
  active_meas := mP
  ae_active := pa
  ae_map := fa
  ic := by
    intro t r
    by_cases ht : t ∈ P <;> by_cases hr : r ∈ P
    · exact (if_pos hr).trans_le <| ((hu t).1 ht).2 _ (hd r hr) |>.trans_eq (if_pos ht).symm
    · simpa only [if_neg hr, if_pos ht] using ((hu t).1 ht).1
    · simpa only [if_pos hr, if_neg ht] using (hu t).2 ht _ (hd r hr)
    · simp [ht,hr]
  ir := by
    intro t
    by_cases ht : t ∈ P
    · simpa only [if_pos ht] using ((hu t).1 ht).1
    · simp [ht]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
private theorem finite_best (a : ℝ) (U : ℝ → ℝ → ℝ) (hm : ∀ r, Measurable (U · r)) (D : Finset ℝ) :
    ∃ f : ℝ → ℝ, Measurable f ∧ Measurable (fun t => U t (f t)) ∧
      ∀ t, f t ∈ insert a D ∧ ∀ r ∈ insert a D, U t r ≤ U t (f t) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => a,measurable_const, hm a, fun t => by simp⟩
  | @insert b s _ ih =>
    obtain ⟨f,hf,hv,hw⟩ := ih
    let E := {t : ℝ | U t (f t) ≤ U t b}
    have hE : MeasurableSet E := measurableSet_le hv (hm b)
    let g := E.piecewise (fun _ => b) f
    refine ⟨g, Measurable.piecewise hE measurable_const hf, ?_, ?_⟩
    · have eq : (fun t => U t (g t)) = E.piecewise (U · b) (fun t => U t (f t)) := by
        funext t; by_cases h : t ∈ E <;> simp [g,Set.piecewise,h]
      rw [eq]; exact Measurable.piecewise hE (hm b) hv
    · intro t
      obtain ⟨hft,hmax⟩ := hw t
      have hsub : insert a s ⊆ insert a (insert b s) :=
        Finset.insert_subset_insert _ (Finset.subset_insert _ _)
      by_cases h : t ∈ E
      · rw [show g t = b by simp [g,Set.piecewise,h]]
        refine ⟨by simp, ?_⟩
        intro r hr
        by_cases hb : r = b
        · simp [hb]
        · exact (hmax r (by simpa [hb] using hr)).trans h
      · rw [show g t = f t by simp [g,Set.piecewise,h]]
        refine ⟨hsub hft, ?_⟩
        intro r hr
        by_cases hb : r = b
        · subst r; exact (le_of_not_ge h)
        · exact hmax r (by simpa [hb] using hr)

theorem finite_menu_extension (μ : Measure ℝ) (D : Set ℝ) (hd : D.Finite) (hne : D.Nonempty)
    (hs : ∀ᵐ t ∂μ, t ∈ D) (U : ℝ → ℝ → ℝ) (hm : ∀ r, Measurable (U · r))
    (hic : ∀ t ∈ D, ∀ r ∈ D, U t r ≤ U t t) (hir : ∀ t ∈ D, 0 ≤ U t t) :
    Nonempty (ReportRule μ id U) := by
  classical
  obtain ⟨a,ha⟩ := hne
  obtain ⟨f,hf,hv,hw⟩ := finite_best a U hm hd.toFinset
  have hw' (t) : f t ∈ D ∧ ∀ r ∈ D, U t r ≤ U t (f t) := by
    simpa only [Finset.insert_eq_of_mem (hd.mem_toFinset.mpr ha), hd.mem_toFinset] using hw t
  let g := D.piecewise id f
  have hg : Measurable g := Measurable.piecewise hd.measurableSet measurable_id hf
  have eq (t) : U t (g t) = U t (f t) := by
    by_cases h : t ∈ D
    · simp only [g,Set.piecewise,h,if_true,id_eq]
      exact le_antisymm ((hw' t).2 _ h) (hic t h _ (hw' t).1)
    · simp [g,Set.piecewise,h]
  let P := {t : ℝ | 0 ≤ U t (f t)}
  apply Nonempty.intro (makeRule g P D hg (measurableSet_le measurable_const hv) ?_ ?_ ?_ ?_)
  · exact hs.mono fun t ht => (hir t ht).trans ((hw' t).2 _ ht)
  · exact hs.mono fun t ht => by simp [g,Set.piecewise,ht]
  · intro t _
    by_cases ht : t ∈ D <;> simp [g,Set.piecewise,ht,(hw' t).1]
  · intro t
    rw [eq]
    exact ⟨fun h => ⟨h,(hw' t).2⟩,fun h r hr => ((hw' t).2 r hr).trans (le_of_not_ge h)⟩

theorem interval_menu_extension (μ : Measure ℝ) (l u : ℝ) (hlu : l ≤ u)
    (hs : ∀ᵐ t ∂μ, t ∈ Icc l u) (q p : ℝ → ℝ)
    (hm : MonotoneOn q (Icc l u))
    (hic : ∀ t ∈ Icc l u, ∀ r ∈ Icc l u, t*q r-p r ≤ t*q t-p t)
    (hir : ∀ t ∈ Icc l u, 0 ≤ t*q t-p t) :
    Nonempty (ReportRule μ id (fun t r => t*q r-p r)) := by
  classical
  let D := Icc l u
  let f := proj l u
  have mf : Measurable f := by unfold f proj; fun_prop
  have hmem (t) : f t ∈ D := ⟨le_max_left _ _,max_le hlu (min_le_left _ _)⟩
  have hfix (t) (ht : t ∈ D) : f t = t := by simp [f,proj,min_eq_right ht.2,max_eq_right ht.1]
  have hmax (t) (r) (hr : r ∈ D) : t*q r-p r ≤ t*q (f t)-p (f t) := by
    by_cases hlo : t < l
    · rw [show f t = l by simp [f,proj,min_eq_right (hlo.le.trans hlu),max_eq_left hlo.le]]
      have a := hic l (left_mem_Icc.mpr hlu) r hr
      have b := mul_nonneg (sub_nonneg.mpr hlo.le) (sub_nonneg.mpr (hm (left_mem_Icc.mpr hlu) hr hr.1))
      nlinarith only [a,b]
    by_cases hhi : u < t
    · rw [show f t = u by simp [f,proj,min_eq_left hhi.le,max_eq_right hlu]]
      have a := hic u (right_mem_Icc.mpr hlu) r hr
      have b := mul_nonneg (sub_nonneg.mpr hhi.le) (sub_nonneg.mpr (hm hr (right_mem_Icc.mpr hlu) hr.2))
      nlinarith only [a,b]
    have ht : t ∈ D := ⟨le_of_not_gt hlo,le_of_not_gt hhi⟩
    rw [hfix t ht]
    exact hic t ht r hr
  let P := D ∪ (Iio l ∩ {t : ℝ | 0 ≤ t*q l-p l}) ∪ (Ioi u ∩ {t : ℝ | 0 ≤ t*q u-p u})
  have mP : MeasurableSet P := by
    apply MeasurableSet.union
    · exact measurableSet_Icc.union (measurableSet_Iio.inter (measurableSet_le measurable_const (by fun_prop)))
    · exact measurableSet_Ioi.inter (measurableSet_le measurable_const (by fun_prop))
  have hP (t : ℝ) : t ∈ P ↔ 0 ≤ t*q (f t)-p (f t) := by
    by_cases hlo : t < l
    · have ff : f t = l := by simp [f,proj,min_eq_right (hlo.le.trans hlu),max_eq_left hlo.le]
      simp [P,D,Set.mem_Icc,ff, hlo, not_le.mpr hlo,not_lt.mpr (hlo.le.trans hlu)]
    by_cases hhi : u < t
    · have ff : f t = u := by simp [f,proj,min_eq_left hhi.le,max_eq_right hlu]
      simp [P,D,Set.mem_Icc,ff, hhi,hlo,not_le.mpr hhi]
    have ht : t ∈ D := ⟨le_of_not_gt hlo,le_of_not_gt hhi⟩
    exact ⟨fun _ => by rw [hfix t ht]; exact hir t ht,fun _ => Or.inl (Or.inl ht)⟩
  apply Nonempty.intro (makeRule f P D mf mP ?_ ?_ (fun t _ => hmem t) ?_)
  · exact hs.mono fun t ht => Or.inl (Or.inl ht)
  · exact hs.mono fun t ht => hfix t ht
  · exact fun t => ⟨fun h => ⟨(hP t).mp h,hmax t⟩,fun h r hr => (hmax t r hr).trans (le_of_not_ge (mt (hP t).mpr h))⟩
end BilatMatch
end

section
open MeasureTheory

namespace BilatMatch.ReportTranslation
variable {B S : Type*} [Fintype B] [Fintype S] (T : ReportTranslation B S)
variable {I J : Market B S} (hI : I.IsValid) (hF : J.family = I.family) (A : Mechanism J)
  (hp : MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure J))
  (hact : ∀ᵐ θ ∂typeMeasure I, θ ∈ T.active)

private theorem integral_map_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {v : Measure X} {w : Measure Y} {m : X → Y} (hm : MeasurePreserving m v w)
    {f : X → ℝ} {g : Y → ℝ} (hg : Measurable g) (hfg : ∀ᵐ x ∂v, f x = g (m x)) :
    ∫ x, f x ∂v = ∫ y, g y ∂w := by
  rw [integral_congr_ae hfg, ← hm.map_eq, integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable]


include hp hact

open Classical in
theorem interimB (i : B) (r : ℝ) :
    (T.lift I J hI hF A).interimXB i r = (if r ∈ T.P i then A.interimXB i (T.f i r) else 0) ∧
    (T.lift I J hI hF A).interimPayB i r = (if r ∈ T.P i then A.interimPayB i (T.f i r) else 0) := by
  by_cases hr : r ∈ T.P i
  · simp only [if_pos hr]
    constructor
    · unfold Mechanism.interimXB
      apply integral_map_ae hp ((bm_meas_xB A i).comp (bm_meas_updateB i _))
      filter_upwards [hact] with θ hθ
      rw [T.xB_eq, if_pos ((T.updateB_active hθ i r).mpr hr), T.map_updateB]
      rfl
    · unfold Mechanism.interimPayB
      apply integral_map_ae hp ((A.pay_meas _).comp (bm_meas_updateB i _))
      filter_upwards [hact] with θ hθ
      rw [T.pay_eq, if_pos ((T.updateB_active hθ i r).mpr hr), T.map_updateB]
      rfl
  · simp only [if_neg hr]
    constructor
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.xB_eq hI hF A _ i).trans (if_neg fun hu => hr ((T.updateB_active hθ i r).mp hu))
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.pay_eq hI hF A _ _).trans (if_neg fun hu => hr ((T.updateB_active hθ i r).mp hu))

open Classical in
theorem utilB_eq (i : B) (t r : ℝ) :
    (T.lift I J hI hF A).utilB i t r = if r ∈ T.P i then A.utilB i t (T.f i r) else 0 := by
  obtain ⟨hx,hp'⟩ := T.interimB hI hF A hp hact i r
  by_cases h : r ∈ T.P i <;> simp [Mechanism.utilB, hx, hp', h]

theorem integrableB (hA : A.Admissible) (i : B) (r : ℝ) :
    Integrable (fun θ => (T.lift I J hI hF A).pay (updateBuyer θ i r) (.inl i)) (typeMeasure I) := by
  classical
  by_cases hr : r ∈ T.P i
  · have hint := hA.2.2.1 i (T.f i r)
    apply ((hp.integrable_comp hint.aestronglyMeasurable).mpr hint).congr
    filter_upwards [hact] with θ hθ
    rw [T.pay_eq, if_pos ((T.updateB_active hθ i r).mpr hr), T.map_updateB]
    rfl
  · apply (integrable_zero (Profile B S) ℝ (typeMeasure I)).congr
    filter_upwards [hact] with θ hθ
    rw [T.pay_eq, if_neg (fun hu => hr ((T.updateB_active hθ i r).mp hu))]
    rfl

open Classical in
theorem interimS (i : S) (r : ℝ) :
    (T.lift I J hI hF A).interimXS i r = (if r ∈ T.Q i then A.interimXS i (T.g i r) else 0) ∧
    (T.lift I J hI hF A).interimPayS i r = (if r ∈ T.Q i then A.interimPayS i (T.g i r) else 0) := by
  by_cases hr : r ∈ T.Q i
  · simp only [if_pos hr]
    constructor
    · unfold Mechanism.interimXS
      apply integral_map_ae hp ((bm_meas_xS A i).comp (bm_meas_updateS i _))
      filter_upwards [hact] with θ hθ
      rw [T.xS_eq, if_pos ((T.updateS_active hθ i r).mpr hr), T.map_updateS]
      rfl
    · unfold Mechanism.interimPayS
      apply integral_map_ae hp ((A.pay_meas _).comp (bm_meas_updateS i _))
      filter_upwards [hact] with θ hθ
      rw [T.pay_eq, if_pos ((T.updateS_active hθ i r).mpr hr), T.map_updateS]
      rfl
  · simp only [if_neg hr]
    constructor
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.xS_eq hI hF A _ i).trans (if_neg fun hu => hr ((T.updateS_active hθ i r).mp hu))
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.pay_eq hI hF A _ _).trans (if_neg fun hu => hr ((T.updateS_active hθ i r).mp hu))

open Classical in
theorem utilS_eq (i : S) (t r : ℝ) :
    (T.lift I J hI hF A).utilS i t r = if r ∈ T.Q i then A.utilS i t (T.g i r) else 0 := by
  obtain ⟨hx,hp'⟩ := T.interimS hI hF A hp hact i r
  by_cases h : r ∈ T.Q i <;> simp [Mechanism.utilS, hx, hp', h]

theorem integrableS (hA : A.Admissible) (i : S) (r : ℝ) :
    Integrable (fun θ => (T.lift I J hI hF A).pay (updateSeller θ i r) (.inr i)) (typeMeasure I) := by
  classical
  by_cases hr : r ∈ T.Q i
  · have hint := hA.2.2.2 i (T.g i r)
    apply ((hp.integrable_comp hint.aestronglyMeasurable).mpr hint).congr
    filter_upwards [hact] with θ hθ
    rw [T.pay_eq, if_pos ((T.updateS_active hθ i r).mpr hr), T.map_updateS]
    rfl
  · apply (integrable_zero (Profile B S) ℝ (typeMeasure I)).congr
    filter_upwards [hact] with θ hθ
    rw [T.pay_eq, if_neg (fun hu => hr ((T.updateS_active hθ i r).mp hu))]
    rfl

end BilatMatch.ReportTranslation
end

section
open MeasureTheory Set
namespace BilatMatch
private theorem auxRule (μ : Measure ℝ) (D : Set ℝ) (hd : IsAuxDomain μ D)
    (q p : ℝ → ℝ) (hm : MonotoneOn q D)
    (hic : ∀ t ∈ D, ∀ r ∈ D, t*q r-p r ≤ t*q t-p t)
    (hir : ∀ t ∈ D, 0 ≤ t*q t-p t) :
    Nonempty (ReportRule μ id (fun t r => t*q r-p r)) := by
  have hs : ∀ᵐ t ∂μ, t ∈ D := mem_ae_iff.mpr hd.2
  rcases hd.1 with ⟨hfin,hne⟩|⟨l,u,hlu,rfl⟩
  · exact finite_menu_extension μ D hfin hne hs _ (fun r => by fun_prop) hic hir
  · exact interval_menu_extension μ l u hlu hs q p hm hic hir

theorem bm_aux_extend {B S : Type*} [Fintype B] [Fintype S] (I : Market B S)
    (hI : I.IsValid) (D : B ⊕ S → Set ℝ) (hd : ∀ z, IsAuxDomain (I.law z) (D z))
    (A : Mechanism I) (ha : A.Admissible) (hc : A.IsBICOn D) (hr : A.IsIIROn D) :
    ∃ N : Mechanism I, N.Admissible ∧ N.IsBICOn (fun _ => Set.univ) ∧ N.IsIIROn (fun _ => Set.univ) ∧ N.GFT = A.GFT ∧ N.Rev = A.Rev := by
  classical
  have hb (i : B) : Nonempty (ReportRule (I.buyerLaw i) id (A.utilB i)) :=
    auxRule _ _ (hd (.inl i)) _ _ (bm_ic_monoB A D hc i) (hc.1 i) (hr.1 i)
  have hs (j : S) : Nonempty (ReportRule (I.sellerLaw j) id (A.utilS j)) := by
    have hh := auxRule _ _ (hd (.inr j)) (fun r => -A.interimXS j r) (A.interimPayS j)
      (fun _ hx _ hy h => neg_le_neg (bm_ic_antiS A D hc j hx hy h))
      (by simpa only [mul_neg,Mechanism.utilS] using hc.2 j)
      (by simpa only [mul_neg,Mechanism.utilS] using hr.2 j)
    change Nonempty (ReportRule (I.law (.inr j)) id (fun t r => -(t*A.interimXS j r)-A.interimPayS j r))
    simpa only [mul_neg] using hh
  let BR i := (hb i).some
  let SR j := (hs j).some
  let T : ReportTranslation B S :=
    ⟨fun i => (BR i).map,fun j => (SR j).map, fun i => (BR i).map_meas,fun j => (SR j).map_meas,
     fun i => (BR i).active,fun j => (SR j).active,fun i => (BR i).active_meas,fun j => (SR j).active_meas⟩
  have hm : bmMapProfile T.f T.g =ᵐ[typeMeasure I] id := by
    have h := bm_joint_ae I hI (fun i t => T.f i t = t) (fun j t => T.g j t = t)
      (fun i => (BR i).ae_map) (fun j => (SR j).ae_map)
    exact h.mono fun θ ⟨b,s⟩ => Prod.ext (funext b) (funext s)
  have hp : MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure I) :=
    ⟨T.profile_meas, (Measure.map_congr hm).trans Measure.map_id⟩
  have ht := T.active_ae hI (fun i => (BR i).ae_active) (fun j => (SR j).ae_active)
  let N := T.lift I I hI rfl A
  have outcomes : ∀ᵐ θ ∂typeMeasure I, (∀ e, N.x e θ = A.x e θ) ∧ ∀ z, N.pay θ z = A.pay θ z := by
    filter_upwards [ht,hm] with θ hθ hφ
    constructor
    · intro e; exact (T.x_eq hI rfl A θ e).trans ((if_pos hθ).trans (congrArg (A.x e) hφ))
    · intro z; exact (T.pay_eq hI rfl A θ z).trans ((if_pos hθ).trans (congrArg (fun x => A.pay x z) hφ))
  refine ⟨N,⟨?_,?_,T.integrableB hI rfl A hp ht ha,T.integrableS hI rfl A hp ht ha⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · refine lt_of_eq_of_lt (lintegral_congr_ae ?_) ha.1
    filter_upwards [outcomes] with θ h
    simp only [h.2]
  · refine lt_of_eq_of_lt (lintegral_congr_ae ?_) ha.2.1
    filter_upwards [outcomes] with θ h
    simp only [h.1]
  · intro i t _ r _
    simpa only [N,T.utilB_eq hI rfl A hp ht] using (BR i).ic t r
  · intro j t _ r _
    simpa only [N,T.utilS_eq hI rfl A hp ht] using (SR j).ic t r
  · intro i t _
    simpa only [N,T.utilB_eq hI rfl A hp ht] using (BR i).ir t
  · intro j t _
    simpa only [N,T.utilS_eq hI rfl A hp ht] using (SR j).ir t
  · apply integral_congr_ae
    filter_upwards [outcomes] with θ h
    simp only [Mechanism.gftIntegrand,h.1]
  · apply integral_congr_ae
    filter_upwards [outcomes] with θ h
    simp only [h.2]

theorem bm_aux_value {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (D : B ⊕ S → Set ℝ) (hd : ∀ z, IsAuxDomain (I.law z) (D z)) (α : ℝ) :
    ValphaOn I D α = Valpha I α := by
  apply le_antisymm
  · apply iSup_le; intro A; apply iSup_le; rintro ⟨ha,hc,hr⟩
    obtain ⟨N,ha',hc',hr',hg,hv⟩ := bm_aux_extend I hI D hd A ha hc hr
    apply le_iSup₂_of_le N ⟨ha',hc',hr'⟩
    rw [hg,hv]
  · apply iSup_le; intro A; apply iSup_le; rintro ⟨ha,⟨hb,hs⟩,⟨hi,hj⟩⟩
    exact le_iSup₂_of_le A ⟨ha,⟨fun i t _ r _ => hb i t trivial r trivial,
      fun j t _ r _ => hs j t trivial r trivial⟩,
      ⟨fun i t _ => hi i t trivial,fun j t _ => hj j t trivial⟩⟩ le_rfl

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

theorem bm38_regularized_bound (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (𝔖 𝔅 : Set (Measure ℝ))
    (h𝔖 : IsSellerClass α 𝔖) (h𝔅 : IsBuyerClass 𝔅)
    (hbil : ∀ GB ∈ 𝔅, ∀ GS ∈ 𝔖,
      ((β * (FB (bilateral GB GS)).toReal : ℝ) : EReal) ≤ Valpha (bilateral GB GS) α)
    {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (hB : ∀ i, I.buyerLaw i ∈ 𝔅) (hS : ∀ j, I.sellerLaw j ∈ 𝔖) :
    let K := regularizedMarket α I
    K.IsValid ∧ Valpha I α = Valpha K α ∧ FB I ≤ FB K ∧
      ∃ D : B ⊕ S → Set ℝ, (∀ u, IsNaturalDomain (K.law u) (D u)) ∧
        ((β * (FB K).toReal : ℝ) : EReal) ≤ ValphaOn K D α := by
  classical
  let K := regularizedMarket α I
  have hb i := (h𝔅 _ (hB i)).1
  have hs j := (h𝔖 _ (hS j)).2.1
  obtain ⟨hr,hval,hfb⟩ := proposition_3_7 α hα I hI hb hs
  choose DS τ hnat hweak using fun j => bm38_seller_domain (hs j) (fun h => (hr j h).1)
  have hK : K.IsValid := by
    refine ⟨hI.family_matching,hI.family_nonempty,hI.family_downward,hI.buyerLaw_prob,?_⟩
    intro j
    rcases hnat j with ⟨hf,_⟩ | ⟨_,_,_,hl,_⟩
    · exact hf.1
    · exact hl.2.2.1
  let DB := fun i => atoms (I.buyerLaw i)
  let D := Sum.elim DB DS
  have hd (u : B ⊕ S) : IsNaturalDomain (K.law u) (D u) := by
    cases u with
    | inl i => exact Or.inl ⟨hb i,rfl⟩
    | inr j => exact hnat j
  refine ⟨hK,hval,hfb,D,hd,?_⟩
  have rules (i : B) (j : S) :
      ∃ z : Set ℝ → ℝ → ℝ → ℝ, IsCapCompatible (DB i) (DS j) z ∧
        ∀ κ : Set ℝ, IsCap (DS j) κ → ∀ x ∈ DB i,
          β * ∫ c in κ, max (x - c) 0 ∂(K.sellerLaw j) ≤
          typewise α (DB i) (DS j) (K.sellerLaw j) (z κ) x := by
    let A := (bm_finite_atoms (hb i)).1.toFinset
    let v : Fin A.card → ℝ := A.orderEmbOfFin rfl
    have hv : StrictMono v := (A.orderEmbOfFin rfl).strictMono
    have he : Set.range v = DB i := by simp [v,A,DB]
    have hbil' (w : Fin A.card → ℝ) (hw : ∀ ℓ, 0 < w ℓ) (hsum : ∑ ℓ, w ℓ = 1)
        (κ : Set ℝ) (hc : IsCap (DS j) κ) (hp : 0 < K.sellerLaw j κ) :
        ((β * (FB (bilateral (finiteLaw v w) (ProbabilityTheory.cond (K.sellerLaw j) κ))).toReal : ℝ) : EReal) ≤
          Valpha (bilateral (finiteLaw v w) (ProbabilityTheory.cond (K.sellerLaw j) κ)) α := by
      obtain ⟨hwf,hwa⟩ := bm38_weights v w hw hsum
      exact hbil _ ((h𝔅 _ (hB i)).2 _ hwf (hwa.trans he)) _
        (bm38_cap_mem h𝔖 (hS j) (mem_ae_iff.mpr (bm38_natural_aux (hnat j)).2) hc hp)
    obtain ⟨z,hz,hv'⟩ := theorem_3_5 α β hα hβ _ _ _ (hweak j) v hv hbil'
    rw [he] at hz hv'
    refine ⟨z,hz,?_⟩
    intro κ hc x hx
    rw [← he] at hx
    obtain ⟨ℓ,rfl⟩ := hx
    exact hv' κ hc ℓ
  choose z hcompat hbound using rules
  exact theorem_3_2 α β hα hβ K hK D (fun u => bm38_natural_aux (hd u))
    (fun e _ => z e.1 e.2) (fun e _ _ _ => hcompat e.1 e.2)
    (fun e _ _ _ => hbound e.1 e.2)
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm38_bound (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (𝔖 𝔅 : Set (Measure ℝ))
    (h𝔖 : IsSellerClass α 𝔖) (h𝔅 : IsBuyerClass 𝔅)
    (hbil : ∀ GB ∈ 𝔅, ∀ GS ∈ 𝔖,
      ((β * (FB (bilateral GB GS)).toReal : ℝ) : EReal) ≤ Valpha (bilateral GB GS) α)
    (I : Market B S) (hI : I.IsValid) (hB : ∀ i, I.buyerLaw i ∈ 𝔅) (hS : ∀ j, I.sellerLaw j ∈ 𝔖)
    (h_ext : let K := regularizedMarket α I
      ∀ D : B ⊕ S → Set ℝ, K.IsValid → (∀ u, IsNaturalDomain (K.law u) (D u)) → ValphaOn K D α ≤ Valpha K α) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ Valpha I α := by
  let K := regularizedMarket α I
  obtain ⟨hK,heq,hfb,D,hd,hbound⟩ := bm38_regularized_bound α β hα hβ 𝔖 𝔅 h𝔖 h𝔅 hbil I hI hB hS
  have hfin := bm38_fb_finite K hK (fun u => bm38_natural_aux (hd u))
  rw [heq]
  exact le_trans (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne hfb) hβ)) (hbound.trans (h_ext D hK hd))
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
theorem bm38_natural_bound (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (𝔖 𝔅 : Set (Measure ℝ))
    (h𝔖 : IsSellerClass α 𝔖) (h𝔅 : IsBuyerClass 𝔅)
    (hbil : ∀ GB ∈ 𝔅, ∀ GS ∈ 𝔖,
      ((β * (FB (bilateral GB GS)).toReal : ℝ) : EReal) ≤ Valpha (bilateral GB GS) α)
    (I : Market B S) (hI : I.IsValid) (hB : ∀ i, I.buyerLaw i ∈ 𝔅) (hS : ∀ j, I.sellerLaw j ∈ 𝔖)
    (D : B ⊕ S → Set ℝ) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ ValphaOn I D α := by
  apply le_trans _ (bm38_whole_le_on I D α)
  apply bm38_bound α β hα hβ 𝔖 𝔅 h𝔖 h𝔅 hbil I hI hB hS
  intro K D hK hd
  exact (bm_aux_value K hK D (fun u => bm38_natural_aux (hd u)) α).le
end BilatMatch
end

section
open MeasureTheory BilatMatch

theorem solution (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (𝔖 𝔅 : Set (Measure ℝ))
    (h𝔖 : IsSellerClass α 𝔖) (h𝔅 : IsBuyerClass 𝔅)
    (hbil : ∀ GB ∈ 𝔅, ∀ GS ∈ 𝔖,
      ((β * (FB (bilateral GB GS)).toReal : ℝ) : EReal) ≤ Valpha (bilateral GB GS) α)
    {B S : Type*} [Fintype B] [Fintype S] (J : Market B S) (hJ : J.IsValid)
    (hJB : ∀ i, J.buyerLaw i ∈ 𝔅) (hJS : ∀ j, J.sellerLaw j ∈ 𝔖) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, IsNaturalDomain (Sum.elim J.buyerLaw J.sellerLaw u) (D u)) :
    ((β * (FB J).toReal : ℝ) : EReal) ≤ ValphaOn J D α ∧
    ∃ A : Mechanism J, A.Admissible ∧ A.IsBICOn D ∧ A.IsIIROn D ∧
      ((A.GFT + α * A.Rev : ℝ) : EReal) = ValphaOn J D α ∧
      A.PosSurplusOn (domainProfiles D) ∧ A.IsNormalizedEnvelope D ∧
      ∃ K : ℝ, ∀ θ ∈ domainProfiles D, ∀ u, |A.pay θ u| ≤ K  := by
  refine ⟨bm38_natural_bound α β hα hβ 𝔖 𝔅 h𝔖 h𝔅 hbil J hJ hJB hJS D, ?_⟩
  exact bm38_mixed_optimum J hJ hα D hD (fun i => (h𝔅 _ (hJB i)).1) (fun j => (h𝔖 _ (hJS j)).2.1)
end
