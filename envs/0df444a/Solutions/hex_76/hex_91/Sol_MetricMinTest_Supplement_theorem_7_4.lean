-- Prove2me | solution 1 for MetricMinTest.Supplement.theorem_7_4
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T23:43:38.754094+00:00
-- url     : https://prove2.me/submissions/6eee9c4f-8590-4a7e-930f-4c508409f71c

import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_d2.hex_c6.Def_MetricMinTest_IsRCover
import Definitions.hex_33.hex_5d.Def_MetricMinTest_Supplement_IsBallCover
import Definitions.hex_e4.hex_fa.Def_MetricMinTest_Supplement_ballCoverCost
import Definitions.hex_f2.hex_9d.Def_MetricMinTest_Supplement_mixedWorkload
import Definitions.hex_94.hex_cf.Def_MetricMinTest_certWorkload
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem compact_cover_minimum_rows {ι κ : Type} [Fintype ι] (a : κ → ι → ℝ)
    (w0 : ι → ℝ) (h0 : ∀ j, 0≤w0 j) (hf : ∀ i, 1≤∑ j,w0 j*a i j) :
    ∃ w : ι → ℝ, (∀ j, 0≤w j) ∧ (∀ i, 1≤∑ j,w j*a i j) ∧
      ∑ j,w j = sInf {y : ℝ | ∃ u : ι → ℝ, (∀ j, 0≤u j) ∧ (∑ j,u j)=y ∧
        ∀ i, 1≤∑ j,u j*a i j} := by
  classical
  let X := ι → ℝ
  let cost (w : X) := ∑ j,w j
  let feasible (w : X) : Prop := (∀ j, 0≤w j) ∧ ∀ i, 1≤∑ j,w j*a i j
  let F : Set X := {w | feasible w}
  let K : Set X := Icc (fun _ => 0) (fun _ => cost w0) ∩ F
  have B (w : X) (hw : ∀ j, 0≤w j) (j : ι) : w j ≤ cost w :=
    Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
  have K0 : w0 ∈ K := ⟨⟨h0,B w0 h0⟩,h0,hf⟩
  have closedF : IsClosed F := by
    have E : F = (⋂ j : ι, {w : X | 0 ≤ w j}) ∩ (⋂ i : κ, {w : X | 1 ≤ ∑ j,w j*a i j}) := by
      ext w
      simp [F,feasible]
    rw [E]
    refine (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_iInter fun i => isClosed_le continuous_const ?_)
    exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  have compactK : IsCompact K := isCompact_Icc.inter_right closedF
  have C : Continuous cost := continuous_finset_sum _ fun j _ => continuous_apply j
  obtain ⟨v,hv,hmin⟩ := compactK.exists_isMinOn ⟨w0,K0⟩ C.continuousOn
  have v0 : ∀ j, 0≤v j := hv.2.1
  have vf : ∀ i, 1≤∑ j,v j*a i j := hv.2.2
  have LB (w : X) (hw : feasible w) : cost v ≤ cost w := by
    by_cases H : cost w ≤ cost w0
    · exact hmin ⟨⟨hw.1,fun j => (B w hw.1 j).trans H⟩,hw⟩
    · exact (hmin K0).trans (le_of_not_ge H)
  let A : Set ℝ := {y | ∃ u : X, (∀ j, 0≤u j) ∧ cost u=y ∧ ∀ i, 1≤∑ j,u j*a i j}
  have vA : cost v ∈ A := ⟨v,v0,rfl,vf⟩
  have bdd : BddBelow A := ⟨cost v, by
    rintro y ⟨u,hu,rfl,hfu⟩
    exact LB u ⟨hu,hfu⟩⟩
  refine ⟨v,v0,vf,?_⟩
  change cost v = sInf A
  exact le_antisymm (le_csInf ⟨_,vA⟩ (by rintro _ ⟨u,hu,rfl,hfu⟩; exact LB u ⟨hu,hfu⟩)) (csInf_le bdd vA)


end MetricMinTest.Supplement

open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def gap {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (j i : ι) :=
  (max (γ - d j i) 0)^2

theorem info_attains {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ)
    (hγ : 0 < γ) (hd : IsPseudometric d) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = infoWorkload d γ ∧
      ∀ i, 1 ≤ ∑ j, w j * gap d γ j i := by
  classical
  have H (i : ι) : 1 ≤ ∑ j, (γ^2)⁻¹ * gap d γ j i := by
    have X : (γ^2)⁻¹ * gap d γ i i = 1 := by
      simp [gap,hd.1,hγ.le,hγ.ne']
    rw [← X]
    exact Finset.single_le_sum (f := fun j => (γ^2)⁻¹ * gap d γ j i)
      (fun j _ => by unfold gap; positivity) (Finset.mem_univ _)
  have E (w : ι → ℝ) (i : ι) :
      ∑ j,w j * gap d γ j i = ∑ j, w j*(max (γ-d i j) 0)^2 := by
    simp only [gap]
    exact Finset.sum_congr rfl fun j _ => by rw [hd.2.1 j i]
  obtain ⟨w, hw, hf, he⟩ := compact_cover_minimum_rows (fun i j => gap d γ j i)
    (fun _ => (γ^2)⁻¹) (fun _ => by positivity) H
  refine ⟨w,hw,?_,hf⟩
  rw [he]
  unfold infoWorkload
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,E]

theorem gap_le_gamma_sq {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ : ℝ} (hγ : 0 ≤ γ) (i j : ι) : gap d γ i j ≤ γ^2 := by
  have hn := hd.2.2 i j i
  rw [hd.1 i,hd.2.1 j i] at hn
  unfold gap
  have H : max (γ - d i j) 0 ≤ γ := max_le (by linarith) hγ
  exact pow_le_pow_left₀ (le_max_right _ _) H _

theorem cert_cost_bddBelow {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ) :
    BddBelow {C : ℝ | ∃ y : ι × ι → ℝ, (∀ p, 0 ≤ y p) ∧
    (∑ p ∈ Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ),
      y p * ((γ - d p.1 p.2) ^ 2)⁻¹) = C ∧
    ∀ i, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι =>
      d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p} := by
  classical
  refine ⟨0, ?_⟩
  rintro C ⟨y,hy,rfl,_⟩
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hy p) (by positivity)

theorem cert_le_candidate {ι : Type} [Fintype ι] {d : ι → ι → ℝ} {γ : ℝ}
    (y : ι × ι → ℝ) (hy : ∀ p, 0 ≤ y p)
    (hc : ∀ i, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι =>
      d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p) :
    certWorkload d γ ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ),
      y p * ((γ - d p.1 p.2) ^ 2)⁻¹ := by
  classical
  exact csInf_le (cert_cost_bddBelow d γ) ⟨y,hy,rfl,hc⟩

end MetricMinTest.Supplement

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def coverCoeff {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (i : ι) (q : ι × ι) : ℝ :=
  if d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2 then (γ - d q.1 q.2)^2 else 0
noncomputable def coverMass {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (z : ι × ι → ℝ) (q : ι × ι) : ℝ :=
  if d q.1 q.2 < γ then z q * (γ - d q.1 q.2)^2 else 0
noncomputable def coverPrice {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (y : ι × ι → ℝ) (q : ι × ι) : ℝ :=
  if d q.1 q.2 < γ then y q * ((γ - d q.1 q.2)^2)⁻¹ else 0

theorem coverMass_rows {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ)
    (z : ι × ι → ℝ) (i : ι) :
    (∑ q, z q * coverCoeff d γ i q) =
      ∑ q ∈ Finset.univ.filter (fun q : ι × ι => d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2),
        coverMass d γ z q := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2
  · simp [coverCoeff,coverMass,h,h.1]
  · simp [coverCoeff,h]

theorem coverPrice_rows {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ)
    (y : ι × ι → ℝ) (i : ι) :
    (∑ q, coverPrice d γ y q * coverCoeff d γ i q) =
      ∑ q ∈ Finset.univ.filter (fun q : ι × ι => d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2),
        y q := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2
  · simp [coverCoeff,coverPrice,h,h.1,mul_assoc,(sub_pos.mpr h.1).ne']
  · simp [coverCoeff,h]

theorem cover_attains {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ y : ι × ι → ℝ, IsBallCover d γ y ∧
      ballCoverCost d γ y = certWorkload d γ := by
  classical
  let z₀ (_ : ι × ι) := (γ^2)⁻¹
  have hf (i : ι) : 1 ≤ ∑ q, z₀ q * coverCoeff d γ i q := by
    have H : z₀ (i,i) * coverCoeff d γ i (i,i) = 1 := by
      simp [coverCoeff,z₀,hd.1,hγ,hγ.ne']
    rw [← H]
    exact Finset.single_le_sum (f := fun q => z₀ q * coverCoeff d γ i q)
      (fun q _ => by unfold coverCoeff z₀; split <;> positivity) (Finset.mem_univ _)
  obtain ⟨z,hz,hf,hm⟩ := compact_cover_minimum_rows (coverCoeff d γ) z₀
    (by intro; dsimp [z₀]; positivity) hf
  let y := coverMass d γ z
  have hy : IsBallCover d γ y := by
    refine ⟨?_,?_⟩
    · intro q
      unfold y coverMass
      split
      · exact mul_nonneg (hz q) (sq_nonneg _)
      · exact le_rfl
    · intro i
      rw [← coverMass_rows d γ z i]
      exact hf i
  have zcost (u : ι × ι → ℝ) (hu : ∀ q, 0 ≤ u q) :
      ballCoverCost d γ (coverMass d γ u) ≤ ∑ q,u q := by
    unfold ballCoverCost
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum ?_
    intro q _
    by_cases h : d q.1 q.2 < γ
    · simp [coverMass,h,mul_assoc,(sub_pos.mpr h).ne']
    · simpa [h] using hu q
  let A : Set ℝ := {v | ∃ u : ι × ι → ℝ, (∀ q, 0 ≤ u q) ∧ (∑ q,u q)=v ∧
        ∀ i, 1 ≤ ∑ q,u q * coverCoeff d γ i q}
  have zA : (∑ q,z q) ∈ A := ⟨z,hz,rfl,hf⟩
  have hB : BddBelow A := by
    refine ⟨0,?_⟩
    intro x hx
    obtain ⟨u,hu,rfl,_⟩ := hx
    exact Finset.sum_nonneg fun q _ => hu q
  have FLB : ∑ q,z q ≤ certWorkload d γ := by
    unfold certWorkload
    apply le_csInf
    · exact ⟨ballCoverCost d γ y, y,hy.1,rfl,hy.2⟩
    · rintro C ⟨u,hu,rfl,hcov⟩
      change ∑ q,z q ≤ ballCoverCost d γ u
      rw [show ballCoverCost d γ u = ∑ q, coverPrice d γ u q by
        unfold ballCoverCost coverPrice; exact Finset.sum_filter _ _]
      rw [hm]
      exact csInf_le hB ⟨coverPrice d γ u, (fun q => by
        unfold coverPrice
        split
        · exact mul_nonneg (hu q) (by positivity)
        · exact le_rfl),rfl,fun i => (coverPrice_rows d γ u i).symm ▸ hcov i⟩
  exact ⟨y,hy,le_antisymm ((zcost z hz).trans FLB) (cert_le_candidate y hy.1 hy.2)⟩

end MetricMinTest.Supplement

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
open Classical in
/-- The diagonal allocation is feasible, and any feasible allocation must
afford at least one centre. These are the workload inequalities used by the
cost calculation. -/
theorem regionWorkload_cost_conditions {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (γ r : ℝ) (Z : Finset ι) (hZ : Z.Nonempty) (hη : r < γ)
    (hdiag : ∀ i, d i i = 0) (hnonneg : ∀ i j, 0 ≤ d i j) :
    0 < regionWorkload d γ Z r ∧ 1 ≤ regionWorkload d γ Z r * (γ-r)^2 ∧
      1 ≤ regionRatio d γ Z r := by
  let η := γ-r
  have he : 0 < η := sub_pos.mpr hη
  have hs : 0 < η^2 := by positivity
  let R : Set ℝ := {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
    ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (η-d z j) 0)^2}
  let H := sInf R
  let v (j : ι) := if j ∈ Z then (η^2)⁻¹ else 0
  have hv (j) : 0 ≤ v j := by unfold v; split <;> positivity
  have hvs : ∑ j, v j = (Z.card : ℝ)*(η^2)⁻¹ := by
    unfold v
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  have hfeas : (Z.card : ℝ)*(η^2)⁻¹ ∈ R := by
    refine ⟨v,hv,hvs,fun z hz => ?_⟩
    have hterm : v z * (max (η-d z z) 0)^2 = 1 := by
      rw [hdiag, sub_zero, max_eq_left he.le]
      dsimp [v]
      rw [if_pos hz]
      exact inv_mul_cancel₀ hs.ne'
    rw [← hterm]
    exact Finset.single_le_sum (f := fun j => v j * (max (η-d z j) 0)^2)
      (fun j _ => mul_nonneg (hv j) (sq_nonneg _)) (Finset.mem_univ z)
  have hlo : ∀ W ∈ R, (η^2)⁻¹ ≤ W := by
    rintro W ⟨w,hw,hwW,hf⟩
    obtain ⟨z,hz⟩ := hZ
    have hsum : (∑ j, w j * (max (η-d z j) 0)^2) ≤ W*η^2 := by
      rw [← hwW, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hw j)
      have hh : max (η-d z j) 0 ≤ η := max_le (by linarith [hnonneg z j]) he.le
      exact pow_le_pow_left₀ (le_max_right _ _) hh 2
    simpa only [one_div] using (div_le_iff₀ hs).mpr ((hf z hz).trans hsum)
  have Hmin : (η^2)⁻¹ ≤ H := le_csInf ⟨_,hfeas⟩ hlo
  have Hmax : H ≤ (Z.card : ℝ)*(η^2)⁻¹ := csInf_le ⟨_,hlo⟩ hfeas
  have Hpos : 0 < H := (inv_pos.mpr hs).trans_le Hmin
  change 0 < H ∧ 1 ≤ H*η^2 ∧ 1 ≤ (Z.card : ℝ)*(η^2)⁻¹/H
  refine ⟨Hpos,(div_le_iff₀ hs).mp (by simpa only [one_div] using Hmin), (le_div_iff₀ Hpos).mpr ?_⟩
  simpa only [one_mul] using Hmax


/-- The infimum of regional screening allocations is always attained at a
nonnegative feasible vector when the gap is positive. -/
theorem regionWorkload_attained {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ r : ℝ)
    (Z : Finset ι) (hdiag : ∀ i, d i i = 0) (hη : r < γ) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j,w j) = regionWorkload d γ Z r ∧
      ∀ z ∈ Z, 1 ≤ ∑ j,w j*(max (γ-r-d z j) 0)^2 := by
  classical
  let η := γ-r
  have he : 0 < η := sub_pos.mpr hη
  let A (z : Z) (j : ι) := (max (η-d z.1 j) 0)^2
  let w₀ (_ : ι) := (η^2)⁻¹
  have hw (j) : 0 ≤ w₀ j := by unfold w₀; positivity
  have hfeas (z : Z) : 1 ≤ ∑ j, w₀ j * A z j := by
    have hz : w₀ z.1 * A z z.1 = 1 := by
      unfold w₀ A
      rw [hdiag, sub_zero, max_eq_left he.le, inv_mul_cancel₀ (pow_ne_zero _ he.ne')]
    rw [← hz]
    exact Finset.single_le_sum (f := fun j => w₀ j * A z j)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (Finset.mem_univ _)
  obtain ⟨w,hw,hf,hm⟩ := compact_cover_minimum_rows A w₀ hw hfeas
  refine ⟨w,hw,?_,fun z hz => hf ⟨z,hz⟩⟩
  rw [hm]
  unfold regionWorkload
  congr 1
  ext W
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v,h0,hs,h⟩
    exact ⟨v,h0,hs,fun z hz => h ⟨z,hz⟩⟩
  · rintro ⟨v,h0,hs,h⟩
    exact ⟨v,h0,hs,fun z => h z.1 z.2⟩

theorem pseudo_nonnegative {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d) (i j : ι) :
    0 ≤ d i j := by
  have H := hd.2.2 i j i
  rw [hd.1 i,hd.2.1 j i] at H
  linarith

theorem regionWorkload_radius_mono {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (Z : Finset ι) {r s : ℝ} (hrs : r ≤ s) (hs : s < γ) :
    regionWorkload d γ Z r ≤ regionWorkload d γ Z s := by
  classical
  obtain ⟨w,hw,hws,hf⟩ := regionWorkload_attained d γ s Z hd.1 hs
  unfold regionWorkload
  refine csInf_le ⟨0,?_⟩ ⟨w,hw,hws,?_⟩
  · rintro B ⟨v,hv,rfl,_⟩; exact Finset.sum_nonneg fun j _ => hv j
  · intro z hz
    refine (hf z hz).trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j))
    refine pow_le_pow_left₀ (le_max_right _ _) ?_ _
    exact max_le_max (by linarith) le_rfl

theorem log_cost_mono {h₁ h₂ M₁ M₂ : ℝ} (h₁p : 0 < h₁) (h12 : h₁ ≤ h₂)
    (M12 : M₁ ≤ M₂) (h1M : h₁ ≤ M₁) (h2M : h₂ ≤ M₂) :
    h₁ * (1 + Real.log (M₁/h₁)) ≤ h₂ * (1 + Real.log (M₂/h₂)) := by
  have h₂p := h₁p.trans_le h12
  have M₁p := h₁p.trans_le h1M
  have M₂p := h₂p.trans_le h2M
  have P : 0 ≤ Real.log (M₂/h₂) := Real.log_nonneg ((one_le_div h₂p).2 h2M)
  calc
    _ ≤ h₁ * (1 + Real.log (M₂/h₁)) := by
      apply mul_le_mul_of_nonneg_left _ h₁p.le
      have H := Real.log_le_log (div_pos M₁p h₁p) ((div_le_div_iff_of_pos_right h₁p).2 M12)
      linarith
    _ ≤ _ := by
      have L := Real.log_le_sub_one_of_pos (div_pos h₂p h₁p)
      have I := mul_le_mul_of_nonneg_left L h₁p.le
      rw [mul_sub, mul_one, show h₁*(h₂/h₁)=h₂ by field_simp [h₁p.ne']] at I
      rw [Real.log_div h₂p.ne' h₁p.ne'] at I
      rw [Real.log_div M₂p.ne' h₂p.ne'] at P
      rw [Real.log_div M₂p.ne' h₁p.ne',Real.log_div M₂p.ne' h₂p.ne']
      have A := mul_nonneg (sub_nonneg.mpr h12) P
      nlinarith only [I,A]

theorem regionCost_ge_workload {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (Z : Finset ι) (hZ : Z.Nonempty) {r : ℝ} (hr : r < γ) :
    0 < regionWorkload d γ Z r ∧ regionWorkload d γ Z r ≤ regionCost d γ Z r := by
  obtain ⟨hpos, _, hρ⟩ := regionWorkload_cost_conditions d γ r Z hZ hr hd.1 (pseudo_nonnegative hd)
  refine ⟨hpos,?_⟩
  unfold regionCost
  have H := mul_nonneg hpos.le (Real.log_nonneg hρ)
  nlinarith only [H]

theorem regionCost_radius_mono {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (Z : Finset ι) (hZ : Z.Nonempty)
    {r s : ℝ} (hrs : r ≤ s) (hs : s < γ) :
    regionCost d γ Z r ≤ regionCost d γ Z s := by
  have hr := hrs.trans_lt hs
  have hp := regionWorkload_cost_conditions d γ r Z hZ hr hd.1 (pseudo_nonnegative hd)
  have hq := regionWorkload_cost_conditions d γ s Z hZ hs hd.1 (pseudo_nonnegative hd)
  unfold regionCost regionRatio
  refine log_cost_mono hp.1 (regionWorkload_radius_mono d hd γ Z hrs hs) ?_ ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hpow : (γ-s)^2 ≤ (γ-r)^2 :=
      pow_le_pow_left₀ (sub_pos.mpr hs).le (sub_le_sub_left hrs γ) _
    exact (inv_le_inv₀ (pow_pos (sub_pos.mpr hr) _) (pow_pos (sub_pos.mpr hs) _)).2 hpow
  · simpa only [one_mul] using (le_div_iff₀ hp.1).1 hp.2.2
  · simpa only [one_mul] using (le_div_iff₀ hq.1).1 hq.2.2

theorem singleton_region_workload {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (i : ι) {r : ℝ} (hr : r < γ) :
    regionWorkload d γ {i} r = ((γ-r)^2)⁻¹ := by
  obtain ⟨hpos, hlo, hhi⟩ := regionWorkload_cost_conditions d γ r {i} (by simp) hr hd.1
    (pseudo_nonnegative hd)
  have H : 0 < (γ-r)^2 := pow_pos (sub_pos.mpr hr) _
  apply le_antisymm
  · have K : 1 ≤ ((γ-r)^2)⁻¹ / regionWorkload d γ {i} r := by simpa [regionRatio] using hhi
    simpa only [one_mul] using (le_div_iff₀ hpos).1 K
  · simpa only [one_div] using (div_le_iff₀ H).2 hlo

theorem singleton_region_cost {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (i : ι) {r : ℝ} (hr : r < γ) :
    regionCost d γ {i} r = ((γ-r)^2)⁻¹ := by
  simp [regionCost,regionRatio,singleton_region_workload d hd γ i hr, (sub_pos.mpr hr).ne']

end MetricMinTest.Supplement

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
abbrev RegionIndex (ι : Type) := Finset ι × (ι × ι)
def regionalEligible {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (q : RegionIndex ι) : Prop :=
  q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
def regionalCovers {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (i : ι) (q : RegionIndex ι) : Prop :=
  q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ z ∈ q.1, d i z ≤ d q.2.1 q.2.2

theorem regionalCost_bddBelow {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ) :
    BddBelow {C : ℝ | ∃ y, IsRegionalCover d γ y ∧ regionalCoverCost d γ y = C} := by
  classical
  refine ⟨0,?_⟩
  rintro C ⟨y,hy,rfl⟩
  apply Finset.sum_nonneg
  intro q hq
  have H := (Finset.mem_filter.1 hq).2
  obtain ⟨hpos,hcost⟩ := regionCost_ge_workload d hd γ q.1 H.1 H.2
  exact mul_nonneg (hy.1 q) (hpos.le.trans hcost)

theorem mixed_le_cost {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (y : RegionIndex ι → ℝ) (hy : IsRegionalCover d γ y) :
    mixedWorkload d γ ≤ regionalCoverCost d γ y :=
  csInf_le (regionalCost_bddBelow d hd γ) ⟨y,hy,rfl⟩

theorem use_one_region {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ : ℝ) (Z : Finset ι) (i j : ι)
    (hr : d i j < γ) (h : IsRCover d Z (d i j)) :
    ∃ y, IsRegionalCover d γ y ∧ regionalCoverCost d γ y = regionCost d γ Z (d i j) := by
  classical
  let q : RegionIndex ι := (Z,i,j)
  let y (p : RegionIndex ι) : ℝ := if p=q then 1 else 0
  refine ⟨y,⟨fun p => by simp [y]; split <;> norm_num,?_⟩,?_⟩
  · intro k
    rw [Finset.sum_eq_single q]
    · simp [y]
    · intro p _ hp
      simp [y,hp]
    · intro hn
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hn
      exact (hn ⟨h.1,hr,h.2 k⟩).elim
  · unfold regionalCoverCost
    rw [Finset.sum_eq_single q]
    · simp [y,q]
    · intro p _ hp; simp [y,hp]
    · intro hn
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hn
      exact (hn ⟨h.1,hr⟩).elim

theorem ball_cover_regional {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ)
    (y : ι × ι → ℝ) (hy : IsBallCover d γ y) :
    ∃ Y, IsRegionalCover d γ Y ∧ regionalCoverCost d γ Y = ballCoverCost d γ y := by
  classical
  let Y (q : RegionIndex ι) := if q.1 = {q.2.1} then y q.2 else 0
  refine ⟨Y,⟨?_,?_⟩,?_⟩
  · intro q; unfold Y; split <;> first | exact hy.1 _ | exact le_rfl
  · intro i
    rw [Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
    have E (p : ι × ι) :
        (∑ Z : Finset ι, if Z.Nonempty ∧ d p.1 p.2 < γ ∧ ∃ z ∈ Z, d i z ≤ d p.1 p.2
          then Y (Z,p) else 0) = if d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2 then y p else 0 := by
      rw [Finset.sum_eq_single ({p.1} : Finset ι)]
      · simp [Y]
      · intro Z _ h; simp [Y,h]
      · simp
    rw [show (∑ p : ι × ι, ∑ Z : Finset ι, if Z.Nonempty ∧ d p.1 p.2 < γ ∧ ∃ z ∈ Z, d i z ≤ d p.1 p.2
          then Y (Z,p) else 0) = ∑ p, if d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2 then y p else 0
      by exact Finset.sum_congr rfl fun p _ => E p,← Finset.sum_filter]
    exact hy.2 i
  · unfold regionalCoverCost ballCoverCost
    rw [Finset.sum_filter,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_eq_single ({p.1} : Finset ι)]
    · by_cases hp : d p.1 p.2 < γ
      · simp [Y,hp,singleton_region_cost d hd γ p.1 hp]
      · simp [Y,hp]
    · intro Z _ h; simp [Y,h]
    · simp

theorem mixed_le_ball_cost {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    mixedWorkload d γ ≤ certWorkload d γ := by
  obtain ⟨y,hy,hC⟩ := cover_attains d hd hγ
  obtain ⟨Y,hY,he⟩ := ball_cover_regional d hd γ y hy
  exact ((mixed_le_cost d hd γ Y hY).trans_eq he).trans_eq hC

end MetricMinTest.Supplement

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
def HasTransitiveIsometries {ι : Type} (d : ι → ι → ℝ) : Prop :=
  ∀ i i' : ι, ∃ σ : ι ≃ ι, (∀ x y, d (σ x) (σ y) = d x y) ∧ σ i = i'

theorem isometry_row {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (ht : HasTransitiveIsometries d) (f : ℝ → ℝ) (i i' : ι) :
    (∑ j,f (d i j)) = ∑ j,f (d i' j) := by
  obtain ⟨σ,hσ,hii'⟩ := ht i i'
  calc
    _ = ∑ j,f (d i' (σ j)) := by
      exact Finset.sum_congr rfl fun j _ => by rw [← hii',hσ]
    _ = _ := Equiv.sum_comp σ (fun j => f (d i' j))

theorem symmetric_allocation_optimum {ι : Type} [Fintype ι] (A : ι → ι → ℝ) (s : ℝ) (hs : 0 < s)
    (hSym : ∀ i j, A i j=A j i) (hRow : ∀ i, ∑ j, A i j=s) :
    sInf {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
      ∀ i, 1 ≤ ∑ j, w j * A i j} = (Fintype.card ι:ℝ)/s := by
  let S : Set ℝ := {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
      ∀ i, 1 ≤ ∑ j, w j * A i j}
  let K := (Fintype.card ι:ℝ)/s
  have Hup : K ∈ S := by
    refine ⟨fun _ => 1/s,fun _ => by positivity,?_,?_⟩
    · simp [K,div_eq_mul_inv,nsmul_eq_mul]
    · intro i
      rw [←Finset.mul_sum,hRow i,div_mul_cancel₀ _ hs.ne']
  have Hlo : ∀ W ∈ S, K ≤ W := by
    rintro W ⟨w,_,hW,hcover⟩
    have Hcol (j : ι) : ∑ i, A i j=s := by
      rw [show (∑ i, A i j) = ∑ i, A j i from
        Finset.sum_congr rfl (fun i _ => hSym i j)]
      exact hRow j
    have B : (Fintype.card ι:ℝ) ≤ s*W := by
      calc
        _ = ∑ _i : ι, (1:ℝ) := by simp
        _ ≤ ∑ i, ∑ j, w j * A i j := Finset.sum_le_sum (fun i _ => hcover i)
        _ = ∑ j, w j * s := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun j _ => by rw [←Finset.mul_sum,Hcol j])
        _ = s*W := by rw [←Finset.sum_mul,hW,mul_comm]
    exact (div_le_iff₀ hs).2 (by simpa only [mul_comm] using B)
  have HB : BddBelow S := ⟨K,Hlo⟩
  exact le_antisymm (csInf_le HB Hup) (le_csInf ⟨K,Hup⟩ Hlo)


theorem radial_row_pos {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) (i : ι) : 0 < ∑ j,gap d γ i j := by
  have H := Finset.single_le_sum (f := fun j => gap d γ i j)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h : gap d γ i i = γ^2 := by simp [gap,hd.1,hγ.le]
  exact (show 0 < γ^2 by positivity).trans_le (h ▸ H)

theorem symmetric_info_exact {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (ht : HasTransitiveIsometries d) {γ : ℝ} (hγ : 0 < γ)
    (i : ι) : infoWorkload d γ = (Fintype.card ι : ℝ)/(∑ j,gap d γ i j) :=
  symmetric_allocation_optimum (gap d γ) _ (radial_row_pos d hd hγ i)
    (fun x y => by simp [gap,hd.2.1 x y])
    (fun j => isometry_row d ht (fun r => (max (γ-r) 0)^2) j i)

noncomputable def radialCount {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (j : ι) (r : ℝ) : ℝ :=
  ∑ i, if d j i ≤ r then 1 else 0

theorem radial_count_pos {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {r : ℝ} (hr : 0 ≤ r) (j : ι) : 0 < radialCount d j r := by
  have H := Finset.single_le_sum (f := fun i => (if d j i ≤ r then 1 else 0 : ℝ))
    (fun i _ => by split <;> norm_num) (Finset.mem_univ j)
  exact zero_lt_one.trans_le (by simpa [radialCount,hd.1,hr] using H)

theorem symmetric_ball_density {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (ht : HasTransitiveIsometries d) {γ : ℝ} (j k : ι)
    (hjk : d j k < γ) :
    certWorkload d γ ≤ (Fintype.card ι : ℝ)*((γ-d j k)^2)⁻¹/radialCount d j (d j k) := by
  classical
  let r := d j k
  let B := radialCount d j r
  have Bp : 0 < B := radial_count_pos d hd (pseudo_nonnegative hd j k) j
  have near (x : ι) : ∃ o : ι, d x o = r := by
    obtain ⟨σ,hσ,hj⟩ := ht j x
    refine ⟨σ k,?_⟩
    rw [←hj,hσ]
  choose o ho using near
  let y (q : ι × ι) : ℝ := if q.2=o q.1 then B⁻¹ else 0
  have hy (q : ι × ι) : 0 ≤ y q := by unfold y; split <;> positivity
  have hrow (i : ι) : (∑ x, if d i x ≤ r then 1 else 0 : ℝ) = B :=
    isometry_row d ht (fun a => if a ≤ r then 1 else 0) i j
  have hc (i : ι) :
      1 ≤ ∑ q ∈ Finset.univ.filter (fun q : ι × ι =>
        d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2), y q := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    have K (x : ι) :
        (∑ z, if d x z < γ ∧ d i x ≤ d x z then y (x,z) else 0) =
        B⁻¹ * (if d i x ≤ r then 1 else 0) := by
      rw [Finset.sum_eq_single (o x)]
      · simp [y,ho x,show r < γ from hjk, mul_ite]
      · intro z _ hz; simp [y,hz]
      · simp
    simp_rw [K]
    rw [← Finset.mul_sum,hrow,inv_mul_cancel₀ Bp.ne']
  refine (cert_le_candidate y hy hc).trans_eq ?_
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  have K (x : ι) :
      (∑ z, if d x z < γ then y (x,z)*((γ-d x z)^2)⁻¹ else 0) =
      B⁻¹*((γ-r)^2)⁻¹ := by
    rw [Finset.sum_eq_single (o x)]
    · simp [y,ho x,show r < γ from hjk]
    · intro z _ hz; simp [y,hz]
    · simp
  simp_rw [K]
  simp [B,r,nsmul_eq_mul,div_eq_mul_inv]
  ring

end MetricMinTest.Supplement

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def regionCard {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (Z : Finset ι) (r : ℝ) : ℝ :=
  ∑ i, if ∃ z ∈ Z, d i z ≤ r then 1 else 0

theorem row_upper_subregion {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (ht : HasTransitiveIsometries d) {γ r : ℝ}
    (hγ : 0 < γ) (hr : 0 ≤ r) (hrγ : r < γ) (Z : Finset ι) (i : ι) :
    (Z.card : ℝ)/(∑ j,gap d γ i j) ≤ regionWorkload d γ Z r := by
  classical
  obtain ⟨w,hw,hs,hf⟩ := regionWorkload_attained d γ r Z hd.1 hrγ
  rw [← hs]
  apply (div_le_iff₀ (radial_row_pos d hd hγ i)).2
  calc
    _ = ∑ _z ∈ Z, (1:ℝ) := by simp
    _ ≤ ∑ z ∈ Z, ∑ j,w j*(max (γ-r-d z j) 0)^2 :=
      Finset.sum_le_sum fun z hz => hf z hz
    _ = ∑ j,w j*(∑ z ∈ Z,(max (γ-r-d z j) 0)^2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j,w j*(∑ k,gap d γ i k) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hw j)
      calc
        _ ≤ ∑ z ∈ Z, gap d γ j z := by
          apply Finset.sum_le_sum
          intro z _
          unfold gap
          rw [hd.2.1 z j]
          apply pow_le_pow_left₀ (le_max_right _ _)
          exact max_le_max (by linarith) le_rfl
        _ ≤ ∑ z, gap d γ j z :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z) fun z _ _ => sq_nonneg _
        _ = _ := isometry_row d ht (fun x => (max (γ-x) 0)^2) j i
    _ = _ := (Finset.sum_mul ..).symm

theorem small_radius_card {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ r : ℝ}
    (hr : 0 ≤ r) (hrsmall : r < γ/2)
    (hsep : ∀ i j, i ≠ j → γ/2 ≤ d i j) (Z : Finset ι) :
    regionCard d Z r = Z.card := by
  classical
  have E (i : ι) : (∃ z ∈ Z, d i z ≤ r) ↔ i ∈ Z := by
    constructor
    · rintro ⟨z,hz,hiz⟩
      by_cases h : i=z
      · exact h ▸ hz
      · exact (not_le_of_gt hrsmall ((hsep i z h).trans hiz)).elim
    · intro hi
      exact ⟨i,hi,by simpa [hd.1] using hr⟩
  simp [regionCard,E,← Finset.sum_filter]

theorem large_radius_regional_workload {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ r : ℝ}
    (hrbig : γ/2 ≤ r) (hr : r < γ)
    (hsep : ∀ i j, i ≠ j → γ/2 ≤ d i j) (Z : Finset ι) (hZ : Z.Nonempty) :
    regionWorkload d γ Z r = (Z.card : ℝ)*((γ-r)^2)⁻¹ := by
  classical
  have hη : 0 < γ-r := sub_pos.mpr hr
  have hP : 0 < (γ-r)^2 := pow_pos hη _
  obtain ⟨h0,_,hρ⟩ := regionWorkload_cost_conditions d γ r Z hZ hr hd.1 (pseudo_nonnegative hd)
  apply le_antisymm
  · simpa only [one_mul,regionRatio] using (le_div_iff₀ h0).1 hρ
  · obtain ⟨w,hw,hs,hf⟩ := regionWorkload_attained d γ r Z hd.1 hr
    rw [← hs]
    have L (z : ι) (hz : z ∈ Z) : ((γ-r)^2)⁻¹ ≤ w z := by
      have E :
          (∑ j,w j*(max (γ-r-d z j) 0)^2) = w z*(γ-r)^2 := by
        rw [Finset.sum_eq_single z]
        · simp [hd.1,hη.le]
        · intro j _ hj
          have K := hsep z j (Ne.symm hj)
          have N : γ-r-d z j ≤ 0 := by linarith
          simp [max_eq_right N]
        · simp
      have H := hf z hz
      rw [E,mul_comm] at H
      rw [← one_div]
      exact (div_le_iff₀ hP).2 (by simpa only [mul_comm] using H)
    calc
      _ = ∑ _z ∈ Z, ((γ-r)^2)⁻¹ := by simp [nsmul_eq_mul]
      _ ≤ ∑ z ∈ Z,w z := Finset.sum_le_sum L
      _ ≤ ∑ j,w j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hw j

theorem large_radius_region_cost {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ r : ℝ}
    (hrbig : γ/2 ≤ r) (hr : r < γ)
    (hsep : ∀ i j, i ≠ j → γ/2 ≤ d i j) (Z : Finset ι) (hZ : Z.Nonempty) :
    regionCost d γ Z r = (Z.card : ℝ)*((γ-r)^2)⁻¹ := by
  have E := large_radius_regional_workload d hd hrbig hr hsep Z hZ
  have P := (regionWorkload_cost_conditions d γ r Z hZ hr hd.1 (pseudo_nonnegative hd)).1
  unfold regionCost regionRatio
  rw [← E,div_self P.ne',Real.log_one,add_zero,mul_one]

theorem region_card_le_sum_balls {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (ht : HasTransitiveIsometries d) (Z : Finset ι) (r : ℝ) (j : ι) :
    regionCard d Z r ≤ (Z.card : ℝ)*radialCount d j r := by
  classical
  have K (i : ι) : (if ∃ z ∈ Z,d i z ≤ r then 1 else 0 : ℝ) ≤
      ∑ z ∈ Z, if d i z ≤ r then 1 else 0 := by
    by_cases h : ∃ z ∈ Z,d i z ≤ r
    · obtain ⟨z,hz,hi⟩ := h
      have E : ∃ z ∈ Z,d i z ≤ r := ⟨z,hz,hi⟩
      rw [if_pos E]
      have K := Finset.single_le_sum (f := fun z => if d i z ≤ r then (1:ℝ) else 0)
        (fun z _ => by split <;> norm_num) hz
      simpa only [if_pos hi] using K
    · rw [if_neg h]
      exact Finset.sum_nonneg fun z _ => by split <;> norm_num
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => K i)).trans_eq ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ z ∈ Z, radialCount d j r := by
      apply Finset.sum_congr rfl
      intro z _
      have E := isometry_row d ht (fun x => if x ≤ r then 1 else 0) z j
      simpa [radialCount,hd.2.1 z] using E
    _ = _ := by simp [nsmul_eq_mul]

end MetricMinTest.Supplement

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem regional_density_lower {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ c : ℝ) (hc : 0 ≤ c)
    (hγ : 0 < γ) (hd : IsPseudometric d)
    (hcost : ∀ q : RegionIndex ι, regionalEligible d γ q →
      c * regionCard d q.1 (d q.2.1 q.2.2) ≤ regionCost d γ q.1 (d q.2.1 q.2.2)) :
    c * (Fintype.card ι : ℝ) ≤ mixedWorkload d γ := by
  classical
  unfold mixedWorkload
  apply le_csInf
  · let i : ι := Classical.arbitrary ι
    have H : IsRCover d Finset.univ (d i i) := ⟨Finset.univ_nonempty,
      fun k => ⟨k,Finset.mem_univ _,by rw [hd.1 k,hd.1 i]⟩⟩
    obtain ⟨y,hy,_⟩ := use_one_region d γ Finset.univ i i (by rwa [hd.1]) H
    exact ⟨regionalCoverCost d γ y,y,hy,rfl⟩
  · rintro C ⟨y,hy,rfl⟩
    have T : (Fintype.card ι : ℝ) ≤
        ∑ q : RegionIndex ι, if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
          then y q * regionCard d q.1 (d q.2.1 q.2.2) else 0 := by
      calc
        _ = ∑ _i : ι, (1:ℝ) := by simp
        _ ≤ ∑ i : ι, ∑ q : RegionIndex ι,
          if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ z ∈ q.1, d i z ≤ d q.2.1 q.2.2
          then y q else 0 := by
          apply Finset.sum_le_sum
          intro i _
          simpa only [← Finset.sum_filter] using hy.2 i
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q _
          by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
          · simp only [hq.1,hq.2,true_and,if_true,regionCard,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            split <;> simp
          · have K (i : ι) :
              ¬(q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ z ∈ q.1, d i z ≤ d q.2.1 q.2.2) :=
              fun H => hq ⟨H.1,H.2.1⟩
            simp [hq,K]
    refine (mul_le_mul_of_nonneg_left T hc).trans ?_
    unfold regionalCoverCost
    rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro q _
    by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
    · simp only [hq.1,hq.2,true_and,if_true]
      calc
        _ = y q * (c*regionCard d q.1 (d q.2.1 q.2.2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcost q hq) (hy.1 q)
    · simp [hq]

theorem symmetric_regional_floor {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (ht : HasTransitiveIsometries d)
    {γ : ℝ} (hγ : 0 < γ) (hsep : ∀ i j, i ≠ j → γ/2 ≤ d i j) (i : ι) :
    min (certWorkload d γ)
      (infoWorkload d γ * (1+Real.log ((∑ j,gap d γ i j)/γ^2))) ≤ mixedWorkload d γ := by
  classical
  let S := ∑ j, gap d γ i j
  let n : ℝ := Fintype.card ι
  let A := (1+Real.log (S/γ^2))/S
  let c := min (certWorkload d γ/n) A
  have n0 : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have S0 : 0 < S := radial_row_pos d hd hγ i
  have hg : 0 < γ^2 := pow_pos hγ _
  have gS : γ^2 ≤ S := by
    have H := Finset.single_le_sum (f := fun j => gap d γ i j)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [S,gap,hd.1,hγ.le] using H
  have Alog : 0 ≤ Real.log (S/γ^2) := Real.log_nonneg ((one_le_div hg).2 gS)
  have hc : 0 ≤ c := le_min (div_nonneg (by
    obtain ⟨y,hy,he⟩ := cover_attains d hd hγ
    rw [← he]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (hy.1 q) (by positivity)) n0.le)
    (div_nonneg (by linarith) S0.le)
  have E : c*n = min (certWorkload d γ) (infoWorkload d γ*(1+Real.log (S/γ^2))) := by
    have EX : A*n = infoWorkload d γ*(1+Real.log (S/γ^2)) := by
      rw [symmetric_info_exact d hd ht hγ i]
      change (1+Real.log (S/γ^2))/S*n = n/S*(1+Real.log (S/γ^2))
      ring
    let F := certWorkload d γ
    have EY : (F/n)*n=F := div_mul_cancel₀ _ n0.ne'
    change min (F/n) A*n = min F _
    rcases le_total (F/n) A with h | h
    · rw [min_eq_left h,EY,min_eq_left]
      exact EY ▸ EX ▸ mul_le_mul_of_nonneg_right h n0.le
    · rw [min_eq_right h,EX,min_eq_right]
      exact EY ▸ EX ▸ mul_le_mul_of_nonneg_right h n0.le
  rw [← E]
  apply regional_density_lower d γ c hc hγ hd
  intro q hq
  let r := d q.2.1 q.2.2
  have hr0 : 0 ≤ r := pseudo_nonnegative hd q.2.1 q.2.2
  have hr : r < γ := hq.2
  have hz : q.1.Nonempty := hq.1
  have Z0 : 0 < (q.1.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hz
  change c * regionCard d q.1 r ≤ regionCost d γ q.1 r
  by_cases small : r < γ/2
  · rw [small_radius_card d hd hr0 small hsep]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) Z0.le).trans ?_
    let h₁ := (q.1.card : ℝ)/S
    let M₁ := (q.1.card : ℝ)/γ^2
    let M₂ := (q.1.card : ℝ)*((γ-r)^2)⁻¹
    have h₁p : 0 < h₁ := div_pos Z0 S0
    have h12 : h₁ ≤ regionWorkload d γ q.1 r := row_upper_subregion d hd ht hγ hr0 hr q.1 i
    have h1M : h₁ ≤ M₁ := div_le_div_of_nonneg_left Z0.le hg gS
    have M12 : M₁ ≤ M₂ := by
      unfold M₁ M₂
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ Z0.le
      have hh : (γ-r)^2 ≤ γ^2 := pow_le_pow_left₀ (sub_pos.mpr hr).le (by linarith) _
      exact (inv_le_inv₀ hg (pow_pos (sub_pos.mpr hr) _)).2 hh
    have P := regionWorkload_cost_conditions d γ r q.1 hz hr hd.1 (pseudo_nonnegative hd)
    have h2M : regionWorkload d γ q.1 r ≤ M₂ := by
      simpa only [one_mul, M₂, regionRatio] using (le_div_iff₀ P.1).1 P.2.2
    have K := log_cost_mono h₁p h12 M12 h1M h2M
    unfold h₁ M₁ at K
    have E' : ((q.1.card : ℝ)/γ^2)/((q.1.card : ℝ)/S)=S/γ^2 := by
      field_simp [Z0.ne',S0.ne',hγ.ne']
    rw [E'] at K
    unfold regionCost regionRatio
    calc
      A*(q.1.card : ℝ) = ((q.1.card : ℝ)/S)*(1+Real.log (S/γ^2)) := by unfold A; ring
      _ ≤ _ := K
  · rw [large_radius_region_cost d hd (le_of_not_gt small) hr hsep q.1 hz]
    have Hp : 0 < radialCount d q.2.1 r := radial_count_pos d hd hr0 _
    have HH : certWorkload d γ/n ≤ ((γ-r)^2)⁻¹/radialCount d q.2.1 r := by
      apply (div_le_iff₀ n0).2
      have B := symmetric_ball_density d hd ht q.2.1 q.2.2 hr
      simpa only [n,r,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using B
    calc
      _ ≤ c*((q.1.card : ℝ)*radialCount d q.2.1 r) :=
        mul_le_mul_of_nonneg_left (region_card_le_sum_balls d hd ht q.1 r q.2.1) hc
      _ ≤ (((γ-r)^2)⁻¹/radialCount d q.2.1 r)*((q.1.card : ℝ)*radialCount d q.2.1 r) :=
        mul_le_mul_of_nonneg_right ((min_le_left _ _).trans HH) (mul_nonneg Z0.le Hp.le)
      _ = _ := by field_simp [Hp.ne']

theorem symmetric_regional_upper {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (ht : HasTransitiveIsometries d)
    {γ : ℝ} (hγ : 0 < γ) (i : ι) :
    mixedWorkload d γ ≤ min (certWorkload d γ)
      (infoWorkload d γ * (1+Real.log ((∑ j,gap d γ i j)/γ^2))) := by
  classical
  apply le_min (mixed_le_ball_cost d hd hγ)
  have H : IsRCover d Finset.univ (d i i) := ⟨Finset.univ_nonempty,
      fun k => ⟨k,Finset.mem_univ _,by rw [hd.1 k,hd.1 i]⟩⟩
  obtain ⟨y,hy,he⟩ := use_one_region d γ Finset.univ i i (by rwa [hd.1]) H
  refine ((mixed_le_cost d hd γ y hy).trans_eq he).trans_eq ?_
  have hW : regionWorkload d γ Finset.univ 0 = infoWorkload d γ := by
    unfold regionWorkload infoWorkload
    simp
  rw [hd.1,regionCost,regionRatio,hW]
  congr 2
  rw [symmetric_info_exact d hd ht hγ i]
  simp only [Finset.card_univ,sub_zero]
  have n0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have S0 := radial_row_pos d hd hγ i
  field_simp [n0.ne',S0.ne',hγ.ne']

end MetricMinTest.Supplement

open scoped BigOperators
open MetricMinTest MetricMinTest.Supplement
theorem solution {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (hmet : ∀ i j, d i j = 0 → i = j)
    (htrans : ∀ i i' : ι, ∃ σ : ι ≃ ι, (∀ x y, d (σ x) (σ y) = d x y) ∧ σ i = i')
    (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hsep : ∀ i j, i ≠ j → γ / 2 ≤ d i j) :
    (∀ i i', ∑ j, (max (γ - d i j) 0) ^ 2 = ∑ j, (max (γ - d i' j) 0) ^ 2) ∧
    ∀ i, infoWorkload d γ =
        (Fintype.card ι : ℝ) / (γ ^ 2 * ((∑ j, (max (γ - d i j) 0) ^ 2) / γ ^ 2)) ∧
      mixedWorkload d γ = min (certWorkload d γ)
        (infoWorkload d γ * (1 + Real.log ((∑ j, (max (γ - d i j) 0) ^ 2) / γ ^ 2))) := by
  have ht : HasTransitiveIsometries d := htrans
  constructor
  · intro i i'
    exact isometry_row d ht (fun r => (max (γ-r) 0)^2) i i'
  · intro i
    constructor
    · rw [symmetric_info_exact d hd ht hγ.1 i]
      have K : γ^2*((∑ j,(max (γ-d i j) 0)^2)/γ^2) = (∑ j,gap d γ i j) := by
        unfold gap
        field_simp [hγ.1.ne']
      rw [K]
    · simpa only [gap] using le_antisymm (symmetric_regional_upper d hd ht hγ.1 i)
        (symmetric_regional_floor d hd ht hγ.1 hsep i)
#print axioms solution
