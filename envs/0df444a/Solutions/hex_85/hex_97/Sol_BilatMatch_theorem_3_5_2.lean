-- Prove2me | solution 2 for BilatMatch.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T14:25:31.786303+00:00
-- url     : https://prove2.me/submissions/07052e11-f0d3-417c-894f-5cb1cadf9d43

import Mathlib
import Definitions.hex_2d.hex_5d.Def_BilatMatch_sellerCost
import Definitions.hex_af.hex_14.Def_BilatMatch_typewise
import Definitions.hex_c4.hex_71.Def_BilatMatch_massLagrangian
import Definitions.hex_76.hex_10.Def_BilatMatch_rounding
import Definitions.hex_f7.hex_06.Def_BilatMatch_FB
import Definitions.hex_1d.hex_5c.Def_BilatMatch_priorClasses
import Definitions.hex_08.hex_d3.Def_BilatMatch_ValphaOn
import Definitions.hex_8f.hex_3f.Def_BilatMatch_bilateral

section
open Filter Set
open scoped Topology
namespace BilatMatch

/-- Varying strictly positive buyer weights suffices to obtain one mass vector
meeting every target, even if the saddle-point buyer weights vanish. -/
theorem bm35_weights {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hne : K.Nonempty) (hc : Convex ℝ K) (g : Fin n → (Fin n → ℝ) → ℝ)
    (hcont : ∀ i, ContinuousOn (g i) K) (hcv : ∀ i, ConcaveOn ℝ K (g i))
    (hw : ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∃ m ∈ K, 0 ≤ ∑ i, w i * g i m) : ∃ m ∈ K, ∀ i, 0 ≤ g i m := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => exact ⟨hne.choose,hne.choose_spec,fun i => isEmptyElim i⟩
  | inr h =>
    let X := stdSimplex ℝ (Fin n)
    let P (w : Fin n → ℝ) (m : Fin n → ℝ) := ∑ i, w i * g i m
    have hXn : X.Nonempty := ⟨_,single_mem_stdSimplex ℝ h.some⟩
    have hXc : Convex ℝ X := convex_stdSimplex ℝ _
    have hpcont (m : Fin n → ℝ) : Continuous (fun w => P w m) :=
      continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)
    have hpcv (m : Fin n → ℝ) : ConvexOn ℝ X (fun w => P w m) := by
      refine ⟨hXc,fun w hw y hy a b ha hb hab => ?_⟩
      unfold P
      simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,
        ← Finset.mul_sum,le_refl]
    have hPcont (w : Fin n → ℝ) : ContinuousOn (P w) K :=
      continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hcont i)
    have hPcv (w : Fin n → ℝ) (h : w ∈ X) : ConcaveOn ℝ K (P w) := by
      refine ⟨hc, fun m hm v hv a b ha hb hab => ?_⟩
      change a * (∑ i, w i * g i m) + b * (∑ i, w i * g i v) ≤ _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = w i * (a * g i m + b * g i v) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((hcv i).2 hm hv ha hb hab) (h.1 i)
    obtain ⟨w,hwX,m,hm,hsp⟩ := Sion.exists_isSaddlePointOn (f := P) hXn hXc
      (isCompact_stdSimplex ℝ _) (fun m _ => (hpcont m).continuousOn.lowerSemicontinuousOn)
      (fun m _ => (hpcv m).quasiconvexOn) hc hne hK
      (fun w _ => (hPcont w).upperSemicontinuousOn) (fun w hw => (hPcv w hw).quasiconcaveOn)
    obtain ⟨u,hu,hmax⟩ := hK.exists_isMaxOn hne (continuousOn_finsetSum _ (fun i _ => hcont i))
    refine ⟨m,hm,?_⟩
    intro j
    have hvertex (z) (hz : z ∈ K) : P w z ≤ g j m := by
      have hs := hsp (Pi.single j 1) (single_mem_stdSimplex ℝ j) z hz
      simpa [P,Pi.single_apply] using hs
    have hb (ε : ℝ) (hε : 0 < ε) : 0 ≤ g j m + ε * ∑ i, g i u := by
      let v := fun i => w i + ε
      have hv (i) : 0 < v i := add_pos_of_nonneg_of_pos (hwX.1 i) hε
      have hsum : 0 < ∑ i, v i := Finset.sum_pos (by intro i hi; exact hv i) Finset.univ_nonempty
      have hn : ∑ i, v i / (∑ k, v k) = 1 := by rw [← Finset.sum_div, div_self hsum.ne']
      obtain ⟨z,hz,hzv⟩ := hw _ (fun i => div_pos (hv i) hsum) hn
      have hpos : 0 ≤ ∑ i, v i * g i z := by
        have hprod := mul_nonneg hsum.le hzv
        rwa [Finset.mul_sum,Finset.sum_congr rfl (fun i _ => show (∑ k, v k) * (v i / (∑ k, v k) * g i z) = v i * g i z by field_simp)] at hprod
      simp only [v,add_mul,Finset.sum_add_distrib,← Finset.mul_sum] at hpos
      exact hpos.trans <| add_le_add (hvertex z hz) (mul_le_mul_of_nonneg_left (hmax hz) hε.le)
    have hlim : Tendsto (fun k : ℕ => g j m + 1 / ((k:ℝ) + 1) * ∑ i, g i u)
        atTop (𝓝 (g j m)) := by
      simpa using (tendsto_const_nhds (x:=g j m)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul (tendsto_const_nhds (x:=∑ i,g i u)))
    exact ge_of_tendsto' hlim (fun n => hb _ (by positivity))
end BilatMatch
end

section
open Set
namespace BilatMatch

/-- Minimizing total mass selects a least element, with monotonicity across
caps, whenever the smaller feasible set is stable under minima with the larger. -/
theorem bm35_select_nested {n : ℕ} {C : Type*} [Preorder C] (F : C → Set (Fin n → ℝ))
    (hK : ∀ c, IsCompact (F c)) (hne : ∀ c, (F c).Nonempty)
    (hmin : ∀ c d, c ≤ d → ∀ m ∈ F c, ∀ m' ∈ F d, (m ⊓ m') ∈ F c) :
    ∃ m : C → Fin n → ℝ, (∀ c, m c ∈ F c) ∧
      (∀ c d, c ≤ d → ∀ z ∈ F d, m c ≤ z) ∧ Monotone m := by
  classical
  choose m hm hopt using fun c =>
    (hK c).exists_isMinOn (hne c) (f := fun m : Fin n → ℝ => ∑ i, m i) (by fun_prop)
  have hleast (c d) (hcd : c ≤ d) (z) (hz : z ∈ F d) : m c ≤ z := by
    have hl := hopt c (hmin c d hcd _ (hm c) z hz)
    intro i
    by_contra! hi
    have hlt : ∑ k, (m c ⊓ z) k < ∑ k, m c k :=
      Finset.sum_lt_sum (fun k _ => min_le_left _ _) ⟨i,Finset.mem_univ _,(min_le_right _ _).trans_lt hi⟩
    exact (not_lt_of_ge hl) hlt
  exact ⟨m,hm,hleast,fun c d h => hleast c d h _ (hm d)⟩

theorem bm35_lagrangian_min {n : ℕ} (α : ℝ) (hα : 0 ≤ α) (v : Fin n → ℝ) (hv : Monotone v)
    (C : ℝ → ℝ) (m z : Fin n → ℝ) (i : Fin n) (hi : m i ≤ z i) :
    massLagrangian α v C m i ≤ massLagrangian α v C (m ⊓ z) i := by
  have hsum : ∑ t ∈ Finset.univ.filter (· < i), (nextVal v t - v t) * (m ⊓ z) t ≤
      ∑ t ∈ Finset.univ.filter (· < i), (nextVal v t - v t) * m t := by
    apply Finset.sum_le_sum
    intro t ht
    apply mul_le_mul_of_nonneg_left (min_le_left _ _)
    apply sub_nonneg.mpr
    unfold nextVal
    split
    · exact hv (show t.val ≤ t.val+1 from Nat.le_succ _)
    · exact le_rfl
  unfold massLagrangian
  simp only [Pi.inf_apply, inf_of_le_left hi]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsum hα) _

/-- Pointwise minima preserve all the smaller cap's typewise bounds. -/
theorem bm35_mass_min {n : ℕ} (α : ℝ) (hα : 0 ≤ α) (v : Fin n → ℝ) (hv : Monotone v)
    (C : ℝ → ℝ) {q q' : ℝ} {m z : Fin n → ℝ} (hm : m ∈ massPolytope n q)
    (hz : z ∈ massPolytope n q') {b b' : Fin n → ℝ} (hb : b ≤ b')
    (hmc : ∀ i, b i ≤ massLagrangian α v C m i)
    (hzc : ∀ i, b' i ≤ massLagrangian α v C z i) :
    m ⊓ z ∈ massPolytope n q ∧ ∀ i, b i ≤ massLagrangian α v C (m ⊓ z) i := by
  refine ⟨⟨fun i => ⟨le_min (hm.1 i).1 (hz.1 i).1, (min_le_left _ _).trans (hm.1 i).2⟩,
    hm.2.inf hz.2⟩,?_⟩
  intro i
  rcases le_total (m i) (z i) with h|h
  · exact (hmc i).trans (bm35_lagrangian_min α hα v hv C m z i h)
  · rw [inf_comm]
    exact ((hb i).trans (hzc i)).trans (bm35_lagrangian_min α hα v hv C z m i h)

end BilatMatch
end

section
open Set
namespace BilatMatch 

private theorem bm35_mass_compact {n : ℕ} (q : ℝ) : IsCompact (massPolytope n q) := by
  have he : massPolytope n q = Set.Icc (0 : Fin n → ℝ) (fun _ => q) ∩ {m | Monotone m} := by
    ext m
    change ((∀i, 0 ≤ m i ∧ m i ≤ q) ∧ _) ↔ ((_ ∧ _) ∧ _)
    exact ⟨fun ⟨h,hm⟩ => ⟨⟨fun i => (h i).1,fun i => (h i).2⟩,hm⟩,
      fun ⟨⟨hl,hu⟩,hm⟩ => ⟨fun i => ⟨hl i,hu i⟩,hm⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right isClosed_monotone

private theorem bm35_mass_convex {n : ℕ} (q : ℝ) : Convex ℝ (massPolytope n q) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ⟨add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1),?_⟩,?_⟩
  · change a*x i + b*y i ≤ q
    calc _ ≤ a*q+b*q := add_le_add (mul_le_mul_of_nonneg_left (hx.1 i).2 ha) (mul_le_mul_of_nonneg_left (hy.1 i).2 hb)
         _ = q := by rw [←add_mul,hab,one_mul]
  · exact fun i j hij => add_le_add (mul_le_mul_of_nonneg_left (hx.2 hij) ha) (mul_le_mul_of_nonneg_left (hy.2 hij) hb)

private theorem bm35_Lcont {n : ℕ} (α : ℝ) (v : Fin n → ℝ) {C : ℝ → ℝ}
    (hC : ContinuousOn C (Set.Icc 0 1)) {q : ℝ} (hq : q ≤ 1) (i : Fin n) :
    ContinuousOn (fun m => massLagrangian α v C m i) (massPolytope n q) := by
  have hc : ContinuousOn (fun m => C (m i)) (massPolytope n q) :=
    hC.comp (continuous_apply i).continuousOn (fun m hm => ⟨(hm.1 i).1,(hm.1 i).2.trans hq⟩)
  unfold massLagrangian
  apply ContinuousOn.sub
  · exact (continuousOn_const.mul (continuous_apply i).continuousOn).sub hc
  · fun_prop

private theorem bm35_Lconcave {n : ℕ} (α : ℝ) (v : Fin n → ℝ) {C : ℝ → ℝ}
    (hC : ConvexOn ℝ (Set.Icc 0 1) C) {q : ℝ} (hq : q ≤ 1) (i : Fin n) :
    ConcaveOn ℝ (massPolytope n q) (fun m => massLagrangian α v C m i) := by
  refine ⟨bm35_mass_convex _,?_⟩
  intro x hx y hy a b ha hb hab
  have hcomp := hC.2 (show x i ∈ Set.Icc 0 1 from ⟨(hx.1 i).1,(hx.1 i).2.trans hq⟩)
      (show y i ∈ Set.Icc 0 1 from ⟨(hy.1 i).1,(hy.1 i).2.trans hq⟩) ha hb hab
  simp only [smul_eq_mul] at hcomp
  let A := Finset.univ.filter (· < i)
  have hsum : (∑ t ∈ A, (nextVal v t - v t) * (a*x t + b*y t)) =
      a * ∑ t ∈ A, (nextVal v t - v t)*x t + b * ∑ t ∈ A, (nextVal v t-v t)*y t := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [massLagrangian,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change a * _ + b * _ ≤ _ - α * ∑ t ∈ A, (nextVal v t - v t) * (a * x t + b * y t)
  rw [hsum]
  dsimp only [A]
  linarith only [hcomp]

theorem bm35_coordinated {n : ℕ} {Cap : Type*} [Preorder Cap] (α : ℝ) (hα : 0 ≤ α)
    (v : Fin n → ℝ) (hv : Monotone v) (C : ℝ → ℝ)
    (hcont : ContinuousOn C (Set.Icc 0 1)) (hconv : ConvexOn ℝ (Set.Icc 0 1) C)
    (q : Cap → ℝ) (hq : ∀ c, q c ∈ Set.Icc 0 1)
    (b : Cap → Fin n → ℝ) (hb : Monotone b)
    (hw : ∀ c (w : Fin n → ℝ), (∀ i, 0 < w i) → ∑ i, w i = 1 →
       ∃ m ∈ massPolytope n (q c), ∑ i, w i*b c i ≤ ∑ i, w i*massLagrangian α v C m i) :
    ∃ m : Cap → Fin n → ℝ, Monotone m ∧ ∀ c, m c ∈ massPolytope n (q c) ∧
      ∀ i, b c i ≤ massLagrangian α v C (m c) i := by
  classical
  let F (c : Cap) := {m ∈ massPolytope n (q c) | ∀ i, b c i ≤ massLagrangian α v C m i}
  have hne (c : Cap) : (F c).Nonempty := by
    let K := massPolytope n (q c)
    have hK : K.Nonempty := ⟨fun _ => 0, fun _ => ⟨le_rfl,(hq c).1⟩, monotone_const⟩
    obtain ⟨m,hm,hg⟩ := bm35_weights (bm35_mass_compact _) hK (bm35_mass_convex _)
      (fun i m => massLagrangian α v C m i - b c i)
      (fun i => (bm35_Lcont α v hcont (hq c).2 i).sub continuousOn_const)
      (fun i => (bm35_Lconcave α v hconv (hq c).2 i).sub (convexOn_const _ (bm35_mass_convex _)))
      (fun w hpos hw1 => by
        obtain ⟨z,hz,hv⟩ := hw c w hpos hw1
        exact ⟨z,hz,by simpa only [mul_sub,Finset.sum_sub_distrib,sub_nonneg] using hv⟩)
    exact ⟨m,hm,fun i => sub_nonneg.mp (hg i)⟩
  have hK (c : Cap) : IsCompact (F c) := by
    let K := massPolytope n (q c)
    have : CompactSpace K := isCompact_iff_compactSpace.mp (bm35_mass_compact _)
    let H := {m : K | ∀ i, b c i ≤ massLagrangian α v C m.val i}
    have hclosed : IsClosed H := by
      dsimp only [H]
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      exact isClosed_le continuous_const (continuousOn_iff_continuous_restrict.mp (bm35_Lcont α v hcont (hq c).2 i))
    have he : F c = Subtype.val '' H := by
      ext m
      constructor
      · intro hm
        exact Set.mem_image_of_mem Subtype.val (show (⟨m,hm.1⟩ : K) ∈ H from hm.2)
      · rintro ⟨w,hw,heq⟩
        rw [←heq]
        exact ⟨w.property,hw⟩
    rw [he]
    exact hclosed.isCompact.image continuous_subtype_val
  have hf (c d : Cap) (hcd : c ≤ d) (m z : Fin n → ℝ) (hm : m ∈ F c) (hz : z ∈ F d) :
      (m ⊓ z) ∈ F c := bm35_mass_min α hα v hv C hm.1 hz.1 (hb hcd) hm.2 hz.2
  obtain ⟨m,hm,_,hmono⟩ := bm35_select_nested F hK hne (fun c d hcd m hm z hz => hf c d hcd m z hm hz)
  exact ⟨m,hmono,hm⟩
end BilatMatch
end

section
open Set
namespace BilatMatch

theorem bm35_buyer_rent {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v) (h : ℝ → ℝ) (i : Fin n) :
    buyerRent (Set.range v) h (v i) =
      ∑ t ∈ Finset.univ.filter (· < i), (nextVal v t-v t)*h (v t) := by
  classical
  let P := Finset.univ.filter (· < i)
  let e : Fin n ↪ ℝ := ⟨v,hv.injective⟩
  have he : {x | x ∈ Set.range v ∧ x < v i} = (P.map e : Finset ℝ) := by
    ext x
    constructor
    · rintro ⟨⟨k,rfl⟩,hk⟩
      exact Finset.mem_map.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.lt_iff_lt.mp hk⟩,rfl⟩
    · intro hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨⟨k,rfl⟩,hv (Finset.mem_filter.mp hk).2⟩
  have hnext (k : Fin n) (hk : k ∈ P) : succIn (Set.range v) (v k) = nextVal v k := by
    have hki : k < i := (Finset.mem_filter.mp hk).2
    have hlt : k.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hki) i.isLt
    let j : Fin n := ⟨k.val + 1,hlt⟩
    have hkj : k < j := show k.val < k.val + 1 from Nat.lt_succ_self _
    unfold nextVal
    rw [dif_pos hlt]
    apply IsLeast.csInf_eq
    refine ⟨⟨⟨j,rfl⟩,hv hkj⟩,?_⟩
    rintro x ⟨⟨z,rfl⟩,hz⟩
    exact hv.monotone (show j ≤ z from Nat.succ_le_of_lt (hv.lt_iff_lt.mp hz))
  unfold buyerRent
  rw [if_pos (Set.finite_range v),he, finsum_mem_eq_finite_toFinset_sum _ (P.map e).finite_toSet,
    Finset.finite_toSet_toFinset,Finset.sum_map]
  exact Finset.sum_congr rfl (fun t ht => by change (succIn (Set.range v) (v t)-v t)*h (v t) = _; rw [hnext t ht])

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm35_cutoff_bounds (F : Measure ℝ) (m c : ℝ) :
    0 ≤ cutoffAlloc F m c ∧ cutoffAlloc F m c ≤ 1 := by
  classical
  unfold cutoffAlloc
  split
  · exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  · split <;> norm_num

private theorem bm35_cdf (F : Measure ℝ) [IsFiniteMeasure F] (c : ℝ) :
    F.real (Iic c) = F.real (Iio c) + F.real {c} := by
  rw [← Set.Iio_insert,← Set.singleton_union,measureReal_union]
  · exact add_comm _ _
  · exact Set.disjoint_singleton_left.mpr (lt_irrefl c)
  · exact measurableSet_Iio

theorem bm35_cutoff_antitone (F : Measure ℝ) [IsFiniteMeasure F] (m : ℝ) :
    Antitone (cutoffAlloc F m) := by
  classical
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hF : F.real (Iic x) ≤ F.real (Iio y) := measureReal_mono (fun _ hx => lt_of_le_of_lt hx hxy)
  have htest : 0 < cutoffAlloc F m y → F.real (Iio y) < m := by
    unfold cutoffAlloc
    split_ifs with ha hy
    · intro h
      have hh := lt_of_lt_of_le h (min_le_right _ _)
      have hp := lt_of_lt_of_le h (min_le_right _ _)
      have hd : 0 < (F {y}).toReal := ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)
      have hp' := lt_of_le_of_ne (le_max_left 0 _) (ne_of_lt hh)
      have hq : 0 < (m - (F (Iio y)).toReal) / (F {y}).toReal :=
        (lt_max_iff.mp hh).resolve_left (lt_irrefl _)
      exact sub_pos.mp ((div_pos_iff_of_pos_right hd).mp hq)
    · intro _
      exact (measureReal_mono Iio_subset_Iic_self).trans_lt hy
    · simp
  by_cases hpos : 0 < cutoffAlloc F m y
  · have hm : F.real (Iic x) < m := hF.trans_lt (htest hpos)
    have hxone : cutoffAlloc F m x = 1 := by
      unfold cutoffAlloc
      split_ifs with h h'
      · apply min_eq_left
        apply le_trans _ (le_max_right _ _)
        have hp : 0 < (F {x}).toReal := ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
        apply (le_div_iff₀ hp).mpr
        rw [bm35_cdf] at hm
        change (F (Iio x)).toReal + (F {x}).toReal < m at hm
        linarith only [hm]
      · rfl
      · exact False.elim (h' hm)
    rw [hxone]
    exact (bm35_cutoff_bounds _ _ _).2
  · exact (le_of_not_gt hpos).trans (bm35_cutoff_bounds _ _ _).1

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
namespace BilatMatch

theorem bm35_virtual_law {F : Measure ℝ} {DS : Set ℝ} {τ : ℝ → ℝ} {α : ℝ}
    (hF : IsAlphaWeaklyRegular α F DS τ) {q : ℝ → ℝ} (hm : Measurable q)
    (hb : ∀ c, |q c| ≤ 1) :
    ∫ c, ((1+α)*c*q c + α*sellerRent DS q c) ∂F = ∫ c, τ c*q c ∂F := by
  rcases hF.1 with ⟨hf,rfl,rfl⟩ | ⟨l,u,f,hr,rfl,rfl⟩
  · exact bm35_finite_seller_virtual hf α q
  · have : IsProbabilityMeasure F := hr.2.2.1
    have ha := bm_interval_ae hr
    have hp := bm38_virtual_premium (α:=α) hr hm hb
    obtain ⟨hint,heint⟩ := bm38_expected_interval_rent hr.1 ha hm zero_le_one hb
    have hbase : Integrable (fun t => t*q t) F := by
      apply (integrable_const (|l|+|u|)).mono' (measurable_id.mul hm).aestronglyMeasurable
      filter_upwards [ha] with t ht
      change |t*q t| ≤ |l|+|u|
      rw [abs_mul]
      have ht' : |t| ≤ |l|+|u| := abs_le.mpr ⟨by linarith [ht.1,neg_abs_le l,abs_nonneg u],
        by linarith [ht.2,le_abs_self u,abs_nonneg l]⟩
      calc _ ≤ |t| * 1 := by gcongr; exact hb t
           _ ≤ _ := by simpa using ht'
    let base := fun c => (1+α) * (c*q c)
    let prem := fun c => (intervalAlphaCost α F l f c - (1+α)*c) * q c
    have hL : (fun c => (1+α)*c*q c+α*sellerRent (Icc l u) q c) =
        fun c => base c+α*sellerRent (Icc l u) q c := by funext c; dsimp [base]; ring
    have hR : (fun c => intervalAlphaCost α F l f c*q c) = fun c => base c+prem c := by
      funext c; dsimp [base,prem]; ring
    rw [hL,hR,integral_add (hbase.const_mul _) (hint.const_mul α),
      integral_add (hbase.const_mul _) hp.1]
    simp only [integral_const_mul, heint]
    exact congrArg _ hp.2.symm

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

private theorem bm35_cdf_atom (F : Measure ℝ) [IsFiniteMeasure F] (c : ℝ) :
    F.real (Iic c) = F.real (Iio c) + F.real {c} := by
  rw [←Set.Iio_insert, ←Set.singleton_union,measureReal_union]
  · exact add_comm _ _
  · exact Set.disjoint_singleton_left.mpr (lt_irrefl c)
  · exact measurableSet_Iio

theorem bm35_pivot {F : Measure ℝ} (hf : IsFiniteSupport F) {m : ℝ} (hm : m ∈ Icc 0 1) :
    ∃ c ∈ atoms F, F.real (Iio c) ≤ m ∧ m ≤ F.real (Iic c) := by
  classical
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  let D := hs.toFinset
  have hD : (D : Set ℝ) = atoms F := hs.coe_toFinset
  have hac : ∀ᵐ t ∂F, t ∈ D := by simpa [D] using ha
  have hd : D.Nonempty := hac.exists
  let U := D.max' hd
  have hU : F.real (Iic U) = 1 := by
    rw [←probReal_univ (μ:=F)]
    apply measureReal_congr
    filter_upwards [hac] with t ht
    exact propext ⟨fun _ => trivial,fun _ => D.le_max' _ ht⟩
  let K := D.filter fun c => m ≤ F.real (Iic c)
  have hk : K.Nonempty := ⟨U,Finset.mem_filter.mpr ⟨D.max'_mem _,hU ▸ hm.2⟩⟩
  let c := K.min' hk
  have hc := Finset.mem_filter.mp (K.min'_mem hk)
  refine ⟨c,hD ▸ hc.1,?_,hc.2⟩
  let L := D.filter (· < c)
  by_cases hn : L.Nonempty
  · let d := L.max' hn
    have hd := Finset.mem_filter.mp (L.max'_mem hn)
    have he : F.real (Iio c) = F.real (Iic d) := by
      apply measureReal_congr
      filter_upwards [hac] with t ht
      apply propext
      change t < c ↔ t ≤ d
      exact ⟨fun h => L.le_max' t (Finset.mem_filter.mpr ⟨ht,h⟩),fun h => h.trans_lt hd.2⟩
    rw [he]
    by_contra! h
    exact (not_le_of_gt hd.2) (K.min'_le d (Finset.mem_filter.mpr ⟨hd.1,h.le⟩))
  · suffices he : F.real (Iio c) = 0 by rw [he]; exact hm.1
    rw [←measureReal_empty (μ := F)]
    apply measureReal_congr
    filter_upwards [hac] with t ht
    apply propext
    exact ⟨fun h => (hn ⟨t,Finset.mem_filter.mpr ⟨ht,h⟩⟩).elim,fun h => h.elim⟩

theorem bm35_pivot_rule {F : Measure ℝ} [IsFiniteMeasure F] {m c : ℝ} (hc : c ∈ atoms F)
    (hlo : F.real (Iio c) ≤ m) (hhi : m ≤ F.real (Iic c)) :
    (∀ x ∈ atoms F, x < c → cutoffAlloc F m x = 1) ∧
    cutoffAlloc F m c = (m-F.real (Iio c))/F.real {c} ∧
    (∀ x ∈ atoms F, c < x → cutoffAlloc F m x = 0) := by
  classical
  have hP (x : ℝ) (hx : x ∈ atoms F) : 0 < F.real {x} := ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)
  refine ⟨?_,?_,?_⟩
  · intro x hx hxc
    rw [cutoffAlloc, if_pos (show 0 < F {x} from hx),min_eq_left]
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (hP _ hx)).mpr
    have he : F.real (Iic x) ≤ F.real (Iio c) := measureReal_mono (fun _ hx => hx.trans_lt hxc)
    rw [bm35_cdf_atom] at he
    change _ ≤ m - F.real (Iio x)
    linarith
  · rw [cutoffAlloc,if_pos (show 0<F {c} from hc),max_eq_right, min_eq_right]
    · rfl
    · apply (div_le_iff₀ (hP _ hc)).mpr
      rw [bm35_cdf_atom] at hhi
      change m - F.real (Iio c) ≤ _
      linarith
    · exact div_nonneg (sub_nonneg.mpr hlo) (hP _ hc).le
  · intro x hx hcx
    rw [cutoffAlloc,if_pos (show 0<F {x} from hx),max_eq_left, min_eq_right zero_le_one]
    have he : F.real (Iic c) ≤ F.real (Iio x) := measureReal_mono (fun _ hc => hc.trans_lt hcx)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hhi.trans he)) (hP _ hx).le

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

private theorem bm33_left {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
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

theorem bm33_finite_alloc {F : Measure ℝ} (hf : IsFiniteSupport F) {m : ℝ} (hm : m ∈ Icc 0 1) :
    ∫ x, cutoffAlloc F m x ∂F = m := by
  classical
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  let D := hs.toFinset
  have hd : (D : Set ℝ) = atoms F := hs.coe_toFinset
  have hfull : ∀ᵐ t ∂F, t ∈ D := by simpa [D] using ha
  obtain ⟨c,hc,hlo,hhi⟩ := bm35_pivot hf hm
  obtain ⟨h1,he,h0⟩ := bm35_pivot_rule hc hlo hhi
  have hdc : c ∈ D := by rwa [← hd] at hc
  have hpos : F.real {c} ≠ 0 := (ENNReal.toReal_pos hc.ne' (measure_ne_top _ _)).ne'
  calc
    ∫ x, cutoffAlloc F m x ∂F = ∑ x ∈ D, F.real {x} * cutoffAlloc F m x := bm35_int_atoms hfull _
    _ = ∑ x ∈ D, ((if x < c then F.real {x} else 0) +
        (if x = c then m - F.real (Iio c) else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rcases lt_trichotomy x c with h | rfl | h
      · rw [h1 x (hd ▸ hx) h,if_pos h,if_neg h.ne]; ring
      · rw [he,if_neg (lt_irrefl _),if_pos rfl]; field_simp; ring
      · rw [h0 x (hd ▸ hx) h,if_neg h.not_gt,if_neg h.ne']; ring
    _ = m := by rw [Finset.sum_add_distrib,←bm33_left hfull]; simp [hdc]

theorem bm33_finite_integrable {F : Measure ℝ} (hf : IsFiniteSupport F) (f : ℝ → ℝ) : Integrable f F := by
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  have hd : ∀ᵐ t ∂F, t ∈ hs.toFinset := by simpa using ha
  have h := IntegrableOn.finset (μ := F) (s := hs.toFinset) (f := f)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hd] at h

theorem bm33_finite_min {F : Measure ℝ} (hf : IsFiniteSupport F) (τ : ℝ → ℝ)
    (hτ : MonotoneOn τ (atoms F)) {m : ℝ} (hm : m ∈ Icc 0 1)
    (z : ℝ → ℝ) (hz : ∀ c ∈ atoms F, z c ∈ Icc 0 1) (he : ∫ c,z c ∂F = m) :
    sellerCost F τ m ≤ ∫ c, τ c * z c ∂F := by
  classical
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  obtain ⟨c,hc,hlo,hhi⟩ := bm35_pivot hf hm
  obtain ⟨h1,_,h0⟩ := bm35_pivot_rule hc hlo hhi
  have hp : 0 ≤ ∫ x, (τ x - τ c)*(z x-cutoffAlloc F m x) ∂F := by
    apply integral_nonneg_of_ae
    filter_upwards [ha] with x hx
    rcases lt_trichotomy x c with ht | rfl | ht
    · rw [h1 x hx ht]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hτ hx hc ht.le)) (sub_nonpos.mpr (hz x hx).2)
    · simp
    · rw [h0 x hx ht,sub_zero]
      exact mul_nonneg (sub_nonneg.mpr (hτ hc hx ht.le)) (hz x hx).1
  have hfun : (fun x => (τ x-τ c)*(z x-cutoffAlloc F m x)) =
    fun x => (τ x*z x - τ x*cutoffAlloc F m x) - τ c*(z x-cutoffAlloc F m x) := by funext x; ring
  rw [hfun,integral_sub (bm33_finite_integrable hf _) (bm33_finite_integrable hf _),
    integral_sub (bm33_finite_integrable hf _) (bm33_finite_integrable hf _),integral_const_mul,
    integral_sub (bm33_finite_integrable hf _) (bm33_finite_integrable hf _), he, bm33_finite_alloc hf hm,
    sub_self,mul_zero,sub_zero] at hp
  exact sub_nonneg.mp hp

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm33_mass_nested (F : Measure ℝ) {m n : ℝ} (hm : m ≤ n) (c : ℝ) :
    cutoffAlloc F m c ≤ cutoffAlloc F n c := by
  classical
  unfold cutoffAlloc
  split
  · gcongr
  · split_ifs with h h' h' <;> norm_num <;> linarith

theorem bm33_support {F : Measure ℝ} [IsFiniteMeasure F] {D K : Set ℝ} (hK : IsCap D K)
    {m : ℝ} (hm : m ≤ (F K).toReal) {c : ℝ} (hc : c ∈ D) (hcK : c ∉ K) :
    cutoffAlloc F m c = 0 := by
  have hsub : K ⊆ Iio c := fun x hx => lt_of_not_ge (fun h => hcK (hK.2 x hx c hc h))
  have hlo : m ≤ F.real (Iio c) := hm.trans (measureReal_mono hsub)
  change m ≤ (F (Iio c)).toReal at hlo
  unfold cutoffAlloc
  split_ifs with h h'
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) ENNReal.toReal_nonneg)]
    exact min_eq_right zero_le_one
  · exact False.elim ((hlo.trans (measureReal_mono Iio_subset_Iic_self)).not_gt h')
  · rfl

theorem bm33_convex {F : Measure ℝ} [IsProbabilityMeasure F] (τ : ℝ → ℝ)
    (hI : ∀ m ∈ Icc 0 1, Integrable (fun c => τ c * cutoffAlloc F m c) F)
    (hA : ∀ m ∈ Icc 0 1, ∫ c,cutoffAlloc F m c ∂F = m)
    (hmin : ∀ m ∈ Icc (0:ℝ) 1, ∀ z : ℝ → ℝ, Measurable z → (∀ c, z c ∈ Icc (0:ℝ) 1) →
       ∫ c,z c ∂F = m → sellerCost F τ m ≤ ∫ c,τ c*z c ∂F) :
    ConvexOn ℝ (Icc 0 1) (sellerCost F τ) := by
  classical
  have hC : Convex ℝ (Icc (0:ℝ) 1) := convex_Icc _ _
  refine ⟨hC,fun x hx y hy a b ha hb hab => ?_⟩
  let Z := cutoffAlloc F
  have hM (m) : Measurable (Z m) := (bm35_cutoff_antitone F m).measurable
  have hZ (m) : Integrable (Z m) F := by
    apply (integrable_const (1:ℝ)).mono' (hM m).aestronglyMeasurable
    exact ae_of_all _ fun c => (abs_le.mpr ⟨by linarith [(bm35_cutoff_bounds F m c).1],(bm35_cutoff_bounds F m c).2⟩)
  let z := fun c => a*Z x c + b*Z y c
  have hz : Measurable z := (measurable_const.mul (hM x)).add (measurable_const.mul (hM y))
  have hzb (c) : z c ∈ Icc 0 1 := by
    exact hC (bm35_cutoff_bounds F x c) (bm35_cutoff_bounds F y c) ha hb hab
  have he : ∫ c,z c ∂F = a*x + b*y := by
    dsimp [z]
    rw [integral_add ((hZ x).const_mul _) ((hZ y).const_mul _),integral_const_mul,integral_const_mul,hA x hx,hA y hy]
  have H := hmin _ (hC hx hy ha hb hab) z hz hzb he
  have hfun : (fun c => τ c*z c) = fun c => a*(τ c*Z x c)+b*(τ c*Z y c) := by funext c; dsimp [z]; ring
  rw [hfun,integral_add ((hI x hx).const_mul _) ((hI y hy).const_mul _),integral_const_mul,integral_const_mul] at H
  exact H

theorem bm33_finite_continuous {F : Measure ℝ} (hf : IsFiniteSupport F) (τ : ℝ → ℝ) :
    Continuous (sellerCost F τ) := by
  classical
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  have hd : ∀ᵐ t ∂F, t ∈ hs.toFinset := by simpa using ha
  have he : sellerCost F τ = fun m => ∑ c ∈ hs.toFinset,F.real {c}*(τ c*cutoffAlloc F m c) :=
    funext fun m => bm35_int_atoms hd _
  rw [he]
  apply continuous_finsetSum
  intro c hc
  have hp : 0 < F {c} := show c ∈ atoms F from hs.mem_toFinset.mp hc
  simp only [cutoffAlloc,if_pos hp]
  fun_prop

theorem bm33_finite_regular {F : Measure ℝ} (hf : IsFiniteSupport F) (τ : ℝ → ℝ)
    (hτ : MonotoneOn τ (atoms F)) :
    (∀ m ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun c => τ c * cutoffAlloc F m c) F ∧
      (∀ c ∈ atoms F, cutoffAlloc F m c ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ c, cutoffAlloc F m c ∂F = m ∧
      ∀ z : ℝ → ℝ, Measurable z → (∀ c, z c ∈ Set.Icc (0 : ℝ) 1) → ∫ c, z c ∂F = m →
        sellerCost F τ m ≤ ∫ c, τ c*z c ∂F) ∧
    (∀ m m' : ℝ, 0 ≤ m → m ≤ m' → m' ≤ 1 → ∀ c ∈ atoms F, cutoffAlloc F m c ≤ cutoffAlloc F m' c) ∧
    ContinuousOn (sellerCost F τ) (Set.Icc 0 1) ∧ ConvexOn ℝ (Set.Icc 0 1) (sellerCost F τ) ∧
    (∀ κ : Set ℝ, IsCap (atoms F) κ → ∀ m ∈ Set.Icc (0 : ℝ) (F κ).toReal,
      ∀ c ∈ atoms F, c ∉ κ → cutoffAlloc F m c = 0) := by
  have : IsProbabilityMeasure F := hf.1
  have hi (m : ℝ) := bm33_finite_integrable hf (fun c => τ c*cutoffAlloc F m c)
  have hmin (m) (hm : m ∈ Icc (0:ℝ) 1) (z : ℝ → ℝ) (_ : Measurable z) (hb : ∀ c, z c ∈ Icc 0 1) :=
    bm33_finite_min hf τ hτ hm z (fun c _ => hb c)
  exact ⟨fun m hm => ⟨hi m,fun c _ => bm35_cutoff_bounds F m c,bm33_finite_alloc hf hm,hmin m hm⟩,
    fun _ _ _ h _ c _ => bm33_mass_nested F h c,(bm33_finite_continuous hf τ).continuousOn,
    bm33_convex τ (fun m _ => hi m) (fun _ hm => bm33_finite_alloc hf hm) hmin,
    fun _ hK _ hm _ hc hout => bm33_support hK hm.2 hc hout⟩

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm33_finite (α : ℝ) (hα : 0 ≤ α) (F : Measure ℝ) (DS : Set ℝ) (τα : ℝ → ℝ)
    (hF : IsAlphaWeaklyRegular α F DS τα) (hf : IsFiniteSupport F) :
    (∀ m ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun c => τα c * cutoffAlloc F m c) F ∧
      (∀ c ∈ DS, cutoffAlloc F m c ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ c, cutoffAlloc F m c ∂F = m ∧
      ∀ z : ℝ → ℝ, Measurable z → (∀ c, z c ∈ Set.Icc (0 : ℝ) 1) → ∫ c, z c ∂F = m →
        sellerCost F τα m ≤ ∫ c, τα c * z c ∂F) ∧
    (∀ m m' : ℝ, 0 ≤ m → m ≤ m' → m' ≤ 1 → ∀ c ∈ DS, cutoffAlloc F m c ≤ cutoffAlloc F m' c) ∧
    ContinuousOn (sellerCost F τα) (Set.Icc 0 1) ∧
    ConvexOn ℝ (Set.Icc 0 1) (sellerCost F τα) ∧
    (∀ κ : Set ℝ, IsCap DS κ → ∀ m ∈ Set.Icc (0 : ℝ) (F κ).toReal,
      ∀ c ∈ DS, c ∉ κ → cutoffAlloc F m c = 0) := by
  obtain ⟨hD,hm⟩ := hF
  rcases hD with ⟨_,rfl,_⟩ | ⟨a,b,f,hreg,_⟩
  · apply bm33_finite_regular hf
    have hall (x : ℝ) (hx : x ∈ atoms F) : 0 < F (Ici x) := lt_of_lt_of_le hx
      (measure_mono (singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
    exact fun x hx y hy h => hm ⟨hx,hall x hx⟩ ⟨hy,hall y hy⟩ h
  · exact (bm_not_regular_finite hf hreg).elim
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

theorem bm38_interval_ae_Ico {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) : ∀ᵐ c ∂F, c ∈ Ico l u := by
  rw [hF.2.2.2.2,ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure _ _
    simp [hF.1]
  · apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ h => ⟨h.1.le,h.2⟩)

end BilatMatch
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace BilatMatch

theorem bm33_nonatom {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {c : ℝ} (hc : c ≠ l) : F {c} = 0 := by
  rw [hF.2.2.2.2,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
  change F {l} * (if l ∈ ({c} : Set ℝ) then 1 else 0) + _ = 0
  rw [if_neg (show l ∉ ({c} : Set ℝ) from hc.symm),mul_zero,zero_add]
  apply withDensity_absolutelyContinuous _ _
  exact measure_singleton _

theorem bm33_cont_cdf {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f) :
    ContinuousOn (fun x => F.real (Iic x)) (Icc l u) := by
  classical
  have : IsProbabilityMeasure F := hF.2.2.1
  intro x hx
  let K := Icc l u
  let T (y t : ℝ) := (Iic y).indicator (fun _ : ℝ => (1:ℝ)) t
  have hT (y) : (∫ t,T y t ∂F) = F.real (Iic y) := integral_indicator_one measurableSet_Iic
  change Tendsto (fun y => F.real (Iic y)) (𝓝[K] x) (𝓝 (F.real (Iic x)))
  simp_rw [←hT]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) (Filter.Eventually.of_forall
    fun y => (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · refine Filter.Eventually.of_forall fun y => ae_of_all _ fun t => ?_
    by_cases ht : t ≤ y <;> simp [T,ht]
  · have hh : ∀ᵐ t ∂F, t ≠ x ∨ t = l := by
      by_cases hxl : x = l
      · exact ae_of_all _ fun t => by by_cases ht : t = x; exact Or.inr (ht.trans hxl); exact Or.inl ht
      · have hn : ∀ᵐ t ∂F, t ∉ ({x}:Set ℝ) := by
          rw [ae_iff]; simpa only [not_not,setOf_mem_eq] using bm33_nonatom hF hxl
        exact hn.mono (fun _ h => Or.inl h)
    filter_upwards [hh] with t ht
    by_cases htx : t = x
    · subst t
      have hxl := ht.resolve_left (not_ne_iff.mpr rfl)
      subst x
      apply (tendsto_const_nhds (x:=T l l)).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [T,show l ≤ y from hy.1]
    · rcases lt_or_gt_of_ne htx with h | h
      · apply (tendsto_const_nhds (x:=T x t)).congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with y hy
        simp [T,h.le,hy.le]
      · apply (tendsto_const_nhds (x:=T x t)).congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with y hy
        simp [T,h.not_ge,hy.not_ge]

theorem bm33_interval_mass_pos {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) {x y : ℝ} (hl : l ≤ x) (h : x < y) (hu : y ≤ u) :
    0 < F (Ioo x y) := by
  by_contra! hn
  have hz : F ((Ioo x y)ᶜ)ᶜ = 0 := by simpa using (le_antisymm hn bot_le)
  have he := bm38_interval_of_full_closed hF isOpen_Ioo.isClosed_compl hz
  have hmid := he (show (x+y)/2 ∈ Icc l u from ⟨by linarith,by linarith⟩)
  exact hmid ⟨by linarith,by linarith⟩

theorem bm33_cdf_strict {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {x y : ℝ} (hl : l ≤ x) (h : x < y) (hu : y ≤ u) : F.real (Iic x) < F.real (Iio y) := by
  have : IsProbabilityMeasure F := hF.2.2.1
  have hpos : 0 < F.real (Ioo x y) := ENNReal.toReal_pos (bm33_interval_mass_pos hF hl h hu).ne' (measure_ne_top _ _)
  have he : Iio y = Iic x ∪ Ioo x y := by
    ext t
    change t < y ↔ t ≤ x ∨ (x < t ∧ t < y)
    exact ⟨fun ht => or_iff_not_imp_left.mpr (fun hn => ⟨lt_of_not_ge hn,ht⟩),fun hh => hh.elim (fun h' => h'.trans_lt h) And.right⟩
  have hd : Disjoint (Iic x) (Ioo x y) := Set.disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx
  rw [he,measureReal_union hd measurableSet_Ioo]
  linarith
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm33_cdf_atom (F : Measure ℝ) [IsFiniteMeasure F] (c : ℝ) :
    F.real (Iic c) = F.real (Iio c) + F.real {c} := by
  rw [← Set.Iio_insert,← Set.singleton_union,measureReal_union]
  · exact add_comm _ _
  · exact Set.disjoint_singleton_left.mpr (lt_irrefl c)
  · exact measurableSet_Iio

theorem bm33_reg_pivot {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {m : ℝ} (hm : m ∈ Icc 0 1) :
    ∃ c ∈ Icc l u, F.real (Iio c) ≤ m ∧ m ≤ F.real (Iic c) ∧ (c = u → m = 1) := by
  have : IsProbabilityMeasure F := hF.2.2.1
  have hfull := bm_interval_ae hF
  have hL : F.real (Iio l) = 0 := by
    rw [←measureReal_empty (μ:=F)]
    apply measureReal_congr
    filter_upwards [hfull] with x hx
    exact propext ⟨fun h => (hx.1.not_gt h).elim,fun h => h.elim⟩
  have hU : F.real (Iic u) = 1 := by
    rw [←probReal_univ (μ:=F)]
    apply measureReal_congr
    filter_upwards [hfull] with x hx
    exact propext ⟨fun _ => trivial,fun _ => hx.2⟩
  by_cases hmlo : m ≤ F.real (Iic l)
  · exact ⟨l,left_mem_Icc.mpr hF.1.le,hL ▸ hm.1,hmlo,fun h => (hF.1.ne h).elim⟩
  · obtain ⟨c,hc,he⟩ := intermediate_value_Icc hF.1.le (bm33_cont_cdf hF)
        (show m ∈ Icc (F.real (Iic l)) (F.real (Iic u)) from ⟨(lt_of_not_ge hmlo).le,hU ▸ hm.2⟩)
    exact ⟨c,hc,he ▸ measureReal_mono Iio_subset_Iic_self,he.symm.le,fun h => he.symm.trans (h ▸ hU)⟩

theorem bm33_reg_pivot_rule {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {m c : ℝ} (hc : c ∈ Icc l u) (hlo : F.real (Iio c) ≤ m) (hhi : m ≤ F.real (Iic c)) :
    (∀ x ∈ Icc l u, x < c → cutoffAlloc F m x = 1) ∧
     F.real (Iio c) + F.real {c} * cutoffAlloc F m c = m ∧
    (∀ x ∈ Icc l u, c < x → cutoffAlloc F m x = 0) := by
  have : IsProbabilityMeasure F := hF.2.2.1
  refine ⟨?_,?_,?_⟩
  · intro x hx h
    have H : F.real (Iic x) < m := (bm33_cdf_strict hF hx.1 h hc.2).trans_le hlo
    unfold cutoffAlloc
    split_ifs with hatom h'
    · apply min_eq_left
      apply le_trans _ (le_max_right _ _)
      apply (le_div_iff₀ (ENNReal.toReal_pos hatom.ne' (measure_ne_top _ _))).mpr
      rw [bm33_cdf_atom] at H
      change 1 * F.real {x} ≤ m - F.real (Iio x)
      linarith
    · rfl
    · exact (h' H).elim
  · by_cases h : 0 < F {c}
    · rw [(bm35_pivot_rule (show c ∈ atoms F from h) hlo hhi).2.1]
      have hn : F.real {c} ≠ 0 := (ENNReal.toReal_pos h.ne' (measure_ne_top _ _)).ne'
      field_simp [hn]
      <;> ring
    · have hz : F.real {c}=0 := by rw [measureReal_def,nonpos_iff_eq_zero.mp (le_of_not_gt h)]; rfl
      rw [bm33_cdf_atom,hz,add_zero] at hhi
      simp [hz,hlo.antisymm hhi]
  · intro x hx h
    have H : m < F.real (Iio x) := hhi.trans_lt (bm33_cdf_strict hF hc.1 h hx.2)
    unfold cutoffAlloc
    split_ifs with hatom ht
    · have h' : m ≤ (F (Iio x)).toReal := H.le
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') ENNReal.toReal_nonneg)]
      exact min_eq_right zero_le_one
    · exact False.elim ((H.le.trans (measureReal_mono Iio_subset_Iic_self)).not_gt ht)
    · rfl

theorem bm33_reg_alloc {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {m : ℝ} (hm : m ∈ Icc 0 1) : ∫ x,cutoffAlloc F m x ∂F = m := by
  classical
  have : IsProbabilityMeasure F := hF.2.2.1
  obtain ⟨c,hc,hlo,hhi,_⟩ := bm33_reg_pivot hF hm
  obtain ⟨h1,he,h0⟩ := bm33_reg_pivot_rule hF hc hlo hhi
  let L := (Iio c).indicator (fun _ => (1:ℝ))
  let E := ({c}:Set ℝ).indicator (fun _ => cutoffAlloc F m c)
  have hrep : cutoffAlloc F m =ᵐ[F] fun x => L x + E x := by
    filter_upwards [bm_interval_ae hF] with x hx
    rcases lt_trichotomy x c with h | rfl | h
    · simp [h1 x hx h,L,E,h,h.ne]
    · simp [L,E]
    · simp [h0 x hx h,L,E,h.not_gt,h.ne']
  rw [integral_congr_ae hrep, integral_add ((integrable_const (1:ℝ)).indicator measurableSet_Iio)
        ((integrable_const _).indicator (measurableSet_singleton _))]
  rw [integral_indicator_const (1:ℝ) measurableSet_Iio,integral_indicator_const _ (measurableSet_singleton _)]
  simpa [smul_eq_mul] using he
end BilatMatch
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace BilatMatch

theorem bm33_M_integrable {F : Measure ℝ} [IsFiniteMeasure F] {τ z : ℝ → ℝ} (hτ : Integrable τ F)
    (hz : Measurable z) (hb : ∀ x, z x ∈ Icc 0 1) : Integrable (fun x => τ x * z x) F :=
  hτ.mul_bdd hz.aestronglyMeasurable (c:=1) (ae_of_all _ fun x => (abs_of_nonneg (hb x).1).trans_le (hb x).2)

theorem bm33_reg_tau {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    (α : ℝ) : Integrable (intervalAlphaCost α F l f) F := by
  have : IsProbabilityMeasure F := hF.2.2.1
  have hp := (bm38_virtual_premium (α:=α) (q:=fun _ => (1:ℝ)) hF measurable_const (K:=1) (by simp)).1
  simp only [mul_one] at hp
  have hx : Integrable (fun t : ℝ => t) F := by
    apply (integrable_const (|l|+|u|)).mono' measurable_id.aestronglyMeasurable
    filter_upwards [bm_interval_ae hF] with t ht
    change |t| ≤ |l|+|u|
    exact abs_le.mpr ⟨by linarith [ht.1,neg_abs_le l,abs_nonneg u],by linarith [ht.2, abs_nonneg l,le_abs_self u]⟩
  exact (hp.add (hx.const_mul (1+α))).congr (ae_of_all _ (fun x => by dsimp; ring))

theorem bm33_reg_continuous {F : Measure ℝ} {l u : ℝ} {f τ : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    (hτ : Integrable τ F) : Continuous (sellerCost F τ) := by
  classical
  have : IsProbabilityMeasure F := hF.2.2.1
  apply continuous_iff_continuousAt.mpr
  intro m
  have hS (x y : ℝ) (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) (h : x < y) : F.real (Iic x) < F.real (Iic y) :=
    (bm33_cdf_strict hF hx.1 h hy.2).trans_le (measureReal_mono Iio_subset_Iic_self)
  have hAe : ∀ᵐ x ∂F, 0 < F {x} ∨ F.real (Iic x) ≠ m := by
    by_cases hx : ∃ x ∈ Icc l u, F {x}=0 ∧ F.real (Iic x)=m
    · obtain ⟨x,hx,hz,he⟩ := hx
      have hn : ∀ᵐ t ∂F,t ∉ ({x}:Set ℝ) := by rw [ae_iff]; simpa using hz
      filter_upwards [hn,bm_interval_ae hF] with t ht hd
      right
      intro hh
      rcases lt_or_gt_of_ne (show t ≠ x from ht) with h | h
      · exact (hS t x hd hx h).ne (hh.trans he.symm)
      · exact (hS x t hx hd h).ne (he.trans hh.symm)
    · filter_upwards [bm_interval_ae hF] with t ht
      by_cases ha : 0 < F {t}
      · exact Or.inl ha
      · exact Or.inr (fun he => hx ⟨t,ht,le_antisymm (le_of_not_gt ha) bot_le,he⟩)
  change Tendsto (fun y => ∫ x,τ x*cutoffAlloc F y x ∂F) (𝓝 m) (𝓝 (∫ x,τ x*cutoffAlloc F m x ∂F))
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |τ x|) (Eventually.of_forall
    (fun y => (bm33_M_integrable hτ (bm35_cutoff_antitone F y).measurable (bm35_cutoff_bounds F y)).aestronglyMeasurable))
    (Eventually.of_forall fun y => ae_of_all _ fun x => ?_) hτ.abs ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (bm35_cutoff_bounds F y x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (bm35_cutoff_bounds F y x).2
  · filter_upwards [hAe] with x hx
    apply tendsto_const_nhds.mul
    rcases hx with h | h
    · simp only [cutoffAlloc,if_pos h]
      exact (show Continuous (fun y : ℝ => min 1 (max 0 ((y-(F (Iio x)).toReal)/(F {x}).toReal))) by fun_prop).continuousAt
    · by_cases ha : 0 < F {x}
      · simp only [cutoffAlloc,if_pos ha]
        exact (show Continuous (fun y : ℝ => min 1 (max 0 ((y-(F (Iio x)).toReal)/(F {x}).toReal))) by fun_prop).continuousAt
      simp only [cutoffAlloc,if_neg ha]
      change (F (Iic x)).toReal ≠ m at h
      rcases lt_or_gt_of_ne h with h | h
      · rw [if_pos h]
        apply tendsto_const_nhds.congr'
        filter_upwards [lt_mem_nhds h] with y hy
        simp [hy]
      · rw [if_neg h.not_gt]
        apply tendsto_const_nhds.congr'
        filter_upwards [gt_mem_nhds h] with y hy
        simp [hy.not_gt]
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

private theorem bm33_z_int {F : Measure ℝ} [IsProbabilityMeasure F] {z : ℝ → ℝ}
    (hz : Measurable z) (hb : ∀ x, z x ∈ Icc 0 1) : Integrable z F := by
  apply (integrable_const (1:ℝ)).mono' hz.aestronglyMeasurable
  exact ae_of_all _ fun x => (abs_of_nonneg (hb x).1).trans_le (hb x).2

private theorem bm33_eq_one {F : Measure ℝ} [IsProbabilityMeasure F] {z : ℝ → ℝ} (hI : Integrable z F)
    (hb : ∀ x, z x ≤ 1) (hz : ∫ x,z x ∂F = 1) : ∀ᵐ x ∂F, z x = 1 := by
  have hp : (0:ℝ → ℝ) ≤ᵐ[F] fun x => 1-z x := ae_of_all _ fun x => sub_nonneg.mpr (hb x)
  have he : ∫ x,1-z x ∂F = 0 := by rw [integral_sub (integrable_const _) hI,hz]; simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hp ((integrable_const _).sub hI)).mp he] with x hx
  change 1-z x=0 at hx
  linarith

theorem bm33_reg_min {F : Measure ℝ} {l u : ℝ} {f τ : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    (hI : Integrable τ F) (hτ : MonotoneOn τ (Ico l u)) {m : ℝ} (hm : m ∈ Icc 0 1)
    (z : ℝ → ℝ) (hz : Measurable z) (hb : ∀ c, z c ∈ Icc 0 1) (he : ∫ c,z c ∂F = m) :
    sellerCost F τ m ≤ ∫ c, τ c * z c ∂F := by
  classical
  have : IsProbabilityMeasure F := hF.2.2.1
  let Z := cutoffAlloc F m
  have hZ : Measurable Z := (bm35_cutoff_antitone F m).measurable
  have hZI := bm33_z_int (F:=F) hZ (bm35_cutoff_bounds F m)
  have hzi := bm33_z_int (F:=F) hz hb
  have hmass : ∫ x,Z x ∂F = m := bm33_reg_alloc hF hm
  by_cases hm1 : m = 1
  · apply le_of_eq
    apply integral_congr_ae
    filter_upwards [bm33_eq_one hzi (fun x => (hb x).2) (he.trans hm1),
      bm33_eq_one hZI (fun x => (bm35_cutoff_bounds F m x).2) (hmass.trans hm1)] with x hx hZx
    change τ x * Z x = τ x * z x
    rw [hx,hZx]
  obtain ⟨c,hc,hlo,hhi,hcu⟩ := bm33_reg_pivot hF hm
  have hcu' : c ∈ Ico l u := ⟨hc.1, lt_of_le_of_ne hc.2 (fun h => hm1 (hcu h))⟩
  obtain ⟨h1,_,h0⟩ := bm33_reg_pivot_rule hF hc hlo hhi
  have hp : 0 ≤ ∫ x, (τ x-τ c)*(z x-Z x) ∂F := by
    apply integral_nonneg_of_ae
    filter_upwards [bm38_interval_ae_Ico hF] with x hx
    rcases lt_trichotomy x c with h | rfl | h
    · change 0 ≤ (τ x-τ c)*(z x-cutoffAlloc F m x)
      rw [h1 x ⟨hx.1,hx.2.le⟩ h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hτ hx hcu' h.le)) (sub_nonpos.mpr (hb x).2)
    · simp
    · change 0 ≤ (τ x-τ c)*(z x-cutoffAlloc F m x)
      rw [h0 x ⟨hx.1,hx.2.le⟩ h,sub_zero]
      exact mul_nonneg (sub_nonneg.mpr (hτ hcu' hx h.le)) (hb x).1
  have hfun : (fun x => (τ x-τ c)*(z x-Z x)) =
    fun x => (τ x*z x-τ x*Z x)-τ c*(z x-Z x) := by funext x; ring
  have hi := bm33_M_integrable hI hz hb
  have hZi := bm33_M_integrable hI hZ (bm35_cutoff_bounds F m)
  rw [hfun, integral_sub (f:=fun x => τ x*z x-τ x*Z x) (g:=fun x => τ c*(z x-Z x)) (hi.sub hZi) ((hzi.sub hZI).const_mul _),
    integral_sub hi hZi,integral_const_mul,integral_sub (f:=z) (g:=Z) hzi hZI,hmass,he,sub_self,mul_zero,sub_zero] at hp
  exact sub_nonneg.mp hp

end BilatMatch
end

section
open MeasureTheory Set BilatMatch

theorem BilatMatch.bm33_direct (α : ℝ) (hα : 0 ≤ α) (F : Measure ℝ) (DS : Set ℝ) (τα : ℝ → ℝ)
    (hF : IsAlphaWeaklyRegular α F DS τα) :
    (∀ m ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun c => τα c * cutoffAlloc F m c) F ∧
      (∀ c ∈ DS, cutoffAlloc F m c ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ c, cutoffAlloc F m c ∂F = m ∧
      ∀ z : ℝ → ℝ, Measurable z → (∀ c, z c ∈ Set.Icc (0 : ℝ) 1) → ∫ c, z c ∂F = m →
        sellerCost F τα m ≤ ∫ c, τα c * z c ∂F) ∧
    (∀ m m' : ℝ, 0 ≤ m → m ≤ m' → m' ≤ 1 → ∀ c ∈ DS, cutoffAlloc F m c ≤ cutoffAlloc F m' c) ∧
    ContinuousOn (sellerCost F τα) (Set.Icc 0 1) ∧
    ConvexOn ℝ (Set.Icc 0 1) (sellerCost F τα) ∧
    (∀ κ : Set ℝ, IsCap DS κ → ∀ m ∈ Set.Icc (0 : ℝ) (F κ).toReal,
      ∀ c ∈ DS, c ∉ κ → cutoffAlloc F m c = 0) := by
  rcases hF.1 with ⟨hf,hds,ht⟩ | ⟨l,u,f,hr,hds,ht⟩
  · exact bm33_finite α hα F DS τα hF hf
  · subst DS τα
    have : IsProbabilityMeasure F := hr.2.2.1
    let τ := intervalAlphaCost α F l f
    have hi := bm33_reg_tau hr α
    have hm : MonotoneOn τ (Ico l u) := by
      have hall (x : ℝ) (hx : x ∈ Ico l u) : 0 < F (Ici x) := lt_of_lt_of_le
        (bm33_interval_mass_pos hr hx.1 hx.2 (le_rfl : u ≤ u))
        (measure_mono (fun _ hy => hy.1.le))
      intro x hx y hy h
      exact hF.2 ⟨⟨hx.1,hx.2.le⟩,hall x hx⟩ ⟨⟨hy.1,hy.2.le⟩,hall y hy⟩ h
    have hI (m : ℝ) := bm33_M_integrable hi (bm35_cutoff_antitone F m).measurable (bm35_cutoff_bounds F m)
    have hmin (m) (h : m ∈ Icc (0:ℝ) 1) := bm33_reg_min hr hi hm h
    exact ⟨fun m h => ⟨hI m,fun c _ => bm35_cutoff_bounds F m c,bm33_reg_alloc hr h,hmin m h⟩,
      fun _ _ _ h _ c _ => bm33_mass_nested F h c,(bm33_reg_continuous hr hi).continuousOn,
      bm33_convex τ (fun m _ => hI m) (fun _ h => bm33_reg_alloc hr h) hmin,
      fun _ hK _ h _ hc hn => bm33_support hK h.2 hc hn⟩
end

section
open Set MeasureTheory
namespace BilatMatch

theorem bm35_direct_realize {n : ℕ} (α : ℝ) (hα : 0 ≤ α) (v : Fin n → ℝ) (hv : StrictMono v)
    (F : Measure ℝ) (DS : Set ℝ) (τ : ℝ → ℝ) (hF : IsAlphaWeaklyRegular α F DS τ)
    (b : {κ : Set ℝ // IsCap DS κ} → Fin n → ℝ)
    (m : {κ : Set ℝ // IsCap DS κ} → Fin n → ℝ) (hmono : Monotone m)
    (hm : ∀ c, m c ∈ massPolytope n (F c.val).toReal ∧ ∀ i, b c i ≤ massLagrangian α v (sellerCost F τ) (m c) i) :
    ∃ z : Set ℝ → ℝ → ℝ → ℝ, IsCapCompatible (Set.range v) DS z ∧
       ∀ κ (hk : IsCap DS κ) (i : Fin n), b ⟨κ,hk⟩ i ≤ typewise α (Set.range v) DS F (z κ) (v i) := by
  classical
  have : IsProbabilityMeasure F := by
    rcases hF.1 with ⟨hf,_,_⟩ | ⟨_,_,_,hf,_,_⟩
    · exact hf.1
    · exact hf.2.2.1
  obtain ⟨hc,hnested,_,_,hsupp⟩ := bm33_direct α hα F DS τ hF
  let z := fun κ x c => if hκ : IsCap DS κ then
      if hx : x ∈ Set.range v then cutoffAlloc F (m ⟨κ,hκ⟩ (Classical.choose hx)) c else 0 else 0
  have he (κ : Set ℝ) (hκ : IsCap DS κ) (i : Fin n) :
      z κ (v i) = cutoffAlloc F (m ⟨κ,hκ⟩ i) := by
    funext x
    have hi : v i ∈ Set.range v := ⟨i,rfl⟩
    simp [z,hκ,hi,hv.injective hi.choose_spec]
  have h01 (κ : {κ : Set ℝ // IsCap DS κ}) (i) : m κ i ∈ Icc (0:ℝ) 1 :=
    ⟨((hm κ).1.1 i).1,((hm κ).1.1 i).2.trans (measureReal_le_one)⟩
  refine ⟨z,?_,?_⟩
  · intro κ hk
    let k : {κ : Set ℝ // IsCap DS κ} := ⟨κ,hk⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro x ⟨i,rfl⟩ c hcd
      rw [he _ hk]
      exact bm35_cutoff_bounds _ _ _
    · rintro x ⟨i,rfl⟩ c hcd hn
      rw [he _ hk]
      exact hsupp κ hk _ ((hm k).1.1 i) c hcd hn
    · rintro c hc x ⟨i,rfl⟩ y ⟨j,rfl⟩ h
      change z κ (v i) c ≤ z κ (v j) c
      rw [he _ hk,he _ hk]
      exact hnested _ _ (h01 k i).1 ((hm k).1.2 (hv.le_iff_le.mp h)) (h01 k j).2 c hc
    · rintro x ⟨i,rfl⟩
      rw [he _ hk]
      exact (bm35_cutoff_antitone _ _).antitoneOn _
    · rintro κ' hk' hsub x ⟨i,rfl⟩ c hcd
      rw [he _ hk,he _ hk']
      exact hnested _ _ (h01 k i).1 (hmono (show k ≤ ⟨κ',hk'⟩ from hsub) i)
        (h01 ⟨κ',hk'⟩ i).2 c hcd
  · intro κ hk i
    let k : {κ : Set ℝ // IsCap DS κ} := ⟨κ,hk⟩
    have hmrow (t : Fin n) : ∫ c, z κ (v t) c ∂F = m k t := by
      rw [he _ hk]
      exact (hc _ (h01 k t)).2.2.1
    have hyrent := bm35_buyer_rent v hv (fun d => ∫ c, z κ d c ∂F) i
    simp only [hmrow] at hyrent
    have hreal : typewise α (range v) DS F (z κ) (v i) = massLagrangian α v (sellerCost F τ) (m k) i := by
      unfold typewise massLagrangian
      rw [hmrow,hyrent,he _ hk]
      have hqmeas := (bm35_cutoff_antitone F (m k i)).measurable
      have hqbd (c) : |cutoffAlloc F (m k i) c| ≤ 1 :=
        (abs_of_nonneg (bm35_cutoff_bounds _ _ _).1).trans_le (bm35_cutoff_bounds _ _ _).2
      rw [bm35_virtual_law hF hqmeas hqbd]
      unfold sellerCost
      ring
    rw [hreal]
    exact (hm k).2 i
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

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

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
private theorem bilateral_formula (V C : Measure ℝ) [IsProbabilityMeasure V] [IsProbabilityMeasure C] :
    FB (bilateral V C) = ∫⁻ v, ∫⁻ c, ENNReal.ofReal (v-c) ∂C ∂V := by
  have pV := measurePreserving_eval_infinitePi (fun _ : Unit => V) ()
  have pC := measurePreserving_eval_infinitePi (fun _ : Unit => C) ()
  have mp := pV.prod pC
  let f (x : ℝ × ℝ) := ENNReal.ofReal (x.1-x.2)
  have mf : Measurable f := by dsimp [f]; fun_prop
  unfold FB
  calc
    _ = ∫⁻ x, f (x.1 (),x.2 ()) ∂typeMeasure (bilateral V C) := by
      congr 1; funext θ
      apply le_antisymm
      · apply iSup₂_le; intro M hM
        change M ∈ ({∅, {((),())}} : Set (Set (Unit × Unit))) at hM
        rcases hM with rfl|h
        · simp
        · have eq : M = {((),())} := h
          subst M
          simp [f]
      · apply le_iSup₂_of_le ({((),())} : Set (Unit × Unit)) (by simp [bilateral])
        simp [f]
    _ = ∫⁻ x, f x ∂V.prod C := mp.lintegral_comp mf
    _ = _ := lintegral_prod _ mf.aemeasurable

theorem bm35_fb_cond {α : ℝ} {F : Measure ℝ} {DS : Set ℝ} {τ : ℝ → ℝ}
    (hF : IsAlphaWeaklyRegular α F DS τ) {n : ℕ} (v w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (κ : Set ℝ) (hq : 0 < F κ) :
    (F κ).toReal * (FB (bilateral (finiteLaw v w) (ProbabilityTheory.cond F κ))).toReal =
      ∑ i, w i * ∫ c in κ, max (v i - c) 0 ∂F := by
  classical
  have hN : IsNaturalDomain F DS := by
    rcases hF.1 with ⟨hf,hd,_⟩|⟨l,u,f,hr,hd,_⟩
    · exact Or.inl ⟨hf,hd⟩
    · exact Or.inr ⟨l,u,f,hr,hd⟩
  have hp : IsProbabilityMeasure F := by
    rcases hF.1 with ⟨hf,_,_⟩|⟨l,u,f,hr,_,_⟩
    · exact hf.1
    · exact hr.2.2.1
  letI := hp
  letI := (bm38_weights v w hw hw1).1.1
  letI := ProbabilityTheory.cond_isProbabilityMeasure (μ := F) hq.ne'
  obtain ⟨K,hK⟩ := bm38_bounded (bm38_natural_aux hN)
  let p := F κ
  let m (i : Fin n) := ∫⁻ c in κ, ENNReal.ofReal (v i-c) ∂F
  have hm (i) : m i ≠ ⊤ := by
    apply ne_of_lt
    have ha : ∀ᵐ c ∂F.restrict κ, c ∈ Icc (-K) K :=
      ae_mono Measure.restrict_le_self (mem_ae_iff.mpr hK)
    have hu : m i ≤ ∫⁻ _ in κ, ENNReal.ofReal (v i + K) ∂F := by
      apply lintegral_mono_ae
      filter_upwards [ha] with c hc
      exact ENNReal.ofReal_le_ofReal (by linarith [hc.1])
    exact hu.trans_lt (by simp [ENNReal.mul_lt_top])
  have aux (i) : (m i).toReal = ∫ c in κ, max (v i-c) 0 ∂F := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun c : ℝ => max (v i-c) 0) (Filter.Eventually.of_forall fun c => le_max_right _ _) (by fun_prop)]
    simp only [m,ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le]
  rw [bilateral_formula]
  unfold finiteLaw
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure,smul_eq_mul,lintegral_dirac,ProbabilityTheory.cond]
  let k (i : Fin n) := ENNReal.ofReal (w i) * (p⁻¹ * m i)
  change p.toReal * (∑ i, k i).toReal = _
  have pi : p⁻¹ ≠ ⊤ := by simp [p,hq.ne']
  have hpi : p.toReal ≠ 0 := (ENNReal.toReal_pos hq.ne' (measure_ne_top F κ)).ne'
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top pi (hm i))),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [k,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hw i).le,ENNReal.toReal_inv,aux]
  field_simp
end BilatMatch
end

section
open MeasureTheory Set ProbabilityTheory
namespace BilatMatch

theorem bm34_cond_finite {F : Measure ℝ} (hf : IsFiniteSupport F) {K : Set ℝ} (hp : 0<F K) :
    IsFiniteSupport (cond F K) := by
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨D,hD⟩ := hf.2
  refine ⟨cond_isProbabilityMeasure hp.ne',D,?_⟩
  rw [cond_apply' D.measurableSet.compl F]
  rw [measure_mono_null inter_subset_right hD,mul_zero]

theorem bm34_cond_atoms {F : Measure ℝ} [IsFiniteMeasure F] {K : Set ℝ} (hp : 0<F K) :
    atoms (cond F K) = atoms F ∩ K := by
  ext x
  change 0 < cond F K {x} ↔ (0 < F {x} ∧ x ∈ K)
  rw [cond_apply' (measurableSet_singleton x) F]
  by_cases hx : x ∈ K
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx)]
    simp [hx,ENNReal.inv_pos.mpr (measure_ne_top _ _)]
  · rw [Set.inter_singleton_eq_empty.mpr hx]
    simp [hx]

theorem bm34_cond_vcost {F : Measure ℝ} (hf : IsFiniteSupport F) {K : Set ℝ}
    (hK : IsCap (atoms F) K) (hp : 0<F K) {x : ℝ} (hx : x ∈ K) :
    virtualCost (cond F K) x = virtualCost F x := by
  classical
  have : IsProbabilityMeasure F := hf.1
  have hat := bm34_cond_atoms hp
  have hlow : {y | y ∈ atoms (cond F K) ∧ y < x} = {y | y ∈ atoms F ∧ y < x} := by
    rw [hat]
    ext y
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hK.2 x hx y h.1 h.2.le⟩,h.2⟩⟩
  have hex : (∃ y ∈ atoms (cond F K), y<x) ↔ ∃ y ∈ atoms F,y<x := by
    change Set.Nonempty {y | y ∈ atoms (cond F K) ∧ y < x} ↔ Set.Nonempty {y | y ∈ atoms F ∧ y < x}
    rw [hlow]
  have he : (K ∩ Iio x : Set ℝ) =ᵐ[F] Iio x := by
    filter_upwards [(bm_finite_atoms hf).2] with y hy
    apply propext
    exact ⟨fun h => h.2,fun h => ⟨hK.2 x hx y hy h.le,h⟩⟩
  have heq := measure_congr he
  simp only [virtualCost,hex,hlow]
  split
  · rw [cond_apply' measurableSet_Iio F,cond_apply' (measurableSet_singleton _) F,
        inter_eq_right.mpr (singleton_subset_iff.mpr hx),heq,ENNReal.toReal_mul,ENNReal.toReal_mul,
        ENNReal.toReal_inv]
    have hn : (F K).toReal ≠ 0 := (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).ne'
    by_cases hx0 : (F {x}).toReal = 0
    · simp [hx0]
    · field_simp
  · rfl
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
open MeasureTheory

namespace BilatMatch
variable {B S : Type*}

theorem bm_meas_x {I : Market B S} (A : Mechanism I) (e : B × S) : Measurable (A.x e) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (A.alloc_meas e)).ennreal_toReal

theorem bm_meas_xB [Countable S] {I : Market B S} (A : Mechanism I) (i : B) : Measurable (A.xB i) :=
  Measurable.tsum (fun j => bm_meas_x A (i,j))

theorem bm_meas_xS [Countable B] {I : Market B S} (A : Mechanism I) (j : S) : Measurable (A.xS j) :=
  Measurable.tsum (fun i => bm_meas_x A (i,j))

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
open Set MeasureTheory ProbabilityTheory
namespace BilatMatch

theorem bm34_valid (V C : Measure ℝ) [IsProbabilityMeasure V] [IsProbabilityMeasure C] :
    (bilateral V C).IsValid := by
  classical
  constructor
  · intro M hM
    refine ⟨fun e _ => Subsingleton.elim _ _,fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  · exact ⟨∅,Or.inl rfl⟩
  · intro M hM M' hsub
    by_cases h : M' = ∅
    · exact Or.inl h
    · right
      obtain ⟨e,he⟩ := Set.nonempty_iff_ne_empty.mpr h
      ext t
      exact ⟨fun _ => Subsingleton.elim _ _,fun _ => (Subsingleton.elim e t) ▸ he⟩
  · intro _; assumption
  · intro _; assumption

noncomputable def bm34_Q {V C : Measure ℝ} (A : Mechanism (bilateral V C)) (v c : ℝ) : ℝ :=
  A.x ((),()) (fun _ => v,fun _ => c)

theorem bm34_rows {V C : Measure ℝ} [IsProbabilityMeasure V] [IsProbabilityMeasure C]
    (A : Mechanism (bilateral V C)) :
    (∀ v, Measurable (bm34_Q A v)) ∧ (∀ c, Measurable (fun v => bm34_Q A v c)) ∧
    (∀ v c, bm34_Q A v c ∈ Icc (0:ℝ) 1) ∧
    (∀ v, A.interimXB () v = ∫ c,bm34_Q A v c ∂C) ∧
      ∀ c, A.interimXS () c = ∫ v,bm34_Q A v c ∂V := by
  letI : ∀ i, IsProbabilityMeasure ((bilateral V C).buyerLaw i) := fun _ => (inferInstance : IsProbabilityMeasure V)
  letI : ∀ i, IsProbabilityMeasure ((bilateral V C).sellerLaw i) := fun _ => (inferInstance : IsProbabilityMeasure C)
  have hqm : Measurable (fun p : ℝ × ℝ => bm34_Q A p.1 p.2) :=
    (bm_meas_x A ((),())).comp (by fun_prop)
  have hb (v : ℝ) : Measurable (bm34_Q A v) := hqm.comp measurable_prodMk_left
  have hs (c : ℝ) : Measurable (fun v => bm34_Q A v c) := hqm.comp measurable_prodMk_right
  have hQ (v c) : bm34_Q A v c ∈ Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg,(le_abs_self _).trans (bm38_x_abs A _ _)⟩
  refine ⟨hb,hs,hQ,?_,?_⟩
  · intro v
    let f := fun θ : Profile Unit Unit => θ.2 ()
    have mp : MeasurePreserving f (typeMeasure (bilateral V C)) C :=
      (measurePreserving_eval_infinitePi (fun _ : Unit => C) ()).comp measurePreserving_snd
    have he (θ : Profile Unit Unit) : updateBuyer θ () v = (fun _ => v,fun _ => f θ) := by
      apply Prod.ext <;> funext x <;> cases x <;> simp [updateBuyer,f]
    unfold Mechanism.interimXB
    simp [he,Mechanism.xB,tsum_fintype]
    change ∫ θ,bm34_Q A v (f θ) ∂typeMeasure (bilateral V C) = _
    exact (integral_map mp.measurable.aemeasurable (hb v).aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ c,bm34_Q A v c ∂μ) mp.map_eq)
  · intro c
    let f := fun θ : Profile Unit Unit => θ.1 ()
    have mp : MeasurePreserving f (typeMeasure (bilateral V C)) V :=
      (measurePreserving_eval_infinitePi (fun _ : Unit => V) ()).comp measurePreserving_fst
    have he (θ : Profile Unit Unit) : updateSeller θ () c = (fun _ => f θ,fun _ => c) := by
      apply Prod.ext <;> funext x <;> cases x <;> simp [updateSeller,f]
    unfold Mechanism.interimXS
    simp [he,Mechanism.xS,tsum_fintype]
    change ∫ θ,bm34_Q A (f θ) c ∂typeMeasure (bilateral V C) = _
    exact (integral_map mp.measurable.aemeasurable (hs c).aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ v,bm34_Q A v c ∂μ) mp.map_eq)

theorem bm34_weights {n : ℕ} (v w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (g : ℝ → ℝ) :
    ∫ x,g x ∂finiteLaw v w = ∑ i,w i*g (v i) := by
  classical
  unfold finiteLaw
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i).le,smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem bm34_scale {F : Measure ℝ} [IsFiniteMeasure F] {K : Set ℝ} (hp : 0<F K) (g : ℝ → ℝ) :
    (F K).toReal * (∫ x,g x ∂cond F K) = ∫ x in K,g x ∂F := by
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,←mul_assoc,
      mul_inv_cancel₀ (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).ne',one_mul]
end BilatMatch
end

section
open MeasureTheory Set ProbabilityTheory
namespace BilatMatch

theorem bm34_row_cost {F : Measure ℝ} (hf : IsFiniteSupport F) {K : Set ℝ}
    (hK : IsCap (atoms F) K) (hp : 0<F K) (τ z : ℝ → ℝ) (hτ : MonotoneOn τ (atoms F))
    (hz : ∀ c,z c ∈ Icc 0 1) :
    let C := ProbabilityTheory.cond F K
    let m := (F K).toReal * ∫ c,z c ∂C
    m ∈ Icc 0 (F K).toReal ∧ sellerCost F τ m ≤ (F K).toReal * ∫ c,τ c*z c ∂C := by
  classical
  have : IsProbabilityMeasure F := hf.1
  let C := ProbabilityTheory.cond F K
  have hc : IsFiniteSupport C := bm34_cond_finite hf hp
  have : IsProbabilityMeasure C := hc.1
  let m := (F K).toReal * ∫ c,z c ∂C
  have hi : (∫ c,z c ∂C) ≤ 1 := by
    calc ∫ c,z c ∂C ≤ ∫ _,(1:ℝ) ∂C := integral_mono (bm33_finite_integrable hc _) (integrable_const _)
          (fun x => (hz x).2)
         _ = _ := by simp
  have hab : m ∈ Icc 0 (F K).toReal :=
    ⟨mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun c => (hz c).1)),
     mul_le_of_le_one_right ENNReal.toReal_nonneg hi⟩
  have hKm : MeasurableSet K := ((bm_finite_atoms hf).1.subset hK.1).measurableSet
  let Z := K.indicator z
  have hZ (c) : Z c ∈ Icc 0 1 := by by_cases h : c ∈ K <;> simp [Z,h,hz c]
  have hm : ∫ c,Z c ∂F = m := by
    exact (integral_indicator hKm).trans (bm34_scale hp z).symm
  have HH := bm33_finite_min hf τ hτ (show m ∈ Icc 0 1 from ⟨hab.1,hab.2.trans measureReal_le_one⟩)
       Z (fun c _ => hZ c) hm
  refine ⟨hab,HH.trans_eq ?_⟩
  rw [bm34_scale hp]
  have he : (fun x => τ x*Z x) = K.indicator (fun x => τ x*z x) := by funext x; by_cases h : x ∈ K <;> simp [Z,h]
  rw [he,integral_indicator hKm]

theorem bm34_vcost_transport {F : Measure ℝ} (hf : IsFiniteSupport F) {K : Set ℝ}
    (hK : IsCap (atoms F) K) (hp : 0<F K) (α : ℝ) (z : ℝ → ℝ) :
    ∫ c,alphaVirtualCost α (cond F K) c * z c ∂cond F K = ∫ c,alphaVirtualCost α F c * z c ∂cond F K := by
  have : IsProbabilityMeasure F := hf.1
  have he := (bm_finite_atoms (bm34_cond_finite hf hp)).2
  rw [bm34_cond_atoms hp] at he
  apply integral_congr_ae
  filter_upwards [he] with c hc
  simp only [alphaVirtualCost,bm34_cond_vcost hf hK hp hc.2]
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

theorem bm34_buyer_env {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v) {α : ℝ} (ha : 0 ≤ α)
    (Q P : ℝ → ℝ) (hic : ∀ x r : ℝ,x*Q r-P r ≤ x*Q x-P x) (hir : ∀ x : ℝ,0 ≤ x*Q x-P x)
    (i : Fin n) :
    v i*Q (v i) + α*P (v i) ≤ (1+α)*v i*Q (v i) -
        α*∑ t ∈ Finset.univ.filter (· < i),(nextVal v t-v t)*Q (v t) := by
  have hu := bm6_buyer_rent_le (range v) (finite_range v) Q (fun x => x*Q x-P x)
    (fun x _ => hir x) (fun x _ r _ _ => by linarith [hic x r]) (v i) (mem_range_self i)
  rw [bm35_buyer_rent v hv] at hu
  nlinarith [mul_le_mul_of_nonneg_left hu ha]

theorem bm34_seller_env {C : Measure ℝ} (hf : IsFiniteSupport C) {α : ℝ} (ha : 0 ≤ α)
    (Q P : ℝ → ℝ) (hic : ∀ x r : ℝ,-(x*Q r)-P r ≤ -(x*Q x)-P x) (hir : ∀ x : ℝ,0 ≤ -(x*Q x)-P x) :
    ∫ c,-(c*Q c) + α*P c ∂C ≤ -(∫ c,alphaVirtualCost α C c * Q c ∂C) := by
  have : IsProbabilityMeasure C := hf.1
  rw [←bm35_finite_seller_virtual hf α Q,←integral_neg]
  apply integral_mono_ae (bm33_finite_integrable hf _) (bm33_finite_integrable hf _)
  filter_upwards [(bm_finite_atoms hf).2] with c hc
  have hu := bm6_seller_rent_le (atoms C) (bm_finite_atoms hf).1 Q (fun x => -(x*Q x)-P x)
    (fun x _ => hir x) (fun x _ r _ _ => by linarith [hic x r]) c hc
  nlinarith [mul_le_mul_of_nonneg_left hu ha]
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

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

end BilatMatch
end

section
open MeasureTheory Set ProbabilityTheory
namespace BilatMatch

theorem bm34_A_bound {α : ℝ} (ha : 0 ≤ α) {F : Measure ℝ} (hf : IsFiniteSupport F)
    (hτ : MonotoneOn (alphaVirtualCost α F) (atoms F)) {K : Set ℝ} (hK : IsCap (atoms F) K) (hp : 0<F K)
    {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v) (w : Fin n → ℝ) (hw : ∀ i,0 < w i) (hw1 : ∑ i,w i=1)
    (A : Mechanism (bilateral (finiteLaw v w) (cond F K))) (had : A.Admissible)
    (hic : A.IsBICOn (wholeLine Unit Unit)) (hir : A.IsIIROn (wholeLine Unit Unit)) :
    ∃ m ∈ massPolytope n (F K).toReal,
      (F K).toReal * (A.GFT + α*A.Rev) ≤ ∑ i,w i*massLagrangian α v (sellerCost F (alphaVirtualCost α F)) m i := by
  classical
  have : IsProbabilityMeasure F := hf.1
  let V := finiteLaw v w
  let C := cond F K
  let J := bilateral V C
  have hV : IsFiniteSupport V := (bm38_weights v w hw hw1).1
  have hC : IsFiniteSupport C := bm34_cond_finite hf hp
  have : IsProbabilityMeasure V := hV.1
  have : IsProbabilityMeasure C := hC.1
  have hJ : J.IsValid := bm34_valid V C
  let q := (F K).toReal
  let τ := alphaVirtualCost α F
  let XB := A.interimXB ()
  let XS := A.interimXS ()
  let PB := A.interimPayB ()
  let PS := A.interimPayS ()
  let Q := bm34_Q A
  let m (i : Fin n) := q*XB (v i)
  obtain ⟨hbm,hsm,hQ,hB,hS⟩ := bm34_rows (V:=V) (C:=C) A
  have hRC (i : Fin n) : m i ∈ Icc 0 q ∧ sellerCost F τ (m i) ≤ q*(∫ c,τ c*Q (v i) c ∂C) := by
    simpa only [m,XB,hB] using bm34_row_cost hf hK hp τ (Q (v i)) hτ (hQ _)
  have hmon := bm_ic_monoB A (wholeLine Unit Unit) hic ()
  refine ⟨m,⟨fun i => (hRC i).1, fun i j hij => mul_le_mul_of_nonneg_left (hmon trivial trivial (hv.monotone hij)) ENNReal.toReal_nonneg⟩,?_⟩
  have hac := bm38_lag_account hJ A had α (fun _ => bm33_finite_integrable hV _) (fun _ => bm33_finite_integrable hC _)
  change A.GFT + α*A.Rev = (∑ _ : Unit, ∫ t,t*XB t+α*PB t ∂V) + ∑ _ : Unit, ∫ t,-(t*XS t)+α*PS t ∂C at hac
  simp only [Fintype.sum_unique] at hac
  have hbuyer (i : Fin n) := bm34_buyer_env v hv ha XB PB (fun a b => hic.1 () a trivial b trivial)
    (fun a => hir.1 () a trivial) i
  have hSeller := bm34_seller_env hC ha XS PS (fun a b => hic.2 () a trivial b trivial) (fun a => hir.2 () a trivial)
  rw [bm34_vcost_transport hf hK hp] at hSeller
  have hSI : (∫ c,τ c*XS c ∂C) = ∑ i,w i*∫ c,τ c*Q (v i) c ∂C := by
    have H (c) : τ c*XS c = ∑ i, w i*(τ c*Q (v i) c) := by
      dsimp only [XS]
      rw [hS,bm34_weights v w hw,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [Q]; ring
    simp_rw [H]
    rw [integral_finsetSum _ (fun _ _ => bm33_finite_integrable hC _)]
    simp only [integral_const_mul]
  change (∫ t,-(t*XS t)+α*PS t ∂C) ≤ -(∫ c,τ c*XS c ∂C) at hSeller
  rw [hSI] at hSeller
  rw [hac,bm34_weights v w hw]
  have hstep := mul_le_mul_of_nonneg_left (add_le_add_right hSeller
    (∑ i,w i*(v i * XB (v i)+α*PB (v i)))) (show 0 ≤ q from ENNReal.toReal_nonneg)
  apply hstep.trans
  rw [mul_add,mul_neg,Finset.mul_sum,Finset.mul_sum,← sub_eq_add_neg,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hB' := mul_le_mul_of_nonneg_left (hbuyer i) (show 0≤q from ENNReal.toReal_nonneg)
  have hT := sub_le_sub hB' (hRC i).2
  have hweight := mul_le_mul_of_nonneg_left hT (hw i).le
  convert hweight using 1
  · ring
  · have hs : (∑ t ∈ Finset.univ.filter (· < i),(nextVal v t-v t)*m t) =
        q * ∑ t ∈ Finset.univ.filter (· < i),(nextVal v t-v t)*XB (v t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [m]; ring
    rw [massLagrangian,hs]
    dsimp only [m]
    ring
end BilatMatch
end

section
open MeasureTheory Set ProbabilityTheory
namespace BilatMatch
private theorem bm34_compact {n : ℕ} (q : ℝ) : IsCompact (massPolytope n q) := by
  have he : massPolytope n q = Set.Icc (0 : Fin n → ℝ) (fun _ => q) ∩ {m | Monotone m} := by
    ext m
    change ((∀i, 0 ≤ m i ∧ m i ≤ q) ∧ _) ↔ ((_ ∧ _) ∧ _)
    exact ⟨fun ⟨h,hm⟩ => ⟨⟨fun i => (h i).1,fun i => (h i).2⟩,hm⟩,
      fun ⟨⟨hl,hu⟩,hm⟩ => ⟨fun i => ⟨hl i,hu i⟩,hm⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right isClosed_monotone

theorem bm34_upper_finite (α : ℝ) (hα : 0 ≤ α) (F : Measure ℝ) (DS : Set ℝ) (τα : ℝ → ℝ)
    (hF : IsAlphaWeaklyRegular α F DS τα) (hf : IsFiniteSupport F) (κ : Set ℝ) (hκ : IsCap DS κ) (hpos : 0 < F κ)
    {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v) (w : Fin n → ℝ) (hw : ∀ ℓ, 0 < w ℓ)
    (hw1 : ∑ ℓ,w ℓ=1) :
    ∃ m ∈ massPolytope n (F κ).toReal,
      (∀ m' ∈ massPolytope n (F κ).toReal, ∑ i,w i*massLagrangian α v (sellerCost F τα) m' i ≤
        ∑ i,w i*massLagrangian α v (sellerCost F τα) m i) ∧
      ((F κ).toReal : EReal) * Valpha (bilateral (finiteLaw v w) (ProbabilityTheory.cond F κ)) α ≤
        ((∑ i,w i*massLagrangian α v (sellerCost F τα) m i : ℝ) : EReal) := by
  classical
  have : IsProbabilityMeasure F := hf.1
  rcases hF.1 with ⟨_,rfl,rfl⟩ | ⟨a,b,f,hr,_⟩
  swap
  · exact (bm_not_regular_finite hf hr).elim
  let τ := alphaVirtualCost α F
  let q := (F κ).toReal
  have hq : 0 < q := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have ht : MonotoneOn τ (atoms F) := by
    have hall (x : ℝ) (hx : x ∈ atoms F) : 0 < F (Ici x) := lt_of_lt_of_le hx
      (measure_mono (singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
    exact fun x hx y hy h => hF.2 ⟨hx,hall x hx⟩ ⟨hy,hall y hy⟩ h
  let L := fun m : Fin n → ℝ => ∑ i,w i*massLagrangian α v (sellerCost F τ) m i
  have hC := bm33_finite_continuous hf τ
  have hL : Continuous L := by
    dsimp only [L,massLagrangian]
    fun_prop
  have hn : (massPolytope n q).Nonempty := ⟨fun _ => 0,⟨fun _ => ⟨le_rfl,hq.le⟩,monotone_const⟩⟩
  obtain ⟨m,hm,hmax⟩ := (bm34_compact q).exists_isMaxOn hn hL.continuousOn
  refine ⟨m,hm,fun _ h => hmax h,?_⟩
  have hb : Valpha (bilateral (finiteLaw v w) (cond F κ)) α ≤ ((L m/q:ℝ):EReal) := by
    apply iSup₂_le
    rintro A ⟨had,hic,hir⟩
    apply EReal.coe_le_coe_iff.mpr
    apply (le_div_iff₀ hq).mpr
    rw [mul_comm]
    obtain ⟨z,hz,h⟩ := bm34_A_bound hα hf ht hκ hpos v hv w hw hw1 A had hic hir
    exact h.trans (hmax hz)
  have hh := mul_le_mul_of_nonneg_left hb (EReal.coe_nonneg.mpr hq.le)
  rw [←EReal.coe_mul] at hh
  have he : q*(L m/q) = L m := by field_simp
  rwa [he] at hh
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
open MeasureTheory Set ProbabilityTheory
open scoped NNReal
namespace BilatMatch

theorem bm34_cap_meas {l u : ℝ} {K : Set ℝ} (h : IsCap (Icc l u) K) : MeasurableSet K := by
  have ho : K.OrdConnected := ⟨fun a ha b hb x hx => h.2 b hb x
    ⟨(h.1 ha).1.trans hx.1,hx.2.trans (h.1 hb).2⟩ hx.2⟩
  exact ho.measurableSet

theorem bm34_int_cond {F : Measure ℝ} [IsFiniteMeasure F] {K : Set ℝ} (hp : 0<F K)
    {g : ℝ → ℝ} (hi : Integrable g F) : Integrable g (ProbabilityTheory.cond F K) :=
  hi.restrict.smul_measure (by simpa using hp.ne')

theorem bm34_id_reg {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hr : IsRegularIntervalLaw F l u f) :
    Integrable (fun x => x) F := by
  have : IsProbabilityMeasure F := hr.2.2.1
  apply (integrable_const (|l|+|u|)).mono' measurable_id.aestronglyMeasurable
  filter_upwards [bm_interval_ae hr] with t ht
  change |t| ≤ |l|+|u|
  exact abs_le.mpr ⟨by linarith [ht.1,neg_abs_le l,abs_nonneg u],by linarith [ht.2,abs_nonneg l,le_abs_self u]⟩

theorem bm34_gate_reg {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hr : IsRegularIntervalLaw F l u f) {α : ℝ}
    (ha : 0 ≤ α) (hreg : IsAlphaWeaklyRegular α F (Icc l u) (intervalAlphaCost α F l f))
    {K : Set ℝ} (hK : IsCap (Icc l u) K) (hp : 0<F K) (Q P : ℝ → ℝ) (hQ : Measurable Q)
    (hb : ∀ t,Q t ∈ Icc 0 1) (hP : Integrable P (cond F K))
    (hic : ∀ x r : ℝ,-(x*Q r)-P r ≤ -(x*Q x)-P x) (hir : ∀ x : ℝ,0 ≤ -(x*Q x)-P x) :
    (∫ t,-(t*Q t)+α*P t ∂cond F K) ≤ -(∫ t,intervalAlphaCost α F l f t*Q t ∂cond F K) := by
  classical
  have : IsProbabilityMeasure F := hr.2.2.1
  let C := cond F K
  have : IsProbabilityMeasure C := cond_isProbabilityMeasure hp.ne'
  let τ := intervalAlphaCost α F l f
  let Z := K.indicator Q
  have hKm := bm34_cap_meas hK
  have hZ : Measurable Z := hQ.indicator hKm
  have hZi (t) : Z t ∈ Icc 0 1 := by by_cases h : t ∈ K <;> simp [Z,h,hb t]
  have hQ' (t) : |Q t|≤1 := (abs_of_nonneg (hb t).1).trans_le (hb t).2
  have hZ' (t) : |Z t|≤1 := (abs_of_nonneg (hZi t).1).trans_le (hZi t).2
  let g := fun x => -(x*Q x)+α*P x
  have hgi : Integrable g C := ((bm33_M_integrable (bm34_int_cond hp (bm34_id_reg hr)) hQ hb).neg).add (hP.const_mul α)
  have hg : Integrable (K.indicator g) F := (integrable_indicator_iff hKm).mpr
    ((integrable_smul_measure (show (F K)⁻¹ ≠ 0 by simp) (show (F K)⁻¹ ≠ ⊤ by simpa using hp.ne')).mp hgi)
  have hgbase := bm33_M_integrable (bm34_id_reg hr) hZ hZi
  have hgrent := (bm38_expected_interval_rent hr.1 (bm_interval_ae hr) hZ zero_le_one hZ').1
  let rent := sellerRent (Icc l u) Z
  have hgn : Integrable (fun t => -((1+α)*t*Z t+α*rent t)) F := by
    have H := ((hgbase.const_mul (1+α)).add (hgrent.const_mul α)).neg
    exact H.congr (ae_of_all _ fun t => by dsimp only [Pi.neg_apply,Pi.add_apply,rent]; ring)
  have hmain : ∫ t,K.indicator g t ∂F ≤ ∫ t,-((1+α)*t*Z t+α*rent t) ∂F := by
    apply integral_mono_ae hg hgn
    filter_upwards [bm_interval_ae hr] with t ht
    change K.indicator g t ≤ -((1+α)*t*Z t+α*rent t)
    have hR (H : ℝ → ℝ): sellerRent (Icc l u) H t = ∫ x in t..u,H x := by
      rw [sellerRent,if_neg (Icc_infinite hr.1).not_finite,csSup_Icc hr.1.le]
    by_cases h : t ∈ K
    · have hbI (H : ℝ → ℝ) (hm : Measurable H) (hbound : ∀ x,|H x|≤1) : IntervalIntegrable H volume t u := by
        have : IsFiniteMeasure (volume.restrict (uIoc t u)) := isFiniteMeasure_restrict.mpr (by rw [uIoc_of_le ht.2]; exact measure_Ioc_lt_top.ne)
        apply intervalIntegrable_iff.mpr
        apply (integrable_const (μ:=volume.restrict (uIoc t u)) (1:ℝ)).mono' hm.aestronglyMeasurable
        exact ae_of_all _ hbound
      have hm : rent t ≤ sellerRent (Icc l u) Q t := by
        dsimp only [rent]; rw [hR,hR]
        apply intervalIntegral.integral_mono_on ht.2 (hbI Z hZ hZ') (hbI Q hQ hQ')
        intro x hx
        by_cases hxK : x ∈ K <;> simp [Z,hxK,(hb x).1]
      have henv := bm38_seller_IC_envelope hr.1 (q:=Q) (U:=fun c => -(c*Q c)-P c) (K:=(1:ℝ≥0))
        (fun c _ => hQ' c) (fun x _ r _ => by linarith [hic x r]) ht
      have hrle : rent t ≤ -(t*Q t)-P t := by linarith [hir u]
      simp [Z,h,g]
      nlinarith [mul_le_mul_of_nonneg_left hrle ha]
    · have hzero : rent t = 0 := by
        dsimp only [rent]; rw [hR,intervalIntegral.integral_of_le ht.2]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro x hx
        exact indicator_of_notMem (fun hxK => h (hK.2 x hxK t ht hx.1.le)) _
      simp [Z,h,hzero]
  have hvir := bm35_virtual_law hreg hZ hZ'
  change (∫ t, (1+α)*t*Z t + α*rent t ∂F) = ∫ t,τ t*Z t ∂F at hvir
  rw [integral_neg,hvir,integral_indicator hKm,←bm34_scale hp g] at hmain
  have hgate : (fun x => τ x*Z x) = K.indicator (fun x => τ x*Q x) := by
    funext x; by_cases hx : x ∈ K <;> simp [Z,hx]
  rw [hgate,integral_indicator hKm,←bm34_scale hp,←mul_neg] at hmain
  exact le_of_mul_le_mul_left hmain (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))
end BilatMatch
end

section
open MeasureTheory Set ProbabilityTheory
namespace BilatMatch

theorem bm34_reg_row {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hr : IsRegularIntervalLaw F l u f)
    {K : Set ℝ} (hK : IsCap (Icc l u) K) (hp : 0<F K) (τ z : ℝ → ℝ) (hi : Integrable τ F)
    (hτ : MonotoneOn τ (Ico l u)) (hzm : Measurable z) (hz : ∀ c,z c ∈ Icc 0 1) :
    let C := ProbabilityTheory.cond F K
    let m := (F K).toReal * ∫ c,z c ∂C
    m ∈ Icc 0 (F K).toReal ∧ sellerCost F τ m ≤ (F K).toReal * ∫ c,τ c*z c ∂C := by
  classical
  have : IsProbabilityMeasure F := hr.2.2.1
  let C := ProbabilityTheory.cond F K
  have : IsProbabilityMeasure C := cond_isProbabilityMeasure hp.ne'
  let m := (F K).toReal * ∫ c,z c ∂C
  have hzi : Integrable z C := by
    apply (integrable_const (1:ℝ)).mono' hzm.aestronglyMeasurable
    exact ae_of_all _ fun t => (abs_of_nonneg (hz t).1).trans_le (hz t).2
  have hhi : (∫ c,z c ∂C) ≤ 1 := by
    calc ∫ c,z c ∂C ≤ ∫ _,(1:ℝ) ∂C := integral_mono hzi (integrable_const _) (fun x => (hz x).2)
         _ = _ := by simp
  have hab : m ∈ Icc 0 (F K).toReal :=
    ⟨mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun c => (hz c).1)),
     mul_le_of_le_one_right ENNReal.toReal_nonneg hhi⟩
  have hKm := bm34_cap_meas hK
  let Z := K.indicator z
  have hZ (c) : Z c ∈ Icc 0 1 := by by_cases h : c ∈ K <;> simp [Z,h,hz c]
  have hm : ∫ c,Z c ∂F = m := (integral_indicator hKm).trans (bm34_scale hp z).symm
  have HH := bm33_reg_min hr hi hτ (show m ∈ Icc 0 1 from ⟨hab.1,hab.2.trans measureReal_le_one⟩)
       Z (hzm.indicator hKm) hZ hm
  refine ⟨hab,HH.trans_eq ?_⟩
  rw [bm34_scale hp]
  have he : (fun x => τ x*Z x) = K.indicator (fun x => τ x*z x) := by funext x; by_cases h : x ∈ K <;> simp [Z,h]
  rw [he,integral_indicator hKm]

end BilatMatch
end

section
open MeasureTheory Set ProbabilityTheory
namespace BilatMatch

theorem bm34_A_reg {α : ℝ} (ha : 0 ≤ α) {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hr : IsRegularIntervalLaw F l u f)
    (hreg : IsAlphaWeaklyRegular α F (Icc l u) (intervalAlphaCost α F l f))
    (hτ : MonotoneOn (intervalAlphaCost α F l f) (Ico l u)) {K : Set ℝ} (hK : IsCap (Icc l u) K) (hp : 0<F K)
    {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v) (w : Fin n → ℝ) (hw : ∀ i,0 < w i) (hw1 : ∑ i,w i=1)
    (A : Mechanism (bilateral (finiteLaw v w) (cond F K))) (had : A.Admissible)
    (hic : A.IsBICOn (wholeLine Unit Unit)) (hir : A.IsIIROn (wholeLine Unit Unit)) :
    ∃ m ∈ massPolytope n (F K).toReal,
      (F K).toReal * (A.GFT + α*A.Rev) ≤ ∑ i,w i*massLagrangian α v (sellerCost F (intervalAlphaCost α F l f)) m i := by
  classical
  have : IsProbabilityMeasure F := hr.2.2.1
  let V := finiteLaw v w
  let C := cond F K
  let J := bilateral V C
  have hV : IsFiniteSupport V := (bm38_weights v w hw hw1).1
  have : IsProbabilityMeasure V := hV.1
  have : IsProbabilityMeasure C := cond_isProbabilityMeasure hp.ne'
  have hJ : J.IsValid := bm34_valid V C
  let q := (F K).toReal
  let τ := intervalAlphaCost α F l f
  let XB := A.interimXB ()
  let XS := A.interimXS ()
  let PB := A.interimPayB ()
  let PS := A.interimPayS ()
  let Q := bm34_Q A
  let m (i : Fin n) := q*XB (v i)
  obtain ⟨hbm,hsm,hQ,hB,hS⟩ := bm34_rows (V:=V) (C:=C) A
  have hiτ : Integrable τ F := bm33_reg_tau hr α
  have hiτC : Integrable τ C := bm34_int_cond hp hiτ
  have hRC (i : Fin n) : m i ∈ Icc 0 q ∧ sellerCost F τ (m i) ≤ q*(∫ c,τ c*Q (v i) c ∂C) := by
    simpa only [m,XB,hB] using bm34_reg_row hr hK hp τ (Q (v i)) hiτ hτ (hbm _) (hQ _)
  have hmon := bm_ic_monoB A (wholeLine Unit Unit) hic ()
  refine ⟨m,⟨fun i => (hRC i).1, fun i j hij => mul_le_mul_of_nonneg_left (hmon trivial trivial (hv.monotone hij)) ENNReal.toReal_nonneg⟩,?_⟩
  have hac := bm38_lag_account hJ A had α (fun _ => bm33_finite_integrable hV _) (fun _ => bm34_int_cond hp (bm34_id_reg hr))
  change A.GFT + α*A.Rev = (∑ _ : Unit, ∫ t,t*XB t+α*PB t ∂V) + ∑ _ : Unit, ∫ t,-(t*XS t)+α*PS t ∂C at hac
  simp only [Fintype.sum_unique] at hac
  have hbuyer (i : Fin n) := bm34_buyer_env v hv ha XB PB (fun a b => hic.1 () a trivial b trivial)
    (fun a => hir.1 () a trivial) i
  have hXB (c) : XS c ∈ Icc 0 1 := by
    dsimp only [XS]; rw [hS]
    refine ⟨integral_nonneg (fun v => (hQ v c).1),?_⟩
    calc (∫ v,bm34_Q A v c ∂V) ≤ ∫ _,(1:ℝ) ∂V := integral_mono (bm33_finite_integrable hV _) (integrable_const _) (fun v => (hQ v c).2)
         _ = _ := by simp
  have hSeller := bm34_gate_reg hr ha hreg hK hp XS PS (bm38_interimS_meas A hJ ()) hXB
    ((bm38_int_pay hJ A had).2 ()) (fun a b => hic.2 () a trivial b trivial) (fun a => hir.2 () a trivial)
  have hSI : (∫ c,τ c*XS c ∂C) = ∑ i,w i*∫ c,τ c*Q (v i) c ∂C := by
    have H (c) : τ c*XS c = ∑ i, w i*(τ c*Q (v i) c) := by
      dsimp only [XS]
      rw [hS,bm34_weights v w hw,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [Q]; ring
    simp_rw [H]
    rw [integral_finsetSum _ (fun i _ => (bm33_M_integrable hiτC (hbm (v i)) (hQ (v i))).const_mul (w i))]
    simp only [integral_const_mul]
    rfl
  change (∫ t,-(t*XS t)+α*PS t ∂C) ≤ -(∫ c,τ c*XS c ∂C) at hSeller
  rw [hSI] at hSeller
  rw [hac,bm34_weights v w hw]
  have hstep := mul_le_mul_of_nonneg_left (add_le_add_right hSeller
    (∑ i,w i*(v i * XB (v i)+α*PB (v i)))) (show 0 ≤ q from ENNReal.toReal_nonneg)
  apply hstep.trans
  rw [mul_add,mul_neg,Finset.mul_sum,Finset.mul_sum,← sub_eq_add_neg,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hB' := mul_le_mul_of_nonneg_left (hbuyer i) (show 0≤q from ENNReal.toReal_nonneg)
  have hT := sub_le_sub hB' (hRC i).2
  have hweight := mul_le_mul_of_nonneg_left hT (hw i).le
  convert hweight using 1
  · ring
  · have hs : (∑ t ∈ Finset.univ.filter (· < i),(nextVal v t-v t)*m t) =
        q * ∑ t ∈ Finset.univ.filter (· < i),(nextVal v t-v t)*XB (v t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [m]; ring
    rw [massLagrangian,hs]
    dsimp only [m]
    ring
end BilatMatch
end

section
open Set MeasureTheory ProbabilityTheory
namespace BilatMatch
private theorem bm34_compact_reg {n : ℕ} (q : ℝ) : IsCompact (massPolytope n q) := by
  have he : massPolytope n q = Set.Icc (0 : Fin n → ℝ) (fun _ => q) ∩ {m | Monotone m} := by
    ext m
    change ((∀i, 0 ≤ m i ∧ m i ≤ q) ∧ _) ↔ ((_ ∧ _) ∧ _)
    exact ⟨fun ⟨h,hm⟩ => ⟨⟨fun i => (h i).1,fun i => (h i).2⟩,hm⟩,
      fun ⟨⟨hl,hu⟩,hm⟩ => ⟨fun i => ⟨hl i,hu i⟩,hm⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right isClosed_monotone

theorem bm34_upper_reg (α : ℝ) (hα : 0 ≤ α) (F : Measure ℝ) (DS : Set ℝ) (τα : ℝ → ℝ)
    (hF : IsAlphaWeaklyRegular α F DS τα) {l u : ℝ} {f : ℝ → ℝ} (hr : IsRegularIntervalLaw F l u f)
    (hds : DS=Icc l u) (htau : τα=intervalAlphaCost α F l f) (κ : Set ℝ) (hκ : IsCap DS κ) (hpos : 0 < F κ)
    {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v) (w : Fin n → ℝ) (hw : ∀ ℓ, 0 < w ℓ)
    (hw1 : ∑ ℓ,w ℓ=1) :
    ∃ m ∈ massPolytope n (F κ).toReal,
      (∀ m' ∈ massPolytope n (F κ).toReal, ∑ i,w i*massLagrangian α v (sellerCost F τα) m' i ≤
        ∑ i,w i*massLagrangian α v (sellerCost F τα) m i) ∧
      ((F κ).toReal : EReal) * Valpha (bilateral (finiteLaw v w) (ProbabilityTheory.cond F κ)) α ≤
        ((∑ i,w i*massLagrangian α v (sellerCost F τα) m i : ℝ) : EReal) := by
  classical
  subst DS τα
  have : IsProbabilityMeasure F := hr.2.2.1
  let τ := intervalAlphaCost α F l f
  let q := (F κ).toReal
  have hq : 0 < q := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have ht : MonotoneOn τ (Ico l u) := by
    have hall (x : ℝ) (hx : x ∈ Ico l u) : 0 < F (Ici x) := lt_of_lt_of_le
      (bm33_interval_mass_pos hr hx.1 hx.2 (le_rfl : u ≤ u)) (measure_mono (fun _ hy => hy.1.le))
    exact fun x hx y hy h => hF.2 ⟨⟨hx.1,hx.2.le⟩,hall x hx⟩ ⟨⟨hy.1,hy.2.le⟩,hall y hy⟩ h
  let L := fun m : Fin n → ℝ => ∑ i,w i*massLagrangian α v (sellerCost F τ) m i
  have hC := bm33_reg_continuous hr (bm33_reg_tau hr α)
  have hL : Continuous L := by
    dsimp only [L,massLagrangian]
    fun_prop
  have hn : (massPolytope n q).Nonempty := ⟨fun _ => 0,⟨fun _ => ⟨le_rfl,hq.le⟩,monotone_const⟩⟩
  obtain ⟨m,hm,hmax⟩ := (bm34_compact_reg q).exists_isMaxOn hn hL.continuousOn
  refine ⟨m,hm,fun _ h => hmax h,?_⟩
  have hb : Valpha (bilateral (finiteLaw v w) (cond F κ)) α ≤ ((L m/q:ℝ):EReal) := by
    apply iSup₂_le
    rintro A ⟨had,hic,hir⟩
    apply EReal.coe_le_coe_iff.mpr
    apply (le_div_iff₀ hq).mpr
    rw [mul_comm]
    obtain ⟨z,hz,h⟩ := bm34_A_reg hα hr hF ht hκ hpos v hv w hw hw1 A had hic hir
    exact h.trans (hmax hz)
  have hh := mul_le_mul_of_nonneg_left hb (EReal.coe_nonneg.mpr hq.le)
  rw [←EReal.coe_mul] at hh
  have he : q*(L m/q) = L m := by field_simp
  rwa [he] at hh
end BilatMatch
end

section
open MeasureTheory BilatMatch Set

theorem solution (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (F : Measure ℝ) (DS : Set ℝ)
    (τα : ℝ → ℝ) (hF : IsAlphaWeaklyRegular α F DS τα) {n : ℕ} (v : Fin n → ℝ)
    (hv : StrictMono v)
    (hbil : ∀ w : Fin n → ℝ, (∀ ℓ, 0 < w ℓ) → ∑ ℓ, w ℓ = 1 → ∀ κ : Set ℝ, IsCap DS κ →
      0 < F κ →
      ((β * (FB (bilateral (finiteLaw v w) (ProbabilityTheory.cond F κ))).toReal : ℝ) : EReal) ≤
        Valpha (bilateral (finiteLaw v w) (ProbabilityTheory.cond F κ)) α) :
    ∃ z : Set ℝ → ℝ → ℝ → ℝ, IsCapCompatible (Set.range v) DS z ∧
      ∀ κ : Set ℝ, IsCap DS κ → ∀ ℓ : Fin n,
        β * ∫ c in κ, max (v ℓ - c) 0 ∂F ≤ typewise α (Set.range v) DS F (z κ) (v ℓ) := by
  classical
  have : IsProbabilityMeasure F := by
    rcases hF.1 with ⟨hf,_,_⟩ | ⟨_,_,_,hf,_,_⟩
    · exact hf.1
    · exact hf.2.2.1
  let Cap := {κ : Set ℝ // IsCap DS κ}
  let q (c : Cap) := (F c.val).toReal
  let b (c : Cap) (i : Fin n) := β * ∫ x in c.val, max (v i - x) 0 ∂F
  have hq (c : Cap) : q c ∈ Icc 0 1 := ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩
  have hN : IsNaturalDomain F DS := by
    rcases hF.1 with ⟨hf,h,_⟩ | ⟨l,u,f,hf,h,_⟩
    · exact Or.inl ⟨hf,h⟩
    · exact Or.inr ⟨l,u,f,hf,h⟩
  obtain ⟨K,hK⟩ := bm38_bounded (bm38_natural_aux hN)
  have hInt (i : Fin n) : Integrable (fun x => max (v i-x) 0) F := by
    apply (integrable_const (|v i|+|K|)).mono' (by fun_prop)
    filter_upwards [mem_ae_iff.mpr hK] with x hx
    change |max (v i-x) 0| ≤ |v i|+|K|
    rw [abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · linarith [(show -K ≤ x from hx.1),le_abs_self K,le_abs_self (v i)]
    · positivity
  have hb : Monotone b := by
    intro c d hcd i
    apply mul_le_mul_of_nonneg_left _ hβ
    exact setIntegral_mono_set (hInt i).integrableOn (ae_of_all _ fun _ => le_max_right _ _) (Filter.Eventually.of_forall hcd)
  obtain ⟨_,_,hcont,hconv,_⟩ := bm33_direct α hα F DS τα hF
  have hw (c : Cap) (w : Fin n → ℝ) (hwp : ∀ i, 0 < w i) (hw1 : ∑ i,w i=1) :
      ∃ m ∈ massPolytope n (q c), ∑ i,w i*b c i ≤ ∑ i,w i*massLagrangian α v (sellerCost F τα) m i := by
    by_cases hp : 0 < F c.val
    · have HU : ∃ m ∈ massPolytope n (F c.val).toReal,
          (((F c.val).toReal:ℝ):EReal) * Valpha (bilateral (finiteLaw v w) (ProbabilityTheory.cond F c.val)) α ≤
            ((∑ i, w i*massLagrangian α v (sellerCost F τα) m i : ℝ):EReal) := by
        rcases hF.1 with ⟨hf,_,_⟩ | ⟨l,u,f,hr,hds,htau⟩
        · obtain ⟨m,hm,_,h⟩ := bm34_upper_finite α hα F DS τα hF hf c.val c.property hp v hv w hwp hw1
          exact ⟨m,hm,h⟩
        · obtain ⟨m,hm,_,h⟩ := bm34_upper_reg α hα F DS τα hF hr hds htau c.val c.property hp v hv w hwp hw1
          exact ⟨m,hm,h⟩
      obtain ⟨m,hmp,heq⟩ := HU
      refine ⟨m,hmp,?_⟩
      have hG := bm35_fb_cond hF v w hwp hw1 c.val hp
      have hB := hbil w hwp hw1 c.val c.property hp
      have hmul := mul_le_mul_of_nonneg_left hB
        (show (0 : EReal) ≤ ((F c.val).toReal : EReal) from EReal.coe_nonneg.mpr ENNReal.toReal_nonneg)
      have hfinal := hmul.trans heq
      rw [←EReal.coe_mul,EReal.coe_le_coe_iff] at hfinal
      calc
        ∑ i,w i*b c i = β * ∑ i,w i * ∫ x in c.val,max (v i-x) 0 ∂F := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by dsimp [b]; ring
        _ = _ := by rw [←hG]; ring
        _ ≤ _ := hfinal
    · have hzero : F c.val = 0 := le_antisymm (le_of_not_gt hp) (bot_le)
      have hc0 (x : ℝ) : cutoffAlloc F 0 x = 0 := by
        unfold cutoffAlloc
        split_ifs with h h'
        · have hn : (0-(F (Iio x)).toReal)/(F {x}).toReal ≤ 0 := div_nonpos_of_nonpos_of_nonneg
             (by simp) ENNReal.toReal_nonneg
          rw [max_eq_left hn]; norm_num
        · exact False.elim (not_lt_of_ge ENNReal.toReal_nonneg h')
        · rfl
      refine ⟨fun _ => 0,⟨fun _ => ⟨le_rfl,(hq c).1⟩,monotone_const⟩,?_⟩
      simp [b, Measure.restrict_eq_zero.mpr hzero, massLagrangian,sellerCost,hc0]
  obtain ⟨m,hm,hall⟩ := bm35_coordinated α hα v hv.monotone _ hcont hconv q hq b hb hw
  exact bm35_direct_realize α hα v hv F DS τα hF b m hm hall
end
