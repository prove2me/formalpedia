-- Prove2me | solution 1 for BilatMatch.theorem_3_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T14:23:12.155547+00:00
-- url     : https://prove2.me/submissions/311106aa-10c6-4fdf-a0f9-ec3cf403f7e5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_68.hex_84.Thm_BilatMatch_lemma_3_3
import Theorems.hex_84.hex_04.Thm_BilatMatch_lemma_3_4
import Mathlib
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
open Set MeasureTheory
namespace BilatMatch

theorem bm35_realize {n : ℕ} (α : ℝ) (hα : 0 ≤ α) (v : Fin n → ℝ) (hv : StrictMono v)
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
  obtain ⟨hc,hnested,_,_,hsupp⟩ := lemma_3_3 α hα F DS τ hF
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
  obtain ⟨_,_,hcont,hconv,_⟩ := lemma_3_3 α hα F DS τα hF
  have hw (c : Cap) (w : Fin n → ℝ) (hwp : ∀ i, 0 < w i) (hw1 : ∑ i,w i=1) :
      ∃ m ∈ massPolytope n (q c), ∑ i,w i*b c i ≤ ∑ i,w i*massLagrangian α v (sellerCost F τα) m i := by
    by_cases hp : 0 < F c.val
    · obtain ⟨m,hmp,_,heq⟩ := lemma_3_4 α hα F DS τα hF c.val c.property hp v hv w hwp hw1
      refine ⟨m,hmp,?_⟩
      have hG := bm35_fb_cond hF v w hwp hw1 c.val hp
      have hB := hbil w hwp hw1 c.val c.property hp
      have hmul := mul_le_mul_of_nonneg_left hB
        (show (0 : EReal) ≤ ((F c.val).toReal : EReal) from EReal.coe_nonneg.mpr ENNReal.toReal_nonneg)
      rw [heq,←EReal.coe_mul,EReal.coe_le_coe_iff] at hmul
      calc
        ∑ i,w i*b c i = β * ∑ i,w i * ∫ x in c.val,max (v i-x) 0 ∂F := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by dsimp [b]; ring
        _ = _ := by rw [←hG]; ring
        _ ≤ _ := hmul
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
  exact bm35_realize α hα v hv F DS τα hF b m hm hall
end
