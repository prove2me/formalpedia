-- Prove2me | solution 1 for CEPolytopeHard.claim_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:15:03.294512+00:00
-- url     : https://prove2.me/submissions/cd01217b-3949-44b0-b9a3-47854a0a2cab

import Mathlib
import Definitions.hex_ee.hex_61.Def_CEPolytopeHard_IsConvexEFP
import Definitions.hex_a4.hex_c3.Def_CEPolytopeHard_IsFixedSet
import Definitions.hex_95.hex_67.Def_CEPolytopeHard_liftG
import Theorems.hex_3f.hex_f7.Thm_CEPolytopeHard_Red_claim_4_2_fs
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace CEPolytopeHard.K33
open CEPolytopeHard
noncomputable def pr {ι : Type} [Fintype ι] (a v : ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ l, a l * v l
theorem nnorm_nonneg' {ι : Type} [Fintype ι] (v : ι → ℝ) : 0 ≤ nnorm v := Real.sqrt_nonneg _
theorem nnorm_sq' {ι : Type} [Fintype ι] (v : ι → ℝ) :
    nnorm v ^ 2 = (1 / (Fintype.card ι : ℝ)) * ∑ l, v l ^ 2 := by
  unfold nnorm
  rw [Real.sq_sqrt]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => sq_nonneg _)
theorem nnorm_smul' {ι : Type} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    nnorm (c • v) = |c| * nnorm v := by
  unfold nnorm
  have : (1 / (Fintype.card ι : ℝ)) * ∑ l, (c • v) l ^ 2 =
      c ^ 2 * ((1 / (Fintype.card ι : ℝ)) * ∑ l, v l ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
theorem nnorm_sub_comm' {ι : Type} [Fintype ι] (v w : ι → ℝ) :
    nnorm (v - w) = nnorm (w - v) := by
  have : v - w = (-1 : ℝ) • (w - v) := by funext l; simp
  rw [this, nnorm_smul']; simp
theorem pr_le_mul {ι : Type} [Fintype ι] (a v : ι → ℝ) : pr a v ≤ nnorm a * nnorm v := by
  unfold pr nnorm
  rw [← Real.sqrt_mul (mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => sq_nonneg _))]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a v
  have hD : 0 ≤ (1 / (Fintype.card ι : ℝ)) ^ 2 := sq_nonneg _
  calc ((1 / (Fintype.card ι : ℝ)) * ∑ l, a l * v l) ^ 2
      = (1 / (Fintype.card ι : ℝ)) ^ 2 * (∑ l, a l * v l) ^ 2 := by ring
    _ ≤ (1 / (Fintype.card ι : ℝ)) ^ 2 * ((∑ l, a l ^ 2) * ∑ l, v l ^ 2) :=
        mul_le_mul_of_nonneg_left h hD
    _ = _ := by ring
theorem pr_le {ι : Type} [Fintype ι] (a v : ι → ℝ) (ha : nnorm a ≤ 1) : pr a v ≤ nnorm v := by
  have := pr_le_mul a v
  have h0 := nnorm_nonneg' v
  nlinarith
theorem pr_sub {ι : Type} [Fintype ι] (a v w : ι → ℝ) : pr a (v - w) = pr a v - pr a w := by
  unfold pr; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem pr_add {ι : Type} [Fintype ι] (a v w : ι → ℝ) : pr a (v + w) = pr a v + pr a w := by
  unfold pr; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem pr_lin_right {ι : Type} [Fintype ι] (s t : ℝ) (a v w : ι → ℝ) :
    pr a (s • v + t • w) = s * pr a v + t * pr a w := by
  unfold pr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => by ring
theorem pr_zero_right {ι : Type} [Fintype ι] (a : ι → ℝ) : pr a 0 = 0 := by
  unfold pr; simp
theorem pr_zero_left {ι : Type} [Fintype ι] (v : ι → ℝ) : pr 0 v = 0 := by
  unfold pr; simp
theorem pr_lin_left {ι : Type} [Fintype ι] (s t : ℝ) (a b v : ι → ℝ) :
    pr (s • a + t • b) v = s * pr a v + t * pr b v := by
  unfold pr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  ring
theorem pr_sum_right {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℝ) (w : κ → ℝ)
    (u : κ → ι → ℝ) : pr a (∑ j, w j • u j) = ∑ j, w j * pr a (u j) := by
  unfold pr
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
theorem pr_self {ι : Type} [Fintype ι] (v : ι → ℝ) : pr ((nnorm v)⁻¹ • v) v = nnorm v := by
  have h : pr ((nnorm v)⁻¹ • v) v = (nnorm v)⁻¹ * nnorm v ^ 2 := by
    rw [nnorm_sq']; unfold pr
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, sq]; ring
  rw [h]
  rcases eq_or_ne (nnorm v) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp
theorem nnorm_normalize_le {ι : Type} [Fintype ι] (v : ι → ℝ) : nnorm ((nnorm v)⁻¹ • v) ≤ 1 := by
  rw [nnorm_smul', abs_inv, abs_of_nonneg (nnorm_nonneg' v)]
  rcases eq_or_ne (nnorm v) 0 with h0 | h0
  · rw [h0]; simp
  · rw [inv_mul_cancel₀ h0]
theorem nnorm_le_one_iff {ι : Type} [Fintype ι] (a : ι → ℝ) :
    nnorm a ≤ 1 ↔ (1 / (Fintype.card ι : ℝ)) * ∑ l, a l ^ 2 ≤ 1 := by
  unfold nnorm; rw [Real.sqrt_le_one]
theorem weightsDist_apply {ι : Type} [Fintype ι] (S : Finset (ι → ℝ)) (w : S → ℝ) (x : S) :
    weightsDist S w (x : ι → ℝ) = w x := by
  unfold weightsDist
  rw [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    rw [Finsupp.single_apply, if_neg]
    intro h; exact hy (Subtype.ext h)
  · simp
theorem weightsDist_apply_of_not_mem {ι : Type} [Fintype ι] (S : Finset (ι → ℝ)) (w : S → ℝ)
    (z : ι → ℝ) (hz : z ∉ S) : weightsDist S w z = 0 := by
  unfold weightsDist
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Finsupp.single_apply, if_neg]
  intro h; exact hz (h ▸ y.2)
theorem weightsDist_support {ι : Type} [Fintype ι] (S : Finset (ι → ℝ)) (w : S → ℝ) :
    (weightsDist S w).support ⊆ S := by
  intro z hz
  by_contra h
  exact (Finsupp.mem_support_iff.mp hz) (weightsDist_apply_of_not_mem S w z h)
theorem weightsDist_sum {ι : Type} [Fintype ι] (S : Finset (ι → ℝ)) (w : S → ℝ)
    (g : (ι → ℝ) → ℝ) :
    ∑ z ∈ (weightsDist S w).support, weightsDist S w z * g z = ∑ x : S, w x * g x := by
  rw [Finset.sum_subset (weightsDist_support S w)]
  · rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [weightsDist_apply]
  · intro z _ hz
    rw [Finsupp.notMem_support_iff.mp hz, zero_mul]
theorem part2 {ι : Type} [Fintype ι] (X : Set (ι → ℝ)) (hXc : Convex ℝ X)
    (f : (ι → ℝ) → ι → ℝ) (hfX : Set.MapsTo f X X) (ε : ℝ)
    (S : Finset (ι → ℝ)) (P : Matrix S S ℝ) (w : S → ℝ) (h : IsFixedSetWith X f ε S P w) :
    IsConvexEFP X f ε (weightsDist S w) := by
  obtain ⟨hSX, ⟨hP0, hP1⟩, ⟨hw0, hw1, hwst⟩, hfix⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ S
    · have := weightsDist_apply S w ⟨z, hz⟩
      simp only at this; rw [this]; exact hw0 _
    · rw [weightsDist_apply_of_not_mem S w z hz]
  · have := weightsDist_sum S w (fun _ => 1)
    simp only [mul_one] at this
    unfold Finsupp.sum; rw [this, hw1]
  · exact fun z hz => hSX (weightsDist_support S w hz)
  · intro Q hQ hQL
    rw [weightsDist_sum S w (fun z => Q z - Q (f z))]
    have hfS : ∀ y : S, f y ∈ X := fun y => hfX (hSX y.2)
    have hmem : ∀ x : S, ∑ y : S, P x y • f y ∈ X := fun x =>
      hXc.sum_mem (fun y _ => hP0 x y) (hP1 x) (fun y _ => hfS y)
    have hst : ∑ x : S, w x * Q (f x) = ∑ x : S, w x * ∑ y : S, P x y * Q (f y) := by
      calc ∑ x : S, w x * Q (f x) = ∑ y : S, (∑ x : S, w x * P x y) * Q (f y) := by
            refine Finset.sum_congr rfl fun y _ => ?_; rw [hwst y]
        _ = _ := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hJ : ∀ x : S, Q (∑ y : S, P x y • f y) ≤ ∑ y : S, P x y * Q (f y) := by
      intro x
      have := hQ.map_sum_le (t := Finset.univ) (w := fun y => P x y) (p := fun y => f y)
        (fun y _ => hP0 x y) (hP1 x) (fun y _ => hfS y)
      simpa [smul_eq_mul] using this
    calc ∑ x : S, w x * (Q x - Q (f x))
        = ∑ x : S, w x * Q x - ∑ x : S, w x * ∑ y : S, P x y * Q (f y) := by
          rw [← hst, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x : S, w x * Q x - ∑ x : S, w x * Q (∑ y : S, P x y • f y) := by
          apply sub_le_sub_left
          exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hJ x) (hw0 x)
      _ = ∑ x : S, w x * (Q x - Q (∑ y : S, P x y • f y)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x : S, w x * nnorm ((x : ι → ℝ) - ∑ y : S, P x y • f y) := by
          gcongr with x
          · exact hw0 x
          · exact le_trans (le_abs_self _) (hQL _ (hSX x.2) _ (hmem x))
      _ ≤ ε := hfix
section part1
variable {ι : Type} [Fintype ι] (X : Set (ι → ℝ)) (F : (ι → ℝ) → ι → ℝ) (ε : ℝ)
  (μ : (ι → ℝ) →₀ ℝ)
noncomputable def lag (W : μ.support → μ.support → ℝ) (y : (μ.support → ι → ℝ) × (μ.support → ℝ)) : ℝ :=
  ∑ i : μ.support, ∑ j : μ.support,
      W i j * (pr (y.1 i) ((i : ι → ℝ) - F (j : ι → ℝ)) + y.2 j) -
    ∑ j : μ.support, y.2 j * μ j
def XW : Set (μ.support → μ.support → ℝ) :=
  {W | (∀ i j, 0 ≤ W i j) ∧ ∀ i, ∑ j, W i j = μ i}
def YY : Set ((μ.support → ι → ℝ) × (μ.support → ℝ)) :=
  {y | ∀ i, (1 / (Fintype.card ι : ℝ)) * ∑ l, y.1 i l ^ 2 ≤ 1}
theorem lag_affine_W (W V : μ.support → μ.support → ℝ) (y) (a b : ℝ) (hab : a + b = 1) :
    lag F μ (a • W + b • V) y = a * lag F μ W y + b * lag F μ V y := by
  unfold lag
  have h1 : ∀ i j : μ.support, (a • W + b • V) i j *
      (pr (y.1 i) ((i : ι → ℝ) - F (j : ι → ℝ)) + y.2 j) =
      a * (W i j * (pr (y.1 i) ((i : ι → ℝ) - F (j : ι → ℝ)) + y.2 j)) +
        b * (V i j * (pr (y.1 i) ((i : ι → ℝ) - F (j : ι → ℝ)) + y.2 j)) := by
    intro i j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination (∑ j : μ.support, y.2 j * μ j) * hab
theorem lag_lin_y (W : μ.support → μ.support → ℝ) (y z) (a b : ℝ) :
    lag F μ W (a • y + b • z) = a * lag F μ W y + b * lag F μ W z := by
  unfold lag
  have h1 : ∀ i j : μ.support, W i j *
      (pr ((a • y + b • z).1 i) ((i : ι → ℝ) - F (j : ι → ℝ)) + (a • y + b • z).2 j) =
      a * (W i j * (pr (y.1 i) ((i : ι → ℝ) - F (j : ι → ℝ)) + y.2 j)) +
        b * (W i j * (pr (z.1 i) ((i : ι → ℝ) - F (j : ι → ℝ)) + z.2 j)) := by
    intro i j
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, pr_lin_left, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ j : μ.support, (a • y + b • z).2 j * μ j = a * (y.2 j * μ j) + b * (z.2 j * μ j) := by
    intro j; simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
theorem lag_cont_W (y) : Continuous fun W : μ.support → μ.support → ℝ => lag F μ W y := by
  unfold lag; fun_prop
theorem lag_cont_y (W : μ.support → μ.support → ℝ) :
    Continuous fun y : (μ.support → ι → ℝ) × (μ.support → ℝ) => lag F μ W y := by
  unfold lag pr; fun_prop
theorem XW_convex : Convex ℝ (XW μ) := by
  intro W hW V hV a b ha hb hab
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hW.1 i j; have := hV.1 i j; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hW.2 i, hV.2 i]
    rw [← add_mul, hab, one_mul]
theorem XW_closed : IsClosed (XW μ) := by
  have : XW μ = (⋂ i, ⋂ j, {W : μ.support → μ.support → ℝ | 0 ≤ W i j}) ∩
      ⋂ i, {W | ∑ j, W i j = μ i} := by
    ext W; simp [XW]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    (isClosed_iInter fun i => ?_)
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_eq (by fun_prop) continuous_const
theorem YY_convex : Convex ℝ (YY (ι := ι) μ) := by
  intro y hy z hz a b ha hb hab i
  have h1 := hy i; have h2 := hz i
  simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hpt : ∀ l, (a * y.1 i l + b * z.1 i l) ^ 2 ≤ a * y.1 i l ^ 2 + b * z.1 i l ^ 2 := by
    intro l
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [sq_nonneg (y.1 i l - z.1 i l), mul_nonneg ha hb]
  have hD : 0 ≤ (1 / (Fintype.card ι : ℝ)) := by positivity
  calc (1 / (Fintype.card ι : ℝ)) * ∑ l, (a * y.1 i l + b * z.1 i l) ^ 2
      ≤ (1 / (Fintype.card ι : ℝ)) * ∑ l, (a * y.1 i l ^ 2 + b * z.1 i l ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hpt l) hD
    _ = a * ((1 / (Fintype.card ι : ℝ)) * ∑ l, y.1 i l ^ 2) +
          b * ((1 / (Fintype.card ι : ℝ)) * ∑ l, z.1 i l ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by rw [mul_one, mul_one, hab]
variable {X F ε μ}
theorem claimA (hXc : Convex ℝ X) (hEFP : IsConvexEFP X F ε μ) (y) (hy : y ∈ YY (ι := ι) μ) :
    ∃ W ∈ XW μ, lag F μ W y ≤ ε := by
  obtain ⟨hnn, hsum, hsupp, hQ⟩ := hEFP
  have hne : (Finset.univ : Finset μ.support).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    by_contra h
    rw [not_nonempty_iff] at h
    have : μ.support = ∅ := by
      ext z; constructor
      · intro hz; exact (h.false ⟨z, hz⟩).elim
      · simp
    unfold Finsupp.sum at hsum; rw [this] at hsum; simp at hsum
  set c : μ.support → μ.support → ℝ := fun i j => pr (y.1 i) ((i : ι → ℝ) - F j) + y.2 j with hc
  have hmin : ∀ i, ∃ j, ∀ j', c i j ≤ c i j' := by
    intro i
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (c i) hne
    exact ⟨j, fun j' => hj j' (Finset.mem_univ _)⟩
  choose js hjs using hmin
  set b : μ.support → ℝ := fun i => c i (js i) with hb
  let W : μ.support → μ.support → ℝ := fun i j => if j = js i then μ i else 0
  have hW : W ∈ XW μ := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [W]; split_ifs
      · exact hnn _
      · exact le_rfl
    · simp [W]
  refine ⟨W, hW, ?_⟩
  have hlag : lag F μ W y = ∑ i : μ.support, μ i * (b i - y.2 i) := by
    unfold lag
    have : ∀ i : μ.support, ∑ j : μ.support,
        W i j * (pr (y.1 i) ((i : ι → ℝ) - F (j : ι → ℝ)) + y.2 j) = μ i * b i := by
      intro i
      simp only [W, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hb, hc]
    rw [Finset.sum_congr rfl fun i _ => this i]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hlag]
  let Q : (ι → ℝ) → ℝ := fun z => Finset.univ.sup' hne (fun i => b i + pr (y.1 i) (z - i))
  have hQx : ∀ i : μ.support, b i ≤ Q i := by
    intro i
    calc b i = b i + pr (y.1 i) ((i : ι → ℝ) - i) := by rw [sub_self, pr_zero_right, add_zero]
      _ ≤ Q i := Finset.le_sup' (fun i' => b i' + pr (y.1 i') ((i : ι → ℝ) - i')) (Finset.mem_univ i)
  have hQf : ∀ j : μ.support, Q (F j) ≤ y.2 j := by
    intro j
    refine Finset.sup'_le _ _ fun i _ => ?_
    have h1 := hjs i j
    have : pr (y.1 i) (F (j : ι → ℝ) - i) = - pr (y.1 i) ((i : ι → ℝ) - F j) := by
      rw [pr_sub, pr_sub]; ring
    rw [this]
    simp only [hb, hc] at h1 ⊢
    linarith
  have hQconv : ConvexOn ℝ X Q := by
    refine ⟨hXc, fun z _ w _ s t hs ht hst => ?_⟩
    refine Finset.sup'_le _ _ fun i _ => ?_
    have e : s • z + t • w - (i : ι → ℝ) = s • (z - i) + t • (w - i) := by
      funext l; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : t = 1 - s := by linarith
      subst this; ring
    have h1 : b i + pr (y.1 i) (z - i) ≤ Q z :=
      Finset.le_sup' (fun i' => b i' + pr (y.1 i') (z - i')) (Finset.mem_univ i)
    have h2 : b i + pr (y.1 i) (w - i) ≤ Q w :=
      Finset.le_sup' (fun i' => b i' + pr (y.1 i') (w - i')) (Finset.mem_univ i)
    rw [e, pr_lin_right]
    simp only [smul_eq_mul]
    calc b i + (s * pr (y.1 i) (z - i) + t * pr (y.1 i) (w - i))
        = s * (b i + pr (y.1 i) (z - i)) + t * (b i + pr (y.1 i) (w - i)) := by
          linear_combination (-(b i)) * hst
      _ ≤ s * Q z + t * Q w := by gcongr
  have hupper : ∀ z w, Q z ≤ Q w + nnorm (z - w) := by
    intro z w
    refine Finset.sup'_le _ _ fun i _ => ?_
    have h2 : b i + pr (y.1 i) (w - i) ≤ Q w :=
      Finset.le_sup' (fun i' => b i' + pr (y.1 i') (w - i')) (Finset.mem_univ i)
    have e : z - (i : ι → ℝ) = (w - i) + (z - w) := by funext l; simp
    rw [e, pr_add]
    have := pr_le (y.1 i) (z - w) ((nnorm_le_one_iff _).mpr (hy i))
    change b i + (pr (y.1 i) (w - ↑i) + pr (y.1 i) (z - w)) ≤ Q w + nnorm (z - w)
    linarith
  have hQL : ∀ x ∈ X, ∀ z ∈ X, |Q x - Q z| ≤ nnorm (x - z) := by
    intro x _ z _
    rw [abs_sub_le_iff]
    constructor
    · linarith [hupper x z]
    · have := hupper z x; rw [nnorm_sub_comm'] at this; linarith
  have hE := hQ Q hQconv hQL
  rw [← Finset.sum_coe_sort] at hE
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hE
  exact mul_le_mul_of_nonneg_left (by linarith [hQx i, hQf i]) (hnn _)
theorem XW_nonempty (hnn : ∀ x, 0 ≤ μ x) : (XW μ).Nonempty := by
  refine ⟨fun i j => if i = j then μ i else 0, fun i j => ?_, fun i => ?_⟩
  · simp only; split_ifs
    · exact hnn _
    · exact le_rfl
  · simp
theorem XW_compact (hnn : ∀ x, 0 ≤ μ x) (hsum1 : ∑ i : μ.support, μ i = 1) :
    IsCompact (XW μ) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := 0) (b := 1)) (XW_closed μ) ?_
  intro W hW
  have hle : ∀ i : μ.support, μ i ≤ 1 := by
    intro i; rw [← hsum1]
    exact Finset.single_le_sum (f := fun i : μ.support => μ i) (fun i _ => hnn _) (Finset.mem_univ i)
  refine ⟨fun i j => hW.1 i j, fun i j => ?_⟩
  have : W i j ≤ ∑ j', W i j' :=
    Finset.single_le_sum (f := fun j' => W i j') (fun j' _ => hW.1 i j') (Finset.mem_univ j)
  rw [hW.2 i] at this
  exact le_trans this (hle i)
theorem claimB (hXc : Convex ℝ X) (hEFP : IsConvexEFP X F ε μ) :
    ∃ W ∈ XW μ, ∀ y ∈ YY (ι := ι) μ, lag F μ W y ≤ ε := by
  have hnn := hEFP.1
  have hsum1 : ∑ i : μ.support, μ i = 1 := by
    have := hEFP.2.1; unfold Finsupp.sum at this; rw [← Finset.sum_coe_sort] at this; exact this
  have ne_X := XW_nonempty hnn
  have kX := XW_compact hnn hsum1
  have hfy : ∀ y ∈ YY (ι := ι) μ, LowerSemicontinuousOn (fun W => lag F μ W y) (XW μ) :=
    fun y _ => (lag_cont_W F μ y).continuousOn.lowerSemicontinuousOn
  have hfx : ∀ W ∈ XW μ, UpperSemicontinuousOn (fun y => lag F μ W y) (YY (ι := ι) μ) :=
    fun W _ => (lag_cont_y F μ W).continuousOn.upperSemicontinuousOn
  have hfy' : ∀ y ∈ YY (ι := ι) μ, QuasiconvexOn ℝ (XW μ) (fun W => lag F μ W y) := by
    intro y _
    refine ConvexOn.quasiconvexOn ⟨XW_convex μ, fun W _ V _ a b _ _ hab => le_of_eq ?_⟩
    show lag F μ (a • W + b • V) y = a * lag F μ W y + b * lag F μ V y
    exact lag_affine_W F μ W V y a b hab
  have hfx' : ∀ W ∈ XW μ, QuasiconcaveOn ℝ (YY (ι := ι) μ) (fun y => lag F μ W y) := by
    intro W _
    refine ConcaveOn.quasiconcaveOn ⟨YY_convex μ, fun y _ z _ a b _ _ _ => le_of_eq ?_⟩
    show a * lag F μ W y + b * lag F μ W z = lag F μ W (a • y + b • z)
    exact (lag_lin_y F μ W y z a b).symm
  have key : ∀ s : Set ((μ.support → ι → ℝ) × (μ.support → ℝ)), s.Finite → s ⊆ YY μ →
      ∃ W ∈ XW μ, ∀ y ∈ s, lag F μ W y ≤ ε := by
    intro s hs hsY
    by_contra h
    push Not at h
    obtain ⟨y0, hy0, hlt⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite
      (X := XW μ) (Y := YY (ι := ι) μ) (f := fun W y => lag F μ W y)
      (ne_X := ne_X) (kX := kX) (hfy := hfy) (hfy' := hfy') (cY := YY_convex μ) (hfx := hfx)
      (hfx' := hfx') (cX := XW_convex μ) hs hsY h
    obtain ⟨W, hW, hle⟩ := claimA hXc hEFP y0 hy0
    exact absurd (hlt W hW) (not_lt.mpr hle)
  obtain ⟨W, hW, hall⟩ := kX.inter_iInter_nonempty
    (fun y : YY (ι := ι) μ => {W | lag F μ W y ≤ ε})
    (fun y => isClosed_le (lag_cont_W F μ y.1) continuous_const) (fun u => by
      obtain ⟨W, hW, h⟩ := key (Subtype.val '' (u : Set (YY (ι := ι) μ)))
        (u.finite_toSet.image _) (by rintro _ ⟨y, _, rfl⟩; exact y.2)
      exact ⟨W, hW, Set.mem_iInter₂.mpr fun y hy => h y.1 ⟨y, hy, rfl⟩⟩)
  exact ⟨W, hW, fun y hy => Set.mem_iInter.mp hall ⟨y, hy⟩⟩
theorem lag_zero_left (W : μ.support → μ.support → ℝ) (ψ : μ.support → ℝ) :
    lag F μ W (0, ψ) = ∑ j : μ.support, ψ j * (∑ i : μ.support, W i j - μ j) := by
  unfold lag
  simp only [Pi.zero_apply, pr_zero_left, zero_add]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring
theorem lag_zero_right (W : μ.support → μ.support → ℝ) (a : μ.support → ι → ℝ) :
    lag F μ W (a, 0) = ∑ i : μ.support,
      pr (a i) (∑ j : μ.support, W i j • ((i : ι → ℝ) - F (j : ι → ℝ))) := by
  unfold lag
  simp only [Pi.zero_apply, add_zero, zero_mul, Finset.sum_const_zero, sub_zero,
    pr_sum_right]
theorem part1 (hXc : Convex ℝ X) (hEFP : IsConvexEFP X F ε μ) :
    ∃ P : Matrix μ.support μ.support ℝ, IsFixedSetWith X F ε μ.support P (fun x => μ x) := by
  obtain ⟨W, hW, hall⟩ := claimB hXc hEFP
  have hnn := hEFP.1
  have hsum1 : ∑ i : μ.support, μ i = 1 := by
    have := hEFP.2.1; unfold Finsupp.sum at this; rw [← Finset.sum_coe_sort] at this; exact this
  have hpos : ∀ i : μ.support, 0 < μ i := fun i =>
    lt_of_le_of_ne (hnn _) (Ne.symm (Finsupp.mem_support_iff.mp i.2))
  set dev : μ.support → ℝ := fun j => ∑ i : μ.support, W i j - μ j with hdev
  have hS : ∑ j, dev j ^ 2 = 0 := by
    have hS0 : 0 ≤ ∑ j, dev j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    by_contra hne
    have hSpos : 0 < ∑ j, dev j ^ 2 := lt_of_le_of_ne hS0 (Ne.symm hne)
    set t := (|ε| + 1) / ∑ j, dev j ^ 2
    have hy : ((0 : μ.support → ι → ℝ), t • dev) ∈ YY (ι := ι) μ := by
      intro i; simp
    have h1 := hall _ hy
    rw [lag_zero_left] at h1
    have : ∑ j : μ.support, (t • dev) j * (∑ i : μ.support, W i j - μ j) =
        t * ∑ j, dev j ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, hdev]; ring
    rw [this, div_mul_cancel₀ _ (ne_of_gt hSpos)] at h1
    linarith [le_abs_self ε]
  have hcol : ∀ j : μ.support, ∑ i : μ.support, W i j = μ j := by
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (dev j))).mp hS j
      (Finset.mem_univ j)
    have h0 : dev j = 0 := by simpa using this
    simp only [hdev] at h0; linarith
  set v : μ.support → ι → ℝ := fun i => ∑ j : μ.support, W i j • ((i : ι → ℝ) - F (j : ι → ℝ))
    with hv
  have hnorm : ∑ i, nnorm (v i) ≤ ε := by
    have hy : ((fun i => (nnorm (v i))⁻¹ • v i), (0 : μ.support → ℝ)) ∈ YY (ι := ι) μ :=
      fun i => (nnorm_le_one_iff _).mp (nnorm_normalize_le _)
    have h1 := hall _ hy
    rw [lag_zero_right] at h1
    calc ∑ i, nnorm (v i) = ∑ i, pr ((nnorm (v i))⁻¹ • v i) (v i) := by simp only [pr_self]
      _ ≤ ε := h1
  refine ⟨fun i j => W i j / μ i, hEFP.2.2.1, ⟨fun i j => div_nonneg (hW.1 i j) (hnn _),
    fun i => ?_⟩, ⟨fun i => hnn _, hsum1, fun j => ?_⟩, ?_⟩
  · rw [← Finset.sum_div, hW.2 i, div_self (ne_of_gt (hpos i))]
  · show ∑ i : μ.support, μ i * (W i j / μ i) = μ j
    rw [← hcol j]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [ne_of_gt (hpos i)]
  · refine le_trans (le_of_eq ?_) hnorm
    refine Finset.sum_congr rfl fun i _ => ?_
    show μ i * nnorm ((i : ι → ℝ) - ∑ y : μ.support, (W i y / μ i) • F (y : ι → ℝ)) = nnorm (v i)
    rw [← abs_of_pos (hpos i), ← nnorm_smul', abs_of_pos (hpos i)]
    congr 1
    funext l
    simp only [hv, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
    have e1 : ∑ j : μ.support, W i j * ((i : ι → ℝ) l - F (j : ι → ℝ) l) =
        μ i * (i : ι → ℝ) l - ∑ j : μ.support, W i j * F (j : ι → ℝ) l := by
      rw [← hW.2 i, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [e1, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [ne_of_gt (hpos i)]
end part1
end CEPolytopeHard.K33
open CEPolytopeHard CEPolytopeHard.K33 in
theorem solution {d : ℕ} (f : (Fin d → ℝ) → Fin d → ℝ)
    (hf : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, f x ∈ Set.Icc (0 : Fin d → ℝ) 1) (L : ℝ) (hL : 1 ≤ L)
    (hlip : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      nnorm (f x - f y) ≤ L * nnorm (x - y))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (lam : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (μ : (Fin (liftR K L δ) × Fin d → ℝ) →₀ ℝ) (hsupp : μ.support.card ≤ K)
    (hμ : IsConvexEFP (Set.Icc (0 : Fin (liftR K L δ) × Fin d → ℝ) 1) (liftG (liftB lam L δ) f)
      (liftZeta (liftR K L δ) (liftB lam L δ) δ) μ) :
    ∃ x ∈ μ.support, ∃ ℓ : Fin (liftR K L δ), nnorm (f (layer x ℓ) - layer x ℓ) ≤ δ := by
  obtain ⟨P, hSX, ⟨hP0, hP1⟩, ⟨hw0, hw1, hwst⟩, hfix⟩ := part1 (convex_Icc _ _) hμ
  set e := (Fintype.equivFin μ.support).symm with he
  have hk : Fintype.card μ.support ≤ K := by rw [Fintype.card_coe]; exact hsupp
  have hb2 : 2 ≤ liftB lam L δ := by
    have h : (2 : ℝ) ≤ (liftB lam L δ : ℝ) := by
      unfold liftB
      exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_ceil _)
    exact_mod_cast h
  have hb : 2 ^ 14 * (L + 1) ^ 2 / δ ^ 3 ≤ (liftB lam L δ : ℝ) := by
    unfold liftB; exact le_trans (le_max_right _ _) (Nat.le_ceil _)
  obtain ⟨i, hi, ℓ, hℓ⟩ := CEPolytopeHard.Red.claim_4_2_fs (r := liftR K L δ) (b := liftB lam L δ)
    (K := K) (k := Fintype.card μ.support) f hf L hL hlip δ hδ0 hδ1 hK hk le_rfl hb2 hb
    (fun i j => P (e i) (e j)) ⟨fun i j => hP0 _ _, fun i => by
      rw [Equiv.sum_comp e (fun j => P (e i) j)]; exact hP1 _⟩
    (fun i => μ (e i)) ⟨fun i => hw0 _, by rw [Equiv.sum_comp e (fun j => μ j)]; exact hw1,
      fun j => by rw [Equiv.sum_comp e (fun i => μ i * P i (e j))]; exact hwst _⟩
    (fun i => (e i : Fin (liftR K L δ) × Fin d → ℝ)) (fun i => hSX (e i).2)
    (by
      rw [Equiv.sum_comp e (fun i => μ i * nnorm ((i : Fin (liftR K L δ) × Fin d → ℝ) -
        ∑ j, P i (e j) • liftG (liftB lam L δ) f (e j : Fin (liftR K L δ) × Fin d → ℝ)))]
      refine le_trans (le_of_eq ?_) hfix
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Equiv.sum_comp e (fun j => P i j • liftG (liftB lam L δ) f (j : Fin (liftR K L δ) × Fin d → ℝ))])
  exact ⟨e i, (e i).2, ℓ, hℓ⟩
