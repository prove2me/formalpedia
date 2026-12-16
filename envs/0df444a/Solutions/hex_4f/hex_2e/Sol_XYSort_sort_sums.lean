-- Prove2me | solution 1 for XYSort.sort_sums
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:01:31.689339+00:00
-- url     : https://prove2.me/submissions/1118915d-23a1-4337-afb7-149fe90e6b3e

import Theorems.hex_04.hex_98.Thm_mme_omega_lt_2376
import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_cf.hex_57.Thm_XYSort_RAM_Request_main_of_recovered
import Theorems.hex_de.hex_82.Thm_XYSort_RAM_Request_gather_run
import Theorems.hex_e2.hex_0d.Thm_XYSort_RAM_Request_Sampled_both_run
import Theorems.hex_38.hex_a4.Thm_XYSort_RAM_Request_panel_of_trial
import Theorems.hex_91.hex_64.Thm_XYSort_RAM_FP_WLS_Block_one_trial
import Theorems.hex_d6.hex_c4.Thm_XYSort_RAM_Request_Post_available

-- Solutions.Pivots
section
namespace XYSort
open Finset Module
variable {m q : ℕ}
namespace PivotBasis
variable {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)} {α : Fin m → Fin m → ℚ}
/-- Select as many columns as pivot rows and invert this square submatrix.
All the earlier row expansions still hold after the column restriction. -/
theorem square_columns (h : PivotBasis g good P α) :
    ∃ C : Finset (Fin q), C.card = P.card ∧
      ∃ T : (P → ℚ) ≃ₗ[ℚ] (C → ℚ),
        (∀ (v : P → ℚ) (j : P), ∑ i : C, g j i * T v i = v j) ∧
        (∀ (v : P → ℚ) (t : Fin m), t ∈ good →
          ∑ i : C, g t i * T v i = ∑ j : P, α t j * v j) := by
  classical
  let col (i : Fin q) (j : P) := g j i
  obtain ⟨S,_,_,hspan,hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ col) (Set.empty_subset Set.univ)
  let C := S.toFinset
  have hc : (↑C : Set (Fin q)) = S := Set.coe_toFinset S
  have hi : LinearIndependent ℚ (fun i : C => col i) := by
    change LinearIndepOn ℚ col ↑C
    rwa [hc]
  have hs : ⊤ ≤ Submodule.span ℚ (Set.range fun i : C => col i) := by
    have hS : Set.range (fun i : C => col i) = col '' S := by
      rw [← hc]
      exact (Set.image_eq_range col ↑C).symm
    rw [hS]
    intro v _
    obtain ⟨u,hu⟩ := h.realize (fun j => if hj : j ∈ P then v ⟨j,hj⟩ else 0)
    have eq : ∑ i, u i • col i = v := by
      ext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col]
      simp_rw [mul_comm (u _)]
      rw [hu _ j.property,dif_pos j.property]
    rw [← eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (hspan ⟨i,Set.mem_univ _,rfl⟩)
  let b := Basis.mk hi hs
  have he (v : P → ℚ) (j : P) : ∑ i : C, g j i * b.equivFun v i = v j := by
    simpa [b,Basis.mk_apply,Finset.sum_apply,col,mul_comm] using congrFun (b.sum_equivFun v) j
  refine ⟨C,?_,b.equivFun,he,?_⟩
  · simpa [Module.finrank_pi] using (Module.finrank_eq_card_basis b).symm
  intro v t ht
  have eq (i : C) : g t i = ∑ j : P, α t j * g j i := by
    rw [sum_coe_sort P (fun j => α t j * g j i)]
    simpa [Finset.sum_apply] using congrFun (h.expansion _ ht).symm i
  simp_rw [eq, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum,he v j]

end PivotBasis
end XYSort
end

-- Solutions.PivotGram
section
namespace XYSort.PivotBasis
open Finset
local notation "⟪" x ", " y "⟫" => inner ℝ x y
variable {m q n : ℕ} {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)}
  {α : Fin m → Fin m → ℚ}
theorem euclid_inner (x y : Fin q → ℚ) :
    ⟪euclid q x, euclid q y⟫ = ((∑ i, x i * y i : ℚ) : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,euclid,mul_comm]

/-- Rational dual vectors provided by the pivot system also separate
the real rows, hence linear independence survives the field extension. -/
theorem real_independent (h : PivotBasis g good P α) :
    LinearIndependent ℝ (fun i : P => euclid q (g i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  obtain ⟨u,hu⟩ := h.realize (fun i => if i = j.val then 1 else 0)
  have dual (i : P) : ⟪euclid q (g i), euclid q u⟫ = if i = j then 1 else 0 := by
    rw [euclid_inner,hu i i.property]
    by_cases he : i = j <;> simp [he]
  have h0 := congrArg (fun x => ⟪x, euclid q u⟫) hc
  simpa [sum_inner,real_inner_smul_left,dual,mul_ite] using h0

theorem euclid_integral {x y : Fin q → ℚ} {z w : Fin q → ℤ}
    (hx : ∀ i, x i = (z i : ℚ)) (hy : ∀ i, y i = (w i : ℚ)) :
    ∃ t : ℤ, ⟪euclid q x, euclid q y⟫ = (t : ℝ) := by
  refine ⟨∑ i, z i * w i, ?_⟩
  rw [euclid_inner]
  simp [hx,hy]

theorem euclid_norm {x : Fin q → ℚ} {z : Fin q → ℤ} (hx : ∀ i, x i = (z i : ℚ)) :
    ‖euclid q x‖ ≤ (Forest.mass z : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  refine (sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg _)).trans ?_
  have eq : (∑ i, ‖(euclid q x).ofLp i‖) = (Forest.mass z : ℝ) := by
    unfold Forest.mass
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    change ‖(x i : ℝ)‖ = ((z i).natAbs : ℝ)
    rw [hx,Real.norm_eq_abs,Rat.cast_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [eq]

/-- The full-dimensional Euclidean rows satisfy all three hypotheses
of the Gram determinant and weight argument in Section 5.3. -/
theorem euclid_data (h : PivotBasis g good P α) (hn : 0 < n)
    (hg : ∀ t ∈ good, ∃ z : Fin q → ℤ, (∀ i, g t i = (z i : ℚ)) ∧ Forest.mass z ≤ n^4) :
    (∀ i ∈ good, ‖euclid q (g i)‖ ≤ (n:ℝ)^5) ∧
    LinearIndependent ℝ (fun j : P => euclid q (g j)) ∧
    (∀ i j : P, ∃ z : ℤ, ⟪euclid q (g i), euclid q (g j)⟫ = (z:ℝ)) := by
  let f := fun i : P => euclid q (g i)
  have hint (i j : P) : ∃ t : ℤ, ⟪f i,f j⟫ = (t : ℝ) := by
    obtain ⟨z,hz,_⟩ := hg _ (h.subset i.property)
    obtain ⟨w,hw,_⟩ := hg _ (h.subset j.property)
    exact euclid_integral hz hw
  have hnorm (i : Fin m) (hi : i ∈ good) : ‖euclid q (g i)‖ ≤ (n:ℝ)^5 := by
    obtain ⟨z,hz,hm⟩ := hg i hi
    refine (euclid_norm hz).trans ?_
    exact_mod_cast hm.trans (Nat.pow_le_pow_right hn (by decide : 4 ≤ 5))
  exact ⟨hnorm,h.real_independent,hint⟩

end XYSort.PivotBasis
end

-- Solutions.OrderParameters
section
namespace XYSort
open Filter
theorem eventually_polylog (C j : ℕ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (ell n)^j ≤ n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt j (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(4*(C:ℝ)))))
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have he : k ≤ ell n := by
    rw [← Nat.clog_pow 2 k (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have h := hk (ell n) he
  change (ell n:ℝ)^j / (2:ℝ)^(ell n) < 1/(4*(C:ℝ)) at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have hh : (ell n)^j * (4*C) < 2^(ell n) := by exact_mod_cast h
  have ht : 1 < 2*n := by omega
  have hpow : 2^(ell n) < 2*n*2 := by
    have h0 : 0 < ell n := Nat.clog_pos (by decide) ht
    have q : ell n = (ell n).pred+1 := (Nat.succ_pred_eq_of_pos h0).symm
    rw [q,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_pred_clog_lt_self (by decide) ht) (by decide)
  have eq : (ell n)^j * (4*C) = 4 * (C * (ell n)^j) := by ring
  omega

end XYSort
end

-- Solutions.GramWeights
section
namespace XYSort
open Finset Matrix InnerProductSpace
variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "⟪" x ", " y "⟫" => inner ℝ x y
private theorem gs_diag (f : ι → E) (i : ι) :
    ⟪gramSchmidt ℝ f i, f i⟫ = ‖gramSchmidt ℝ f i‖^2 := by
  rw [gramSchmidt_def'' ℝ f i,inner_add_right,real_inner_self_eq_norm_sq,inner_sum]
  refine add_eq_left.mpr (sum_eq_zero ?_)
  intro j hj
  rw [inner_smul_right,gramSchmidt_orthogonal ℝ f (mem_Iio.mp hj).ne',mul_zero]

/-- Factor the Gram matrix into a unit lower triangular matrix and an
upper triangular matrix whose diagonal consists of squared residual norms. -/
theorem gram_det_product (f : ι → E) :
    (gram ℝ f).det = (∏ i, ‖gramSchmidt ℝ f i‖)^2 := by
  let G := gramSchmidt ℝ f
  let B : Matrix ι ι ℝ := Matrix.of fun i j => ⟪G i, f j⟫
  let c := fun i j => ⟪G j, f i⟫ / ‖G j‖^2
  let A : Matrix ι ι ℝ := Matrix.of fun i j =>
    (if i = j then 1 else 0) + (if j < i then c i j else 0)
  have ha : A.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [A,hij.ne,hij.not_gt]
  have hb : B.IsUpperTriangular := by
    intro i j hij
    exact gramSchmidt_inv_triangular ℝ f (show j < i from hij)
  have factor : gram ℝ f = A * B := by
    ext i j
    rw [gram_apply,mul_apply]
    have eq := congrArg (fun v => ⟪v, f j⟫) (gramSchmidt_def'' ℝ f i)
    rw [inner_add_left,sum_inner] at eq
    simp_rw [real_inner_smul_left] at eq
    rw [eq]
    have flt : univ.filter (fun k => k < i) = Finset.Iio i := by ext; simp
    simp only [A,of_apply,add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,
      sum_ite_eq,mem_univ,if_true,← sum_filter,flt]
    rfl
  rw [factor,det_mul,det_of_isLowerTriangular A ha,det_of_isUpperTriangular hb]
  have diag : ∀ i, B i i = ‖G i‖^2 := gs_diag f
  have unit : ∀ i, A i i = 1 := by simp [A]
  simp_rw [diag,unit,prod_const_one,one_mul,prod_pow]
  rfl

theorem gs_distance (f : ι → E) (hf : LinearIndependent ℝ f) (i : ι)
    (y : E) (hy : y ∈ Submodule.span ℝ (f '' Set.Iio i)) :
    ‖gramSchmidt ℝ f i‖ ≤ ‖f i - y‖ := by
  have orth : ⟪gramSchmidt ℝ f i, y⟫ = 0 := by
    induction hy using Submodule.span_induction with
    | mem v h =>
      obtain ⟨j,hj,rfl⟩ := h
      exact gramSchmidt_inv_triangular ℝ f hj
    | zero => exact inner_zero_right _
    | add x z _ _ hx hz => rw [inner_add_right,hx,hz,add_zero]
    | smul a x _ hx => rw [inner_smul_right,hx,mul_zero]
  have h := real_inner_le_norm (gramSchmidt ℝ f i) (f i - y)
  rw [inner_sub_right,orth,sub_zero,gs_diag,pow_two] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr (gramSchmidt_ne_zero i hf))

end XYSort
end

-- Solutions.BinCuts
section
namespace XYSort
open Finset
theorem binReverse_step {i N : ℕ} (W : ℕ → ℕ) (hi : i < N) :
    binReverse N W i = binReverse N W (i+1) + 4 * W i - 1 := by
  unfold binReverse
  rw [show N-i = N-(i+1)+1 by omega, binScan, show N-1-(N-(i+1)) = i by omega]

theorem mem_allowedCuts {N c : ℕ} {W : ℕ → ℕ} :
    c ∈ allowedCuts N W ↔ c + 1 < N ∧ binScan W (c+1) = 0 ∧ binReverse N W (c+1) = 0 := by
  simp only [allowedCuts, forbiddenCuts, mem_sdiff, mem_range, mem_filter]
  omega

/-- Track weight and number of nonzero counter states across an interval
in each direction. A nonzero output costs one subtraction. -/
private theorem scan_interval {N a b : ℕ} (W : ℕ → ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    let S := 4 * ∑ i ∈ Ico a b, W i
    binScan W a + S ≤ binScan W b + (b-a) ∧
    binReverse N W b + S ≤ binReverse N W a + (b-a) ∧
    binScan W b + (∑ i ∈ Ico a b, if 0 < binScan W (i+1) then 1 else 0) ≤
      binScan W a + S ∧
    binReverse N W a + (∑ i ∈ Ico a b, if 0 < binReverse N W i then 1 else 0) ≤
      binReverse N W b + S := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (by omega)
    have e := binReverse_step W hb
    simp only [sum_Ico_succ_top hi]
    have f : binScan W (i+1) = binScan W i + 4 * W i - 1 := by rw [binScan]
    split_ifs <;> exact ⟨by omega,by omega,by omega,by omega⟩

/-- At most eight cuts are forbidden per unit of pivot weight. -/
theorem forbiddenCuts_card (N : ℕ) (W : ℕ → ℕ) :
    (forbiddenCuts N W).card ≤ 8 * ∑ i ∈ range N, W i := by
  cases N with
  | zero => simp [forbiddenCuts]
  | succ n =>
    obtain ⟨_,_,h₁,h₂⟩ := scan_interval (N := n+1) W
      (show 0 ≤ n+1 by omega) le_rfl
    have hz : binReverse (n+1) W (n+1) = 0 := by simp [binReverse, binScan]
    simp only [Nat.Ico_zero_eq_range, hz, show binScan W 0 = 0 by rfl] at h₁ h₂
    rw [sum_range_succ] at h₁
    rw [sum_range_succ'] at h₂
    unfold forbiddenCuts
    rw [Nat.add_sub_cancel, card_filter]
    calc
      _ ≤ ∑ i ∈ range n, ((if 0 < binScan W (i+1) then 1 else 0) +
          (if 0 < binReverse (n+1) W (i+1) then 1 else 0)) := by
        apply sum_le_sum
        intro i _
        split_ifs <;> omega
      _ ≤ _ := by rw [sum_add_distrib]; omega

/-- The two sets partition the interior cuts. -/
theorem cuts_cover {N c : ℕ} (W : ℕ → ℕ) (hc : c+1 < N) :
    c ∈ allowedCuts N W ∨ c ∈ forbiddenCuts N W := by
  by_cases h : c ∈ forbiddenCuts N W
  · exact Or.inr h
  exact Or.inl (mem_sdiff.mpr ⟨mem_range.mpr (by omega), h⟩)

/-- Both scans stay at zero throughout a zero-weight block bounded by
allowed cuts or the ends of the list. Hence no interior cut is forbidden. -/
theorem pivotFree_cuts {N a b : ℕ} {W : ℕ → ℕ}
    (ha : a = 0 ∨ a-1 ∈ allowedCuts N W)
    (hb : b = N ∨ b-1 ∈ allowedCuts N W)
    (hw : ∀ i ∈ Ico a b, W i = 0) : Ico a (b-1) ⊆ allowedCuts N W := by
  intro c hc
  obtain ⟨hac,hcb⟩ := mem_Ico.mp hc
  have hf : binScan W a = 0 := by
    by_cases h : a = 0
    · rw [h, binScan]
    have he := (mem_allowedCuts.mp (ha.resolve_left h)).2.1
    rwa [show a-1+1 = a by omega] at he
  have ⟨hbN, hr⟩ : b ≤ N ∧ binReverse N W b = 0 := by
    rcases hb with hb | hb
    · simp [hb, binReverse, binScan]
    have he := mem_allowedCuts.mp hb
    rw [show b-1+1 = b by omega] at he
    exact ⟨he.1.le, he.2.2⟩
  have hl := (scan_interval (N := N) W (show a ≤ c+1 by omega) (by omega)).2.2.1
  have hr' := (scan_interval W (show c+1 ≤ b by omega) hbN).2.2.2
  have zl : ∑ i ∈ Ico a (c+1), W i = 0 := sum_eq_zero fun i hi =>
    hw i (mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega))
  have zr : ∑ i ∈ Ico (c+1) b, W i = 0 := sum_eq_zero fun i hi =>
    hw i (mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega))
  exact mem_allowedCuts.mpr ⟨by omega, by omega, by omega⟩

end XYSort
end

-- Solutions.Residues
section
namespace XYSort
open Finset
variable {ι : Type} {H J : ℕ}
/-- Every full stretch of H internal positions in a block has a position at
the selected residue. Its cut must have been forbidden. -/
theorem block_length_bound {a b H r : ℕ} {allowed forbidden : Finset ℕ}
    (hr : r < H) (all : ∀ c ∈ Ico a (b-1), c ∈ allowed ∨ c ∈ forbidden)
    (nocut : ∀ c ∈ Ico a (b-1), c ∉ cutResidue allowed H r) :
    b - a ≤ ((forbidden ∩ Ico a (b-1)).card + 1) * H := by
  have hH : 0 < H := by omega
  let δ := (H - a % H + r) % H
  have hδ : δ < H := Nat.mod_lt _ hH
  have hmod : (a + δ) % H = r := by
    unfold δ
    rw [Nat.add_mod_mod,← Nat.mod_add_mod,← Nat.add_assoc,
      Nat.add_sub_of_le (Nat.mod_lt a hH).le,Nat.add_mod_left,Nat.mod_eq_of_lt hr]
  let m := (b-1-a)/H
  have count : m ≤ (forbidden ∩ Ico a (b-1)).card := by
    rw [← card_range m]
    apply card_le_card_of_injOn (fun i => a + δ + i * H)
    · intro i hi
      have hmul := (Nat.mul_le_mul_right H (Nat.succ_le_of_lt (mem_range.mp hi))).trans
        (Nat.div_mul_le_self (b-1-a) H)
      rw [Nat.succ_mul] at hmul
      have hpos : a + δ + i * H ∈ Ico a (b-1) := mem_Ico.mpr (by omega)
      refine mem_inter.mpr ⟨(all _ hpos).resolve_left ?_,hpos⟩
      intro hallow
      exact nocut _ hpos (mem_filter.mpr ⟨hallow,by rw [Nat.add_mul_mod_self_right,hmod]⟩)
    · intro i _ j _ he
      exact Nat.mul_right_cancel hH (Nat.add_left_cancel he)
  have h := (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_of_le count)
  rw [Nat.succ_eq_add_one] at h
  omega

end XYSort
end

-- Solutions.BlockSize
section
namespace XYSort
open Finset
variable {N a b H r : ℕ} {W : ℕ → ℕ}
/-- The block [a,b) contains at most H bins per segment between forbidden cuts. -/
theorem block_length (hr : r < H) (hb : b ≤ N)
    (nocut : ∀ c ∈ Ico a (b-1), c ∉ cutResidue (allowedCuts N W) H r) :
    b - a ≤ ((forbiddenCuts N W ∩ Ico a (b-1)).card + 1) * H := by
  apply block_length_bound hr _ nocut
  intro c hc
  obtain ⟨_,h⟩ := mem_Ico.mp hc
  exact cuts_cover W (by omega)

/-- A zero-weight block has no forbidden internal cut. -/
theorem pivotFree_length (hr : r < H)
    (ha : a = 0 ∨ a-1 ∈ allowedCuts N W) (hb : b = N ∨ b-1 ∈ allowedCuts N W)
    (hw : ∀ i ∈ Ico a b, W i = 0)
    (nocut : ∀ c ∈ Ico a (b-1), c ∉ cutResidue (allowedCuts N W) H r) :
    b - a ≤ H := by
  have h := block_length_bound (forbidden := ∅) hr
    (fun _ hc => Or.inl (pivotFree_cuts ha hb hw hc)) nocut
  simpa using h

/-- The combined size of any disjoint family of blocks with positive pivot
weight is bounded by 9H times the total weight. Each forbidden cut is
charged only once and every such block pays one weight unit. -/
theorem pivot_total_length {ι : Type} (S : Finset ι) (s e : ι → ℕ)
    (hr : r < H) (hend : ∀ z ∈ S, e z ≤ N)
    (hdisj : (S : Set ι).PairwiseDisjoint fun z => Ico (s z) (e z))
    (hw : ∀ z ∈ S, ∃ i ∈ Ico (s z) (e z), 0 < W i)
    (nocut : ∀ z ∈ S, ∀ c ∈ Ico (s z) (e z-1), c ∉ cutResidue (allowedCuts N W) H r) :
    (∑ z ∈ S, (e z - s z)) ≤ (9 * ∑ i ∈ range N, W i) * H := by
  let F := fun z => forbiddenCuts N W ∩ Ico (s z) (e z-1)
  have hsub (z) : F z ⊆ Ico (s z) (e z) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_inter.mp hi).2
    exact mem_Ico.mpr ⟨h₁,by omega⟩
  have hF : (S : Set ι).PairwiseDisjoint F := by
    intro u hu v hv hne
    exact Disjoint.mono (hsub u) (hsub v) (hdisj hu hv hne)
  have hcount : (∑ z ∈ S, (F z).card) ≤ 8 * ∑ i ∈ range N, W i := by
    rw [← card_biUnion hF]
    refine le_trans (card_le_card ?_) (forbiddenCuts_card N W)
    intro i hi
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hi
    exact (mem_inter.mp hz).1
  have hweight : (∑ _ ∈ S, 1) ≤ ∑ i ∈ range N, W i := by
    calc
      _ ≤ ∑ z ∈ S, ∑ i ∈ Ico (s z) (e z), W i :=
        sum_le_sum fun z hz => Nat.succ_le_of_lt (sum_pos' (fun _ _ => Nat.zero_le _) (hw z hz))
      _ ≤ _ := by
        rw [← sum_biUnion hdisj]
        apply sum_le_sum_of_subset
        intro i hi
        obtain ⟨z,hz,hi⟩ := mem_biUnion.mp hi
        exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le (hend z hz))
  calc
    _ ≤ ∑ z ∈ S, ((F z).card + 1) * H :=
      sum_le_sum fun z hz => block_length hr (hend z hz) (nocut z hz)
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib]
      exact Nat.mul_le_mul_right H (by omega)

end XYSort
end

-- Solutions.Blocks
section
namespace XYSort
open Finset
/-- Inclusive left endpoint, zero for the initial block. -/
def blockStart (N : ℕ) (C : Finset ℕ) (b : ℕ) : ℕ :=
  ((blockEnds N C).filter (· < b)).sup id

variable {N i a b H r : ℕ} {C : Finset ℕ} {W : ℕ → ℕ}
theorem mem_blockEnds : b ∈ blockEnds N C ↔ b ≤ N ∧ 0 < b ∧ (b = N ∨ b-1 ∈ C) := by
  simp [blockEnds]

theorem end_le_start (ha : a ∈ blockEnds N C) (hab : a < b) : a ≤ blockStart N C b :=
  le_sup (f := id) (mem_filter.mpr ⟨ha,hab⟩)

theorem block_membership (hb : b ∈ blockEnds N C) :
    b ≤ N ∧ blockStart N C b < b ∧
    (blockStart N C b = 0 ∨ blockStart N C b - 1 ∈ C) ∧
    (b = N ∨ b - 1 ∈ C) ∧
    ∀ c ∈ Ico (blockStart N C b) (b-1), c ∉ C := by
  obtain ⟨hN,hb',hcut⟩ := mem_blockEnds.mp hb
  have prev : blockStart N C b < b ∧ (blockStart N C b = 0 ∨ blockStart N C b - 1 ∈ C) := by
    unfold blockStart
    by_cases h : ((blockEnds N C).filter (· < b)).Nonempty
    · obtain ⟨a,ha,hmax⟩ := exists_mem_eq_sup _ h id
      obtain ⟨ha,hlt⟩ := mem_filter.mp ha
      rw [hmax]
      exact ⟨hlt,Or.inr ((mem_blockEnds.mp ha).2.2.resolve_left (by omega))⟩
    · rw [not_nonempty_iff_eq_empty.mp h,sup_empty]
      exact ⟨hb',Or.inl rfl⟩
  refine ⟨hN,prev.1,prev.2,hcut,?_⟩
  intro c hc h
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hc
  have hc' : c+1 ∈ blockEnds N C :=
    mem_blockEnds.mpr ⟨by omega,by omega,Or.inr (by simpa using h)⟩
  have := end_le_start hc' (show c+1 < b by omega)
  omega

theorem blockOf_mem (C : Finset ℕ) (hi : i < N) :
    blockOf N C i ∈ blockEnds N C ∧ i ∈ Ico (blockStart N C (blockOf N C i)) (blockOf N C i) := by
  let S := (blockEnds N C).filter (i < ·)
  have h : S.Nonempty :=
    ⟨N,mem_filter.mpr ⟨mem_blockEnds.mpr ⟨le_rfl,by omega,Or.inl rfl⟩,hi⟩⟩
  have he : blockOf N C i = S.min' h := dif_pos h
  rw [he]
  obtain ⟨hm,hi'⟩ := mem_filter.mp (min'_mem S h)
  refine ⟨hm,mem_Ico.mpr ⟨Finset.sup_le ?_,hi'⟩⟩
  intro a ha
  obtain ⟨ha,hlt⟩ := mem_filter.mp ha
  exact le_of_not_gt (fun hia => hlt.not_ge (min'_le S a (mem_filter.mpr ⟨ha,hia⟩)))

theorem block_disjoint (N : ℕ) (C : Finset ℕ) :
    (blockEnds N C : Set ℕ).PairwiseDisjoint fun b => Ico (blockStart N C b) b := by
  intro a ha b hb hne
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact hi₂.not_ge ((end_le_start ha h).trans hj₁)
  · exact hj₂.not_ge ((end_le_start hb h).trans hi₁)

theorem blockOf_eq (hb : b ∈ blockEnds N C) (hi : i ∈ Ico (blockStart N C b) b) :
    blockOf N C i = b := by
  have ⟨he,hm⟩ := blockOf_mem C ((mem_Ico.mp hi).2.trans_le (mem_blockEnds.mp hb).1)
  by_contra h
  exact disjoint_left.mp (block_disjoint N C he hb h) hm hi

/-- Any term from a different, no later bin is separated by a selected cut. -/
theorem earlier_cut (hab : a ≤ b) (hb : b < N) (hne : blockOf N C a ≠ blockOf N C b) :
    ∃ c ∈ C, a ≤ c ∧ c < b := by
  obtain ⟨he,hm⟩ := blockOf_mem C hb
  obtain ⟨hl,hr⟩ := mem_Ico.mp hm
  have ha : a < blockStart N C (blockOf N C b) :=
    lt_of_not_ge (fun h => hne (blockOf_eq he (mem_Ico.mpr ⟨h,hab.trans_lt hr⟩)))
  have hcut := (block_membership he).2.2.1.resolve_left (by omega)
  exact ⟨_,hcut,by omega,by omega⟩

theorem same_block_iff (hab : a ≤ b) (hb : b < N) :
    blockOf N C a = blockOf N C b ↔ ¬ ∃ c ∈ C, a ≤ c ∧ c < b := by
  constructor
  · rintro he ⟨c,hc,ha,hb'⟩
    have hm := (blockOf_mem C (hab.trans_lt hb)).2
    rw [he] at hm
    obtain ⟨hend,hmb⟩ := blockOf_mem C hb
    have := (mem_Ico.mp hm).1
    have := (mem_Ico.mp hmb).2
    exact (block_membership hend).2.2.2.2 c (mem_Ico.mpr (by omega)) hc
  · exact fun h => by_contra fun hn => h (earlier_cut hab hb hn)

/-- A pivot-free block is short. -/
theorem zero_block_size (hr : r < H) (C : Finset ℕ)
    (hC : C = cutResidue (allowedCuts N W) H r)
    (hb : b ∈ blockEnds N C) (hw : ∀ i ∈ Ico (blockStart N C b) b, W i = 0) :
    b - blockStart N C b ≤ H := by
  subst C
  obtain ⟨_,_,hl,he,hn⟩ := block_membership hb
  exact pivotFree_length hr (hl.imp_right fun h => (mem_filter.mp h).1)
    (he.imp_right fun h => (mem_filter.mp h).1) hw hn

end XYSort
end

-- Solutions.Shifts
section
namespace XYSort.Blocks
open Finset
open scoped Classical
variable {n ℓ N i j b : ℕ} {r V W : ℕ → ℕ} {C : Finset ℕ}
theorem blockNo_mono (C : Finset ℕ) : Monotone (blockNo C) := by
  intro a b hab
  exact card_le_card (monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hab)

theorem blockNo_eq {a : ℕ} (hab : a ≤ b) :
    blockNo C a = blockNo C b ↔ localBin C b a := by
  have sub : C.filter (· < a) ⊆ C.filter (· < b) :=
    monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hab
  constructor
  · intro h
    refine ⟨hab,?_⟩
    rintro ⟨c,hc,ha,hb⟩
    have he := eq_of_subset_of_card_le sub (le_of_eq h.symm)
    have hm : c ∈ C.filter (· < b) := mem_filter.mpr ⟨hc,hb⟩
    rw [← he] at hm
    exact (mem_filter.mp hm).2.not_ge ha
  · rintro ⟨_,hn⟩
    unfold blockNo
    apply le_antisymm (card_le_card sub)
    apply card_le_card
    intro c hc
    obtain ⟨hc,hb⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc,lt_of_not_ge (fun ha => hn ⟨c,hc,ha,hb⟩)⟩

theorem blockNo_iff_blockOf {a : ℕ} (hab : a ≤ b) (hb : b < N) :
    blockNo C a = blockNo C b ↔ blockOf N C a = blockOf N C b := by
  rw [blockNo_eq hab, same_block_iff hab hb]
  exact and_iff_right hab

end XYSort.Blocks
end

-- Solutions.BlockMatrix
section
namespace XYSort.Blocks
open Finset
open scoped Classical
variable {G : Type} {M n H k a b q : ℕ}
namespace Plan
variable (A : Plan M G)
def coordBlock (H : ℕ) : A.Coord → ℕ
  | .inl j => blockNo (A.cuts H) (A.bin j)
  | .inr x => blockNo (A.cuts H) x.1.val

theorem cols_card (H a b : ℕ) (hrep : ∀ i, ∀ r < a,
    (univ.image (A.rep i r)).card ≤ min (A.m i) (2^k)) :
    (A.cols H a b).card ≤ (A.pivots H b).card +
      ∑ i ∈ A.bins H b, a * min (A.m i) (2^k) := by
  apply (card_union_le _ _).trans
  refine Nat.add_le_add card_image_le (card_biUnion_le.trans (sum_le_sum ?_))
  intro i _
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _r ∈ range a, min (A.m i) (2^k) :=
      sum_le_sum (fun r hr => card_image_le.trans (hrep i r (mem_range.mp hr)))
    _ = _ := by simp

theorem coordBlock_eq {x : A.Coord} (hx : x ∈ A.cols H a b) : A.coordBlock H x = b := by
  rcases mem_union.mp hx with hj₀ | hi₀
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hj₀
    exact (mem_filter.mp hj).2
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hi₀
  obtain ⟨r,_,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hi).2

end Plan
namespace Valid
end Valid
end XYSort.Blocks
namespace XYSort.Blocks.Plan
end XYSort.Blocks.Plan
end

-- Solutions.RoundBudget
section
namespace XYSort
theorem clog_four (n : ℕ) : Nat.clog 2 (4*n) ≤ ell n + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have h : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  omega

end XYSort
end

-- Solutions.LightChoices
section
namespace XYSort
theorem lightR_range {n : ℕ} (hn : 0 < n) : n ≤ (lightR n)^2 ∧
    (lightR n - 1)^2 < n ∧ (lightR n)^2 ≤ 4*n := by
  have hu := Nat.lt_succ_sqrt' (n-1)
  rw [Nat.succ_eq_add_one] at hu
  have hl := Nat.sqrt_le' (n-1)
  unfold lightR
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel]
    omega
  · nlinarith [Nat.sub_add_cancel hn, Nat.zero_le ((n-1).sqrt),
      Nat.mul_self_le_mul_self (show (n-1).sqrt ≤ (n-1).sqrt + 1 by omega)]

end XYSort
end

-- Solutions.LightRoot
section
namespace XYSort
theorem rootCeil_bounds {n p : ℕ} (hn : 16 ≤ n) (hp : 8 ≤ p) :
    0 < rootCeil n p ∧ n ≤ (rootCeil n p)^p ∧
    (rootCeil n p - 1)^p < n ∧ (rootCeil n p)^4 ≤ n := by
  have hs : n ≤ (rootCeil n p)^p := by
    have h : n ≤ (rootCeil n p)^(p-1+1) := Nat.find_spec (root_ex n (p-1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact h
  have hr : 0 < rootCeil n p := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_pow (show p ≠ 0 by omega)] at hs
    omega
  have hl : (rootCeil n p - 1)^p < n := by
    have h := Nat.find_min (root_ex n (p-1)) (show rootCeil n p - 1 < rootCeil n p by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact lt_of_not_ge h
  refine ⟨hr,hs,hl,?_⟩
  by_cases h : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left h 4).trans hn
  · have e : 2 ≤ rootCeil n p - 1 := by omega
    calc
      _ ≤ (2*(rootCeil n p - 1))^4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((rootCeil n p - 1)*(rootCeil n p - 1))^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
      _ = (rootCeil n p - 1)^8 := by ring
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans hl.le

end XYSort
end

-- Solutions.Compress
section
namespace XYSort.Signed
open Finset
variable {n M : ℕ} {α : Type} [Fintype α]
theorem sum_compress {R : Type} [AddCommMonoid R] (U : Finset α)
    (f : α → R) (hz : ∀ i, i ∉ U → f i = 0) :
    ∑ i, f (coordOf U i) = ∑ i, f i := by
  rw [show (∑ i, f (coordOf U i)) = ∑ i : U, f i from
    U.equivFin.symm.sum_comp (fun i => f i),Finset.sum_coe_sort]
  exact (sum_subset (subset_univ U) (fun x _ => hz x))

end XYSort.Signed
end

-- Solutions.Claim32
section
namespace XYSort
open Finset Filter
theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

end XYSort
end

-- Solutions.ColoredStage
section
namespace XYSort
open Finset Filter
variable {n s b q : ℕ}
theorem sampleLength_le (hn : 2 ≤ n) : sampleLength n ≤ n^2 := by
  have hd := (parameter_bounds hn).2.1
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < sampleDenom n)).mpr
  exact lt_mul_of_one_lt_right (by positivity) hd

end XYSort
end

-- Solutions.LightSystems
section
namespace XYSort
open Filter Finset Signed Blocks
theorem digit_params {n : ℕ} (hn : 16 ≤ n) :
    0 < Hpar n ∧ n^5 ≤ (2^digitDepth n)^digitRounds ∧ 2^digitDepth n ≤ 2*(Hpar n)^2 := by
  obtain ⟨hH,hpow,_,_⟩ := rootCeil_bounds (p := 1000) hn (by decide)
  have hk : (Hpar n)^2 ≤ 2^digitDepth n := Nat.le_pow_clog (by decide) _
  refine ⟨hH,?_,?_⟩
  · calc
      _ ≤ ((Hpar n)^1000)^5 := Nat.pow_le_pow_left hpow _
      _ = ((Hpar n)^2)^digitRounds := by rw [← pow_mul,← pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_left hk _
  · have H : 0 < Hpar n := hH
    by_cases h : 1 < (Hpar n)^2
    · have e : 0 < digitDepth n := Nat.clog_pos (by decide) h
      have p := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
      change 2 ^ (digitDepth n).pred < _ at p
      rw [← Nat.succ_pred_eq_of_pos e,pow_succ]
      omega
    · have e : (Hpar n)^2 = 1 := le_antisymm (by omega) (Nat.one_le_pow 2 _ H)
      simp [digitDepth,e]

end XYSort
end

-- Solutions.SharpTail
section
namespace XYSort
open Finset
variable {s : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
private theorem single_moment_xySharpTail (p : Ω → Prop) [DecidablePred p] :
    (∑ w, Real.exp (-(if p w then 1 else 0 : ℝ))) ≤
    Real.exp (-(((univ.filter p).card : ℝ) / Fintype.card Ω) * (5/8)) * Fintype.card Ω := by
  have h1 : Real.exp (-1) ≤ (3:ℝ)/8 := by
    have he : (8:ℝ)/3 ≤ Real.exp 1 := by
      have h := pow_le_pow_left₀ (show 0 ≤ (1:ℝ)/32 + 1 by norm_num)
        (Real.add_one_le_exp ((1:ℝ)/32)) 32
      rw [← Real.exp_nat_mul, show (↑(32:ℕ) : ℝ) * (1/32) = 1 by norm_num] at h
      exact le_trans (by norm_num) h
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ w, (1 - (if p w then 1 else 0 : ℝ) * (5/8)) := by
      apply sum_le_sum
      intro w _
      split
      · linarith
      · simp
    _ = (-(((univ.filter p).card : ℝ) / Fintype.card Ω) * (5/8) + 1) * Fintype.card Ω := by
      rw [sum_sub_distrib, ← sum_mul, sum_boole, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hc.le

theorem sharp_tail (bad : Fin s → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (k : ℕ) (μ : ℝ)
    (hμ : μ ≤ ∑ i, ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω) :
    ((univ.filter (fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card ≤ k)).card : ℝ) ≤
      Real.exp ((k:ℝ) - μ * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let S := fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card
  let B := univ.filter (fun x : Fin s → Ω => S x ≤ k)
  let f := fun i w => Real.exp (-(if bad i w then 1 else 0 : ℝ))
  let q := fun i => ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω
  have point (x : Fin s → Ω) : Real.exp (-(S x : ℝ)) = ∏ i, f i (x i) := by
    unfold S f
    rw [← Real.exp_sum, sum_neg_distrib, sum_boole]
  have lim : (∑ x : Fin s → Ω, Real.exp (-(S x : ℝ))) ≤
      Real.exp (-(μ * (5/8))) * (Fintype.card (Fin s → Ω) : ℝ) := by
    simp_rw [point]
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => Ω) f]
    calc
      _ ≤ ∏ i, (Real.exp (-(q i) * (5/8)) * Fintype.card Ω) := by
        refine prod_le_prod (fun i _ => sum_nonneg fun w _ => (Real.exp_pos _).le) ?_
        exact fun i _ => single_moment_xySharpTail (bad i)
      _ = Real.exp (-(∑ i, q i) * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
        rw [prod_mul_distrib, ← Real.exp_sum, ← sum_mul, sum_neg_distrib,
          prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Real.exp_le_exp.mpr
        change μ ≤ ∑ i, q i at hμ
        linarith
  calc
    (B.card : ℝ) = ∑ _x ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ B, Real.exp k * Real.exp (-(S x : ℝ)) := by
      apply sum_le_sum
      intro x hx
      rw [← Real.exp_add, Real.one_le_exp_iff]
      exact sub_nonneg.mpr (Nat.cast_le.mpr (mem_filter.mp hx).2)
    _ ≤ ∑ x : Fin s → Ω, Real.exp k * Real.exp (-(S x : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sub_eq_add_neg, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left lim (Real.exp_pos _).le

theorem sharp_union {α : Type} [DecidableEq Ω]
    (F : Finset α) (bad : α → Fin s → Ω → Prop)
    [∀ a i, DecidablePred (bad a i)] (k : ℕ) (μ : ℝ)
    (hμ : ∀ a ∈ F, μ ≤ ∑ i, ((univ.filter (bad a i)).card : ℝ) / Fintype.card Ω) :
    ((F.biUnion (fun a => univ.filter (fun x : Fin s → Ω =>
      (univ.filter (fun i => bad a i (x i))).card ≤ k))).card : ℝ) ≤
      (F.card : ℝ) * Real.exp ((k:ℝ) - μ * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let B := fun a => univ.filter (fun x : Fin s → Ω =>
    (univ.filter (fun i => bad a i (x i))).card ≤ k)
  calc
    ((F.biUnion B).card : ℝ) ≤ ((∑ a ∈ F, (B a).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _a ∈ F, Real.exp ((k:ℝ) - μ * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun a ha => sharp_tail (bad a) k μ (hμ a ha)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

end XYSort
end

-- Solutions.Subsample
section
namespace XYSort
open Finset Filter
theorem pattern_decay {n q c m : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hm : m+1 ≤ n^c) (hl : 8*(2*c+10) ≤ ell n) :
    (((m+1)^(q+1) : ℕ) : ℝ) * Real.exp (-((q:ℝ) * (ell n:ℝ)^2 / 8)) ≤
      1 / (n:ℝ)^10 := by
  have np : 0 < n := by omega
  have hp : (0:ℝ) < n := by positivity
  have hlog := (parameter_bounds hn).2.2.2
  have he : (8:ℝ)*(2*(c:ℝ)+10) ≤ ell n := by exact_mod_cast hl
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hr : (c:ℝ)*(q+1)+10 ≤ q*(2*(c:ℝ)+10) := by nlinarith
  have hprod : ((c:ℝ)*(q+1)+10) * Real.log n ≤ q*(ell n:ℝ)^2 / 8 := by
    calc
      _ ≤ (q*(2*(c:ℝ)+10)) * (ell n:ℝ) := by
        exact mul_le_mul hr hlog (Real.log_natCast_nonneg _) (by positivity)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (q:ℝ)*ell n by positivity)]
  calc
    _ ≤ (((n^c)^(q+1) : ℕ) : ℝ) * Real.exp (-((q:ℝ) * (ell n:ℝ)^2 / 8)) := by
      gcongr
    _ = Real.exp (((c:ℝ)*(q+1)) * Real.log n - (q:ℝ)*(ell n:ℝ)^2/8) := by
      rw [← pow_mul, Nat.cast_pow, ← Real.exp_log (pow_pos hp (c*(q+1))),
        Real.log_pow, ← Real.exp_add]
      push_cast
      ring_nf
    _ ≤ Real.exp (-(10 * Real.log n)) := by
      rw [Real.exp_le_exp]
      linarith
    _ = _ := by
      rw [Real.exp_neg, show (10:ℝ) = ↑(10:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hp,
        one_div]

theorem subsample {n q m c H s : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hm : m+1 ≤ n^c) (hl : 8*(2*c+10) ≤ ell n)
    (hm' : 0 < m) (hH : 0 < H) (hs : q*H*(ell n)^2 ≤ s)
    (F : Finset (Finset (Fin m))) (hF : F.card ≤ (m+1)^(q+1)) :
    ∃ B : Finset (Fin s → Fin m),
      (B.card : ℝ) / Fintype.card (Fin s → Fin m) ≤ 1 / (n:ℝ)^10 ∧
      ∀ x ∉ B, ∀ D ∈ F, 2*H*sampleErrors D x ≤ s → H*D.card ≤ m := by
  have : NeZero m := ⟨hm'.ne'⟩
  let G := F.filter fun D => m < H*D.card
  let bad := fun (D : Finset (Fin m)) (_ : Fin s) (j : Fin m) => j ∈ D
  have hp : (0:ℝ) < H := by positivity
  have mp : (0:ℝ) < m := by positivity
  have high : ∀ D ∈ G, (s:ℝ)/H ≤
      ∑ i, ((univ.filter (bad D i)).card : ℝ) / Fintype.card (Fin m) := by
    intro D hD
    have h : (m:ℝ) ≤ H*(D.card:ℝ) := by exact_mod_cast (mem_filter.mp hD).2.le
    have eq (i : Fin s) : univ.filter (bad D i) = D := by ext; simp [bad]
    simp_rw [eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_div_assoc, div_le_div_iff₀ hp mp]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) s)]
  have prob := sharp_union G bad (s/(2*H)) ((s:ℝ)/H) high
  have expb : ((s/(2*H) : ℕ):ℝ) - (s:ℝ)/H*(5/8) ≤ -((q:ℝ)*(ell n:ℝ)^2/8) := by
    have h1 : ((s/(2*H) : ℕ):ℝ)*(2*H) ≤ (s:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self s (2*H)
    have h2 : (q:ℝ)*H*(ell n:ℝ)^2 ≤ (s:ℝ) := by exact_mod_cast hs
    field_simp
    linarith only [h1,h2]
  have pos : 0 < (Fintype.card (Fin s → Fin m):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have gc : G.card ≤ (m+1)^(q+1) := (card_filter_le _ _).trans hF
  have pr := (div_le_iff₀ pos).mpr prob
  refine ⟨_,pr.trans (le_trans ?_ (pattern_decay hn hq hm hl)),?_⟩
  · exact mul_le_mul (Nat.cast_le.mpr gc) (Real.exp_le_exp.mpr expb)
      (Real.exp_pos _).le (by positivity)
  intro x hx D hD low
  by_contra! hn
  exact hx (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hD,hn⟩,mem_filter.mpr ⟨mem_univ x,
    (Nat.le_div_iff_mul_le (by positivity : 0 < 2*H)).mpr
      ((Nat.mul_comm _ _).trans_le low)⟩⟩)

end XYSort
end

-- Solutions.SignCount
section
namespace XYSort
open Finset
variable {m q : ℕ}
noncomputable def patterns (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) : Finset (Finset (Fin m)) := by
  classical
  exact univ.filter (fun S => ∃ x, violations A b x = S)

theorem mem_patterns {A : Fin m → Fin q → ℝ} {b : Fin m → ℝ} {S : Finset (Fin m)} :
    S ∈ patterns A b ↔ ∃ x, violations A b x = S := by
  classical
  simp [patterns]

/-- If all violation patterns on S are realized, then the rows in S are independent.
For a putative dependence, choose two assignments that violate exactly its negative
and positive supports respectively. Their difference tests the dependence. -/
theorem shattered_independent (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ)
    (S : Finset (Fin m)) (h : (patterns A b).Shatters S) :
    LinearIndepOn ℝ A (↑S : Set (Fin m)) := by
  rw [linearIndepOn_finset_iff]
  intro c hc
  have realize (P : Fin m → Prop) [DecidablePred P] :
      ∃ x : Fin q → ℝ, ∀ i ∈ S, (∑ j, A i j * x j) < b i ↔ P i := by
    obtain ⟨U,hU,he⟩ := h (filter_subset P S)
    obtain ⟨x,rfl⟩ := mem_patterns.mp hU
    refine ⟨x,fun i hi => ?_⟩
    simpa [violations,hi] using (show i ∈ S ∩ violations A b x ↔ i ∈ S.filter P by rw [he])
  obtain ⟨x,hx⟩ := realize (fun i => c i < 0)
  obtain ⟨y,hy⟩ := realize (fun i => 0 < c i)
  let w (i : Fin m) := c i * ((∑ j, A i j * x j) - ∑ j, A i j * y j)
  have hpos (i : Fin m) (hi : i ∈ S) (hne : c i ≠ 0) : 0 < w i := by
    rcases lt_or_gt_of_ne hne with hneg|hpos
    · have ha := (hx i hi).mpr hneg
      have hb := le_of_not_gt (mt (hy i hi).mp (not_lt_of_ge hneg.le))
      exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr (ha.trans_le hb))
    · have ha := (hy i hi).mpr hpos
      have hb := le_of_not_gt (mt (hx i hi).mp (not_lt_of_ge hpos.le))
      exact mul_pos hpos (sub_pos.mpr (ha.trans_le hb))
  have hd (u : Fin q → ℝ) : ∑ i ∈ S, c i * (∑ j, A i j * u j) = 0 := by
    have hj (j : Fin q) : ∑ i ∈ S, c i * A i j = 0 := by
      simpa [Finset.sum_apply,Pi.smul_apply] using congrFun hc j
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,hj,zero_mul]
    simp
  have hz : ∑ i ∈ S, w i = 0 := by
    simp only [w, mul_sub, sum_sub_distrib, hd,sub_self]
  intro i hi
  by_contra he
  apply (ne_of_gt (sum_pos' (f := w) (s := S) ?_ ⟨i,hi,hpos i hi he⟩)) hz
  intro j hj
  by_cases h0 : c j = 0
  · simp [w,h0]
  exact (hpos j hj h0).le

private theorem small_sets (m d : ℕ) : ∑ i ∈ Iic d, m.choose i ≤ (m+1)^d := by
  have he : Iic d = range (d+1) := by ext i; simp
  rw [he]
  clear he
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    calc
      _ ≤ (m+1)^d + m^(d+1) := Nat.add_le_add ih (Nat.choose_le_pow _ _)
      _ ≤ (m+1)^d + (m+1)^d*m :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ m) d)) _
      _ = _ := by ring

theorem sign_count_sharp (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) :
    (patterns A b).card ≤ (m+1)^q := by
  have hv : (patterns A b).vcDim ≤ q := by
    apply Finset.sup_le
    intro S hS
    have hi := shattered_independent A b S (mem_shatterer.mp hS)
    have hc := hi.fintype_card_le_finrank
    simpa [Module.finrank_pi] using hc
  apply (card_le_card_shatterer _).trans
  apply (card_shatterer_le_sum_vcDim (𝒜 := patterns A b)).trans
  rw [Fintype.card_fin]
  exact (small_sets _ _).trans (Nat.pow_le_pow_right (Nat.succ_pos m) hv)

theorem sign_count (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) :
    (patterns A b).card ≤ (m+1)^(q+1) :=
  (sign_count_sharp A b).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ _))

end XYSort
end

-- Solutions.Claim41
section
namespace XYSort
open Filter Finset
/-- Claim 4.1. H is the integer parameter rounded up in the paper. A polynomial
bound on the number of rows is uniform; the dimension and H can depend on n. -/
theorem claim41 (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m q H : ℕ, 0 < m → m ≤ n^c → 1 ≤ q → 0 < H →
    ∀ (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ),
    let s := q*H*(ell n)^2
    ∃ B : Finset (Fin s → Fin m),
      (B.card : ℝ) / Fintype.card (Fin s → Fin m) ≤ 1 / (n:ℝ)^10 ∧
      ∀ x ∉ B, ∀ z : Fin q → ℝ, 2*H*sampleErrors (violations A b z) x ≤ s →
        H*(violations A b z).card ≤ m := by
  let K := 8*(2*(c+1)+10)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2^K)] with n hn hk
  intro m q H hm hp hq hH A b s
  have hle : m+1 ≤ n^(c+1) := by
    rw [pow_succ]; nlinarith
  have hlarge : K ≤ ell n := by
    rw [← Nat.clog_pow 2 K (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  obtain ⟨B,prob,good⟩ := subsample hn hq hle hlarge hm hH le_rfl _ (sign_count A b)
  exact ⟨B,prob,fun x hx z => good x hx _ (mem_patterns.mpr ⟨z,rfl⟩)⟩

end XYSort
end

-- Solutions.BlockSamples
section
namespace XYSort
open Finset Filter
/-- Each block may use a different finite probability space. -/
theorem independent_union {ι : Type} [Fintype ι] (Ω : ι → Type)
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] [DecidableEq ι]
    (B : ∀ i, Finset (Ω i)) (ε : ℝ)
    (hp : ∀ i, ((B i).card : ℝ) / Fintype.card (Ω i) ≤ ε) :
    ∃ bad : Finset (∀ i, Ω i),
      (bad.card : ℝ) / Fintype.card (∀ i, Ω i) ≤ Fintype.card ι * ε ∧
      ∀ x ∉ bad, ∀ i, x i ∉ B i := by
  classical
  let T := ∀ i, Ω i
  let A := fun i => univ.filter (fun x : T => x i ∈ B i)
  have bound (i : ι) : ((A i).card : ℝ) ≤ ε * Fintype.card T := by
    let swap : T × Ω i → T × Ω i := fun z => (Function.update z.1 i z.2, z.1 i)
    have inv : ∀ z, swap (swap z) = z := by rintro ⟨x,u⟩; simp [swap]
    let f := fun z : T × Ω i => if z.1 i ∈ B i then (1:ℝ) else 0
    have eq : ∑ z, f z = ∑ z, f (swap z) :=
      sum_bij' (fun z _ => swap z) (fun z _ => swap z)
        (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
        (fun z _ => inv z) (fun z _ => inv z) (fun z _ => by rw [inv])
    have lhs : ∑ z, f z = (Fintype.card (Ω i):ℝ) * (A i).card := by
      rw [Fintype.sum_prod_type,sum_comm]
      simp [f,A]
    have rhs : (∑ z, f (swap z)) = (Fintype.card T:ℝ) * (B i).card := by
      rw [Fintype.sum_prod_type]
      simp [f,swap]
    have pos : (0:ℝ) < Fintype.card (Ω i) := Nat.cast_pos.mpr Fintype.card_pos
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [← lhs,eq,rhs]
    apply (mul_le_mul_of_nonneg_left ((div_le_iff₀ pos).mp (hp i)) (Nat.cast_nonneg _)).trans
    exact le_of_eq (by ring)
  refine ⟨univ.biUnion A,?_,?_⟩
  · apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    apply ((Nat.cast_le (α := ℝ)).mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum (fun i _ => bound i)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  · intro x hx i hi
    exact hx (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)

/-- Section 5.5, restricted to the blocks with at least one remaining
inequality. The dimensions, sample lengths and solution vectors vary by block. -/
theorem all_block_samples :
    ∀ᶠ n : ℕ in atTop, ∀ k H : ℕ, k ≤ n^2 → 0 < H →
      ∀ (m q : Fin k → ℕ), (∀ i, 0 < m i) → (∑ i, m i) ≤ n^2 →
      (∀ i, 1 ≤ q i) → ∀ (F : ∀ i, Fin (m i) → Fin (q i) → ℝ),
      let s := fun i => blockSampleCount n (q i) H
      let T := ∀ i, Fin (s i) → Fin (m i)
      ∃ bad : Finset T, (bad.card : ℝ) / Fintype.card T ≤ 1 / (n:ℝ)^8 ∧
        ∀ x ∉ bad, ∀ z : ∀ i, Fin (q i) → ℝ,
          (∀ i, 2 * H * sampleErrors (violations (F i) 1 (z i)) (x i) ≤ s i) →
          H * (∑ i, (violations (F i) 1 (z i)).card) ≤ ∑ i, m i := by
  filter_upwards [claim41 2,eventually_ge_atTop 2] with n h41 hn
  intro k H hk hH m q hm htotal hq F s T
  let _ : ∀ i, Nonempty (Fin (m i)) := fun i => ⟨⟨0,hm i⟩⟩
  have hle (i : Fin k) : m i ≤ n^2 :=
    (single_le_sum (f := m) (fun j _ => Nat.zero_le _) (mem_univ i)).trans htotal
  choose B hprob correct using fun i => h41 (m i) (q i) H (hm i) (hle i) (hq i) hH (F i) 1
  obtain ⟨bad,hbad,ok⟩ := independent_union (fun i => Fin (s i) → Fin (m i)) B (1/(n:ℝ)^10) (fun i => hprob i)
  refine ⟨bad,hbad.trans ?_,?_⟩
  · rw [Fintype.card_fin]
    have pos : 0 < (n:ℝ) := by positivity
    calc
      _ ≤ (n:ℝ)^2 * (1 / (n:ℝ)^10) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      _ = _ := by field_simp
  intro x hx z few
  rw [mul_sum]
  exact sum_le_sum (fun i _ => correct i (x i) (ok x hx i) (z i) (few i))

end XYSort
end

-- Solutions.RadixSize
section
namespace XYSort
variable (P : Program) {n m k : ℕ}
/-- One more bit than the floor logarithm strictly dominates the input
size. Repeating that group of bits gives the program's radix. -/
theorem radix_lower (n : ℕ) : (n+1)^(P.factor+1) < radix P n := by
  rw [radix,Nat.mul_comm (P.factor+1),Nat.pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _))
    (Nat.succ_ne_zero _)

theorem radix_power_lt (n : ℕ) {a : ℕ} (ha : a ≤ P.factor + 1) :
    n^a < radix P n := by
  exact (Nat.pow_le_pow_left (Nat.le_succ n) a).trans_lt
    ((Nat.pow_le_pow_right (Nat.succ_pos _) ha).trans_lt (radix_lower P n))

end XYSort
end

-- Solutions.BlockDrawLaw
section
namespace XYSort.RAM.BlockDraw
open Finset Filter
variable {n M : ℕ} {F : Family M}
theorem cap_bound (n : ℕ) : cut n + capacity n = n^2 := by unfold cut capacity cut; omega

theorem eventually_bounds :
    ∀ᶠ n : ℕ in atTop, ∀ {M : ℕ} {F : Family M} {P Q : Fin M → IndexPair n},
      M ≤ n^2 → F.Reduces P Q → (∑ i, F.q i) ≤ 30002*n → Bounds n F := by
  filter_upwards [eventually_ge_atTop 16,eventually_polylog (120008^2) 4 (by decide)] with n hn hs
  intro M F P Q hm red small
  refine ⟨red.number.trans hm,red.positive,fun i => ?_,?_⟩
  · exact (single_le_sum (f:=F.m) (fun j _ => Nat.zero_le _) (mem_univ i)).trans (red.size.trans hm)
  have hsqp : (Hpar n)^2 ≤ n := by
    obtain ⟨p,_,_,h⟩ := rootCeil_bounds (p:=1000) hn (by decide)
    exact (Nat.pow_le_pow_right p (show 2 ≤ 4 by decide)).trans h
  have scale : 120008*(ell n)^2 * Hpar n ≤ n := by
    apply le_of_not_gt
    intro gt
    have le : (120008*(ell n)^2 * Hpar n)^2 ≤ n*n := by
      rw [mul_pow,mul_pow,←pow_mul]
      exact Nat.mul_le_mul hs hsqp
    exact (Nat.mul_self_lt_mul_self gt).not_ge (by rwa [pow_two] at le)
  have room : 4 * (∑ i, count n F i) ≤ n^2 := by
    simp only [count,blockSampleCount,←sum_mul]
    calc
      _ ≤ 4 * (30002*n * Hpar n * ell n^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small))
      _ = (120008*ell n^2*Hpar n)*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ scale
      _ = n^2 := (pow_two _).symm
  unfold capacity cut
  omega

end XYSort.RAM.BlockDraw
end

-- Solutions.KeyCells
section
namespace XYSort.RAM
open Finset
variable {n : ℕ}
theorem indexCell_val (i : Cell n) : (indexCell n i).val = i.1.val*n + i.2.val := by
  change i.2.val + n*i.1.val = _
  rw [Nat.mul_comm, Nat.add_comm]

end XYSort.RAM
end

-- Solutions.DecodeWord
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
noncomputable def calculate (tape : ℕ → Fin (radix P n)) (s : Data) : List Prim → Data
  | [] => s
  | p :: ps => calculate (dropTape tape 1) (p.eval P X Y s (tape 0)) ps

theorem straight_exec (ps : List Prim) (tape : ℕ → Fin (radix P n)) (s : Data) :
    Exec P X Y tape (straight ps) s ps.length (calculate P X Y tape s ps) := by
  induction ps generalizing s tape with
  | nil => exact .skip
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .seq (.prim p) (ih _ _)

end XYSort.RAM
end

-- Solutions.CompareCells
section
namespace XYSort.RAM
variable {n : ℕ}
theorem indexCell_decode (p : Cell n) :
    (indexCell n p).val / n = p.1.val ∧ (indexCell n p).val % n = p.2.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt p.1.isLt
  rw [indexCell_val,Nat.add_comm,Nat.add_mul_div_right _ _ hn,
    Nat.div_eq_of_lt p.2.isLt,Nat.zero_add,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt p.2.isLt]
  exact ⟨rfl,rfl⟩

end XYSort.RAM
end

-- Solutions.RangeLoop
section
namespace XYSort.RAM
open Finset
/-- Prefix cost, counting the guard, increment and jump in each iteration.
The final unsuccessful guard and exit jump add two further instructions. -/
def rangeCost (bodyCost : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∑ i ∈ range m, bodyCost i) + 3*m

theorem rangeCost_succ (c : ℕ → ℕ) (i : ℕ) :
    rangeCost c (i+1) = rangeCost c i + c i + 3 := by
  unfold rangeCost
  rw [sum_range_succ]
  omega

theorem rangeCost_const (c m : ℕ) : rangeCost (fun _ => c) m = (c+3)*m := by
  simp [rangeCost]
  ring

variable {n cur last one base m : ℕ}
  (P : Program) (X Y : Fin n → ℝ)
/-- A loop invariant may include arbitrary conditions on registers and
memory. Body runtimes can vary with data and tape, with per-index bounds. -/
theorem exec_range_bounds (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (lo hi : ℕ → ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ t b, Exec P X Y w body a t b ∧ lo i ≤ t ∧ t ≤ hi i ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ t z, Exec P X Y tape (rangeLoop cur last one body) s t z ∧
      rangeCost lo m + 2 ≤ t ∧ t ≤ rangeCost hi m + 2 ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have go (remaining i : ℕ) (he : i+remaining = m)
      (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) :
      ∃ t z, Exec P X Y w (rangeLoop cur last one body) a t z ∧
        rangeCost lo m + 2 ≤ rangeCost lo i + t ∧
        rangeCost hi i + t ≤ rangeCost hi m + 2 ∧
        z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
    induction remaining generalizing i a w with
    | zero =>
      rw [Nat.add_zero] at he
      subst i
      exact ⟨2,a,.whileFalse (by omega),le_rfl,le_rfl,hc,hl,ho,inv⟩
    | succ remaining ih =>
      obtain ⟨t,b,hb,low,high,bc,bl,bo,bI⟩ :=
        body_ok i (by omega) a (dropTape w 1) hc hl ho inv
      let d := b.write (radix P n) cur (base+i+1)
      have hinc : base+i+1 < radix P n := by omega
      have dc : d.reg cur = base+(i+1) := by
        rw [← Nat.add_assoc]
        simp [d,Data.write,Nat.mod_eq_of_lt hinc]
      have dl : d.reg last = base+m-1 := by simp [d,Data.write,diff.symm,bl]
      have do' : d.reg one = 1 := by simp [d,Data.write,diff'.symm,bo]
      have bodyExec : Exec P X Y (dropTape w 1) (.seq body (.bin cur .add cur one)) a (t+1) d := by
        apply Exec.seq hb
        change Exec _ _ _ _ _ _ _ (b.write _ _ _)
        rw [show base+i+1 = b.reg cur + b.reg one by rw [bc,bo]]
        exact .prim (.bin cur .add cur one)
      obtain ⟨u,z,hz,hlo,hhi,post⟩ := ih (i+1) (by omega) d
        (dropTape w (1+(t+1)+1)) dc dl do' bI
      rw [rangeCost_succ] at hlo hhi
      exact ⟨_,z,.whileTrue (by omega) bodyExec hz,by omega,by omega,post⟩
  simpa [rangeCost] using go m 0 (by omega) s tape start stop unit init

end XYSort.RAM
end

-- Solutions.MergeInterface
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Frame (s z : Data) (u l : ℕ) : Prop :=
  ∀ i, i < u ∨ u+l ≤ i → z.mem i = s.mem i

end XYSort.RAM.MS
end

-- Solutions.CofactorBound
section
namespace XYSort
open Matrix Finset
/-- D bounds the ratio of any absolute minor to any nonzero absolute
minor. Injective index maps allow arbitrary orderings of rows and columns. -/
def MinorBound {m q : ℕ} (F : Fin m → Fin q → ℝ) (D : ℝ) : Prop :=
  1 ≤ D ∧ ∀ (r t : ℕ) (f : Fin r → Fin m) (c : Fin r → Fin q)
    (g : Fin t → Fin m) (b : Fin t → Fin q),
    Function.Injective f → Function.Injective c →
    Function.Injective g → Function.Injective b →
    (Matrix.of (fun i j => F (g i) (b j))).det ≠ 0 →
    |(Matrix.of (fun i j => F (f i) (c j))).det| ≤
      D * |(Matrix.of (fun i j => F (g i) (b j))).det|

end XYSort
end

-- Solutions.MinorRatio
section
namespace XYSort
open Finset
noncomputable section
variable {m q : ℕ} (F : Fin m → Fin q → ℝ)
theorem minMinor_mem : minMinor F ∈ minorValues F := min'_mem _ _

theorem maxMinor_mem : maxMinor F ∈ minorValues F := max'_mem _ _

theorem minMinor_pos : 0 < minMinor F := ((mem_minorValues F _).mp (minMinor_mem F)).1

theorem minMinor_le_one : minMinor F ≤ 1 := min'_le _ _ (empty_minor F)

theorem one_le_maxMinor : 1 ≤ maxMinor F := le_max' _ _ (empty_minor F)

theorem one_le_minorRatio : 1 ≤ minorRatio F := by
  rw [minorRatio,le_div_iff₀ (minMinor_pos F),one_mul]
  exact (minMinor_le_one F).trans (one_le_maxMinor F)

theorem minorRatio_pos : 0 < minorRatio F := zero_lt_one.trans_le (one_le_minorRatio F)

/-- The ratio is attained by two actual minors, including when either
one is the empty minor. -/
theorem minorRatio_attained :
    ∃ (r t : ℕ) (f : Fin r → Fin m) (c : Fin r → Fin q)
        (g : Fin t → Fin m) (b : Fin t → Fin q),
      Function.Injective f ∧ Function.Injective c ∧ Function.Injective g ∧
      Function.Injective b ∧ (Matrix.of (fun i j => F (g i) (b j))).det ≠ 0 ∧
      minorRatio F = |(Matrix.of (fun i j => F (f i) (c j))).det| /
        |(Matrix.of (fun i j => F (g i) (b j))).det| := by
  obtain ⟨_,r,f,c,hf,hc,eq₁⟩ := (mem_minorValues F _).mp (maxMinor_mem F)
  obtain ⟨pos,t,g,b,hg,hb,eq₂⟩ := (mem_minorValues F _).mp (minMinor_mem F)
  refine ⟨r,t,f,c,g,b,hf,hc,hg,hb,abs_pos.mp (eq₂.symm ▸ pos),?_⟩
  rw [eq₁,eq₂,minorRatio]

/-- D(F) controls every minor ratio, with a zero numerator allowed. -/
theorem minorRatio_bound : MinorBound F (minorRatio F) := by
  refine ⟨one_le_minorRatio F,?_⟩
  intro r t f c g b hf hc hg hb ne
  let x := |(Matrix.of (fun i j => F (f i) (c j))).det|
  let y := |(Matrix.of (fun i j => F (g i) (b j))).det|
  have my : y ∈ minorValues F :=
    (mem_minorValues F _).mpr ⟨abs_pos.mpr ne,t,g,b,hg,hb,rfl⟩
  have low : minMinor F ≤ y := min'_le _ _ my
  have high : x ≤ maxMinor F := by
    rcases (abs_nonneg (Matrix.of (fun i j => F (f i) (c j))).det).eq_or_lt with h|h
    · exact (show x = 0 from h.symm).le.trans (zero_le_one.trans (one_le_maxMinor F))
    · exact le_max' _ _ ((mem_minorValues F x).mpr ⟨h,r,f,c,hf,hc,rfl⟩)
  calc
    x ≤ maxMinor F := high
    _ = minorRatio F * minMinor F := (div_mul_cancel₀ _ (minMinor_pos F).ne').symm
    _ ≤ minorRatio F * y := mul_le_mul_of_nonneg_left low (minorRatio_pos F).le

theorem minorBound_iff {D : ℝ} : MinorBound F D ↔ minorRatio F ≤ D := by
  constructor
  · intro h
    obtain ⟨r,t,f,c,g,b,hf,hc,hg,hb,ne,eq⟩ := minorRatio_attained F
    rw [eq,div_le_iff₀ (abs_pos.mpr ne)]
    exact h.2 r t f c g b hf hc hg hb ne
  · intro h
    refine ⟨(one_le_minorRatio F).trans h,?_⟩
    intro r t f c g b hf hc hg hb ne
    exact ((minorRatio_bound F).2 r t f c g b hf hc hg hb ne).trans
      (mul_le_mul_of_nonneg_right h (abs_nonneg _))

end
end XYSort
end

-- Solutions.SharedRows
section
namespace XYSort.Claim55
open Matrix Finset
variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {m q : ι → ℕ}
noncomputable def component (P : Matrix κ κ ℤ) (g e : κ → ℤ) :=
  ∑ j, (∑ t, (g t:ℝ) * (P.map (Int.cast : ℤ → ℝ))⁻¹ t j) * (e j:ℝ)

structure Shared (κ : Type) [Fintype κ] [DecidableEq κ]
    (F : ∀ i, Fin (m i) → Fin (q i) → ℝ) (L : ℕ) where
  P : Matrix κ κ ℤ
  unit : IsUnit (P.map (Int.cast : ℤ → ℝ))
  label : ι → ℕ
  unique : Function.Injective label
  G : ∀ i, Fin (m i) → κ → ℤ
  E : ∀ i, Fin (q i) → κ → ℤ
  R : ∀ i, Fin (m i) → Fin (q i) → ℤ
  bp : ∀ i j, (P i j).natAbs ≤ L
  bg : ∀ i j a, (G i j a).natAbs ≤ L
  be : ∀ i k a, (E i k a).natAbs ≤ L
  br : ∀ i j k, (R i j k).natAbs ≤ L
  entry : ∀ i j k, F i j k = (R i j k:ℝ) + component P (G i j) (E i k)
  upper : ∀ i h, label i < label h → ∀ j k, component P (G i j) (E h k) = 0

namespace Shared
variable {F : ∀ i, Fin (m i) → Fin (q i) → ℝ} {L : ℕ}
    (A : Shared κ F L) {r : ι → ℕ}
    (f : ∀ i, Fin (r i) → Fin (m i)) (c : ∀ i, Fin (r i) → Fin (q i))
abbrev Index (r : ι → ℕ) := Σ i, Fin (r i)

def left : Matrix (Index r) κ ℤ := Matrix.of fun x => A.G x.1 (f x.1 x.2)

def top : Matrix κ (Index r) ℤ := Matrix.of fun t x => - A.E x.1 (c x.1 x.2) t

variable [DecidableEq ι]
def localPart : Matrix (Index r) (Index r) ℤ :=
  Matrix.of fun x y => if h : x.1 = y.1 then
    A.R x.1 (f x.1 x.2) (h.symm ▸ (c y.1 y.2)) else 0

def augmented : Matrix (κ ⊕ Index r) (κ ⊕ Index r) ℤ :=
  fromBlocks A.P (A.top c) (A.left f) (A.localPart f c)

theorem augmented_bound (x y : κ ⊕ Index r) : (A.augmented f c x y).natAbs ≤ L := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact A.bp x y
    | inr y =>
      change (-A.E y.1 (c y.1 y.2) x).natAbs ≤ L
      rw [Int.natAbs_neg]
      exact A.be _ _ _
  | inr x =>
    cases y with
    | inl y => exact A.bg _ _ _
    | inr y =>
      change (A.localPart f c x y).natAbs ≤ L
      rw [localPart,of_apply]
      split
      · exact A.br _ _ _
      · exact Nat.zero_le _

omit [DecidableEq ι] in
theorem mul_entry (i h : ι) (j : Fin (r i)) (k : Fin (r h)) :
    (((A.left f).map (Int.cast : ℤ → ℝ) * (A.P.map (Int.cast : ℤ → ℝ))⁻¹) *
      (A.top c).map (Int.cast : ℤ → ℝ)) ⟨i,j⟩ ⟨h,k⟩ =
      -component A.P (A.G i (f i j)) (A.E h (c h k)) := by
  simp only [Matrix.mul_apply,left,top,Matrix.map_apply,of_apply,
    Int.cast_neg,mul_neg,sum_neg_distrib,component]

end Shared
end XYSort.Claim55
end

-- Solutions.SharedPivot
section
namespace XYSort.Claim55
open Matrix Finset
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {r : ι → ℕ}
noncomputable def schur {μ : Type} (P : Matrix κ κ ℤ)
    (E : Matrix κ μ ℤ) (G : Matrix μ κ ℤ) (R : Matrix μ μ ℤ) : Matrix μ μ ℝ :=
  R.map (Int.cast : ℤ → ℝ) - G.map (Int.cast : ℤ → ℝ) *
    (P.map (Int.cast : ℤ → ℝ))⁻¹ * E.map (Int.cast : ℤ → ℝ)

private def fiberEquiv (r : ι → ℕ) (i : ι) :
    Fin (r i) ≃ {a : Σ i, Fin (r i) // a.1 = i} where
  toFun x := ⟨⟨i,x⟩,rfl⟩
  invFun a := Fin.cast (congrArg r a.2) a.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨j,x⟩,h⟩
    change j = i at h
    subst j
    rfl

/-- A lower triangular family indexed by arbitrary injective block labels.
The determinant formula includes empty diagonal blocks. -/
theorem blocks_det (S : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℝ)
    (label : ι → ℕ) (inj : Function.Injective label)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (diag : ∀ i x y, S ⟨i,x⟩ ⟨i,y⟩ = B i x y)
    (tri : ∀ i j, label i < label j → ∀ x y, S ⟨i,x⟩ ⟨j,y⟩ = 0) :
    S.det = ∏ i, (B i).det := by
  let : LinearOrder ι := LinearOrder.lift' (fun i => OrderDual.toDual (label i)) inj
  have upper : S.BlockTriangular Sigma.fst := by
    intro i j h
    exact tri i.1 j.1 h i.2 j.2
  refine upper.det_fintype.trans (prod_congr rfl ?_)
  intro i _
  rw [← det_submatrix_equiv_self (fiberEquiv r i)]
  congr 1
  ext x y
  exact diag i x y

/-- One Schur complement accounts for the pivot matrix common to all
blocks. In particular there is only one factor of det P in the identity. -/
theorem shared_det (P : Matrix κ κ ℤ) (u : IsUnit (P.map (Int.cast : ℤ → ℝ)))
    (E : Matrix κ (Σ i, Fin (r i)) ℤ) (G : Matrix (Σ i, Fin (r i)) κ ℤ)
    (R : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℤ)
    (label : ι → ℕ) (inj : Function.Injective label)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (diag : ∀ i x y, schur P E G R ⟨i,x⟩ ⟨i,y⟩ = B i x y)
    (tri : ∀ i j, label i < label j → ∀ x y, schur P E G R ⟨i,x⟩ ⟨j,y⟩ = 0) :
    ((Matrix.fromBlocks P E G R).det:ℝ) = (P.det:ℝ) * ∏ i, (B i).det := by
  let f := (Int.cast : ℤ → ℝ)
  let : Invertible (P.map f) := u.invertible
  have cast : (Matrix.fromBlocks P E G R).map f =
      Matrix.fromBlocks (P.map f) (E.map f) (G.map f) (R.map f) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [Int.cast_det, Int.cast_det, cast, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  exact congrArg (fun d => (P.map f).det * d) (blocks_det _ label inj B diag tri)

end XYSort.Claim55
end

-- Solutions.ProjectionCost
section
namespace XYSort.Projection
open Finset
theorem padded_bounds {T : ℕ} (ht : 0 < T) : T ≤ padded T ∧ padded T ≤ 2*T := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  by_cases h : 1 < T
  · have hp : 0 < Nat.clog 2 T := Nat.clog_pos (by decide) h
    have small := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    unfold padded
    conv_lhs => arg 2; rw [← Nat.succ_pred_eq_of_pos hp]
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ small.le
  · have eq : Nat.clog 2 T ≤ 0 := Nat.clog_le_of_le_pow (by simp; omega)
    rw [padded,Nat.eq_zero_of_le_zero eq,pow_zero]
    omega

end XYSort.Projection
end

-- Solutions.TrialParameters
section
namespace XYSort.TrialParams
open Finset
noncomputable section
variable {n m q B : ℕ} {H : ℝ}
private theorem power_bounds (hm : 0 < m) :
    64 * (m:ℝ) ≤ ((2:ℝ)^exponent m)^2 ∧
      ((2:ℝ)^exponent m)^2 ≤ 256 * (m:ℝ) := by
  let c := Nat.clog 2 m
  let e := (c+1)/2
  obtain ⟨lo,hi⟩ := Projection.padded_bounds hm
  change m ≤ 2^c at lo
  change 2^c ≤ 2*m at hi
  have l : m ≤ 2^(e*2) := lo.trans (Nat.pow_le_pow_right (by decide) (by unfold e; omega))
  have u : 2^(e*2) ≤ 4*m := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) (show e*2 ≤ c+1 by unfold e; omega)).trans
    rw [pow_succ]
    omega
  have eq : (2^exponent m : ℕ)^2 = 64 * 2^(e*2) := by
    change (2^(3+e) : ℕ)^2 = _
    rw [pow_add,mul_pow,pow_mul 2 e 2]
    rfl
  have h : 64 * m ≤ (2^exponent m : ℕ)^2 ∧ (2^exponent m : ℕ)^2 ≤ 256 * m := by
    rw [eq]
    omega
  exact_mod_cast h

theorem eta_range (hm : 0 < m) :
    1 / (16 * Real.sqrt m) ≤ eta m ∧ eta m ≤ 1 / (8 * Real.sqrt m) := by
  have low := (power_bounds hm).1
  have high := (power_bounds hm).2
  have sq : (Real.sqrt m)^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hp : (0:ℝ) < 2^exponent m := by positivity
  have hroot : 0 < Real.sqrt m := by positivity
  constructor
  · apply one_div_le_one_div_of_le hp
    nlinarith
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith

end
end XYSort.TrialParams
end

-- Solutions.MinorWitness
section
namespace XYSort
open Matrix Finset
variable {m q : ℕ} {F : Fin m → Fin q → ℝ} {D : ℝ}
namespace NormalSolve
variable {n : ℕ} {H : ℝ}
theorem minorBits_iff (n t : ℕ) (D : ℝ) :
    minorBits n D ≤ ell n + t ↔ D ≤ 2^t := by
  rw [minorBits,Nat.add_le_add_iff_left,Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.ceil_le]
  simp

end NormalSolve
end XYSort
end

-- Solutions.MinorBitSum
section
namespace XYSort.Claim55
open Finset Matrix NormalSolve
theorem det_nat_bound {J : Type} [Fintype J] [DecidableEq J] {n w b : ℕ}
    (_hn : 2 ≤ n) (size : Fintype.card J ≤ n^w) (A : Matrix J J ℤ)
    (ha : ∀ i j, (A i j).natAbs ≤ n^b) : A.det.natAbs ≤ n^((w+b)*Fintype.card J) := by
  let N := Fintype.card J
  let absHom : ℤ →* ℕ :=
    { toFun := Int.natAbs, map_one' := Int.natAbs_one, map_mul' := Int.natAbs_mul }
  rw [Matrix.det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm J, ∏ _ : J, n^b := by
      apply sum_le_sum
      intro σ _
      rw [Int.cast_id,Int.natAbs_mul,Int.units_natAbs,one_mul]
      exact (map_prod absHom (fun i => A (σ i) i) univ).le.trans
        (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => ha (σ i) i))
    _ = N.factorial * (n^b)^N := by simp [Fintype.card_perm,N]
    _ ≤ (n^w)^N * (n^b)^N :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left size N))
    _ = _ := by rw [← mul_pow,← pow_add,← pow_mul]

variable {ι : Type} [Fintype ι]
/-- Rounding the logarithm up costs less than one extra bit per block. -/
private theorem factor_bound (x : ℝ) (hx : 1 ≤ x) :
    (2:ℝ)^(Nat.clog 2 ⌈x⌉₊) ≤ 2*x := by
  cases eq : Nat.clog 2 ⌈x⌉₊ with
  | zero => rw [pow_zero]; linarith
  | succ k =>
    have h : (2:ℝ)^k < x := by
      by_contra! le
      have t := (minorBits_iff 1 k x).mpr le
      rw [minorBits,eq] at t
      omega
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left h.le (by norm_num)

theorem bit_sum (D : ι → ℝ) (n a : ℕ) (hn : 2 ≤ n)
    (hd : ∀ i, 1 ≤ D i) (h : ∏ i, D i ≤ (n:ℝ)^a) :
    ∑ i, minorBits n (D i) ≤ (2*Fintype.card ι + a)*ell n := by
  let N := Fintype.card ι
  have he : 1 ≤ ell n := (show 1 ≤ 2 by omega).trans (parameter_bounds hn).1
  have hn' : (n:ℝ) ≤ 2^(ell n) := by
    exact_mod_cast (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n))
  have hlog : (∑ i, Nat.clog 2 ⌈D i⌉₊) ≤ N + a*ell n := by
    apply (pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
    calc
      _ = ∏ i, (2:ℝ)^Nat.clog 2 ⌈D i⌉₊ := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ i, 2 * D i := prod_le_prod (fun _ _ => by positivity) (fun i _ => factor_bound _ (hd i))
      _ = (2:ℝ)^N * ∏ i, D i := by rw [prod_mul_distrib,prod_const,card_univ]
      _ ≤ (2:ℝ)^N * (2^(ell n))^a :=
        mul_le_mul_of_nonneg_left (h.trans (pow_le_pow_left₀ (by positivity) hn' _)) (by positivity)
      _ = (2:ℝ)^(N+a*ell n) := by rw [← pow_mul,Nat.mul_comm (ell n),pow_add]
  simp only [minorBits,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
  have : N ≤ N * ell n := Nat.le_mul_of_pos_right N he
  change N * ell n + _ ≤ (2*N+a)*ell n
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end XYSort.Claim55
end

-- Solutions.MinorProduct
section
namespace XYSort.Claim55
open Finset
theorem minor_product {ι : Type} [Fintype ι] [DecidableEq ι] {m q : ι → ℕ}
    (F : ∀ i, Fin (m i) → Fin (q i) → ℝ) (p : ℝ) (hp : p ≠ 0) (U : ℕ)
    (lift : ∀ (r : ι → ℕ) (f : ∀ i, Fin (r i) → Fin (m i))
        (c : ∀ i, Fin (r i) → Fin (q i)),
      (∀ i, Function.Injective (f i)) → (∀ i, Function.Injective (c i)) →
      ∃ z : ℤ, (z:ℝ) = p * ∏ i, (Matrix.of (fun j k => F i (f i j) (c i k))).det ∧
        z.natAbs ≤ U) :
    ∏ i, minorRatio (F i) ≤ (U:ℝ) := by
  choose r t f c g b h using fun i => minorRatio_attained (F i)
  let num := fun i => (Matrix.of (fun j k => F i (f i j) (c i k))).det
  let den := fun i => (Matrix.of (fun j k => F i (g i j) (b i k))).det
  obtain ⟨x,ex,hx⟩ := lift r f c (fun i => (h i).1) (fun i => (h i).2.1)
  obtain ⟨y,ey,_⟩ := lift t g b (fun i => (h i).2.2.1) (fun i => (h i).2.2.2.1)
  change (x:ℝ) = p * ∏ i, num i at ex
  change (y:ℝ) = p * ∏ i, den i at ey
  have ny : (y:ℝ) ≠ 0 := by
    rw [ey]
    exact mul_ne_zero hp (prod_ne_zero_iff.mpr fun i _ => (h i).2.2.2.2.1)
  have yr : (1:ℝ) ≤ |(y:ℝ)| := by
    have nz : y ≠ 0 := by exact_mod_cast ny
    have lb : 1 ≤ y.natAbs := Int.natAbs_pos.mpr nz
    have cast := Nat.cast_le (α := ℝ) |>.mpr lb
    rwa [Nat.cast_one,Nat.cast_natAbs,Int.cast_abs] at cast
  have xr : |(x:ℝ)| ≤ (U:ℝ) := by
    have cast := Nat.cast_le (α := ℝ) |>.mpr hx
    rwa [Nat.cast_natAbs,Int.cast_abs] at cast
  calc
    ∏ i, minorRatio (F i) = ∏ i, |num i| / |den i| :=
      prod_congr rfl fun i _ => (h i).2.2.2.2.2
    _ = |(x:ℝ)| / |(y:ℝ)| := by
      rw [prod_div_distrib,← abs_prod,← abs_prod,ex,ey,abs_mul,abs_mul,
        mul_div_mul_left _ _ (abs_pos.mpr hp).ne']
    _ ≤ (U:ℝ) := (div_le_self (abs_nonneg _) yr).trans xr

end XYSort.Claim55
end

-- Solutions.SharedDeterminant
section
namespace XYSort.Claim55
open Matrix Finset NormalSolve
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m q : ι → ℕ} {F : ∀ i, Fin (m i) → Fin (q i) → ℝ} {n b w : ℕ}
namespace Shared
theorem sum_bound (A : Shared κ F (n^b)) (hn : 2 ≤ n)
    (size : Fintype.card κ + ∑ i, q i ≤ n^w) :
    (∑ i, minorBits n (minorRatio (F i))) ≤
      (2*Fintype.card ι+(w+b)*(Fintype.card κ+∑i, q i))*ell n := by
  apply bit_sum (fun i => minorRatio (F i)) n _ hn (fun i => one_le_minorRatio _)
  have hp : (A.P.det : ℝ) ≠ 0 := by
    rw [Int.cast_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp A.unit).ne_zero
  rw [← Nat.cast_pow]
  apply minor_product F (A.P.det:ℝ) hp
  intro r f c _ hf
  refine ⟨(A.augmented f c).det, ?_, ?_⟩
  · apply shared_det A.P A.unit (A.top c) (A.left f) (A.localPart f c)
      A.label A.unique (fun i => Matrix.of fun x y => F i (f i x) (c i y))
    · intro i x y
      rw [schur, Matrix.sub_apply, A.mul_entry f c]
      simp [localPart, A.entry]
    · intro i j lt x y
      have ne : i ≠ j := ne_of_apply_ne A.label lt.ne
      rw [schur, Matrix.sub_apply, A.mul_entry f c, A.upper i j lt]
      simp [localPart, ne]
  · have bound : Fintype.card (κ ⊕ Index r) ≤ Fintype.card κ + ∑ i, q i := by
      simp only [Index,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
      exact Nat.add_le_add_left (sum_le_sum fun i _ => by
        simpa using Fintype.card_le_of_injective (c i) (hf i)) _
    exact (det_nat_bound hn (bound.trans size) (A.augmented f c)
      (A.augmented_bound f c)).trans (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ bound))

end Shared
theorem int_sum_bound (F : ∀ i, Fin (m i) → Fin (q i) → ℝ)
    (hn : 2 ≤ n) (size : ∑ i, q i ≤ n^w) (label : ι → ℕ)
    (inj : Function.Injective label)
    (h : ∀ i x y, ∃ z : ℤ, F i x y = z ∧ z.natAbs ≤ n^b) :
    (∑ i, minorBits n (minorRatio (F i))) ≤
      (2*Fintype.card ι+(w+b)*(∑i, q i))*ell n := by
  choose R e hr using h
  let A : Shared Empty F (n^b) := {
    P := 1
    unit := by
      have eq : (1 : Matrix Empty Empty ℤ).map (Int.cast : ℤ → ℝ) = 1 :=
        Subsingleton.elim _ _
      rw [eq]
      exact isUnit_one
    label := label
    unique := inj
    G := fun _ _ => Empty.elim
    E := fun _ _ => Empty.elim
    R := R
    bp := fun i => i.elim
    bg := fun _ _ i => i.elim
    be := fun _ _ i => i.elim
    br := hr
    entry := by intro i x y; simpa [component] using e i x y
    upper := by intros; simp [component] }
  simpa using A.sum_bound (w:=w) hn (by simpa using size)

end XYSort.Claim55
end

-- Solutions.BlockEntries
section
namespace XYSort.Blocks.Plan
open Finset
open scoped Classical
variable {M q H n k a : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ}
    {c : Fin M → G → ℤ} {t : Fin M} {j : A.P}
/-- On a diagonal block the pivot column agrees with the original
chronological expansion, including zero entries at later pivots. -/
theorem pivot_entry (h : Valid A n H k a good time g c)
    (he : A.block H t = A.coordBlock H (.inl j)) :
    (A.coeff H a c t (.inl j) : ℝ) = (A.α t j : ℝ) := by
  simp only [coeff, chosen, repCol, reduceCtorEq, ↓reduceIte, sum_const_zero,
    add_zero, Sum.inl.injEq, sum_ite_eq']
  split
  · rfl
  · rename_i hj
    have hlt : t < j.val := by
      by_contra! hle
      exact hj (mem_filter.mpr ⟨mem_univ _, (blockNo_eq (h.mono hle)).mp he.symm⟩)
    rw [h.basis.causal _ _ (.inr hlt)]

/-- No pivot from a strictly later block can contribute. -/
theorem pivot_zero (h : Valid A n H k a good time g c)
    (hlt : A.block H t < A.coordBlock H (.inl j)) :
    A.α t j = 0 := by
  apply h.basis.causal _ _ ∘ Or.inr
  exact lt_of_not_ge (fun hle => hlt.not_ge (blockNo_mono _ (h.mono hle)))

/-- Representative columns aggregate integer gap coefficients. Each gap
can contribute at most once in each round. -/
theorem nonpivot_entry (A : Plan M G) {x : A.Coord}
    (hx : ∀ j : A.P, x ≠ Sum.inl j) (hc : Forest.mass (c t) ≤ n^4) :
    ∃ z : ℤ, (A.coeff H a c t x : ℝ) = z ∧ z.natAbs ≤ a*n^4 := by
  refine ⟨∑ i ∈ A.gapTerms H t, ∑ r ∈ range a,
    if A.chosen i r = x then c t (A.e i) else 0, ?_, ?_⟩
  · have hne (j : A.P) : Sum.inl j ≠ x := (hx j).symm
    simp only [coeff, hne, ↓reduceIte, sum_const_zero, zero_add, Rat.cast_sum,
      apply_ite Rat.cast, Rat.cast_intCast, Rat.cast_zero, Int.cast_sum,
      apply_ite Int.cast, Int.cast_zero]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ A.gapTerms H t, ∑ _r ∈ range a, (c t (A.e i)).natAbs := by
      refine sum_le_sum fun i _ => (Int.natAbs_sum_le _ _).trans ?_
      refine sum_le_sum fun r _ => ?_
      split <;> simp
    _ = a * ∑ i ∈ A.gapTerms H t, (c t (A.e i)).natAbs := by simp [mul_sum]
    _ ≤ a * ∑ i, (c t (A.e i)).natAbs :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
    _ ≤ a * n^4 := by
      rw [A.e.sum_comp (fun i => (c t i).natAbs)]
      exact Nat.mul_le_mul_left _ hc

end XYSort.Blocks.Plan
end

-- Solutions.IntegerPivot
section
namespace XYSort.Blocks
open Matrix Finset
/-- The pivot matrix uses the same selected columns at every time.
Multiplying the restricted row by its inverse gives the coefficients α. -/
theorem pivot_inverse {m q : ℕ} {P : Finset (Fin m)} {good : Finset (Fin m)}
    {g : Fin m → Fin q → ℤ} {α : Fin m → Fin m → ℚ}
    (h : PivotBasis (ratRows g) good P α) :
    ∃ c : P → Fin q,
      let U := Matrix.of (fun i j : P => (g i (c j):ℝ))
      IsUnit U ∧ ∀ t ∈ good, ∀ j : P,
        (∑ k : P, (g t (c k):ℝ) * U⁻¹ k j) = (α t j:ℝ) := by
  obtain ⟨C,hC,T,applyT,applyGood⟩ := h.square_columns
  let e : P ≃ C := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hC.symm)
  let c : P → Fin q := fun k => e k
  let U := Matrix.of (fun i j : P => (g i (c j):ℝ))
  let b (j : P) : P → ℚ := Pi.single j 1
  let V : Matrix P P ℝ := Matrix.of fun k j => (T (b j) (e k):ℝ)
  have move (t : Fin m) (j : P) :
      (∑ k : P, (g t (c k):ℝ) * V k j) =
        ((∑ i : C, ratRows g t i * T (b j) i : ℚ):ℝ) := by
    rw [Rat.cast_sum]
    simpa only [Rat.cast_mul,ratRows,Rat.cast_intCast,c,V,of_apply] using
      e.sum_comp (fun i : C => (g t i:ℝ) * (T (b j) i:ℝ))
  have right : U * V = 1 := by
    ext i j
    rw [mul_apply,one_apply]
    change (∑ k : P, (g i (c k):ℝ) * V k j) = _
    rw [move,applyT]
    by_cases hij : i = j <;> simp [b,hij]
  refine ⟨c,(isUnit_iff_isUnit_det U).mpr (isUnit_det_of_right_inverse right),?_⟩
  intro t ht j
  change (∑ k : P, (g t (c k):ℝ) * U⁻¹ k j) = _
  rw [inv_eq_right_inv right,move,applyGood _ _ ht]
  simp [b,Pi.single_apply]

end XYSort.Blocks
end

-- Solutions.PlanMinorBound
section
namespace XYSort.Blocks
open Finset Matrix NormalSolve Claim55
open scoped Classical
variable {M q H n k a b w : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ}
    {c : Fin M → G → ℤ} {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
noncomputable def Plan.sampleMatrix (A : Plan M G) (H a : ℕ) (L : ι → ℕ)
    (c : Fin M → G → ℤ) (rows : ∀ i, Fin (m i) → Fin M) (i : ι) (x : Fin (m i))
    (y : Fin (A.cols H a (L i)).card) : ℝ :=
  A.matrix H a (L i) c (rows i x) y

theorem Valid.minor_bound (h : Valid A n H k a good time g c)
    (hn : 2 ≤ n) (L : ι → ℕ) (inj : Function.Injective L)
    (rows : ∀ i, Fin (m i) → Fin M) (hr : ∀ i j, rows i j ∈ good)
    (lab : ∀ i j, A.block H (rows i j) = L i)
    (hg : ∀ t ∈ good, ∀ j, (g t j).natAbs ≤ n^b)
    (hc : ∀ t ∈ good, Forest.mass (c t) ≤ n^4)
    (ha : a*n^4 ≤ n^b)
    (size : A.P.card + ∑ i, (A.cols H a (L i)).card ≤ n^w) :
    (∑ i, minorBits n (minorRatio (A.sampleMatrix H a L c rows i))) ≤
      (2*Fintype.card ι+(w+b)*(A.P.card+∑ i, (A.cols H a (L i)).card))*ell n := by
  obtain ⟨d,u,eval⟩ := pivot_inverse h.basis
  let P := Matrix.of fun j t : A.P => g j (d t)
  let raw := fun t (j : A.P) => g t (d j)
  let col (i : ι) (y : Fin (A.cols H a (L i)).card) :=
    ((A.index H a (L i)).symm y).val
  have loc (i y) : A.coordBlock H (col i y) = L i :=
    A.coordBlock_eq ((A.index H a (L i)).symm y).property
  let sel (x : A.Coord) (j : A.P) : ℤ := if x = Sum.inl j then 1 else 0
  have pivot (t) (ht : t ∈ good) (p : A.P) :
      component P (raw t) (sel (.inl p)) = (A.α t p : ℝ) := by
    unfold component
    simp only [sel, Sum.inl.injEq, apply_ite Int.cast, Int.cast_one, Int.cast_zero,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    exact eval t ht p
  have empty (t) (x : A.Coord) (hx : ∀ p, x ≠ Sum.inl p) :
      component P (raw t) (sel x) = 0 := by
    simp [component,sel,hx]
  have localZ (i x y) : ∃ z : ℤ, z.natAbs ≤ n^b ∧
      A.sampleMatrix H a L c rows i x y =
        (z:ℝ) + component P (raw (rows i x)) (sel (col i y)) := by
    change (∃ z : ℤ, z.natAbs ≤ n^b ∧
      (A.coeff H a c (rows i x) (col i y):ℝ) = _)
    by_cases hh : ∃ p, col i y = Sum.inl p
    · obtain ⟨p,he⟩ := hh
      refine ⟨0,Nat.zero_le _,?_⟩
      rw [he,Int.cast_zero,zero_add,pivot _ (hr i x)]
      apply Plan.pivot_entry h
      rw [← he,loc,lab]
    · have hx := not_exists.mp hh
      obtain ⟨z,eq,hz⟩ := A.nonpivot_entry (H:=H) (a:=a) hx (hc _ (hr i x))
      exact ⟨z,hz.trans ha,by rw [empty _ _ hx,add_zero,eq]⟩
  choose R br e using localZ
  have upper (i j) (lt : L i < L j) (x y) :
      component P (raw (rows i x)) (sel (col j y)) = 0 := by
    by_cases hh : ∃ p, col j y = Sum.inl p
    · obtain ⟨p,he⟩ := hh
      have hh : A.block H (rows i x) < A.coordBlock H (.inl p) := by
        rw [← he,loc,lab]
        exact lt
      rw [he,pivot _ (hr i x),Plan.pivot_zero h hh,Rat.cast_zero]
    · exact empty _ _ (not_exists.mp hh)
  let D : Shared A.P (A.sampleMatrix H a L c rows) (n^b) := {
    P := P
    unit := u
    label := L
    unique := inj
    G := fun i x => raw (rows i x)
    E := fun i y => sel (col i y)
    R := R
    bp := fun i j => hg _ (h.basis.subset i.property) (d j)
    bg := fun i x j => hg _ (hr i x) (d j)
    be := by
      intro i y j
      unfold sel
      split
      · exact Nat.one_le_pow _ _ (by omega)
      · exact Nat.zero_le _
    br := br
    entry := e
    upper := upper }
  simpa only [Fintype.card_coe] using D.sum_bound (w:=w) hn (by
    rw [Fintype.card_coe]; exact size)

theorem Plan.no_pivot_bound (A : Plan M G)
    (hn : 2 ≤ n) (L : ι → ℕ) (inj : Function.Injective L)
    (rows : ∀ i, Fin (m i) → Fin M)
    (none : ∀ i (j : A.P), A.coordBlock H (.inl j) ≠ L i)
    (hc : ∀ i x, Forest.mass (c (rows i x)) ≤ n^4)
    (ha : a*n^4 ≤ n^b)
    (size : ∑ i, (A.cols H a (L i)).card ≤ n^w) :
    (∑ i, minorBits n (minorRatio (A.sampleMatrix H a L c rows i))) ≤
      (2*Fintype.card ι+(w+b)*(∑ i, (A.cols H a (L i)).card))*ell n := by
  apply int_sum_bound _ hn size L inj
  intro i x y
  let z := (A.index H a (L i)).symm y
  have hx (p : A.P) : z.val ≠ Sum.inl p := by
    intro eq
    apply none i p
    rw [← eq]
    exact A.coordBlock_eq z.property
  obtain ⟨u,e,hu⟩ := A.nonpivot_entry (H:=H) (a:=a) hx (hc i x)
  exact ⟨u,e,hu.trans ha⟩

end XYSort.Blocks
end

-- Solutions.TotalCols
section
namespace XYSort.Blocks.Plan
open Finset
open scoped Classical
theorem total_cols {M : ℕ} {G : Type} [Fintype G] (A : Plan M G) (H a : ℕ)
    {ι : Type*} [Fintype ι] (L : ι → ℕ) (inj : Function.Injective L) :
    (∑ i, (A.cols H a (L i)).card) ≤ A.P.card + a * Fintype.card G := by
  have hdisj : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => A.cols H a (L i)) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij (inj ((A.coordBlock_eq hi).symm.trans (A.coordBlock_eq hj)))
  let piv : Finset A.Coord := (univ : Finset A.P).image Sum.inl
  let gaps (r : ℕ) := (univ : Finset (Listed A.m)).image (fun x => A.repCol x.1 r x.2)
  have sub : (univ.biUnion fun i => A.cols H a (L i)) ⊆ piv ∪ (range a).biUnion gaps := by
    intro x hx
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hx with hp | hg
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ j))
    obtain ⟨b,_,hg⟩ := mem_biUnion.mp hg
    obtain ⟨r,hr,hg⟩ := mem_biUnion.mp hg
    obtain ⟨j,_,rfl⟩ := mem_image.mp hg
    exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨⟨b,j⟩,mem_univ _,rfl⟩⟩)
  rw [← card_biUnion hdisj]
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  refine Nat.add_le_add (card_image_le.trans ?_) (card_biUnion_le.trans ?_)
  · rw [card_univ,Fintype.card_coe]
  calc
    _ ≤ ∑ _r ∈ range a, Fintype.card G := by
      refine sum_le_sum fun r _ => card_image_le.trans ?_
      rw [card_univ,Fintype.card_congr A.e]
    _ = _ := by simp

end XYSort.Blocks.Plan
end

-- Solutions.MixedCompress
section
namespace XYSort.Cross
open Finset Signed
variable {n M K : ℕ}
variable (P Q : Fin M → IndexPair n) (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M))
theorem sum_coords {R : Type} [AddCommMonoid R] (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0)
    (f : MixedCoord n M K → ℤ → R) (hzero : ∀ x, f x 0 = 0) :
    (∑ j : Fin U.card, f (.inl (coordOf U j)) (compactInputs P Q Φ U i j)) +
    (∑ j : G, f (.inr j) (compactGaps P Q Φ G i j)) =
      ∑ x, f x (row P Q Φ i x) := by
  let a := fun j => f (.inl j) (row P Q Φ i (.inl j))
  let b := fun j => f (.inr j) (row P Q Φ i (.inr j))
  have h₁ (j) (hj : j ∉ U) : a j = 0 := by
    have h (x) := ins x j hj
    simp [a,row,h,hzero]
  have h₂ (j) (_ : j ∈ univ) (hj : j ∉ G) : b j = 0 := by
    have h (x) := gaps x j hj
    simp [b,row,h,hzero]
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (sum_compress U a h₁)
    ((sum_coe_sort G b).trans (sum_subset (subset_univ G) h₂))

theorem compact_mass (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0) :
    Forest.mass (compactInputs P Q Φ U i) + Forest.mass (compactGaps P Q Φ G i) =
      Forest.mass (row P Q Φ i) :=
  sum_coords P Q Φ U G i ins gaps (fun _ z => z.natAbs) (fun _ => rfl)

theorem compact_identity (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0)
    (a : Input n → ℝ) (w : Fin K → ℝ) :
    Forest.eval (Sum.elim a w ∘ coordOf U) (compactInputs P Q Φ U i) +
      Forest.eval (gap P Q a ∘ (Subtype.val : G → Fin M)) (compactGaps P Q Φ G i) =
      Forest.eval (mixedWeight P Q a w) (row P Q Φ i) :=
  sum_coords P Q Φ U G i ins gaps (fun x z => (z : ℝ) * mixedWeight P Q a w x) (by simp)

end XYSort.Cross
end

-- Solutions.PlanSizes
section
namespace XYSort
open Finset
/-- Coefficient and dimension bounds for the original integer rows of a
comparison plan. The last bound counts the pivot columns twice, once in
the common pivot matrix and once among the block columns. -/
theorem plan_sizes {n M q : ℕ} {G : Type} [Fintype G]
    {good : Finset (Fin M)} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
    (hn : 4096 ≤ n) (size : q + Fintype.card G < n^50)
    (mass : ∀ i ∈ good, Forest.mass (g i) + Forest.mass (c i) ≤ n^4) :
    (∀ i ∈ good, ∀ j, (g i j).natAbs ≤ n^50) ∧
    (∀ i ∈ good, Forest.mass (c i) ≤ n^4) ∧
    digitRounds*n^4 ≤ n^50 ∧
    2*q + digitRounds*Fintype.card G ≤ n^51 := by
  have hpos : 0 < n := by omega
  have ha : digitRounds ≤ n := (by decide : digitRounds ≤ 4096).trans hn
  refine ⟨?_,fun i hi => (Nat.le_add_left _ _).trans (mass i hi),?_,?_⟩
  · intro i hi j
    have he : (g i j).natAbs ≤ Forest.mass (g i) :=
      single_le_sum (f := fun k => (g i k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact he.trans (((Nat.le_add_right _ _).trans (mass i hi)).trans
      (Nat.pow_le_pow_right hpos (by decide : 4 ≤ 50)))
  · calc
      digitRounds*n^4 ≤ n*n^4 := Nat.mul_le_mul_right _ ha
      _ = n^5 := (pow_succ' n 4).symm
      _ ≤ n^50 := Nat.pow_le_pow_right hpos (by decide)
  · calc
      2*q + digitRounds*Fintype.card G ≤ n*q + n*Fintype.card G :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ ha)
      _ = n*(q + Fintype.card G) := (Nat.mul_add _ _ _).symm
      _ ≤ n*n^50 := Nat.mul_le_mul_left _ size.le
      _ = n^51 := (pow_succ' n 50).symm

end XYSort
end

-- Solutions.SourceLinear
section
namespace XYSort.Cross
open Filter
private theorem root_eighth {n p : ℕ} (hn : 256 ≤ n) (hp : 16 ≤ p) :
    rootCeil n p ^ 8 ≤ n := by
  have ht := (rootCeil_bounds (by omega : 16 ≤ n) (by omega : 8 ≤ p)).2.2.1
  by_cases u : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left u 8).trans hn
  have e : 2 ≤ rootCeil n p - 1 := by omega
  calc
    _ ≤ (2*(rootCeil n p-1))^8 := Nat.pow_le_pow_left (by omega) _
    _ ≤ ((rootCeil n p-1)*(rootCeil n p-1))^8 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
    _ = (rootCeil n p-1)^16 := by ring
    _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans ht.le

/-- The light and heavy contributions to the source budget are each at most
    n for all sufficiently large n. -/
theorem source_two_le : ∀ᶠ n : ℕ in atTop, sourceLimit n ≤ 2*n := by
  filter_upwards [eventually_ge_atTop 256, eventually_polylog (160^4*16) 8 (by positivity),
    eventually_polylog 256 2 (by positivity)] with n hn hp hs
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hc := clog_four n
  have hl := Nat.log_le_clog 2 (4*n)
  have hr : roundCount n ≤ 5*ell n := by unfold roundCount; omega
  obtain ⟨hr1, _, hr2⟩ := lightR_range (show 0 < n by omega)
  have hh : Hpar n ^ 8 ≤ n := root_eighth hn (by decide : 16 ≤ 1000)
  have vol : volumeLimit n ≤ n := by
    unfold volumeLimit
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      _ ≤ (32*(5*ell n)*ell n*lightR n*(Hpar n)^2)^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)))) _
      _ = (160^4*(ell n)^8)*((lightR n)^2)^2*(Hpar n)^8 := by ring
      _ ≤ (160^4*(ell n)^8)*(4*n)^2*n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr2 _)) hh
      _ = ((160^4*16)*(ell n)^8)*n^3 := by ring
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ hp
      _ = n^4 := by ring
  have sm : 8 * Nat.log 2 (4*n) ≤ lightR n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ ≤ (16*ell n)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 256*(ell n)^2 := by ring
      _ ≤ n := hs
      _ ≤ _ := hr1
  have hdiv : 8*n*Nat.log 2 (4*n) / lightR n ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < lightR n from Nat.succ_pos _)
    exact (Nat.div_mul_le_self _ _).trans (by
      rw [Nat.mul_comm 8, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ sm)
  unfold sourceLimit
  omega

end XYSort.Cross
end

-- Solutions.PivotHeight
section
namespace XYSort.Blocks
open Matrix
/-- Bit bound for the common denominator and all numerator entries of
the pivot inverse. Replacing a row by a unit vector preserves the entry
bound, so the same determinant estimate applies to every cofactor. -/
theorem pivot_height {κ : Type} [Fintype κ] [DecidableEq κ] {n q : ℕ}
    (hn : 2 ≤ n) (hκ : Fintype.card κ ≤ q) (hq : q ≤ n^50)
    (U : Matrix κ κ ℤ) (hu : ∀ i j, (U i j).natAbs ≤ n^50) :
    U.det.natAbs ≤ 2^(100*q*ell n) ∧
    ∀ i j, (U.adjugate i j).natAbs ≤ 2^(100*q*ell n) := by
  have hpow : n ≤ 2^ell n :=
    (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n))
  have bound (A : Matrix κ κ ℤ) (hA : ∀ i j, (A i j).natAbs ≤ n^50) :
      A.det.natAbs ≤ 2^(100*q*ell n) := by
    calc
      A.det.natAbs ≤ n^(100*Fintype.card κ) :=
        Claim55.det_nat_bound hn (hκ.trans hq) A hA
      _ ≤ n^(100*q) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 100 hκ)
      _ ≤ (2^ell n)^(100*q) := Nat.pow_le_pow_left hpow _
      _ = _ := by rw [← pow_mul,Nat.mul_comm (ell n)]
  refine ⟨bound U hu,?_⟩
  intro i j
  rw [adjugate_apply]
  apply bound
  intro k l
  rw [updateRow_apply,Pi.single_apply]
  split
  · split
    · exact Nat.one_le_pow _ _ (by omega)
    · exact Nat.zero_le _
  · exact hu k l

end XYSort.Blocks
end

-- Solutions.LightLaw
section
namespace XYSort.RAM.Request
open Finset
open scoped Classical
variable {n M : ℕ} {U : Program}
theorem count_bound (hn : 16 ≤ n) : 0 < count n ∧ count n ≤ 5*(ell n)^2 := by
  have hp : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  have ht : roundCount n ≤ 5*ell n := by have := clog_four n; unfold roundCount; omega
  refine ⟨Nat.mul_pos (Nat.succ_pos _) hp,?_⟩
  rw [sq,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ht

theorem fits (hn : 16 ≤ n) (hbudget : 10*(ell n)^2 ≤ n) :
    count n * (2*n) ≤ n^2 := by
  have := (count_bound hn).2
  calc
    _ = (2*count n)*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (sq _).symm

end XYSort.RAM.Request
end

-- Solutions.LightRead
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data}
theorem space_of (hn : 32 ≤ n) (hf : 70 ≤ U.factor) (budget : 10*(ell n)^2≤n) :
    Space U n := by
  have mid : 24*n^2 ≤ n^3 := by rw [pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
  have big : 2*n^3 ≤ n^4 := by rw [pow_succ' n 3];exact Nat.mul_le_mul_right _ (by omega)
  have huge : 2*n^4 ≤ n^5 := by rw [pow_succ' n 4];exact Nat.mul_le_mul_right _ (by omega)
  have rad := radix_power_lt U n (a:=5) (by omega)
  exact ⟨hn,fits (by omega) budget,by rw [sq];exact Nat.le_mul_of_pos_left n (by omega),mid,big,by omega⟩

end XYSort.RAM.Request
end

-- Solutions.LightRow
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def ptrP (n : ℕ) := n^3+2*n^2

theorem links_move (h : Gap.Links s tag P Q) (hm : M≤n^2) (hn : 32≤n)
    (mem : ∀ a, a<ptrP n → z.mem a=s.mem a) :
    Gap.Links z tag P Q := by
  have sep : 24*n^2 ≤ n^3 := by rw [pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
  have pos : 0 < n^2 := by positivity
  have size := sampleLength_le (n:=n) (by omega)
  intro i
  dsimp only
  specialize h i
  dsimp only at h
  unfold ptrP at mem
  rw [mem (n^3+i.val) (by omega),mem (1+2*n^2+_) (by omega),
    mem (1+21*n^2+_) (by omega),mem (1+4*n^2+_) (by omega),mem (1+4*n^2+_) (by omega)]
  exact h

end XYSort.RAM.Request
end

-- Solutions.LightScale
section
namespace XYSort.RAM.Request
open MS
variable {n : ℕ} {U : Program} {s z : Data}
theorem four_clog (hn : 32≤n) : Nat.clog 2 (4*n) = ell n + 1 := by
  have p : 0<ell n := Nat.clog_pos (by decide) (by omega)
  have lt : 2^(ell n-1) < 2*n := Nat.pow_lt_of_lt_clog (show ell n-1<ell n by omega)
  have step : 2^ell n < 4*n := by
    rw [← show ell n-1+1=ell n from Nat.sub_add_cancel p, pow_succ]
    omega
  exact le_antisymm (clog_four _) ((Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr step)

theorem ell_space (hn : 32≤n) : 2^ell n < 4*n ∧ ell n ≤ 4*n := by
  have lt : 2^ell n < 4*n := Nat.pow_lt_of_lt_clog (by rw [four_clog hn];omega)
  exact ⟨lt,(Nat.lt_two_pow_self.trans lt).le⟩

end XYSort.RAM.Request
end

-- Solutions.BlockDrawData
section
namespace XYSort.RAM.BlockDraw
open Finset MS
variable {n M t : ℕ} {F : Family M} {U : Program} {s z y : Data}
theorem space_of (hn : 256 ≤ n) (hf : 70 ≤ U.factor) (budget : 10*ell n^2≤n) :
    Space U n := by
  have step (i : ℕ) : 256*n^i ≤ n^(i+1) := by
    rw [pow_succ'];exact Nat.mul_le_mul_right _ hn
  have h := Request.space_of (U:=U) (by omega) hf budget
  have h2 : 256*n^2 ≤ n^3 := step 2
  have h3 : 256*n^3 ≤ n^4 := step 3
  have h4 : 256*n^4 ≤ n^5 := step 4
  have h5 : 256*n^5 ≤ n^6 := step 5
  have h6 : n^6 < radix U n := radix_power_lt U n (by omega)
  have s := h.small
  have c := cap_bound n
  refine ⟨h,by omega,?_,?_,?_,h6,budget,hn⟩ <;> simp only [coins,sizes,out] <;> omega

end XYSort.RAM.BlockDraw
end

-- Solutions.BatchStep
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n q r t : ℕ} {s z : Data} {k : Event M → ℕ}
theorem spaces (hn : 30 ≤ n) :
    30*n ≤ n^2 ∧ 30*n^2 ≤ n^3 ∧ 30*n^3 ≤ n^4 ∧ 30*n^4 ≤ n^5 ∧ 30*n^5 ≤ n^6 := by
  have h (m : ℕ) : 30*n^m ≤ n^(m+1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ hn
  exact ⟨by simpa using h 1,h 2,h 3,h 4,h 5⟩

end XYSort.RAM.Gap.Batch
end

-- Solutions.FastInstall
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R a : ℕ}
private theorem installList_props (M : Mat R ℤ) (is : List (Fin R × Fin R)) :
    ClockSafe (installList M is) ∧ ClockDeterministic (installList M is) := by
  induction is with
  | nil => exact ⟨rfl,rfl⟩
  | cons p is ih =>
    rcases p with ⟨i,j⟩
    unfold ClockSafe ClockDeterministic at *
    rw [installList,Cmd.clockSafe,Cmd.clockDeterministic,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem install_safe (M : Mat R ℤ) : ClockSafe (install M) :=
  (installList_props M _).1

theorem install_det (M : Mat R ℤ) : ClockDeterministic (install M) :=
  (installList_props M _).2

end XYSort.RAM.FM
end

-- Solutions.FastPair
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R K d a u x y b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem tables_safe (K : ℕ) : ClockSafe (tables K) := by
  unfold ClockSafe tables put
  simp only [Cmd.clockSafe,show (install (forward K)).clockSafe=true
    from install_safe _,show (install (back K)).clockSafe=true from install_safe _]
  rfl

theorem tables_det (K : ℕ) : ClockDeterministic (tables K) := by
  unfold ClockDeterministic tables put
  simp only [Cmd.clockDeterministic,show (install (forward K)).clockDeterministic=true
    from install_det _,show (install (back K)).clockDeterministic=true from install_det _]
  rfl

end XYSort.RAM.FM
end

-- Solutions.FastBody
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem body_safe : ClockSafe body := rfl

theorem body_det : ClockDeterministic body := rfl

end XYSort.RAM.FM
end

-- Solutions.FastInitialize
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem initialize_safe (K : ℕ) : ClockSafe (initParams K) := by rfl

theorem initialize_det (K : ℕ) : ClockDeterministic (initParams K) := by rfl

end XYSort.RAM.FM
end

-- Solutions.FastProduct
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem multiply_safe (K : ℕ) : ClockSafe (multiply K) := by
  have i := initialize_safe K
  have t := tables_safe K
  have b := body_safe
  unfold ClockSafe at *
  rw [multiply,Cmd.clockSafe,Cmd.clockSafe,i,t,b]
  rfl

theorem multiply_det (K : ℕ) : ClockDeterministic (multiply K) := by
  have i := initialize_det K
  have t := tables_det K
  have b := body_det
  unfold ClockDeterministic at *
  rw [multiply,Cmd.clockDeterministic,Cmd.clockDeterministic,i,t,b]
  rfl

end XYSort.RAM.FM
end

-- Solutions.DivIter
section
namespace XYSort.RAM.DV
open MS XYSort.DivNewton
theorem prod_safe (K : ℕ) (i j o : Slot) : ClockSafe (prod K i j o) := by
  have h := FM.multiply_safe K
  unfold ClockSafe at *
  rw [prod,Cmd.clockSafe,h]
  rfl

theorem prod_det (K : ℕ) (i j o : Slot) : ClockDeterministic (prod K i j o) := by
  have h := FM.multiply_det K
  have good (v : Slot) : clockOrdinary v.reg=true := by cases v <;> rfl
  unfold ClockDeterministic at *
  rw [prod,Cmd.clockDeterministic,h]
  simp only [mulArgs,straight,Cmd.clockDeterministic,Prim.clockDeterministic,good]
  rfl

theorem update_safe (K : ℕ) : ClockSafe (update K) := by
  have h := prod_safe K .y .reci .lo
  have k := prod_safe K .reci .lo .tmp
  unfold ClockSafe at *
  rw [update,Cmd.clockSafe,Cmd.clockSafe,h,k]
  rfl

theorem update_det (K : ℕ) : ClockDeterministic (update K) := by
  have h := prod_det K .y .reci .lo
  have k := prod_det K .reci .lo .tmp
  unfold ClockDeterministic at *
  rw [update,Cmd.clockDeterministic,Cmd.clockDeterministic,h,k]
  rfl

variable {L : Layout} {n y u : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem iterate_safe (K : ℕ) : ClockSafe (iterateCmd K) := by
  have h := update_safe K
  unfold ClockSafe at *
  rw [iterateCmd,rangeLoop,Cmd.clockSafe,Cmd.clockSafe,h]
  rfl

theorem iterate_det (K : ℕ) : ClockDeterministic (iterateCmd K) := by
  have h := update_det K
  unfold ClockDeterministic at *
  rw [iterateCmd,rangeLoop,Cmd.clockDeterministic,Cmd.clockDeterministic,h]
  rfl

end XYSort.RAM.DV
end

-- Solutions.DivCorrect
section
namespace XYSort.RAM.DV
open MS XYSort.DivNewton
variable {L : Layout} {n x y q u : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem finish_safe (K : ℕ) : ClockSafe (finish K) := by
  have h := prod_safe K .x .reci .lo
  have k := prod_safe K .hi .y .tmp
  unfold ClockSafe at *
  rw [finish,Cmd.clockSafe,Cmd.clockSafe,h,k]
  rfl

theorem finish_det (K : ℕ) : ClockDeterministic (finish K) := by
  have h := prod_det K .x .reci .lo
  have k := prod_det K .hi .y .tmp
  unfold ClockDeterministic at *
  rw [finish,Cmd.clockDeterministic,Cmd.clockDeterministic,h,k]
  rfl

end XYSort.RAM.DV
end

-- Solutions.DivMachine
section
namespace XYSort.RAM.DV
open MS
theorem divide_safe (K : ℕ) : ClockSafe (divide K) := by
  have r := iterate_safe K
  have t := finish_safe K
  unfold ClockSafe at *
  rw [divide,Cmd.clockSafe,Cmd.clockSafe,Cmd.clockSafe,r,t]
  rfl

theorem divide_det (K : ℕ) : ClockDeterministic (divide K) := by
  have r := iterate_det K
  have t := finish_det K
  unfold ClockDeterministic at *
  rw [divide,Cmd.clockDeterministic,Cmd.clockDeterministic,Cmd.clockDeterministic,r,t]
  rfl

end XYSort.RAM.DV
end

-- Solutions.DivLeaf
section
namespace XYSort.RAM.DV
open MS
theorem leaf_safe (K : ℕ) : ClockSafe (leaf K) := by
  have h := divide_safe K
  unfold ClockSafe at *
  rw [leaf,Cmd.clockSafe,Cmd.clockSafe,h]
  rfl

theorem leaf_det (K : ℕ) : ClockDeterministic (leaf K) := by
  have h := divide_det K
  unfold ClockDeterministic at *
  rw [leaf,Cmd.clockDeterministic,Cmd.clockDeterministic,h]
  rfl

end XYSort.RAM.DV
end

-- Solutions.SmallRank
section
namespace XYSort
open MME PiTensorProduct
/-- The textbook cubic expansion is a finite decomposition, so the
natural-number infimum defining tensor rank is attained. -/
theorem mm_rank_attained (n : ℕ) :
    ∃ f : Fin (tensorRank (MMTensor ℚ n n n)) → ∀ i, MMSpace ℚ n n n i,
      MMTensor ℚ n n n = ∑ j, tprod ℚ (f j) := by
  let S := {r : ℕ | ∃ f : Fin r → ∀ i, MMSpace ℚ n n n i,
    MMTensor ℚ n n n = ∑ j, tprod ℚ (f j)}
  have hS : S.Nonempty := by
    let V := Fin n × Fin n × Fin n
    let e := (Fintype.equivFin V).symm
    let g : V → ∀ i, MMSpace ℚ n n n i := fun t i =>
      match i with
      | ⟨0, _⟩ => (Pi.single (t.1,t.2.1) 1 : Fin n × Fin n → ℚ)
      | ⟨1, _⟩ => (Pi.single (t.2.1,t.2.2) 1 : Fin n × Fin n → ℚ)
      | ⟨2, _⟩ => (Pi.single (t.2.2,t.1) 1 : Fin n × Fin n → ℚ)
    refine ⟨Fintype.card V,fun j => g (e j),?_⟩
    refine Eq.trans ?_ (e.sum_comp (fun t => tprod ℚ (g t))).symm
    unfold V
    simp only [Fintype.sum_prod_type]
    rfl
  exact Nat.sInf_mem hS

/-- A strict improvement of the rational matrix multiplication exponent
gives a single finite rational decomposition below the desired threshold. -/
theorem small_tensor (fast : MME.matMulExp ℚ < 12/5) :
    ∃ n r : ℕ, 2 ≤ n ∧ r^5 < n^12 ∧
      ∃ f : Fin r → ∀ i, MME.MMSpace ℚ n n n i,
        MME.MMTensor ℚ n n n = ∑ j, PiTensorProduct.tprod ℚ (f j) := by
  let price (n : ℕ) : ℝ := if 1 < n then
    Real.log (tensorRank (MMTensor ℚ n n n) : ℝ) / Real.log n else 3
  have witness : ∃ n, price n < 12/5 := by
    by_contra h
    exact (not_lt.mpr (le_ciInf fun n => le_of_not_gt fun hn => h ⟨n,hn⟩ :
      (12:ℝ)/5 ≤ ⨅ n, price n)) fast
  obtain ⟨n,hn⟩ := witness
  unfold price at hn
  split at hn
  · rename_i hn'
    let r := tensorRank (MMTensor ℚ n n n)
    refine ⟨n,r,hn',?_,mm_rank_attained n⟩
    have hnR : 1 < (n:ℝ) := by exact_mod_cast hn'
    by_cases hr : r = 0
    · rw [hr,zero_pow (by decide : (5:ℕ) ≠ 0)]
      exact Nat.pow_pos (by omega)
    have hrR : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hlog : Real.log r < (12:ℝ)/5 * Real.log n :=
      (div_lt_iff₀ (Real.log_pos hnR)).mp hn
    have hpow : Real.log ((r:ℝ)^5) < Real.log ((n:ℝ)^12) := by
      rw [Real.log_pow,Real.log_pow]
      norm_num
      linarith only [hlog]
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hpow
  · norm_num at hn

end XYSort
end

-- Solutions.TensorForm
section
namespace XYSort
open Finset PiTensorProduct
variable {n : ℕ}
private def entrySum (x : Fin n × Fin n → ℚ) :
    (Fin n × Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun a := ∑ p, a p * x p
  map_add' := by intro a b; simp [add_mul,sum_add_distrib]
  map_smul' := by intro c a; simp [mul_sum,mul_assoc]

private def factorMap (x y : Fin n × Fin n → ℚ) (i j : Fin n) :
    ∀ k, MME.MMSpace ℚ n n n k →ₗ[ℚ] ℚ
  | ⟨0,_⟩ => entrySum x
  | ⟨1,_⟩ => entrySum y
  | ⟨2,_⟩ => { toFun := fun z => z (j,i),
                map_add' := fun _ _ => rfl,
                map_smul' := fun _ _ => rfl }

private noncomputable def contraction (x y : Fin n × Fin n → ℚ) (i j : Fin n) :
    PiTensorProduct ℚ (MME.MMSpace ℚ n n n) →ₗ[ℚ] ℚ :=
  lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ).compLinearMap (factorMap x y i j))

private theorem contract_pure (x y : Fin n × Fin n → ℚ) (i j : Fin n)
    (f : ∀ k, MME.MMSpace ℚ n n n k) :
    contraction x y i j (tprod ℚ f) =
      (∑ p, f 0 p * x p) * (∑ p, f 1 p * y p) * f 2 (j,i) := by
  rw [contraction,lift.tprod,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply,Fin.prod_univ_three]
  rfl

private theorem contract_mm (x y : Fin n × Fin n → ℚ) (i j : Fin n) :
    contraction x y i j (MME.MMTensor ℚ n n n) = ∑ k, x (i,k)*y (k,j) := by
  simp only [MME.MMTensor,map_sum,contract_pure]
  simp [Pi.single_apply,ite_mul,Prod.mk.injEq,ite_and]

/-- A decomposition of the matrix multiplication tensor with r terms
gives an exact bilinear algorithm with r products of linear forms. -/
theorem tensor_form {n r : ℕ} (f : Fin r → ∀ i, MME.MMSpace ℚ n n n i)
    (h : MME.MMTensor ℚ n n n = ∑ j, PiTensorProduct.tprod ℚ (f j)) :
    ∃ A B C : Fin r → (Fin n × Fin n) → ℚ,
    ∀ (x y : Fin n × Fin n → ℚ) (i j : Fin n),
      (∑ k, x (i,k)*y (k,j)) =
        ∑ t, (∑ p, A t p * x p) * (∑ p, B t p * y p) * C t (i,j) := by
  refine ⟨fun t => f t 0,fun t => f t 1,fun t p => f t 2 p.swap,?_⟩
  intro x y i j
  rw [← contract_mm x y i j,h,map_sum]
  exact sum_congr rfl (fun t _ => contract_pure x y i j (f t))

end XYSort
end

-- Solutions.ClearBilinear
section
namespace XYSort
open Finset
/-- Clear the denominators in a finite family of linear forms, using
    one positive scale for the entire family. -/
private theorem clear_forms {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → ℚ) :
    ∃ (d : ℕ) (U : ι → κ → ℤ), 0 < d ∧ ∀ i j, (U i j : ℚ) = (d : ℚ) * A i j := by
  classical
  let den (p : ι × κ) := (A p.1 p.2).den
  let U (i : ι) (j : κ) := (∏ p ∈ univ.erase (i,j), den p : ℕ) * (A i j).num
  refine ⟨∏ p, den p,U,prod_pos (fun p _ => (A p.1 p.2).den_pos),?_⟩
  intro i j
  rw [← prod_erase_mul univ den (mem_univ (i,j)),Nat.cast_mul,mul_assoc]
  simp only [U,den,Int.cast_mul,Int.cast_natCast,Rat.den_mul_eq_num]

/-- Appendix A.5. The product of the three positive scales gives an
    integral matrix multiplication identity with the same rank parameter. -/
theorem clear_bilinear {n r : ℕ} (A B C : Fin r → (Fin n × Fin n) → ℚ)
    (form : ∀ (x y : Fin n × Fin n → ℚ) (i j : Fin n),
      (∑ k, x (i,k)*y (k,j)) =
        ∑ t, (∑ p, A t p * x p) * (∑ p, B t p * y p) * C t (i,j)) :
    ∃ (D : ℕ) (U V W : Fin r → (Fin n × Fin n) → ℤ), 0 < D ∧
      ∀ (x y : Fin n × Fin n → ℤ) (i j : Fin n),
        (D:ℤ) * (∑ k, x (i,k)*y (k,j)) =
          ∑ t, (∑ p, U t p * x p) * (∑ p, V t p * y p) * W t (i,j) := by
  obtain ⟨a,U,ha,hU⟩ := clear_forms A
  obtain ⟨b,V,hb,hV⟩ := clear_forms B
  obtain ⟨c,W,hc,hW⟩ := clear_forms C
  refine ⟨a*b*c,U,V,W,Nat.mul_pos (Nat.mul_pos ha hb) hc,?_⟩
  intro x y i j
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Int.cast_sum,hU,hV,hW]
  rw [form (fun p => (x p : ℚ)) (fun p => (y p : ℚ)) i j,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_assoc,← mul_sum]
  ring

end XYSort
end

-- Solutions.IntegerKernel
section
namespace XYSort
/-- Fixed integer bilinear formula used by the dyadic algorithm of
Appendix A.5. D and all coefficients are independent of input precision. -/
theorem fixed_integer_formula (fast : MME.matMulExp ℚ < 12/5) :
    ∃ (n r D : ℕ) (U V W : Fin r → (Fin n × Fin n) → ℤ),
      2 ≤ n ∧ r^5 < n^12 ∧ 0 < D ∧
      ∀ (x y : Fin n × Fin n → ℤ) (i j : Fin n),
        (D:ℤ) * (∑ k, x (i,k)*y (k,j)) =
          ∑ t, (∑ p, U t p * x p) * (∑ p, V t p * y p) * W t (i,j) := by
  obtain ⟨n,r,hn,hr,f,hf⟩ := small_tensor fast
  obtain ⟨A,B,C,eq⟩ := tensor_form f hf
  obtain ⟨D,U,V,W,hD,form⟩ := clear_bilinear A B C eq
  exact ⟨n,r,D,U,V,W,hn,hr,hD,form⟩

end XYSort
end

-- Solutions.FastFormula
section
namespace XYSort.Fast
open Finset
theorem has_scheme (fast : MME.matMulExp ℚ < 12/5) : Nonempty Scheme := by
  obtain ⟨n,r,D,U,V,W,hn,rate,hd,form⟩ := fixed_integer_formula fast
  let R := max (n*n) r
  have width : n*n≤R := le_max_left _ _
  let slot := fun p : Fin n × Fin n => Fin.castLE width (finProdFinEquiv p)
  have inj : Function.Injective slot := fun _ _ e => finProdFinEquiv.injective
    (Fin.ext (congrArg (@Fin.val R) e))
  let e : Fin r → Fin R := Fin.castLE (le_max_right _ _)
  have ie : Function.Injective e := fun _ _ h => Fin.ext (congrArg (@Fin.val R) h)
  let ext (M : Fin r → Fin n × Fin n → ℤ) (t : Fin R) (a : Fin R) :=
    Function.extend e (fun v => Function.extend slot (M v) (fun _ => 0) a) (fun _ => 0) t
  have ext_ok (M : Fin r → Fin n × Fin n → ℤ) (v : Fin r) (a : Fin R) :
      ext M (e v) a = ∑ p, M v p * (if a=slot p then (1:ℤ) else 0) := by
    unfold ext; rw [ie.extend_apply]
    by_cases h : ∃ p, slot p=a
    · obtain ⟨p,rfl⟩ := h
      rw [inj.extend_apply]
      simp [inj.eq_iff]
    · rw [Function.extend_apply' _ _ _ h]
      simp [show ∀ p, a≠slot p from fun p hp => h ⟨p,hp.symm⟩]
  refine ⟨⟨n,R,D,ext U,ext V,fun a t => ext W t a,hn,width,?_,hd,?_,?_⟩⟩
  · unfold R
    rcases le_total (n*n) r with h|h
    · rwa [max_eq_right h]
    · rw [max_eq_left h,← sq,← pow_mul]
      exact Nat.pow_lt_pow_right hn (by decide)
  · intro a ha t
    by_cases ht : ∃ j, e j=t
    · obtain ⟨j,rfl⟩ := ht
      unfold ext
      rw [ie.extend_apply,Function.extend_apply' _ _ _ ha]
    · unfold ext
      rw [Function.extend_apply' _ _ _ ht]
  intro i j a b
  let x := fun p => if a=slot p then (1:ℤ) else 0
  let y := fun p => if b=slot p then (1:ℤ) else 0
  refine Eq.trans (Fintype.sum_of_injective e ie
    (fun t => (∑ p, U t p*x p)*(∑ p, V t p*y p)*W t (i,j))
    (fun t => ext W t (slot (i,j)) * ext U t a * ext V t b) ?_ ?_).symm ?_
  · intro t ht
    unfold ext
    rw [Function.extend_apply' _ _ _ ht,zero_mul,zero_mul]
  · intro t
    have hw : ext W (e t) (slot (i,j))=W t (i,j) := by
      unfold ext; rw [ie.extend_apply,inj.extend_apply]
    rw [hw,ext_ok,ext_ok,mul_assoc (W t (i,j)),mul_comm (W t (i,j))]
  · rw [← form,mul_sum]
    apply sum_congr rfl
    intro k _
    change (D:ℤ)*(x (i,k)*y (k,j)) = if a=slot (i,k) ∧ b=slot (k,j) then (D:ℤ) else 0
    by_cases h : a=slot (i,k) <;> simp [x,y,h]

namespace Scheme
end Scheme
end XYSort.Fast
end

-- Solutions.FastMatrix
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem matrix_safe : ClockSafe matrix := rfl

theorem matrix_det : ClockDeterministic matrix := rfl

end XYSort.RAM.FM.Multi
end

-- Solutions.UnionPaths
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {l r : ℕ → V} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V}
theorem Built.size (w : Built s h enc S e m k U) :
    U.card = (roots S).card + k ∧ roots S ⊆ U := by
  induction w with
  | start => exact ⟨by omega,Subset.rfl⟩
  | add _ hx _ _ ih =>
    exact ⟨by rw [card_insert_of_notMem hx,ih.1]; omega,
      Subset.trans ih.2 (subset_insert _ _)⟩

theorem Built.move (w : Built s h enc S e m k U)
    (mem : ∀ i, h ≤ i → i<h+4*k → z.mem i=s.mem i) : Built z h enc S e m k U := by
  induction w with
  | start => exact .start
  | @add k U x y b _ hx hy op ih =>
    have eq : ticket z h k=ticket s h k := mem _ (by unfold addr; omega) (by unfold addr; omega)
    refine .add (ih (fun j hj hj' => mem j hj (by omega))) hx hy (b:=b)
      ⟨?_,?_,?_,op.bit,by rw [eq]; exact op.bound,by rw [eq]; exact op.equation⟩
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.child
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.par
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.flag

end XYSort.RAM.UF
end

-- Solutions.UnionAdjoint
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m d n : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {p : V → ℤ} {l r : ℕ → V}
theorem Built.bound (w : Built s h enc S e m k U) : k ≤ N := by
  have hc := card_le_univ U
  rw [Fintype.card_congr enc,Fintype.card_fin] at hc
  have := w.size.1
  omega

end XYSort.RAM.UF
end

-- Solutions.UnionPackets
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n q h a k j m : ℕ} {s z : Data}
  {R : ℕ → Fin q → ℤ} {F : ℕ → Fin q → ℤ} {cmd : Cmd}
theorem Packets.move (ok : Packets s n a k R F)
    (mem : ∀ i, a ≤ i → i<a+4*k → z.mem i=s.mem i) : Packets z n a k R F := by
  intro i hi
  rw [mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega)]
  exact ok i hi

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLayer
section
namespace XYSort.RAM.UF
open Forest Finset
variable {n N m h k : ℕ} {s : Data} {V I J : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {e : ℕ → I → ℤ} {U : Finset V}
end XYSort.RAM.UF
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q h m k : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ} {G : Vertex n → Fin q → ℤ}
  {l r : ℕ → Vertex n} {e : ℕ → MixedCoord n M K → ℤ}
theorem Layer.move (old : Layer s h R G)
    (mem : ∀ i, h ≤ i → i≤sizePtr n h → z.mem i=s.mem i) : Layer z h R G := by
  obtain ⟨S,F,m,k,eq,zero,sz,pr,packet⟩ := old
  have bound := pr.bound
  unfold sizePtr packetBase at *
  refine ⟨S,F,m,k,eq,zero,(mem _ (by omega) le_rfl).trans sz,
    pr.move (fun j hj hj' => mem j hj (by omega)),?_⟩
  intro j hj
  have eq : ticket z h j=ticket s h j := mem _ (by unfold addr;omega) (by unfold addr;omega)
  dsimp only;rw [eq]
  exact packet.move (z:=z) (fun i hi hi' => mem i (by omega) (by omega)) j hj

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionCallbacks
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G : Vertex n → Fin q → ℤ}
theorem Compiled.copy (ok : Compiled s tag P Q G) (hn : 30≤n) (hm : M≤n^2)
    (low : ∀ i, i<20*n^5 → z.mem i=s.mem i)
    (p0 : ∀ i, 100*n^5 ≤ i → i≤sizePtr n (100*n^5) → z.mem i=s.mem i)
    (p1 : ∀ i, 101*n^5 ≤ i → i≤sizePtr n (101*n^5) → z.mem i=s.mem i) :
    Compiled z tag P Q G := by
  obtain ⟨U,aux,main,links⟩ := ok
  refine ⟨U,aux.move p0,main.move p1,?_⟩
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces hn
  have hs := sampleLength_le (by omega : 2≤n)
  intro i
  have hi := i.isLt
  have l := links i
  dsimp only at l ⊢
  rw [low _ (by omega),low (1+2*n^2+s.mem (n^3+i.val)) (by omega),
    low (1+21*n^2+_) (by omega),low (1+4*n^2+s.mem (1+2*n^2+_)) (by omega),
    low (1+4*n^2+_) (by omega)]
  exact l

end XYSort.RAM.Gap.OpMap
end

-- Solutions.CutSetup
section
namespace XYSort.RAM.Cut
open MS Finset Filter Blocks
variable {n M N R : ℕ} {s z : Data}
set_option exponentiation.threshold 1100
theorem window_eventual : ∀ᶠ n : ℕ in atTop, J n ≤ Hpar n := by
  filter_upwards [eventually_polylog (100^1000) 1000 (by positivity),
    eventually_ge_atTop 32] with n h hn
  have t : n ≤ (Hpar n)^1000 := (rootCeil_bounds (n:=n) (p:=1000) (by omega) (by decide)).2.1
  rw [←mul_pow] at h
  exact (Nat.pow_le_pow_iff_left (by decide : 1000≠0)).mp (h.trans t)

end XYSort.RAM.Cut
end

-- Solutions.GapQueries
section
namespace XYSort.GapQueries
variable {n m : ℕ}
/-- Signed sums of table entries. -/
structure Expr (n : ℕ) where
  pos : List (Cell n)
  neg : List (Cell n)

def sumXY (X Y : Fin n → ℝ) (L : List (Cell n)) :=
  (L.map fun p => X p.1 + Y p.2).sum

def diffXY (X Y : Fin n → ℝ) (c : Expr n) :=
  sumXY X Y c.pos - sumXY X Y c.neg

def add (a b : Expr n) : Expr n := ⟨a.pos ++ b.pos,a.neg ++ b.neg⟩

def sub (a b : Expr n) : Expr n := ⟨a.pos ++ b.neg,a.neg ++ b.pos⟩

variable (p q : Fin m → Cell n) (rep : ℕ → Fin m → Fin m)
def residualExpr : ℕ → Fin m → Expr n
  | 0, i => ⟨[p i],[q i]⟩
  | t+1, i => sub (residualExpr t i) (residualExpr t (rep t i))

variable (X Y : Fin n → ℝ)
def gapsAt (i : Fin m) :=
  X (p i).1 + Y (p i).2 - (X (q i).1 + Y (q i).2)

theorem sum_append (a b : List (Cell n)) :
    sumXY X Y (a++b) = sumXY X Y a + sumXY X Y b := by simp [sumXY]

theorem eval_add (a b : Expr n) :
    diffXY X Y (add a b) = diffXY X Y a + diffXY X Y b := by
  simp only [diffXY,add,sum_append]
  ring

theorem eval_sub (a b : Expr n) :
    diffXY X Y (sub a b) = diffXY X Y a - diffXY X Y b := by
  simp only [diffXY,sub,sum_append]
  ring

theorem residual_eval (t : ℕ) (i : Fin m) :
    diffXY X Y (residualExpr p q rep t i) = residual (gapsAt p q X Y) rep t i := by
  induction t generalizing i with
  | zero => simp [residualExpr,residual,gapsAt,diffXY,sumXY]
  | succ t ih => rw [residualExpr,eval_sub,ih,ih,residual]

theorem residual_length (t : ℕ) (i : Fin m) :
    (residualExpr p q rep t i).pos.length = 2^t ∧
    (residualExpr p q rep t i).neg.length = 2^t := by
  induction t generalizing i with
  | zero => simp [residualExpr]
  | succ t ih =>
    simp only [residualExpr,sub,List.length_append,(ih _).1,(ih _).2,pow_succ,mul_two,and_self]

/-- The midpoint comparison of Section 5.1. Setting l = u = j gives
the ordinary comparison to residual j, used in computing extrema. -/
def test (t : ℕ) (i l u : Fin m) : Expr n :=
  let R := residualExpr p q rep t
  sub (add (R i) (R i)) (add (R l) (R u))

theorem test_eval (t : ℕ) (i l u : Fin m) :
    diffXY X Y (test p q rep t i l u) =
      let r := residual (gapsAt p q X Y) rep t
      r i + r i - (r l + r u) := by
  simp only [test,eval_sub,eval_add,residual_eval]

theorem test_length (t : ℕ) (i l u : Fin m) :
    (test p q rep t i l u).pos.length = 4 * 2^t ∧
    (test p q rep t i l u).neg.length = 4 * 2^t := by
  simp only [test,sub,add,List.length_append,(residual_length p q rep t _).1,
    (residual_length p q rep t _).2,and_self]
  ring

def loaded (s : State) : ℕ → List (Cell n) → Prop
  | _, [] => True
  | base, c :: cs =>
    s.reg base = c.1.val ∧ s.reg (base+1) = c.2.val ∧ loaded s (base+2) cs

theorem args_length (base count : ℕ) : (args base count).length = 2*count := by
  induction count generalizing base with
  | zero => rfl
  | succ c ih => simp [args,ih,mul_add]

theorem loaded_read (s : State) (base : ℕ) (cs : List (Cell n)) (h : loaded s base cs) :
    readSum X Y s (args base cs.length) = sumXY X Y cs := by
  induction cs generalizing base with
  | nil => simp [readSum,args,sumXY]
  | cons c cs ih =>
    rw [loaded] at h
    have rest := ih (base+2) h.2.2
    unfold readSum sumXY at rest ⊢
    simp [args,h.1,h.2.1,c.1.isLt,c.2.isLt,rest,add_assoc]

end XYSort.GapQueries
end

-- Solutions.QueryPath
section
namespace XYSort.RAM.Paths
open GapQueries MS
variable {n B a x v d : ℕ} {s z : Data} {P : Program} {X Y : Fin n → ℝ}
inductive Path (B : ℕ) (mem : ℕ → ℕ) : ℕ → List ℕ → ℕ → Prop
  | nil {a : ℕ} : a < B → Path B mem a [] a
  | cons {a i : ℕ} {l : List ℕ} {v : ℕ} : a+i < B → Path B mem (mem (a+i)) l v → Path B mem a (i::l) v

def Reads (B : ℕ) (s : Data) (t : Term) (c : Cell n) :=
  s.reg (10+t.1.val) < B ∧ Path B s.mem (s.reg (10+t.1.val)) t.2 (indexCell n c).val

theorem walk_flags (l : List ℕ) : ClockSafe (walk l) ∧ ClockDeterministic (walk l) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    unfold ClockSafe ClockDeterministic at *
    simp only [walk,Cmd.clockSafe,Cmd.clockDeterministic, Bool.and_eq_true]
    exact ⟨⟨rfl,rfl,rfl,ih.1⟩,rfl,rfl,rfl,ih.2⟩

theorem fetch_flags (t : Term) : ClockSafe (fetch t) ∧ ClockDeterministic (fetch t) := by
  have h : clockOrdinary (10+t.1.val) = true := by simp [clockOrdinary];omega
  exact ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(walk_flags _).1⟩,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h,rfl⟩,(walk_flags _).2⟩⟩

variable (P : Program) (X Y : Fin n → ℝ)
theorem walk_run {l : List ℕ} (tape : ℕ → Fin (radix P n)) (s : Data)
    (h : Path (radix P n) s.mem a l v) (r : s.reg 2=a) :
    ∃ z, Exec P X Y tape (walk l) s (3*l.length) z ∧ z.mem=s.mem ∧ z.reg 2=v ∧
      ∀ j, j≠2 → j≠3 → z.reg j=s.reg j := by
  induction l generalizing s a tape with
  | nil =>
    cases h with
    | nil => exact ⟨s,.skip,rfl,r,fun _ _ _ => rfl⟩
  | cons i l ih =>
    cases h with
    | cons hi rest =>
    have val : s.mem (a+i) < radix P n := by cases rest <;> omega
    let u := s.write (radix P n) 3 i
    let w := u.write (radix P n) 2 (u.reg 2+u.reg 3)
    let y := w.write (radix P n) 2 (w.mem (w.reg 2))
    let next := dropTape (dropTape (dropTape tape 1) 1) 1
    have y2 : y.reg 2 = s.mem (a+i) := by
      simp [y,w,u,Data.write,r,Nat.mod_eq_of_lt (by omega : i < radix P n),
        Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt val]
    obtain ⟨z,ez,m,q,k⟩ := ih next y rest y2
    refine ⟨z,?_,m,q,?_⟩
    · rw [List.length_cons,show 3*(l.length+1)=1+(1+(1+3*l.length)) by omega]
      exact .seq (.prim (.const 3 i)) (.seq (.prim (.bin 2 .add 2 3))
        (.seq (.prim (.load 2 2)) ez))
    · intro j h2 h3
      rw [k j h2 h3]
      simp [y,w,u,Data.write,h2,h3]

theorem fetch_run (t : Term) (c : Cell n) (tape : ℕ → Fin (radix P n)) (s : Data)
    (h : Reads (radix P n) s t c) (base : Base n s) :
    ∃ z, Exec P X Y tape (fetch t) s (1+3*t.2.length) z ∧ z.mem=s.mem ∧
      z.reg 2=(indexCell n c).val ∧ ∀ j, j≠2 → j≠3 → z.reg j=s.reg j := by
  let u := s.write (radix P n) 2 (s.reg (10+t.1.val) + s.reg 9)
  have v : u.reg 2 = s.reg (10+t.1.val) := by
    simp [u,Data.write,base.2.2,Nat.mod_eq_of_lt h.1]
  obtain ⟨z,ez,m,q,k⟩ := walk_run P X Y (dropTape tape 1) u h.2 v
  exact ⟨z,.seq (.prim (.bin 2 .add (10+t.1.val) 9)) ez,m,q,fun j h2 h3 =>
    (k j h2 h3).trans (if_neg h2)⟩

end XYSort.RAM.Paths
end

-- Solutions.QueryArgs
section
namespace XYSort.RAM.Paths
open MS GapQueries
variable {n d B : ℕ} {s z : Data} {ts : List Term} {cs : List (Cell n)}
def table (B : ℕ) (s : Data) : List Term → List (Cell n) → Prop
  | [], [] => True
  | t::ts, c::cs => Reads B s t c ∧ table B s ts cs
  | _, _ => False

def total (cs : List (Cell n)) := (cs.map fun c => (indexCell n c).val+1).sum

theorem total_cons (c : Cell n) (l : List (Cell n)) :
    total (c::l)=(indexCell n c).val+1+total l := by simp [total]

theorem total_le (l : List (Cell n)) : total l ≤ l.length*n^2 := by
  induction l with
  | nil => simp [total]
  | cons c cs ih =>
    have := (indexCell n c).isLt
    rw [total_cons,List.length_cons,Nat.succ_mul]
    omega

theorem table.transfer (h : table B s ts cs) (m : z.mem=s.mem)
    (r : ∀ j, 10 ≤ j → j ≤ 12 → z.reg j=s.reg j) : table B z ts cs := by
  induction ts generalizing cs with
  | nil => cases cs <;> exact h
  | cons t l ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [table] at h ⊢
      refine ⟨?_,ih h.2⟩
      unfold Reads
      rw [m,r _ (by omega) (by omega)]
      exact h.1

theorem table.length (h : table B s ts cs) : cs.length=ts.length := by
  induction ts generalizing cs with
  | nil => cases cs <;> first | rfl | contradiction
  | cons t l ih =>
    cases cs with
    | nil => contradiction
    | cons c cs => rw [table] at h; simp [ih h.2]

theorem gather_flags (hd : 100 ≤ d) (l : List Term) :
    ClockSafe (gather d l) ∧ ClockDeterministic (gather d l) := by
  induction l generalizing d with
  | nil => exact ⟨rfl,rfl⟩
  | cons t l ih =>
    have safe : ClockSafe (unpack d) := by
      simp [ClockSafe,unpack,Cmd.clockSafe,Prim.clockSafe];omega
    have det : ClockDeterministic (unpack d) := rfl
    have h := ih (d:=d+2) (by omega)
    have f := fetch_flags t
    exact ⟨Bool.and_eq_true_iff.mpr ⟨f.1,Bool.and_eq_true_iff.mpr ⟨safe,h.1⟩⟩,
      Bool.and_eq_true_iff.mpr ⟨f.2,Bool.and_eq_true_iff.mpr ⟨det,h.2⟩⟩⟩

variable (P : Program) (X Y : Fin n → ℝ)
set_option maxHeartbeats 600000 in
theorem unpack_run (hd : 100 ≤ d) (tape : ℕ → Fin (radix P n)) (s : Data)
    (c : Cell n) (base : Base n s) (id : s.reg 2=(indexCell n c).val)
    (fit : s.reg 4 + (indexCell n c).val+1 < radix P n) :
    ∃ z, Exec P X Y tape (unpack d) s 4 z ∧ z.mem=s.mem ∧
      z.reg d=c.1.val ∧ z.reg (d+1)=c.2.val ∧ z.reg 4=s.reg 4+(indexCell n c).val+1 ∧
      ∀ j, j < d → j≠4 → z.reg j=s.reg j := by
  let u := s.write (radix P n) d (s.reg 2 / s.reg 0)
  let b := u.write (radix P n) (d+1) (u.reg 2 % u.reg 0)
  let a := b.write (radix P n) 4 (b.reg 4 + b.reg 2)
  let z := a.write (radix P n) 4 (a.reg 4 + a.reg 1)
  have eq (j) (hj : j < d) : b.reg j = s.reg j := by
    simp [b,u,Data.write,show j ≠ d by omega,show j ≠ d+1 by omega]
  have r := input_fits (n:=n) P
  refine ⟨z,.seq (.prim (.bin d .div 2 0)) (.seq (.prim (.bin (d+1) .rem 2 0))
    (.seq (.prim (.bin 4 .add 4 2)) (.prim (.bin 4 .add 4 1)))),rfl,?_,?_,?_,?_⟩
  · simp [z,a,b,u,Data.write,show d≠4 by omega,id,base.1,(indexCell_decode c).1,
      Nat.mod_eq_of_lt (c.1.isLt.trans r)]
  · simp [z,a,b,u,Data.write,show d+1≠4 by omega,show 2≠d by omega,show 0≠d by omega,
      id,base.1,(indexCell_decode c).2,Nat.mod_eq_of_lt (c.2.isLt.trans r)]
  · simp [z,a,Data.write,eq 4 (by omega),eq 2 (by omega),eq 1 (by omega),base.2.1,id,
      Nat.mod_eq_of_lt (by omega : s.reg 4 + (indexCell n c).val < radix P n),
      Nat.mod_eq_of_lt fit]
  · intro j hj h
    simp [z,a,Data.write,h,eq j hj]

end XYSort.RAM.Paths
end

-- Solutions.QueryGather
section
namespace XYSort.RAM.Paths
open MS GapQueries
variable {n d B : ℕ} {s z : Data} {ts : List Term} {cs : List (Cell n)}
def Kept (d : ℕ) (s z : Data) := ∀ j, j < d → j≠2 → j≠3 → j≠4 → z.reg j=s.reg j

theorem Kept.base (hd : 100 ≤ d) (k : Kept d s z) (b : Base n s) : Base n z :=
  ⟨(k 0 (by omega) (by decide) (by decide) (by decide)).trans b.1,
    (k 1 (by omega) (by decide) (by decide) (by decide)).trans b.2.1,
    (k 9 (by omega) (by decide) (by decide) (by decide)).trans b.2.2⟩

theorem total_tie (s : Data) (d : ℕ) (h : loaded (s.atPC 0) d cs) :
    readTie n (s.atPC 0) (args d cs.length)=total cs := by
  induction cs generalizing d with
  | nil => simp [args,readTie,total]
  | cons c cs ih =>
    rw [loaded] at h
    have e := ih (d+2) h.2.2
    unfold readTie at e
    rw [total_cons]
    simp [args,readTie,h.1,h.2.1,c.1.isLt,c.2.isLt,e,indexCell_val]
    omega

variable (P : Program) (X Y : Fin n → ℝ)
set_option maxHeartbeats 750000 in
theorem gather_run (hd : 100 ≤ d) (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (h : table (radix P n) s ts cs)
    (fit : s.reg 4 + total cs < radix P n) :
    ∃ z, Exec P X Y tape (gather d ts) s (work ts) z ∧ z.mem=s.mem ∧ Kept d s z ∧
      z.reg 4=s.reg 4+total cs ∧ loaded (z.atPC 0) d cs := by
  induction ts generalizing d s cs tape with
  | nil =>
    cases cs with
    | cons => contradiction
    | nil => exact ⟨s,.skip,rfl,fun _ _ _ _ _ => rfl,rfl,trivial⟩
  | cons t l ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
    rw [table] at h
    rw [total_cons] at fit
    obtain ⟨u,eu,um,u2,uk⟩ := fetch_run P X Y t c tape s h.1 base
    have ke : Kept d s u := fun i _ a b _ => uk i a b
    have u4 := uk 4 (by decide) (by decide)
    let next := dropTape tape (1+3*t.2.length)
    obtain ⟨v,ev,vm,vx,vy,v4,vk⟩ := unpack_run P X Y hd next u c (ke.base hd base) u2 (by omega)
    have keep : Kept d s v := fun j hj j2 j3 j4 => (vk j hj j4).trans (uk j j2 j3)
    have mem := vm.trans um
    have copy := h.2.transfer mem (fun j a b => keep j (by omega) (by omega) (by omega) (by omega))
    obtain ⟨z,ez,zm,zk,z4,load⟩ := ih (d:=d+2) (by omega) (dropTape next 4) v
      (keep.base hd base) copy (by omega)
    refine ⟨z,.seq eu (.seq ev ez),zm.trans mem,fun j hj j2 j3 j4 =>
      (zk j (by omega) j2 j3 j4).trans (keep j hj j2 j3 j4),?_,?_⟩
    · rw [total_cons];omega
    · exact ⟨(zk d (by omega) (by omega) (by omega) (by omega)).trans vx,
        (zk (d+1) (by omega) (by omega) (by omega) (by omega)).trans vy,load⟩

end XYSort.RAM.Paths
end

-- Solutions.QueryDecide
section
namespace XYSort.RAM.Paths
open GapQueries MS
variable {n C : ℕ} {ε : ℝ} {s : Data} {X Y : Fin n → ℝ}
theorem args_ok (d l : ℕ) (hd : 100 ≤ d) :
    (args d l).all (fun p => clockOrdinary p.2) = true := by
  induction l generalizing d with
  | zero => rfl
  | succ m ih =>
    have h : clockOrdinary d = true := by simp [clockOrdinary];omega
    have g : clockOrdinary (d+1) = true := by simp [clockOrdinary];omega
    simp [args,h,g,ih (d+2) (by omega)]

theorem check_flags (a b : ℕ) :
    ClockSafe (check (args 100 a) (args (100+2*a) b)) ∧
    ClockDeterministic (check (args 100 a) (args (100+2*a) b)) :=
  ⟨rfl,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨args_ok _ _ (by omega),
    args_ok _ _ (by omega)⟩,rfl⟩⟩

variable (P : Program) (X Y : Fin n → ℝ)
theorem check_run (tape : ℕ → Fin (radix P n)) (s : Data)
    (lhs rhs : List (Bool × ℕ)) (base : Base n s) (two : s.reg 6=2)
    (three : 3 < radix P n) (pert : Perturbation X Y C ε)
    (hl : lhs.length ≤ C) (hr : rhs.length ≤ C)
    (l : readTie n (s.atPC 0) lhs=s.reg 5) (r : readTie n (s.atPC 0) rhs=s.reg 4) :
    ∃ z, Exec P X Y tape (check lhs rhs) s 4 z ∧ z.mem=s.mem ∧
      (∀ j, j≠7 → z.reg j=s.reg j) ∧
      (z.reg 7=0 ↔ readSum (perturbX X ε) (perturbY Y ε) (s.atPC 0) lhs <
        readSum (perturbX X ε) (perturbY Y ε) (s.atPC 0) rhs) := by
  let a := readSum X Y (s.atPC 0) lhs
  let b := readSum X Y (s.atPC 0) rhs
  let code := if a<b then 0 else if a=b then 1 else 2
  have cmp := (pert.compare (s.atPC 0) lhs rhs hl hr).1
  rw [l,r] at cmp
  have hcode : code ≤ 2 := by unfold code; split_ifs <;> decide
  let v := s.write (radix P n) 7 code
  have step : Exec P X Y tape (.query 7 lhs rhs) s 1 v := .prim _
  have v7 : v.reg 7=code := Nat.mod_eq_of_lt (by omega)
  by_cases h : s.reg 4≤s.reg 5
  · let w := v.write (radix P n) 7 (v.reg 7+v.reg 1)
    have w7 : w.reg 7=code+1 := by
      change (v.reg 7+s.reg 1)%radix P n=_
      rw [v7,base.2.1,Nat.mod_eq_of_lt (by omega)]
    refine ⟨_,.seq step (.seq (.ifTrue (show v.reg 4≤v.reg 5 from h) (.prim (.bin 7 .add 7 1))) (.prim (.bin 7 .div 7 6))),
      rfl,?_,?_⟩
    · intro r hr
      simp only [v,Prim.eval,Data.write,hr,if_false]
    · change (w.reg 7/s.reg 6)%radix P n=0 ↔ _
      rw [w7,two,Nat.mod_eq_of_lt (by omega),cmp]
      change _ ↔ a<b ∨ a=b ∧ s.reg 5<s.reg 4
      unfold code
      split_ifs with lt eq <;> simp [*,h.not_gt]
  · refine ⟨_,.seq step (.seq (.ifFalse (show ¬v.reg 4≤v.reg 5 from h) .skip) (.prim (.bin 7 .div 7 6))),rfl,?_,?_⟩
    · intro r hr
      simp only [v,Prim.eval,Data.write,hr,if_false]
    · change (v.reg 7/s.reg 6)%radix P n=0 ↔ _
      rw [v7,two,Nat.mod_eq_of_lt (by omega),cmp]
      change _ ↔ a<b ∨ a=b ∧ s.reg 5<s.reg 4
      unfold code
      split_ifs with lt eq <;> simp [*,Nat.lt_of_not_ge h]

end XYSort.RAM.Paths
end

-- Solutions.QueryCompiler
section
namespace XYSort.RAM.Paths
open GapQueries MS
variable {n d e C : ℕ} {s z : Data} {ts : List Term} {cs : List (Cell n)} {ε : ℝ}
theorem preserve_loaded (hd : 100 ≤ d) (h : d+2*cs.length ≤ e)
    (k : ∀ j, d ≤ j → j < e → z.reg j=s.reg j) (l : loaded (s.atPC 0) d cs) : loaded (z.atPC 0) d cs := by
  induction cs generalizing d with
  | nil => trivial
  | cons c cs ih =>
    rw [List.length_cons] at h
    rw [loaded] at l
    exact ⟨(k d le_rfl (by omega)).trans l.1,
      (k (d+1) (by omega) (by omega)).trans l.2.1,
      ih (by omega) (by omega) (fun j hj he => k j (by omega) he) l.2.2⟩

theorem collect_flags (hd : 100 ≤ d) (l : List Term) :
    ClockSafe (collect d l) ∧ ClockDeterministic (collect d l) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(gather_flags hd l).1⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,(gather_flags hd l).2⟩⟩

theorem compare_flags (l r : List Term) :
    ClockSafe (compare l r) ∧ ClockDeterministic (compare l r) := by
  have f := collect_flags (d:=100) le_rfl l
  have g := collect_flags (d:=100+2*l.length) (by omega) r
  have h := check_flags l.length r.length
  exact ⟨Bool.and_eq_true_iff.mpr ⟨f.1,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
    ⟨g.1,Bool.and_eq_true_iff.mpr ⟨rfl,h.1⟩⟩⟩⟩,Bool.and_eq_true_iff.mpr ⟨f.2,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨g.2,
      Bool.and_eq_true_iff.mpr ⟨rfl,h.2⟩⟩⟩⟩⟩

variable (P : Program) (X Y : Fin n → ℝ)
theorem collect_run (hd : 100 ≤ d) (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (h : table (radix P n) s ts cs) (fit : total cs < radix P n) :
    ∃ z, Exec P X Y tape (collect d ts) s (1+work ts) z ∧ z.mem=s.mem ∧ Kept d s z ∧
      z.reg 4=total cs ∧ loaded (z.atPC 0) d cs := by
  let a := s.write (radix P n) 4 0
  have r (j) (hj : j≠4) : a.reg j=s.reg j := if_neg hj
  have z : a.reg 4=0 := Nat.zero_mod _
  have v : table (radix P n) a ts cs := h.transfer rfl (fun j hj _ => r j (by omega))
  obtain ⟨u,ex,m,k,u4,l⟩ := gather_run P X Y hd (dropTape tape 1) a base v (by omega)
  exact ⟨u,.seq (.prim (.const 4 0)) ex,m,fun j hj h2 h3 h4 => (k j hj h2 h3 h4).trans (r _ h4),
    by omega,l⟩

set_option maxHeartbeats 1000000 in
theorem compare_run {l r : List Term} {A B : List (Cell n)}
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (a : table (radix P n) s l A) (b : table (radix P n) s r B)
    (hn : 3 ≤ n) (cap : C*n^2 < radix P n) (pert : Perturbation X Y C ε)
    (hl : 2*l.length ≤ C) (hr : 2*r.length ≤ C) :
    ∃ z, Exec P X Y tape (compare l r) s (time l r) z ∧ z.mem=s.mem ∧
      (∀ j, j<100 → (j<2 ∨ 7<j) → z.reg j=s.reg j) ∧
      (z.reg 7=0 ↔ sumXY (perturbX X ε) (perturbY Y ε) A <
        sumXY (perturbX X ε) (perturbY Y ε) B) := by
  have large := hn.trans_lt (input_fits P)
  have fit := (total_le A).trans_lt ((Nat.mul_le_mul_right (n^2)
    (show A.length ≤ C by have := a.length;omega)).trans_lt cap)
  have fit' := (total_le B).trans_lt ((Nat.mul_le_mul_right (n^2)
    (show B.length ≤ C by have := b.length;omega)).trans_lt cap)
  obtain ⟨u,eu,um,ku,u4,lu⟩ := collect_run P X Y (d:=100) le_rfl tape s base a fit
  let w := dropTape tape (1+work l)
  let v := u.write (radix P n) 5 (u.reg 4+u.reg 9)
  have ub := ku.base le_rfl base
  have v5 : v.reg 5=total A := by
    simp [v,Data.write,ub.2.2,u4,Nat.mod_eq_of_lt fit]
  have kv (j) (hj : j ≠ 5) : v.reg j=u.reg j := if_neg hj
  have vb : Base n v := ub
  let e := 100+2*l.length
  have he : 100 ≤ e := by unfold e;omega
  have vc : table (radix P n) v r B := b.transfer um fun j hj hj' =>
    (kv _ (by omega)).trans (ku _ (by omega) (by omega) (by omega) (by omega))
  obtain ⟨y,ey,ym,ky,y4,ly⟩ := collect_run P X Y he (dropTape w 1) v vb vc fit'
  let p := y.write (radix P n) 6 2
  have kp (j) (hj : j≠6) : p.reg j=y.reg j := if_neg hj
  have pb : Base n p := (show Base n y from ky.base he vb)
  have p6 : p.reg 6=2 := Nat.mod_eq_of_lt (by omega)
  have left : loaded (p.atPC 0) 100 A := by
    have h : 100+2*A.length ≤ e := by unfold e;rw [a.length]
    exact preserve_loaded le_rfl h (by
      intro j hj he
      exact (kp _ (by omega)).trans ((ky j he (by omega) (by omega) (by omega)).trans
        (kv j (by omega)))) lu
  have right : loaded (p.atPC 0) e B := by
    exact preserve_loaded he (le_refl _) (by intro j hj _; exact kp _ (by omega)) ly
  have tl := total_tie p 100 left
  have tr := total_tie p e right
  have lt := loaded_read (perturbX X ε) (perturbY Y ε) (p.atPC 0) 100 A left
  have rt := loaded_read (perturbX X ε) (perturbY Y ε) (p.atPC 0) e B right
  rw [a.length] at tl lt
  rw [b.length] at tr rt
  have p5 : p.reg 5=total A := (kp _ (by decide)).trans
    ((ky 5 (by omega) (by decide) (by decide) (by decide)).trans v5)
  let tail := dropTape (dropTape (dropTape w 1) (1+work r)) 1
  obtain ⟨z,ez,m,k,res⟩ := check_run P X Y tail p _ _ pb p6 large pert
    (by rw [args_length];exact hl) (by rw [args_length];exact hr)
    (tl.trans p5.symm) (tr.trans (Eq.symm (show p.reg 4 = total B from y4)))
  refine ⟨z,.seq eu (.seq (.prim (.bin 5 .add 4 9))
    (.seq ey (.seq (.prim (.const 6 2)) ez))),m.trans (ym.trans um),?_,?_⟩
  · intro j hj h
    rw [k j (by omega),kp j (by omega),ky j (by omega) (by omega) (by omega) (by omega),
      kv j (by omega),ku j hj (by omega) (by omega) (by omega)]
  · rw [res,lt,rt]

end XYSort.RAM.Paths
end

-- Solutions.DigitTerms
section
namespace XYSort.RAM.Paths
open GapQueries
variable {n m B a t : ℕ} {s : Data} {U V : Fin m → Cell n}
  {addr : Fin m → ℕ} {rep : ℕ → Fin m → Fin m}
theorem table.append {l r : List Term} {A D : List (Cell n)}
    (h : table B s l A) (g : table B s r D) : table B s (l++r) (A++D) := by
  induction l generalizing A with
  | nil => cases A <;> first | contradiction | exact g
  | cons x xs ih =>
    cases A with
    | nil => contradiction
    | cons c cs =>
      rw [table] at h
      rw [List.cons_append,List.cons_append,table]
      exact ⟨h.1,ih h.2⟩

def Enc (B : ℕ) (s : Data) (c : Code) (e : Expr n) :=
  table B s c.pos e.pos ∧ table B s c.neg e.neg

theorem Enc.sub {x y : Code} {u v : Expr n} (h : Enc B s x u) (g : Enc B s y v) :
    Enc B s (x.sub y) (sub u v) := ⟨h.1.append g.2,h.2.append g.1⟩

theorem Enc.add {x y : Code} {u v : Expr n} (h : Enc B s x u) (g : Enc B s y v) :
    Enc B s (x.add y) (add u v) := ⟨h.1.append g.1,h.2.append g.2⟩

structure Stored (B : ℕ) (s : Data) (U V : Fin m → Cell n) (addr : Fin m → ℕ)
    (rep : ℕ → Fin m → Fin m) (t : ℕ) : Prop where
  room : ∀ i, addr i+1+t < B
  size : n^2 ≤ B
  first : ∀ i, s.mem (addr i) = (indexCell n (U i)).val
  second : ∀ i, s.mem (addr i+1) = (indexCell n (V i)).val
  link : ∀ j < t, ∀ i, s.mem (addr i+(2+j))=addr (rep j i)

def Trail (B : ℕ) (s : Data) (r : Fin 3) (l : List ℕ) (a : ℕ) :=
  s.reg (10+r.val) < B ∧ ∀ p v, Path B s.mem a p v →
    Path B s.mem (s.reg (10+r.val)) (l++p) v

theorem Stored.start (h : Stored B s U V addr rep t) (r : Fin 3) (i : Fin m)
    (e : s.reg (10+r.val)=addr i) : Trail B s r [] (addr i) := by
  unfold Trail
  rw [e]
  exact ⟨by have := h.room i;omega,fun _ _ f => f⟩

theorem compile (h : Stored B s U V addr rep t) (r : Fin 3)
    (k : ℕ) (hk : k ≤ t) (i : Fin m) (l : List ℕ) (trail : Trail B s r l (addr i)) :
    Enc B s (terms r k l) (residualExpr U V rep k i) := by
  induction k generalizing l i with
  | zero =>
    have room := h.room i
    refine ⟨⟨⟨trail.1,trail.2 [0] _ (.cons (by omega) ?_)⟩,trivial⟩,
      ⟨⟨trail.1,trail.2 [1] _ (.cons (by omega) ?_)⟩,trivial⟩⟩
    · rw [Nat.add_zero,h.first]
      exact .nil ((indexCell n (U i)).isLt.trans_le h.size)
    · rw [h.second]
      exact .nil ((indexCell n (V i)).isLt.trans_le h.size)
  | succ j ih =>
    rw [terms,residualExpr]
    apply (ih (by omega) i l trail).sub
    apply ih (by omega)
    refine ⟨trail.1,?_⟩
    intro p v hv
    rw [List.append_assoc]
    apply trail.2
    have room := h.room i
    apply Path.cons (by omega)
    rw [h.link j hk i]
    exact hv

theorem compile_test (h : Stored B s U V addr rep t)
    (i l u : Fin m) (r10 : s.reg 10=addr i) (r11 : s.reg 11=addr l) (r12 : s.reg 12=addr u) :
    Enc B s (digitCode t) (test U V rep t i l u) := by
  have x := compile h 0 t le_rfl i [] (h.start 0 i r10)
  have y := compile h 1 t le_rfl l [] (h.start 1 l r11)
  have z := compile h 2 t le_rfl u [] (h.start 2 u r12)
  exact (x.add x).sub (y.add z)

end XYSort.RAM.Paths
end

-- Solutions.AfterOrder
section
namespace XYSort.RAM.Gap
open MS Finset Filter
variable {n C : ℕ}
theorem matching_bound_eventual : ∀ᶠ n : ℕ in atTop, matchingCount n ≤ n := by
  filter_upwards [eventually_polylog 29 1 (by decide),eventually_ge_atTop 2] with n log hn
  have := (parameter_bounds hn).1
  rw [pow_one] at log; unfold matchingCount; omega

end XYSort.RAM.Gap
end

-- Solutions.DigitQuery
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt
variable {n m t : ℕ} {s : Data} {U V : Fin m → Cell n} {ε : ℝ}
  {addr : Fin m → ℕ} {rep : ℕ → Fin m → Fin m}
theorem midpoint_flags (t : ℕ) : ClockSafe (midpoint t) ∧ ClockDeterministic (midpoint t) :=
  compare_flags _ _

theorem arity_bound {k t : ℕ} (ht : t < k) : 2 * (4*2^t) ≤ 2^(k+2) := by
  rw [show 2*(4*2^t)=2^(t+3) by rw [pow_add];ring]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable (P : Program) (X Y : Fin n → ℝ)
theorem midpoint_run (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (hn : 3 ≤ n) (cap : queryArity*n^2 < radix P n)
    (pert : Perturbation X Y queryArity ε)
    (ht : t < digitRounds) (h : Stored (radix P n) s U V addr rep t)
    (i l u : Fin m) (r10 : s.reg 10=addr i) (r11 : s.reg 11=addr l) (r12 : s.reg 12=addr u) :
    let R := residual (gapsAt U V (perturbX X ε) (perturbY Y ε)) rep t
    ∃ z, Exec P X Y tape (midpoint t) s (time (digitCode t).neg (digitCode t).pos) z ∧
      z.mem=s.mem ∧ (∀ j, j<100 → (j<2 ∨ 7<j) → z.reg j=s.reg j) ∧
      (z.reg 7=0 ↔ R l + R u < R i + R i) := by
  intro R
  have f := compile_test h i l u r10 r11 r12
  have lens := test_length U V rep t i l u
  have small : 2 * (4*2^t) ≤ queryArity :=
    (arity_bound ht).trans (Nat.le_add_left _ 4)
  obtain ⟨z,ez,mem,keep,key⟩ := compare_run P X Y tape s base f.2 f.1 hn cap pert
    (by rw [← f.2.length,lens.2];exact small) (by rw [← f.1.length,lens.1];exact small)
  refine ⟨z,ez,mem,keep,?_⟩
  have he := test_eval U V rep (perturbX X ε) (perturbY Y ε) t i l u
  unfold diffXY at he
  rw [key,← sub_pos,he,sub_pos]

theorem within_flags : ClockSafe within ∧ ClockDeterministic within := compare_flags _ _

end XYSort.RAM.Paths
end

-- Solutions.BinList
section
namespace XYSort.RAM.Bins
open MS Finset
variable {M n m k : ℕ} {P : Program} {s z : Data} {A G J : Finset (Fin M)}
theorem compact_safe : ClockSafe compact := rfl

theorem compact_det : ClockDeterministic compact := rfl

end XYSort.RAM.Bins
end

-- Solutions.RawSamples
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M k q : ℕ}
variable (A : Program) (X Y : Fin n → ℝ)
theorem rawSamples_safe : ClockSafe rawSamples := by rfl

theorem rawSamples_det : ClockDeterministic rawSamples := by rfl

end XYSort.RAM.Gap.OpMap
end

-- Solutions.CutMachine
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N : ℕ} {s : Data} {P good : Finset (Fin M)} {w : P → ℕ}
  {bin : Fin M → ℕ} {V : ℕ → ℕ}
theorem choose_safe : ClockSafe choose := by rfl

theorem choose_det : ClockDeterministic choose := by rfl

end XYSort.RAM.Cut
end

-- Solutions.BlockPrecision
section
namespace XYSort.RAM.AllBlocks
open Finset Blocks NormalSolve Filter
open scoped Classical
variable {n M q l : ℕ} {good : Finset (Fin M)} {G : Type} [Fintype G]
    {A : Plan M G} {g : Fin M → Fin q → ℤ} {time : G → Fin M} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
local notation "H" => (Hpar n)
local notation "V" => Valid A n H (digitDepth n) digitRounds good time g c
local notation "C" => (A.cuts H)
theorem short_bins (v : V) {t : Fin M} (ht : t∈good)
    (nop : ¬hasPivot A n (A.block H t)) :
    (A.bins H (A.block H t)).card ≤ H := by
  let e := blockOf A.N C (A.bin t)
  let a := blockStart A.N C e
  have h := v.rowBin t ht
  have mem := (blockOf_mem C h).1
  have sub : (A.bins H (A.block H t)).image Fin.val ⊆ Ico a e := by
    intro j hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    have eq : blockOf A.N C b.val=e := by
      rcases le_total b.val (A.bin t) with le|le
      · exact (blockNo_iff_blockOf le h).mp (mem_filter.mp hb).2
      · exact ((blockNo_iff_blockOf le b.isLt).mp (mem_filter.mp hb).2.symm).symm
    have hi := (blockOf_mem C b.isLt).2
    rw [eq] at hi;exact hi
  have bound := card_le_card sub
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at bound
  refine bound.trans (zero_block_size (W:=A.W) v.residue C rfl mem ?_)
  intro i hi
  apply sum_eq_zero
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  exfalso
  apply nop
  refine ⟨⟨j,hj⟩,?_⟩
  have hj' := v.rowBin j (v.basis.subset hj)
  have eq : blockOf A.N C (A.bin j)=e := he.symm ▸ blockOf_eq mem hi
  rcases le_total (A.bin j) (A.bin t) with le|le
  · exact (blockNo_iff_blockOf le h).mpr eq
  · exact ((blockNo_iff_blockOf le hj').mpr eq.symm).symm

theorem short_samples (v : V) (hn : 16≤n) (i : Fin l) (nop : ¬hasPivot A n (R.id i)) :
    blockSampleCount n (A.cols H digitRounds (R.id i)).card H ≤ 5000*H^4*(ell n)^2 := by
  let j : Fin (R.m i) := ⟨0,R.pos i⟩
  have mem := (mem_sdiff.mp (R.mem i j)).1
  have np : ¬hasPivot A n (A.block H (R.row i j)) := by rw [R.label];exact nop
  have bound := short_bins v mem np
  rw [R.label] at bound
  have p : A.pivots H (R.id i) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun j h => nop ⟨j,(mem_filter.mp h).2⟩
  have co := A.cols_card H _ (R.id i) v.repCount
  rw [p,card_empty,zero_add] at co
  have cc : (A.cols H digitRounds (R.id i)).card ≤ H*(digitRounds*(2*H^2)) := by
    apply co.trans
    calc
      _ ≤ ∑ _u ∈ A.bins H (R.id i), digitRounds*(2*H^2) :=
        sum_le_sum fun _ _ => Nat.mul_le_mul_left _ ((min_le_right _ _).trans (digit_params hn).2.2)
      _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ bound
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right H cc)).trans_eq (by unfold digitRounds; ring)

theorem samples_cover (hn : 16≤n) (u : ℕ) : u ≤ blockSampleCount n u (Hpar n) := by
  have e : 0<ell n := Nat.clog_pos (by decide) (by omega)
  exact (Nat.le_mul_of_pos_right u (digit_params hn).1).trans (Nat.le_mul_of_pos_right _ (pow_pos e 2))

end XYSort.RAM.AllBlocks
end

-- Solutions.ColPermute
section
namespace XYSort.Family
open Finset
variable {M n : ℕ} {P Q : Fin M → IndexPair n}
theorem minor_unchanged {m q : ℕ} (A : Fin m → Fin q → ℝ) (e : Equiv.Perm (Fin q)) :
    minorRatio (fun i j => A i (e j))=minorRatio A := by
  apply le_antisymm
  · apply (minorBound_iff _).mp
    have h := minorRatio_bound A
    exact ⟨h.1,fun r t f c g b hf hc hg hb => h.2 r t f (e ∘ c) g (e ∘ b) hf
      (e.injective.comp hc) hg (e.injective.comp hb)⟩
  · apply (minorBound_iff _).mp
    have h := minorRatio_bound (fun i j => A i (e j))
    refine ⟨h.1,?_⟩
    intro r t f c g b hf hc hg hb
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      h.2 r t f (e.symm ∘ c) g (e.symm ∘ b) hf
        (e.symm.injective.comp hc) hg (e.symm.injective.comp hb)

end XYSort.Family
end

-- Solutions.SubsetPrecision
section
namespace XYSort.RAM.AllBlocks
open Finset Blocks NormalSolve Filter
open scoped Classical
variable {n M q l : ℕ} {good : Finset (Fin M)} {G : Type} [Fintype G]
    {A : Plan M G} {g : Fin M → Fin q → ℤ} {time : G → Fin M} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
theorem bits_shuffle (F : Family M) (e : F.Order) (y : F.Tape n) (i : Fin F.ℓ) :
    bits (F.shuffle e) n y i=bits F n y i :=
  congrArg (minorBits n) (Family.minor_unchanged (F.sampled y i) (e i))

local notation "H" => (Hpar n)
local notation "V" => Valid A n H (digitDepth n) digitRounds good time g c
local notation "F" => (plain n A c R)
set_option maxHeartbeats 440000 in
theorem bits_selected (v : V) (hn : 4096≤n)
    (size : q + Fintype.card G < n^50)
    (mass : ∀ i ∈ good, Forest.mass (g i) + Forest.mass (c i) ≤ n^4)
    (y : (F).Tape n) (S : Finset (Fin l)) :
    (∑ i ∈ S, bits F n y i) ≤ (2*S.card+101*(A.P.card+∑ i ∈ S,(F).q i))*ell n ∧
    ((∀ i∈S, ¬hasPivot A n (R.id i)) →
      (∑ i ∈ S, bits F n y i) ≤ (2*S.card+101*(∑ i∈S,(F).q i))*ell n) := by
  obtain ⟨hg,hc,ha,hw⟩ := plan_sizes hn size mass
  have tot : (∑ i, (F).q i) ≤ A.P.card+digitRounds*Fintype.card G :=
    A.total_cols H _ R.id R.inj
  let L := fun i : S => R.id i
  have inj : Function.Injective L := R.inj.comp Subtype.val_injective
  have cap : A.P.card+(∑ i : S,(A.cols H digitRounds (L i)).card) ≤ n^51 := by
    have le : (∑ i : S, (F).q i) ≤ (∑ i,(F).q i) := by
      rw [sum_coe_sort];apply sum_le_sum_of_subset (subset_univ _)
    change A.P.card+(∑ i : S,(F).q i) ≤ n^51
    have hb : A.P.card ≤ q := v.basis.size
    clear v
    omega
  let rows := fun i : S => fun x : Fin (blockSampleCount n ((F).q i) H) => R.row i (y i x)
  have hr : ∀ i j, rows i j ∈ good := fun i j => (mem_sdiff.mp (R.mem i (y i j))).1
  have lab : ∀ i j, A.block H (rows i j) = L i := fun i j => R.label i (y i j)
  rw [←sum_coe_sort S,←sum_coe_sort S]
  constructor
  · have z := v.minor_bound (by omega) L inj rows hr lab hg hc ha cap
    rw [Fintype.card_coe] at z
    exact z
  intro np
  have z := A.no_pivot_bound («H» := H) (c:=c) (by omega : 2≤n) L inj rows
    (fun i j eq => np i i.property ⟨j,eq⟩) (fun i j => hc _ (hr i j)) ha
    ((Nat.le_add_left _ _).trans cap)
  rw [Fintype.card_coe] at z
  exact z

end XYSort.RAM.AllBlocks
end

-- Solutions.BinRead
section
namespace XYSort.RAM.Bins
open MS
variable {M n m : ℕ} {e : Fin m → Fin M} {P : Program} {s z : Data} {U V : Fin M → Cell n}
    {tag : Fin M → Fin (matchingCount n)}
variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem build_safe : ClockSafe build := rfl

theorem build_det : ClockDeterministic build := rfl

end XYSort.RAM.Bins
end

-- Solutions.BinTest
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n} {ε : ℝ}
theorem choose_safe : ClockSafe choose := by
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨Paths.within_flags.1,rfl⟩⟩⟩

theorem choose_det : ClockDeterministic choose := by
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨Paths.within_flags.2,rfl⟩⟩⟩

end XYSort.RAM.Bins
end

-- Solutions.BinEmit
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n} {ε : ℝ}
theorem binStep_safe : ClockSafe binStep :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨choose_safe,rfl⟩⟩

theorem binStep_det : ClockDeterministic binStep :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨choose_det,rfl⟩⟩

theorem binLoop_safe : ClockSafe binLoop :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨binStep_safe,rfl⟩⟩

theorem binLoop_det : ClockDeterministic binLoop :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨binStep_det,rfl⟩⟩

end XYSort.RAM.Bins
end

-- Solutions.BinTimeline
section
namespace XYSort.RAM.Bins
open MS Finset
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n} {ε : ℝ}
theorem timeline_safe : ClockSafe timeline := rfl

theorem timeline_det : ClockDeterministic timeline := rfl

end XYSort.RAM.Bins
end

-- Solutions.BinMachine
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ} {s z : Data}
    {U V : Fin M → Cell n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
theorem safe : ClockSafe cmd :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨build_safe,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,binLoop_safe⟩,timeline_safe⟩⟩⟩

theorem det : ClockDeterministic cmd :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨build_det,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,binLoop_det⟩,timeline_det⟩⟩⟩

end XYSort.RAM.Bins
end

-- Solutions.DigitVote
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt
variable {n m t : ℕ} {X Y : Fin n → ℝ} {P : Program} {s z u : Data}
namespace Context
variable (C : Context P X Y m t)
noncomputable def valAt :=
  residual (gapsAt C.U C.V (perturbX X C.ε) (perturbY Y C.ε)) C.rep t

def Readable (s : Data) := Stored (radix P n) s C.U C.V C.addr C.rep t

theorem readable_copy {C : Context P X Y m t} (h : C.Readable s) (mem : z.mem=s.mem) :
    C.Readable z := ⟨h.room,h.size,by rw [mem];exact h.first,by rw [mem];exact h.second,
      by intro i hi j;rw [mem,h.link i hi]⟩

end Context
def Clean (s z : Data) := z.mem=s.mem ∧
  ∀ j, j < 100 → (j < 2 ∨ j=9 ∨ 13 ≤ j) → z.reg j=s.reg j

theorem Clean.base (k : Clean s z) (b : Base n s) : Base n z := by
  exact ⟨(k.2 0 (by decide) (by decide)).trans b.1,(k.2 1 (by decide) (by decide)).trans b.2.1,
    (k.2 9 (by decide) (by decide)).trans b.2.2⟩

theorem vote_flags {x y w : ℕ} (hx : x < 40) (hy : y < 40) (hw : w < 40) :
    ClockSafe (vote t x y w) ∧ ClockDeterministic (vote t x y w) := by
  refine ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(midpoint_flags _).1⟩,
    Bool.and_eq_true_iff.mpr ⟨?_,(midpoint_flags _).2⟩⟩
  simp [straight,setThree,Cmd.clockDeterministic,Prim.clockDeterministic,clockOrdinary]
  omega

set_option maxHeartbeats 700000 in
theorem vote_run (C : Context P X Y m t) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (read : C.Readable s) {x y w : ℕ}
    (_hx : 13≤x) (hy : 13≤y) (hw : 13≤w)
    {i l u : Fin m} (rx : s.reg x=C.addr i) (ry : s.reg y=C.addr l) (rw' : s.reg w=C.addr u) :
    ∃ z, Exec P X Y tape (vote t x y w) s (queryCost t) z ∧ Clean s z ∧
      (z.reg 7=0 ↔ C.valAt l + C.valAt u < C.valAt i + C.valAt i) := by
  let a := calculate P X Y tape s (setThree x y w)
  have first : Exec P X Y tape (straight (setThree x y w)) s 3 a :=
    straight_exec P X Y _ _ _
  have keep : Clean s a := by
    refine ⟨rfl,?_⟩
    intro j _ h
    simp [a,setThree,calculate,Prim.eval,Data.write,show j≠10 by omega,
      show j≠11 by omega,show j≠12 by omega]
  have r : a.reg 10=C.addr i ∧ a.reg 11=C.addr l ∧ a.reg 12=C.addr u := by
    have := read.room i
    have := read.room l
    have := read.room u
    simp [a,setThree,calculate,Prim.eval,Data.write,Op.eval,show y≠10 by omega,
      show w≠10 by omega,show w≠11 by omega,base.2.2,rx,ry,rw',
      Nat.mod_eq_of_lt (by omega : C.addr i < radix P n),
      Nat.mod_eq_of_lt (by omega : C.addr l < radix P n),
      Nat.mod_eq_of_lt (by omega : C.addr u < radix P n)]
  obtain ⟨z,ez,mem,k,ans⟩ := midpoint_run P X Y (dropTape tape 3) a (keep.base base)
    C.hn C.cap C.pert C.ht (Context.readable_copy read keep.1) i l u r.1 r.2.1 r.2.2
  exact ⟨z,.seq first ez,⟨mem.trans keep.1,fun j hj h =>
    (k _ hj (by omega)).trans (keep.2 j hj h)⟩,ans⟩

theorem contest_run (C : Context P X Y m t) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (read : C.Readable s) {i j : Fin m}
    (a : s.reg 13=C.addr i) (b : s.reg 14=C.addr j) (hi : Bool) :
    ∃ z, Exec P X Y tape (contest t hi) s (queryCost t) z ∧ Clean s z ∧
      (z.reg 7=0 ↔ better hi (C.valAt i) (C.valAt j)) := by
  cases hi
  · obtain ⟨z,run,keep,h⟩ := vote_run C tape base read (by decide) (by decide) (by decide) a b b
    refine ⟨z,run,keep,?_⟩
    rw [h];simp [better];constructor <;> intro hh <;> linarith
  · obtain ⟨z,run,keep,h⟩ := vote_run C tape base read (by decide) (by decide) (by decide) b a a
    refine ⟨z,run,keep,?_⟩
    rw [h];simp [better];constructor <;> intro hh <;> linarith

end XYSort.RAM.Paths
end

-- Solutions.DigitPeak
section
namespace XYSort.RAM.Paths
open MS
variable {n m t : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {S : Set (Fin m)} {hi : Bool} {v : ℕ}
def Peak (C : Context P X Y m t) (hi : Bool) (S : Set (Fin m)) (v : ℕ) :=
  (S=∅ ∧ v=0) ∨ ∃ i ∈ S, v=C.addr i ∧ ∀ j ∈ S, ¬ better hi (C.valAt i) (C.valAt j) ∧ (C.valAt i = C.valAt j → i ≤ j)

theorem Peak.here (h : Peak C hi S v) (e : v=0) (j : Fin m) :
    Peak C hi (insert j S) (C.addr j) := by
  rcases h with ⟨rfl,_⟩|⟨i,_,a,_⟩
  · refine Or.inr ⟨j,by simp,rfl,?_⟩
    intro k hk
    simp at hk
    subst k
    cases hi <;> simp [better]
  · have := C.positive i;omega

theorem update_peak (i j : Fin m) (_mem : i∈S)
    (best : ∀ k ∈ S, ¬ better hi (C.valAt i) (C.valAt k) ∧ (C.valAt i = C.valAt k → i ≤ k))
    (win : better hi (C.valAt i) (C.valAt j)) :
    Peak C hi (insert j S) (C.addr j) := by
  refine Or.inr ⟨j,Set.mem_insert _ _,rfl,?_⟩
  intro k hk
  rcases Set.mem_insert_iff.mp hk with rfl|hk
  · cases hi <;> simp [better]
  · have old := (best k hk).1
    have strict : C.valAt j ≠ C.valAt k := by
      cases hi <;> simp only [better,Bool.false_eq_true,if_false,if_true,not_lt] at old win <;> linarith
    refine ⟨?_, fun e => (strict e).elim⟩
    cases hi <;> simp only [better,Bool.false_eq_true,if_false,if_true,not_lt] at * <;> linarith

theorem keep_peak (i j : Fin m) (mem : i∈S)
    (best : ∀ k ∈ S, ¬ better hi (C.valAt i) (C.valAt k) ∧ (C.valAt i = C.valAt k → i ≤ k))
    (lose : ¬ better hi (C.valAt i) (C.valAt j)) (next : ∀ x ∈ S, x ≤ j) :
    Peak C hi (insert j S) (C.addr i) := by
  refine Or.inr ⟨i,Set.mem_insert_of_mem _ mem,rfl,?_⟩
  intro k hk
  rcases Set.mem_insert_iff.mp hk with rfl|hk
  · exact ⟨lose,fun _ => next i mem⟩
  · exact best k hk

theorem take_flags (t : ℕ) (hi : Bool) :
    ClockSafe (takeCandidate t hi) ∧ ClockDeterministic (takeCandidate t hi) := by
  have h : ClockSafe (contest t hi) ∧ ClockDeterministic (contest t hi) := by
    cases hi <;> exact vote_flags (by decide) (by decide) (by decide)
  exact ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨h.1,rfl⟩⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
      ⟨rfl,Bool.and_eq_true_iff.mpr ⟨h.2,rfl⟩⟩⟩⟩

def KeptVars (s z : Data) :=
  z.mem=s.mem ∧ ∀ j, j<100 → (j<2 ∨ j=9 ∨ 14≤j) → z.reg j=s.reg j

set_option maxHeartbeats 850000 in
theorem take_run (tape : ℕ → Fin (radix P n)) (base : Base n s) (read : C.Readable s)
    (peak : Peak C hi S (s.reg 13)) {j : Fin m} (src : s.reg 14=C.addr j) (next : ∀ x ∈ S, x ≤ j) :
    ∃ v ≤ queryCost t+4, ∃ z, Exec P X Y tape (takeCandidate t hi) s v z ∧ KeptVars s z ∧
      Peak C hi (insert j S) (z.reg 13) := by
  have room : C.addr j < radix P n := by have := read.room j;omega
  have r9 := base.2.2
  by_cases h : s.reg 13=0
  · refine ⟨2,by omega,_,.ifTrue (by omega) (.prim (.bin 13 .add 14 9)),
      ⟨rfl,fun k _ hk => if_neg (by omega)⟩,?_⟩
    change Peak C hi _ ((s.reg 14 + s.reg 9)%radix P n)
    rw [r9,src,add_zero,Nat.mod_eq_of_lt room]
    exact peak.here h j
  obtain ⟨i,mem,old,best⟩ := peak.resolve_left (fun a => h a.2)
  obtain ⟨z,run,keep,key⟩ := contest_run C (dropTape tape 1) base read old src hi
  have z9 := (keep.2 9 (by decide) (by decide)).trans r9
  have z14 := (keep.2 14 (by decide) (by decide)).trans src
  by_cases fire : z.reg 7=0
  · refine ⟨1+(queryCost t+2)+1,by omega,_,
      .ifFalse (by omega) (.seq run (.ifTrue (by omega) (.prim (.bin 13 .add 14 9)))),
      ⟨keep.1,fun k hk h' => Eq.trans (if_neg (show k≠13 by omega)) (keep.2 k hk (by omega))⟩,?_⟩
    change Peak C hi _ ((z.reg 14 + z.reg 9)%radix P n)
    rw [z14,z9,add_zero,Nat.mod_eq_of_lt room]
    exact update_peak i j mem best (key.mp fire)
  · refine ⟨1+(queryCost t+2)+1,by omega,z,
      .ifFalse (by omega) (.seq run (.ifFalse (by omega) .skip)),
      ⟨keep.1,fun k hk h' => keep.2 k hk (by omega)⟩,?_⟩
    rw [keep.2 13 (by decide) (by decide),old]
    exact keep_peak i j mem best (mt key.mpr fire) next

end XYSort.RAM.Paths
end

-- Solutions.DigitRange
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f : Fin m → ℕ} {hi : Bool} {i : Fin m}
structure View (C : Context P X Y m t) (a : ℕ) (f : Fin m → ℕ) (s : Data) : Prop where
  read : C.Readable s
  room : a+m+m < radix P n
  tags : ∀ j, f j < radix P n
  atLabel : ∀ j, s.mem (a+j.val)=f j
  atPtr : ∀ j : Fin m, s.mem (a+j.val+m)=C.addr j

theorem View.copy (v : View C a f s) (e : z.mem=s.mem) : View C a f z :=
  ⟨Context.readable_copy v.read e,v.room,v.tags,fun j => (congrFun e _).trans (v.atLabel j),
    fun j => (congrFun e _).trans (v.atPtr j)⟩

theorem hit_flags {c : Cmd} (h : ClockSafe c ∧ ClockDeterministic c) :
    ClockSafe (hitOnly c) ∧ ClockDeterministic (hitOnly c) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨h.1,rfl⟩,rfl⟩⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨h.2,rfl⟩⟩,rfl⟩⟩⟩⟩

theorem peak_flags : ClockSafe (peakStep t hi) ∧ ClockDeterministic (peakStep t hi) :=
  hit_flags ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(take_flags t hi).1⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,(take_flags t hi).2⟩⟩

theorem hit_skip (v : View C a f s) (tape : ℕ → Fin (radix P n)) (c : Cmd)
    (cur : s.reg 18=a+i.val) (miss : f i≠s.reg 16) :
    ∃ u ≤ 4, ∃ y, Exec P X Y tape (hitOnly c) s u y ∧ y.mem=s.mem ∧
      ∀ j, j≠8 → y.reg j=s.reg j := by
  let y := s.write (radix P n) 8 (s.mem (s.reg 18))
  have y8 : y.reg 8=f i := by
    simp [y,Data.write,cur,v.atLabel,Nat.mod_eq_of_lt (v.tags i)]
  have y16 : y.reg 16=s.reg 16 := rfl
  have first : Exec P X Y tape (.load 8 18) s 1 y := .prim _
  by_cases cmp : y.reg 8≤y.reg 16
  · exact ⟨4,le_rfl,y,.seq first (.ifTrue cmp (.ifFalse (by omega) .skip)),rfl,
      fun _ h => if_neg h⟩
  · exact ⟨3,by decide,y,.seq first (.ifFalse cmp .skip),rfl,fun _ h => if_neg h⟩

def prefetch (B : ℕ) (s : Data) :=
  ((s.write B 8 (s.mem (s.reg 18))).write B 14 (s.reg 18+s.reg 17)).write B 14
    (s.mem ((s.reg 18+s.reg 17)%B))

theorem prefetch_run (v : View C a f s) (tape : ℕ → Fin (radix P n)) {c : Cmd} {p : ℕ}
    (cur : s.reg 18=a+i.val) (hit : f i=s.reg 16)
    (body : Exec P X Y (dropTape (dropTape (dropTape (dropTape tape 1) 1) 1) 2)
      c (prefetch (radix P n) s) p z) :
    Exec P X Y tape (hitOnly (.seq getPtr c)) s (1+(1+(1+(2+p)))) z := by
  let y := s.write (radix P n) 8 (s.mem (s.reg 18))
  have y8 : y.reg 8=f i := by
    simp [y,Data.write,cur,v.atLabel,Nat.mod_eq_of_lt (v.tags i)]
  have eq : y.reg 8=y.reg 16 := y8.trans hit
  exact .seq (show Exec P X Y tape (.load 8 18) s 1 y from .prim _)
    (.ifTrue eq.le (.ifTrue eq.ge (.seq (.seq (.prim (.bin 14 .add 18 17))
      (.prim (.load 14 14))) body)))

theorem prefetch_addr (v : View C a f s) (cur : s.reg 18=a+i.val) (size : s.reg 17=m) :
    (prefetch (radix P n) s).reg 14=C.addr i := by
  have h := v.read.room i
  have r := v.room
  simp [prefetch,Data.write,cur,size,Nat.mod_eq_of_lt (by omega : a+i.val+m < radix P n),
    v.atPtr,Nat.mod_eq_of_lt (by omega : C.addr i < radix P n)]

def seen (f : Fin m → ℕ) (k j : ℕ) : Set (Fin m) := {i | i.val<j ∧ f i=k}

theorem seen_hit (e : f i=k) : seen f k (i.val+1) = insert i (seen f k i.val) := by
  ext j
  simp only [seen,Set.mem_ofPred_eq,Set.mem_insert_iff]
  by_cases h : j=i
  · subst j;simp [e]
  · have : j.val≠i.val := mt Fin.ext h
    omega

theorem seen_miss (e : f i≠k) : seen f k (i.val+1) = seen f k i.val := by
  ext j
  simp only [seen,Set.mem_ofPred_eq]
  by_cases h : j=i
  · subst j;simp [e]
  · have : j.val≠i.val := mt Fin.ext h
    omega

def Preserve (s z : Data) :=
  z.mem=s.mem ∧ ∀ j, j < 100 → (j<2 ∨ j=9 ∨ 15≤j) → z.reg j=s.reg j

theorem peak_step (v : View C a f s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (cur : s.reg 18=a+i.val) (size : s.reg 17=m)
    (key : s.reg 16=k) (h : Peak C hi (seen f k i.val) (s.reg 13)) :
    ∃ u ≤ queryCost t+9, ∃ z, Exec P X Y tape (peakStep t hi) s u z ∧ Preserve s z ∧
      Peak C hi (seen f k (i.val+1)) (z.reg 13) := by
  by_cases e : f i=k
  · let y := prefetch (radix P n) s
    let w := dropTape (dropTape (dropTape (dropTape tape 1) 1) 1) 2
    obtain ⟨p,hp,z,run,keep,new⟩ := take_run w (s:=y) (show Base n y from base)
      (show C.Readable y from Context.readable_copy v.read rfl) h (prefetch_addr v cur size) (fun _ hx => Fin.le_of_lt hx.1)
    refine ⟨_,?_,z,prefetch_run v tape cur (e.trans key.symm) run,⟨keep.1,?_⟩,?_⟩
    · omega
    · intro j hj h'
      rw [keep.2 _ hj (by omega)]
      simp [y,prefetch,Data.write,show j≠14 by omega,show j≠8 by omega]
    · rw [seen_hit e];exact new
  · obtain ⟨u,hu,y,ey,mem,r⟩ := hit_skip v tape (.seq getPtr (takeCandidate t hi)) cur (by omega)
    refine ⟨u,by omega,y,ey,⟨mem,fun j _ h' => r j (by omega)⟩,?_⟩
    rw [seen_miss e,r 13 (by decide)]; exact h

end XYSort.RAM.Paths
end

-- Solutions.DigitScan
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f : Fin m → ℕ} {hi : Bool}
def peakTime (t m : ℕ) := (queryCost t+12)*m+2

def Hold (s z : Data) := z.mem=s.mem ∧
  ∀ j, j<100 → (j<2 ∨ j=9 ∨ 15≤j) → j≠18 → z.reg j=s.reg j

theorem Hold.base (k : Hold s z) (b : Base n s) : Base n z :=
  ⟨(k.2 0 (by decide) (by decide) (by decide)).trans b.1,
   (k.2 1 (by decide) (by decide) (by decide)).trans b.2.1,
   (k.2 9 (by decide) (by decide) (by decide)).trans b.2.2⟩

theorem peakLoop_flags : ClockSafe (peakLoop t hi) ∧ ClockDeterministic (peakLoop t hi) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨peak_flags.1,rfl⟩,
   Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨peak_flags.2,rfl⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem peak_loop (v : View C a f s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (ha : 0<a) (size : s.reg 17=m)
    (cur : s.reg 18=a) (last : s.reg 19=a+m-1)
    (key : s.reg 16=k) (init : s.reg 13=0) (hi : Bool) :
    ∃ u ≤ peakTime t m, ∃ z, Exec P X Y tape (peakLoop t hi) s u z ∧ Hold s z ∧
      Peak C hi {i | f i=k} (z.reg 13) := by
  let I := fun j b => Hold s b ∧ Peak C hi (seen f k j) (b.reg 13)
  have start : I 0 s := ⟨⟨rfl,fun _ _ _ _ => rfl⟩,Or.inl ⟨by ext;simp [seen],init⟩⟩
  have room := v.room
  obtain ⟨u,z,run,_,bound,_,_,_,keep,new⟩ := exec_range_bounds (cur:=18) (last:=19) (one:=1)
    (base:=a) (m:=m) P X Y tape s (peakStep t hi) I (fun _ => 0) (fun _ => queryCost t+9)
    (by decide) (by decide) (by omega) (by omega) cur last base.2.1 start (by
      intro j hj b w now stop one inv
      have h := inv.1
      obtain ⟨p,hp,y,ey,ky,best⟩ := peak_step (i:=⟨j,hj⟩) (v.copy h.1) w
        (h.base base) now ((h.2 17 (by decide) (by decide) (by decide)).trans size)
        ((h.2 16 (by decide) (by decide) (by decide)).trans key) inv.2
      refine ⟨p,y,ey,Nat.zero_le _,hp,(ky.2 18 (by decide) (by decide)).trans now,
        (ky.2 19 (by decide) (by decide)).trans stop,(ky.2 1 (by decide) (by decide)).trans one,
        ⟨ky.1.trans h.1,fun l hl ok diff => ?_⟩,best⟩
      exact Eq.trans (if_neg diff) ((ky.2 l hl ok).trans (h.2 l hl ok diff)))
  rw [rangeCost_const] at bound
  have eq : seen f k m = {i | f i=k} := by ext i; simp [seen]
  rw [eq] at new
  exact ⟨u,bound,z,run,keep,new⟩

end XYSort.RAM.Paths
end

-- Solutions.DigitLimits
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f : Fin m → ℕ}
theorem reset_flags (hi : Bool) :
    ClockSafe (reset t hi) ∧ ClockDeterministic (reset t hi) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,peakLoop_flags.1⟩⟩,
   Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,peakLoop_flags.2⟩⟩⟩

theorem limits_flags : ClockSafe (limits t) ∧ ClockDeterministic (limits t) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨(reset_flags false).1,Bool.and_eq_true_iff.mpr
    ⟨rfl,(reset_flags true).1⟩⟩,Bool.and_eq_true_iff.mpr ⟨(reset_flags false).2,
      Bool.and_eq_true_iff.mpr ⟨rfl,(reset_flags true).2⟩⟩⟩

structure Params (a m k : ℕ) (s : Data) : Prop where
  start : s.reg 20=a
  last : s.reg 19=a+m-1
  size : s.reg 17=m
  key : s.reg 16=k

theorem reset_run (v : View C a f s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (ha : 0<a) (p : Params a m k s) (hi : Bool) :
    ∃ u ≤ peakTime t m+2, ∃ z, Exec P X Y tape (reset t hi) s u z ∧ Hold s z ∧
      Peak C hi {i | f i=k} (z.reg 13) := by
  let b := (s.write (radix P n) 18 (s.reg 20+s.reg 9)).write (radix P n) 13 0
  have room := v.room
  have cur : b.reg 18=a := by simp [b,Data.write,p.start,base.2.2,Nat.mod_eq_of_lt (by omega : a<radix P n)]
  obtain ⟨u,hu,y,run,keep,peak⟩ := peak_loop (s:=b) (v.copy rfl)
    (dropTape (dropTape tape 1) 1) base ha p.size cur p.last p.key (Nat.zero_mod _) hi
  refine ⟨1+(1+u),by omega,y,.seq (.prim (.bin 18 .add 20 9)) (.seq (.prim (.const 13 0)) run),
    ⟨keep.1,?_⟩,peak⟩
  intro j hj ok diff
  rw [keep.2 j hj ok diff]
  simp [b,Data.write,diff,show j≠13 by omega]

def Fixed (s z : Data) := ∀ j, j<100 → (j<2 ∨ j=9 ∨ 16≤j) → j≠18 → z.reg j=s.reg j

theorem Fixed.params (h : Fixed s z) (p : Params a m k s) : Params a m k z :=
  ⟨(h 20 (by decide) (by decide) (by decide)).trans p.start,
   (h 19 (by decide) (by decide) (by decide)).trans p.last,
   (h 17 (by decide) (by decide) (by decide)).trans p.size,
   (h 16 (by decide) (by decide) (by decide)).trans p.key⟩

theorem Fixed.base (h : Fixed s z) (b : Base n s) : Base n z :=
  ⟨(h 0 (by decide) (by decide) (by decide)).trans b.1,
   (h 1 (by decide) (by decide) (by decide)).trans b.2.1,
   (h 9 (by decide) (by decide) (by decide)).trans b.2.2⟩

theorem limits_run (v : View C a f s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (ha : 0<a) (p : Params a m k s) :
    ∃ u ≤ 2*peakTime t m+5, ∃ z, Exec P X Y tape (limits t) s u z ∧
      z.mem=s.mem ∧ Fixed s z ∧ Peak C false {i | f i=k} (z.reg 15) ∧
        Peak C true {i | f i=k} (z.reg 13) := by
  obtain ⟨u,hu,y,ey,keep,lo⟩ := reset_run v tape base ha p false
  let b := y.write (radix P n) 15 (y.reg 13+y.reg 9)
  have fit : y.reg 13 < radix P n := by
    rcases lo with ⟨_,h⟩|⟨i,_,h,_⟩
    · rw [h];exact radix_pos _ _
    · have := v.read.room i;omega
  have r15 : b.reg 15=y.reg 13 := by
    simp [b,Data.write,(keep.base base).2.2,Nat.mod_eq_of_lt fit]
  have hold : Fixed s b := by
    intro j hj ok diff
    exact Eq.trans (if_neg (by omega : j≠15)) (keep.2 j hj (by omega) diff)
  obtain ⟨r,hr,z,ez,hz,top⟩ := reset_run (s:=b) (v.copy keep.1)
    (dropTape (dropTape tape u) 1) (hold.base base) ha (hold.params p) true
  refine ⟨u+(1+r),by omega,z,.seq ey (.seq (.prim (.bin 15 .add 13 9)) ez),
    hz.1.trans keep.1,fun j hj ok diff => (hz.2 j hj (by omega) diff).trans (hold j hj ok diff),?_,top⟩
  rw [hz.2 15 (by decide) (by decide) (by decide),r15]
  exact lo

end XYSort.RAM.Paths
end

-- Solutions.DigitChild
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k K : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f : Fin m → ℕ} {i : Fin m}
structure Extremes (C : Context P X Y m t) (f : Fin m → ℕ) (k : ℕ) where
  lo : ℕ
  high : ℕ
  low : Peak C false {i | f i=k} lo
  top : Peak C true {i | f i=k} high

noncomputable def valueOf (C : Context P X Y m t) (x : ℕ) :=
  open Classical in
  if h : ∃ i, C.addr i=x then C.valAt h.choose else 0

theorem at_addr (inj : Function.Injective C.addr) (j : Fin m) :
    valueOf C (C.addr j) = C.valAt j := by
  unfold valueOf
  rw [dif_pos (show ∃ i, C.addr i=C.addr j from ⟨j,rfl⟩)]
  exact congrArg C.valAt (inj (Classical.choose_spec (show ∃ i, C.addr i=C.addr j from ⟨j,rfl⟩)))

noncomputable def Extremes.child (e : Extremes C f k) (K : ℕ) (i : Fin m) :=
  if K ≤ k then e.lo
  else if valueOf C e.lo + valueOf C e.high < C.valAt i + C.valAt i then k+k+1 else k+k

theorem Extremes.resolve (e : Extremes C f k) (h : f i=k) :
    ∃ l u : Fin m, e.lo=C.addr l ∧ e.high=C.addr u ∧ f l=k ∧ f u=k ∧
      ∀ j, f j=k → C.valAt l ≤ C.valAt j ∧ C.valAt j ≤ C.valAt u := by
  have ne : {i | f i=k} ≠ (∅ : Set (Fin m)) := Set.nonempty_iff_ne_empty.mp ⟨i,h⟩
  obtain ⟨l,hl,low,lo⟩ := e.low.resolve_left (fun x => ne x.1)
  obtain ⟨u,hu,top,up⟩ := e.top.resolve_left (fun x => ne x.1)
  exact ⟨l,u,low,top,hl,hu,fun j hj => ⟨le_of_not_gt (lo j hj).1,le_of_not_gt (up j hj).1⟩⟩

theorem branch_flags : ClockSafe (branchCmd t) ∧ ClockDeterministic (branchCmd t) := by
  have h := vote_flags (t:=t) (x:=14) (y:=15) (w:=13) (by decide) (by decide) (by decide)
  exact ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨h.1,rfl⟩⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
      ⟨h.2,rfl⟩⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem branch_run (tape : ℕ → Fin (radix P n)) (base : Base n s) (read : C.Readable s)
    (inj : Function.Injective C.addr) (e : Extremes C f k) (hit : f i=k)
    (x : s.reg 14=C.addr i) (l : s.reg 15=e.lo) (u : s.reg 13=e.high)
    (key : s.reg 16=k) (stop : s.reg 21=K) (space : k+k+1 < radix P n) :
    ∃ r ≤ queryCost t+5, ∃ z, Exec P X Y tape (branchCmd t) s r z ∧ Clean s z ∧
      z.reg 8=e.child K i := by
  obtain ⟨j,b,lo,top,_,_,_⟩ := e.resolve hit
  by_cases leaf : K≤k
  · refine ⟨2,by omega,_,.ifTrue (by omega) (.prim (.bin 8 .add 15 9)),
      ⟨rfl,fun a _ ok => if_neg (by omega)⟩,?_⟩
    change (s.reg 15+s.reg 9)%radix P n=_
    have := read.room j
    rw [Extremes.child,if_pos leaf,base.2.2,l,lo,add_zero,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨y,ey,keep,ans⟩ := vote_run C (dropTape tape 1) base read
    (by decide) (by decide) (by decide) x (l.trans lo) (u.trans top)
  let z := y.write (radix P n) 8 (y.reg 16+y.reg 16)
  have y16 := (keep.2 16 (by decide) (by decide)).trans key
  have z8 : z.reg 8=k+k := by simp [z,Data.write,y16,Nat.mod_eq_of_lt (by omega : k+k < radix P n)]
  have z7 : z.reg 7=y.reg 7 := rfl
  have z9 : z.reg 9=0 := (keep.base base).2.2
  have z1 : z.reg 1=1 := (keep.base base).2.1
  have first : Exec P X Y (dropTape (dropTape tape 1) (queryCost t)) (.bin 8 .add 16 16) y 1 z :=
    .prim _
  have h : Clean s z := ⟨keep.1,fun j hj ok => Eq.trans (if_neg (by omega : j≠8)) (keep.2 j hj ok)⟩
  rw [show e.child K i = (if y.reg 7=0 then k+k+1 else k+k) by
    simp only [Extremes.child,leaf,if_false,lo,top,at_addr inj,ans]]
  by_cases side : y.reg 7=0
  · refine ⟨1+(queryCost t+(1+2))+1,by omega,_,
      .ifFalse (by omega) (.seq ey (.seq first (.ifTrue (by omega) (.prim (.bin 8 .add 8 1))))),
      ⟨h.1,fun j hj ok => Eq.trans (if_neg (by omega : j≠8)) (h.2 j hj ok)⟩,?_⟩
    change (z.reg 8+z.reg 1)%radix P n=_
    rw [z8,z1,if_pos side,Nat.mod_eq_of_lt space]
  · exact ⟨1+(queryCost t+(1+2))+1,by omega,z,
      .ifFalse (by omega) (.seq ey (.seq first (.ifFalse (by omega) .skip))),h,
      by rw [if_neg side,z8]⟩

end XYSort.RAM.Paths
end

-- Solutions.DigitEdit
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k K : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f g : Fin m → ℕ} {i : Fin m}
noncomputable def Extremes.edit (e : Extremes C f k) (K : ℕ) (i : Fin m) :=
  if f i=k then e.child K i else f i

noncomputable def Extremes.progress (e : Extremes C f k) (K j : ℕ) (i : Fin m) :=
  if i.val<j then e.edit K i else f i

theorem Extremes.fits (e : Extremes C f k) (v : View C a f s)
    (space : k+k+1 < radix P n) (K : ℕ) (i : Fin m) :
    e.edit K i < radix P n := by
  by_cases hit : f i=k
  · obtain ⟨l,u,lo,_⟩ := e.resolve hit
    have := v.read.room l
    rw [edit,if_pos hit,child]
    split_ifs <;> omega
  · rw [edit,if_neg hit];exact v.tags i

theorem View.change (v : View C a f s) (frame : Frame s z a m)
    (labels : ∀ j, z.mem (a+j.val)=g j) (fit : ∀ j, g j < radix P n)
    (sep : ∀ i, C.addr i+1+t < a) : View C a g z := by
  have small (i) := sep i
  refine ⟨⟨v.read.room,v.read.size,?_,?_,?_⟩,v.room,fit,labels,?_⟩
  · intro j;rw [frame _ (Or.inl (by have := small j;omega)),v.read.first]
  · intro j;rw [frame _ (Or.inl (by have := small j;omega)),v.read.second]
  · intro j hj l
    rw [frame _ (Or.inl (by have := small l;omega)),v.read.link _ hj]
  · intro j
    rw [frame _ (Or.inr (by omega)),v.atPtr]

theorem edit_flags : ClockSafe (editStep t) ∧ ClockDeterministic (editStep t) :=
  hit_flags ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨branch_flags.1,rfl⟩⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨branch_flags.2,rfl⟩⟩⟩

def Same (s z : Data) := ∀ j, j < 100 → (j<2 ∨ j=9 ∨ j=13 ∨ 15≤j) → z.reg j=s.reg j

set_option maxHeartbeats 900000 in
theorem edit_step (v : View C a g s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (cur : s.reg 18=a+i.val) (size : s.reg 17=m)
    (key : s.reg 16=k) (stop : s.reg 21=K) (space : k+k+1 < radix P n)
    (inj : Function.Injective C.addr) (e : Extremes C f k) (old : g i=f i)
    (l : s.reg 15=e.lo) (u : s.reg 13=e.high) :
    ∃ r ≤ queryCost t+11, ∃ z, Exec P X Y tape (editStep t) s r z ∧ Same s z ∧
      ∀ j, z.mem j=if j=a+i.val then e.edit K i else s.mem j := by
  by_cases hit : f i=k
  · let y := prefetch (radix P n) s
    let w := dropTape (dropTape (dropTape (dropTape tape 1) 1) 1) 2
    obtain ⟨p,hp,z,run,keep,new⟩ := branch_run w (s:=y) (show Base n y from base)
      (Context.readable_copy v.read rfl) inj e hit (prefetch_addr v cur size) l u key stop space
    refine ⟨1+(1+(1+(2+(p+1)))),by omega,z.store 18 8,
      prefetch_run v tape cur (old.trans (hit.trans key.symm)) (.seq run (.prim (.store 18 8))),?_,?_⟩
    · intro j hj ok
      change z.reg j=_
      rw [keep.2 _ hj (by omega)]
      simp [y,prefetch,Data.write,show j≠8 by omega,show j≠14 by omega]
    · intro j
      have z18 := (keep.2 18 (by decide) (by decide)).trans (show y.reg 18=a+i.val from cur)
      have mem : z.mem=s.mem := keep.1
      simp only [Data.store,z18,new,mem,Extremes.edit,if_pos hit]
  · obtain ⟨r,hr,z,ez,mem,same⟩ :=
      hit_skip v tape (.seq getPtr (.seq (branchCmd t) (.store 18 8))) cur (by omega)
    refine ⟨r,by omega,z,ez,fun j _ ok => same _ (by omega),?_⟩
    intro j
    rw [mem,Extremes.edit,if_neg hit]
    split
    · subst j;exact (v.atLabel _).trans old
    · rfl

end XYSort.RAM.Paths
end

-- Solutions.DigitSweep
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k K : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f g : Fin m → ℕ} {i : Fin m}
def sweepCost (t m : ℕ) := 1+((queryCost t+14)*m+2)

theorem sweep_flags : ClockSafe (sweep t) ∧ ClockDeterministic (sweep t) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨edit_flags.1,rfl⟩⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
      ⟨rfl,Bool.and_eq_true_iff.mpr ⟨edit_flags.2,rfl⟩⟩⟩⟩

theorem progress_next {e : Extremes C f k} (view : View C a (e.progress K i.val) s)
    (mem : ∀ j, z.mem j=if j=a+i.val then e.edit K i else s.mem j) :
    ∀ j, z.mem (a+j.val) = e.progress K (i.val+1) j := by
  intro j
  rw [mem]
  by_cases eq : j=i
  · subst j; simp [Extremes.progress]
  · have ne : j.val≠i.val := mt Fin.ext eq
    rw [if_neg (by omega),view.atLabel]
    simp only [Extremes.progress,show j.val < i.val+1 ↔ j.val < i.val by omega]

set_option maxHeartbeats 1100000 in
theorem sweep_run (v : View C a f s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (ha : 0<a) (p : Params a m k s)
    (sep : ∀ i, C.addr i+1+t < a) (stop : s.reg 21=K) (space : k+k+1 < radix P n)
    (inj : Function.Injective C.addr) (e : Extremes C f k)
    (l : s.reg 15=e.lo) (u : s.reg 13=e.high) :
    ∃ r ≤ sweepCost t m, ∃ z, Exec P X Y tape (sweep t) s r z ∧ Fixed s z ∧
      Frame s z a m ∧ View C a (e.edit K) z := by
  let I := fun j z => Fixed s z ∧ z.reg 13=e.high ∧ z.reg 15=e.lo ∧ Frame s z a m ∧
    ∀ b : Fin m, z.mem (a+b.val)=e.progress K j b
  let b := s.write (radix P n) 18 (s.reg 20+s.reg 9)
  have room := v.room
  have b18 : b.reg 18=a := by
    simp [b,Data.write,p.start,base.2.2,Nat.mod_eq_of_lt (by omega : a<radix P n)]
  have start : I 0 b := by
    refine ⟨fun j _ _ h => if_neg h,u,l,fun _ _ => rfl,?_⟩
    intro j
    change s.mem _=_
    rw [v.atLabel]
    simp [Extremes.progress]
  obtain ⟨r,z,run,_,bound,_,_,_,fixed,_,_,frame,labels⟩ :=
    exec_range_bounds (cur:=18) (last:=19) (one:=1) (base:=a) (m:=m) P X Y
      (dropTape tape 1) b (editStep t) I (fun _ => 0) (fun _ => queryCost t+11)
      (by decide) (by decide) (by omega) (by omega) b18 p.last base.2.1 start (by
        intro j hj y w now last one inv
        obtain ⟨h,r13,r15,fr,lab⟩ := inv
        let i : Fin m := ⟨j,hj⟩
        have vis := v.change fr lab (by
          intro q
          rw [Extremes.progress]
          split
          · exact e.fits v space _ _
          · exact v.tags _) sep
        have py := h.params p
        obtain ⟨v',hv,b',eb,keep,mem⟩ := edit_step (i:=i) vis w (h.base base) now py.size py.key
          ((h 21 (by decide) (by decide) (by decide)).trans stop)
          space inj e (by simp [Extremes.progress,i]) r15 r13
        refine ⟨v',b',eb,Nat.zero_le _,hv,(keep 18 (by decide) (by decide)).trans now,
          (keep 19 (by decide) (by decide)).trans last,(keep 1 (by decide) (by decide)).trans one,
          fun q hq ok diff => Eq.trans (if_neg diff) ((keep q hq (by omega)).trans (h q hq ok diff)),
          (keep 13 (by decide) (by decide)).trans r13,(keep 15 (by decide) (by decide)).trans r15,
          ?_,?_⟩
        · intro x hx
          change b'.mem x=s.mem x
          rw [mem,if_neg (by have := i.isLt;omega),fr x hx]
        · exact progress_next (i:=i) vis mem)
  rw [rangeCost_const] at bound
  refine ⟨1+r,Nat.add_le_add_left bound _,z,.seq (.prim (.bin 18 .add 20 9)) run,
    fixed,frame,v.change frame ?_ (e.fits v space K) sep⟩
  intro j
  rw [labels,Extremes.progress,if_pos j.isLt]

def nodeCost (t m : ℕ) := 2*peakTime t m+5+sweepCost t m

theorem node_flags : ClockSafe (node t) ∧ ClockDeterministic (node t) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨limits_flags.1,sweep_flags.1⟩,
    Bool.and_eq_true_iff.mpr ⟨limits_flags.2,sweep_flags.2⟩⟩

theorem node_run (v : View C a f s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (ha : 0<a) (p : Params a m k s)
    (sep : ∀ i, C.addr i+1+t < a) (stop : s.reg 21=K) (space : k+k+1 < radix P n)
    (inj : Function.Injective C.addr) :
    ∃ r ≤ nodeCost t m, ∃ z, Exec P X Y tape (node t) s r z ∧ Fixed s z ∧
      Frame s z a m ∧ ∃ e : Extremes C f k, View C a (e.edit K) z := by
  obtain ⟨r,hr,u,run,mem,fix,lo,high⟩ := limits_run v tape base ha p
  let e : Extremes C f k := ⟨_,_,lo,high⟩
  obtain ⟨q,hq,z,ez,kz,frame,view⟩ := sweep_run (v.copy mem) (dropTape tape r)
    (fix.base base) ha (fix.params p) sep ((fix 21 (by decide) (by decide) (by decide)).trans stop)
    space inj e rfl rfl
  exact ⟨r+q,Nat.add_le_add hr hq,z,.seq run ez,
    fun j hj ok diff => (kz j hj ok diff).trans (fix j hj ok diff),
    fun j hj => (frame j hj).trans (congrFun mem j),e,view⟩

end XYSort.RAM.Paths
end

-- Solutions.DigitWidth
section
namespace XYSort.RAM.Paths
open Finset
variable {n m t k K d : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {C : Context P X Y m t} {f : Fin m → ℕ} {w : ℝ}
def Active (k K r : ℕ) := k ≤ r ∧ r<2*K ∧ r < 2*k

def Close (C : Context P X Y m t) (w : ℝ) (K : ℕ) (i j : Fin m) :=
  0 ≤ C.valAt i-C.valAt j ∧ C.valAt i-C.valAt j ≤ w/(K:ℝ)

/-- The heap is traversed in increasing order. Every record holds either
a still-active heap number, or the address of a completed representative. -/
structure Stage (C : Context P X Y m t) (w : ℝ) (K k : ℕ) (f : Fin m → ℕ) : Prop where
  labels : ∃ S : Finset (Fin m), S.card ≤ k-K ∧ ∀ i, Active k K (f i) ∨
    ∃ j ∈ S, f i=C.addr j ∧ Close C w K i j
  width : ∀ i j, f i<2*K → f i=f j → C.valAt i-C.valAt j ≤ w/2^(Nat.log 2 (f i))

theorem stage_one (pos : 0<K) (h : ∀ i j, C.valAt i-C.valAt j ≤ w) :
    Stage C w K 1 (fun _ => 1) := by
  refine ⟨⟨∅,by simp,fun i => Or.inl (by unfold Active;omega)⟩,?_⟩
  intro i j _ _
  simpa using h i j

theorem split_level (p : 0<k) (r : ℕ) (h : r=k+k ∨ r=k+k+1) :
    w/2^Nat.log 2 r = (w/2^Nat.log 2 k)/2 := by
  have eq : Nat.log 2 r = Nat.log 2 k+1 := by
    rcases h with rfl|rfl
    · rw [← mul_two,Nat.log_mul_base (by decide) p.ne']
    · simpa [Nat.bit,two_mul,mul_two,add_assoc] using (Nat.log_two_bit (b:=true) p.ne')
  rw [eq,pow_succ,← div_div]

set_option maxHeartbeats 650000 in
theorem split_width (h : Stage C w K k f) (e : Extremes C f k)
    (p : 0<k) (mid : k<K) (sep : ∀ i, 2*K ≤ C.addr i) (inj : Function.Injective C.addr) :
    ∀ i j, e.edit K i<2*K → e.edit K i=e.edit K j →
      C.valAt i-C.valAt j ≤ w/2^Nat.log 2 (e.edit K i) := by
  intro i j bound eq
  have large (b : Fin m) (hb : f b=k) :
      e.edit K b=k+k ∨ e.edit K b=k+k+1 := by
    rw [Extremes.edit,if_pos hb,Extremes.child,if_neg mid.not_ge]
    split <;> simp
  have small (b : Fin m) (hb : f b≠k) (lt : e.edit K b<2*K) : e.edit K b<k+k := by
    rw [Extremes.edit,if_neg hb] at lt ⊢
    obtain ⟨S,_,ok⟩ := h.labels
    rcases ok b with ⟨_,_,u⟩|⟨l,_,a,_⟩
    · omega
    · exact False.elim (by have := sep l; omega)
  by_cases hi : f i=k
  · have hj : f j=k := by
      by_contra ne
      have := small j ne (by omega)
      have := large i hi
      omega
    obtain ⟨l,u,lo,top,hl,hu,span⟩ := e.resolve hi
    have wh := h.width u l (by omega) (hu.trans hl.symm)
    rw [hu] at wh
    have a := span i hi
    have b := span j hj
    rw [split_level p _ (large i hi)]
    simp only [Extremes.edit,hi,hj,if_true,Extremes.child,mid.not_ge,if_false,lo,top,at_addr inj] at eq
    split_ifs at eq <;> first | omega | linarith
  · have hj : f j≠k := by
      intro hj
      have := small i hi bound
      have := large j hj
      omega
    simp only [Extremes.edit,hi,hj,if_false] at eq bound ⊢
    exact h.width i j bound eq

end XYSort.RAM.Paths
end

-- Solutions.DigitSpec
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m : ℕ}
def record (b : ℕ) (i : Fin m) := b+(2+digitRounds)*i.val

structure BinStart (P : Program) (s : Data) (U V : Fin m → Cell n) (a b : ℕ) : Prop where
  base : Base n s
  pos : 0 < m
  size : s.reg 17=m
  start : s.reg 20=a
  depth : s.reg 21=2^digitDepth n
  sep : 2*(2^digitDepth n) ≤ b
  room : b+(2+digitRounds)*m ≤ a
  fits : a+2*m < radix P n
  capacity : 4*(2^digitDepth n)+1 < radix P n
  pointers : ∀ i : Fin m, s.mem (a+m+i.val)=record b i
  left : ∀ i, s.mem (record b i)=(indexCell n (U i)).val
  right : ∀ i, s.mem (record b i+1)=(indexCell n (V i)).val

def BinOut (s z : Data) (a b k : ℕ) (δ : Fin m → ℝ) (w : ℝ) :=
  (∀ j, j<100 → (j<2 ∨ j=9 ∨ 23≤j) → z.reg j=s.reg j) ∧
  (∀ j, (j<a ∨ a+m ≤ j) → (j<b ∨ b+(2+digitRounds)*m≤j) → z.mem j=s.mem j) ∧
  ∃ rep : ℕ → Fin m → Fin m,
    (∀ t < digitRounds, ∀ i, z.mem (record b i+(2+t))=record b (rep t i)) ∧
    (∀ t < digitRounds, (univ.image (rep t)).card ≤ min m (2^k)) ∧
    ∀ i, 0 ≤ residual δ rep digitRounds i ∧ residual δ rep digitRounds i ≤ w/(2^k)^digitRounds

def BinSpec (cmd : Cmd) (cost : ℕ) :=
  ClockSafe cmd ∧ ClockDeterministic cmd ∧
  ∀ {n m : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    {s : Data} {U V : Fin m → Cell n} {a b : ℕ} {ε w : ℝ},
    3 ≤ n → queryArity*n^2 < radix P n → Perturbation X Y queryArity ε →
    BinStart P s U V a b →
    let δ := gapsAt U V (perturbX X ε) (perturbY Y ε)
    0 ≤ w → (∀ i j, δ i-δ j ≤ w) →
    ∃ t ≤ cost*(2^digitDepth n)*m, ∃ z, Exec P X Y tape cmd s t z ∧
      BinOut s z a b (digitDepth n) δ w

end XYSort.RAM.Paths
end

-- Solutions.BinDepth
section
namespace XYSort.RAM.Bins
open MS
set_option exponentiation.threshold 1100
variable {n M m : ℕ} {P : Program} {s z : Data}
theorem depth_safe : ClockSafe depth := rfl

theorem depth_det : ClockDeterministic depth := rfl

end XYSort.RAM.Bins
end

-- Solutions.BinPointers
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m a l : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {s z : Data} {U V : Fin M → Cell n}
theorem prelude_safe : ClockSafe binSetupSequence := rfl

theorem prelude_det : ClockDeterministic binSetupSequence := rfl

end XYSort.RAM.Bins
end

-- Solutions.BinDigits
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt Finset
set_option exponentiation.threshold 1100
variable {pick : Paths.DigitChoice} {M n m d : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {s z : Data} {U V : Fin M → Cell n} {ε : ℝ} {body : Cmd}
theorem digits_safe (h : ClockSafe body) : ClockSafe (digits body) :=
  Bool.and_eq_true_iff.mpr ⟨depth_safe,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨prelude_safe,h⟩,rfl⟩⟩

theorem digits_det (h : ClockDeterministic body) : ClockDeterministic (digits body) :=
  Bool.and_eq_true_iff.mpr ⟨depth_det,Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨prelude_det,h⟩,rfl⟩⟩⟩

end XYSort.RAM.Bins
end

-- Solutions.BinPipeline
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt Finset
set_option exponentiation.threshold 1100
variable {pick : Paths.DigitChoice} {M n d : ℕ} {G J : Finset (Fin M)}
    {U V : Fin M → Cell n} {ε : ℝ} {body : Cmd} {tag : Fin M → Fin (matchingCount n)}
theorem pipeline_safe (h : ClockSafe body) : ClockSafe (pipeline body) :=
  Bool.and_eq_true_iff.mpr ⟨compact_safe,Bool.and_eq_true_iff.mpr ⟨safe,digits_safe h⟩⟩

theorem pipeline_det (h : ClockDeterministic body) : ClockDeterministic (pipeline body) :=
  Bool.and_eq_true_iff.mpr ⟨compact_det,Bool.and_eq_true_iff.mpr ⟨det,digits_det h⟩⟩

end XYSort.RAM.Bins
end

-- Solutions.BinTransfer
section
namespace XYSort.Cross
open Finset Signed
variable {n M K : ℕ} {P Q : Fin M → IndexPair n}
    {D : HeavyData n M K} {X : RoundTape n}
    {good G G' J : Finset (Fin M)} {Φ : Input n → MixedCoord n M K → ℤ}
theorem System.transfer (s : System P Q D X good G Φ) (sub : G ⊆ G')
    (size : G'.card ≤ 12*n) (hn : 16≤n) (hs : sourceLimit n ≤ 2*n) :
    System P Q D X good G' Φ := by
  have gap (x) (j) (h : j ∉ G') := s.gapSupport x j (fun he => h (sub he))
  refine ⟨s.loss,size,s.formulaMass,s.inputCount,?_,s.inputSupport,gap,?_,?_,?_⟩
  · have h₁ := Nat.pow_le_pow_right (show 0<n by omega) (by decide : 2≤50)
    have h₂ : 16*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
    rw [Fintype.card_coe]
    have := s.inputCount
    omega
  · intro i hi
    rw [compact_mass P Q Φ _ G' i s.inputSupport gap,←compact_mass P Q Φ _ G i s.inputSupport s.gapSupport]
    exact s.mass i hi
  · intro i hi j hj
    by_cases h : j.val ∈ G
    · exact s.causal i hi ⟨j.val,h⟩ hj
    · simp [compactGaps,row,fun x => s.gapSupport x j.val h] at hj
  · intro i hi a
    rw [compact_identity P Q Φ _ G' i s.inputSupport gap,
      ←compact_identity P Q Φ _ G i s.inputSupport s.gapSupport]
    exact s.identity i hi a

theorem System.addPivots (s : System P Q D X good G Φ) (old : G.card ≤ 10*n)
    (pivots : J.card ≤ 2*n) (hn : 16≤n) (hs : sourceLimit n ≤ 2*n) :
    System P Q D X good (G ∪ J) Φ :=
  s.transfer subset_union_left ((card_union_le _ _).trans (by omega)) hn hs

end XYSort.Cross
end

-- Solutions.ColMachine
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n R : ℕ} {F J good : Finset (Fin M)} {δ : Fin M → ℝ} {s z : Data}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
local notation "B" => (Bins.plan L α w rep r)
local notation "E" => (event L rep J (Plan.cuts B (Hpar n)))
theorem safe : ClockSafe command := by rfl

theorem det : ClockDeterministic command := by rfl

end XYSort.RAM.Cut.Columns
end

-- Solutions.BlockDraw
section
namespace XYSort.RAM.BlockDraw
open MS Finset
set_option exponentiation.threshold 1100
variable {n M : ℕ} {F : Family M} {s z : Data}
theorem safe : ClockSafe sample := rfl

theorem det : ClockDeterministic sample := rfl

end XYSort.RAM.BlockDraw
end

-- Solutions.GramChron
section
namespace XYSort.RAM.Gram
open Blocks Finset Matrix InnerProductSpace
variable {M k q : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem gs_restrict (f : Fin k → E) {i : ℕ} (hi : i≤k) (a : Fin i) :
    gramSchmidt ℝ (f ∘ Fin.castLE hi) a = gramSchmidt ℝ f (Fin.castLE hi a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [gramSchmidt_def,gramSchmidt_def]
    apply congrArg (f (Fin.castLE hi a) - ·)
    refine sum_bij (fun b _ => Fin.castLE hi b) (fun b hb => mem_Iio.mpr (show b < a from mem_Iio.mp hb))
      (fun b _ c _ he => Fin.ext (congrArg (@Fin.val k) he)) ?_ ?_
    · intro b hb
      have lt : b.val < a.val := (show b < Fin.castLE hi a from mem_Iio.mp hb)
      exact ⟨⟨b.val,lt.trans a.isLt⟩,mem_Iio.mpr lt,rfl⟩
    · intro b hb
      rw [ih b (mem_Iio.mp hb)]
      rfl

theorem delta_eq (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) (i : ℕ) (hi : i≤k) :
    (delta g e i hi : ℝ) =
      (∏ j : Fin i, ‖gramSchmidt ℝ (euclid g e) (Fin.castLE hi j)‖)^2 := by
  let Z := Matrix.of fun a b : Fin i =>
    ∑ j, g (e (Fin.castLE hi a)) j * g (e (Fin.castLE hi b)) j
  have mat : (Int.castRingHom ℝ).mapMatrix Z = gram ℝ (euclid g e ∘ Fin.castLE hi) := by
    ext a b
    rw [gram_apply,Function.comp_apply,Function.comp_apply,euclid,euclid,PivotBasis.euclid_inner]
    simp [Z,ratRows]
  have eq : (delta g e i hi : ℝ) = (gram ℝ (euclid g e ∘ Fin.castLE hi)).det :=
    ((Int.castRingHom ℝ).map_det Z).trans (congrArg Matrix.det mat)
  rw [eq,gram_det_product]
  simp only [gs_restrict]

theorem delta_zero (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) :
    delta g e 0 (Nat.zero_le _) = 1 := by simp [delta]

theorem delta_step (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) (j : Fin k) :
    (delta g e (j.val+1) j.isLt : ℝ) =
      (delta g e j.val j.isLt.le : ℝ) * ‖gramSchmidt ℝ (euclid g e) j‖^2 := by
  rw [delta_eq,delta_eq,Fin.prod_univ_castSucc,mul_pow]
  rfl

theorem delta_pos {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    (ind : LinearIndependent ℝ (euclid g e)) (i : ℕ) (hi : i≤k) :
    0 < delta g e i hi := by
  have pos : 0 < (∏ j : Fin i, ‖gramSchmidt ℝ (euclid g e) (Fin.castLE hi j)‖) :=
    prod_pos (fun j _ => norm_pos_iff.mpr (gramSchmidt_ne_zero _ ind))
  have : 0 < (delta g e i hi : ℝ) := by rw [delta_eq]; positivity
  exact_mod_cast this

end XYSort.RAM.Gram
end

-- Solutions.GramBits
section
namespace XYSort.RAM.Gram
open Blocks Finset Matrix InnerProductSpace
variable {M k q n : ℕ} {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
theorem bits_range (ind : LinearIndependent ℝ (euclid g e)) (i : ℕ) (hi : i≤k) :
    (2:ℝ)^bits g e i hi ≤ (delta g e i hi : ℝ) ∧
      (delta g e i hi : ℝ) < 2^(bits g e i hi+1) := by
  have pos := delta_pos ind i hi
  have h := Nat.pow_log_le_self 2 (show (delta g e i hi).toNat ≠ 0 by omega)
  have a := Nat.lt_pow_succ_log_self (by decide : 1<2) (delta g e i hi).toNat
  have eq : ((delta g e i hi).toNat : ℝ) = (delta g e i hi : ℝ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg pos.le]
  rw [←eq]
  unfold bits
  exact_mod_cast And.intro h a

theorem pow_ell (n : ℕ) : (n:ℝ) ≤ 2^ell n := by
  exact_mod_cast ((show n≤2*n by omega).trans (Nat.le_pow_clog (by decide : 1<2) _))

theorem bits_step (ind : LinearIndependent ℝ (euclid g e))
    (bound : ∀ i, ‖euclid g e i‖ ≤ (n:ℝ)^5) (i : Fin k) :
    bits g e (i.val+1) i.isLt ≤ bits g e i.val i.isLt.le+10*ell n := by
  have gs : ‖gramSchmidt ℝ (euclid g e) i‖ ≤ (n:ℝ)^5 := by
    have h := gs_distance _ ind i 0 (Submodule.zero_mem _)
    rw [sub_zero] at h
    exact h.trans (bound i)
  have size : ‖gramSchmidt ℝ (euclid g e) i‖^2 ≤ 2^(10*ell n) := calc
    _ ≤ ((2:ℝ)^ell n)^(5*2) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (gs.trans
        (pow_le_pow_left₀ (by positivity) (pow_ell _) _)) _
    _ = _ := by rw [←pow_mul,mul_comm (ell n)]
  have lt : (2:ℝ)^bits g e (i.val+1) i.isLt <
      2^(bits g e i.val i.isLt.le + 1 + 10*ell n) := calc
    _ ≤ (delta g e (i.val+1) i.isLt : ℝ) := (bits_range ind _ _).1
    _ = _ := delta_step g e i
    _ ≤ _ := mul_le_mul_of_nonneg_left size (by exact_mod_cast (delta_pos ind i.val i.isLt.le).le)
    _ < 2^(bits g e i.val i.isLt.le + 1 + 10*ell n) := by
      rw [pow_add]
      exact mul_lt_mul_of_pos_right (bits_range ind _ _).2 (by positivity)
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp lt
  omega

theorem bits_bound (ind : LinearIndependent ℝ (euclid g e))
    (bound : ∀ i, ‖euclid g e i‖ ≤ (n:ℝ)^5) (i : ℕ) (hi : i≤k) :
    bits g e i hi ≤ i*(10*ell n) := by
  induction i with
  | zero => simp [bits,delta_zero]
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (bits_step ind bound ⟨i,hi⟩).trans (Nat.add_le_add_right (ih (by omega)) _)

end XYSort.RAM.Gram
end

-- Solutions.GramBudget
section
namespace XYSort.RAM.Gram
open Blocks Finset InnerProductSpace
variable {M k q n : ℕ} {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    {good J : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
theorem data (basis : PivotBasis (ratRows g) good J α) (hn : 0<n)
    (hg : ∀ t ∈ good, Forest.mass (g t) ≤ n^4) :
    LinearIndependent ℝ (euclid g (J.orderEmbOfFin rfl)) ∧
    (∀ i, ‖euclid g (J.orderEmbOfFin rfl) i‖ ≤ (n:ℝ)^5) ∧
    (∀ i ∈ good, ‖PivotBasis.euclid q (ratRows g i)‖ ≤ (n:ℝ)^5) := by
  obtain ⟨row,ind,_⟩ := basis.euclid_data hn (fun t ht => ⟨g t,fun _ => rfl,hg t ht⟩)
  exact ⟨ind.comp (J.orderIsoOfFin rfl) (J.orderIsoOfFin rfl).injective,
    fun i => row _ (basis.subset (J.orderEmbOfFin_mem rfl i)),row⟩

end XYSort.RAM.Gram
end

-- Solutions.PColCount
section
namespace XYSort.RAM.PCols
open Blocks Finset BlockDraw
open scoped Classical
variable {M k n q : ℕ} {G : Type} [Fintype G] {A : Plan M G}
  {g : Fin M → Fin q → ℤ} {good : Finset (Fin M)} {time : G → Fin M} {c : Fin M → G → ℤ}
theorem weight_pos (v : Valid A n (Hpar n) (digitDepth n) digitRounds good time g c)
    (hn : 0<n) (mass : ∀ t ∈ good, Forest.mass (g t) ≤ n^4)
    (hw : A.w=Gram.weights n g A.P) (j : A.P) : 0 < A.W (A.bin j) := by
  obtain ⟨ind,b,_⟩ := Gram.data v.basis hn mass
  have a := Gram.bits_step ind b ((A.P.orderIsoOfFin rfl).symm j)
  have p : 0 < A.w j := by
    rw [hw];unfold Gram.weights Gram.weight;omega
  have eq : extendWeight A.w j.val=A.w j := dif_pos j.property
  exact (eq.symm ▸ p : 0 < extendWeight A.w j.val).trans_le
    (single_le_sum (f:=extendWeight A.w) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨j.property,rfl⟩))

theorem same_end {a b : ℕ} {C : Finset ℕ} (ha : a<A.N) (hb : b<A.N) :
    blockNo C a=blockNo C b ↔ blockOf A.N C a=blockOf A.N C b := by
  rcases le_total a b with h|h
  · exact blockNo_iff_blockOf h hb
  · exact (eq_comm.trans (blockNo_iff_blockOf h ha)).trans eq_comm

local notation "H" => (Hpar n)
local notation "C" => (A.cuts H)
local notation "V" => Valid A n H (digitDepth n) digitRounds good time g c
theorem live_bins (v : V) (wt : ∀ j : A.P, 0<A.W (A.bin j))
    (S : Finset (Fin k)) (id : Fin k → ℕ) (inj : Function.Injective id)
    (live : ∀ i ∈ S, ∃ j : A.P, A.block H j=id i) :
    ∑ i ∈ S, (A.bins H (id i)).card ≤ 9*(q*(5*ell n+3))*H := by
  let e := fun i => if h : i ∈ S then blockOf A.N C (A.bin (live i h).choose) else 0
  let a := fun i => blockStart A.N C (e i)
  have hx (i) (hi : i ∈ S) :
      e i ∈ blockEnds A.N C ∧ (∃ b ∈ Ico (a i) (e i), 0<A.W b) ∧
      ∀ b, b<A.N → (blockNo C b=id i ↔ blockOf A.N C b=e i) := by
    let j := (live i hi).choose
    have jb := v.rowBin _ (v.basis.subset j.property)
    have eq : e i=blockOf A.N C (A.bin j) := dif_pos hi
    have mem := blockOf_mem C jb
    refine ⟨eq.symm ▸ mem.1,⟨A.bin j,?_,wt j⟩,?_⟩
    · unfold a;rw [eq]; exact mem.2
    intro b hb
    rw [eq,←same_end hb jb]
    exact iff_of_eq (congrArg (fun z => blockNo C b=z) (live i hi).choose_spec.symm)
  have dis : (S : Set (Fin k)).PairwiseDisjoint fun i => Ico (a i) (e i) := by
    intro i hi l hl ne
    apply block_disjoint _ _ (hx i hi).1 (hx l hl).1
    intro eq
    let j := (live i hi).choose
    have jb := v.rowBin _ (v.basis.subset j.property)
    exact ne (inj ((live i hi).choose_spec.symm.trans (((hx l hl).2.2 _ jb).mpr
      (((hx i hi).2.2 _ jb).mp (live i hi).choose_spec |>.trans eq))))
  calc
    _ ≤ ∑ i ∈ S, (e i-a i) := by
      apply sum_le_sum
      intro i hi
      rw [←Nat.card_Ico,←card_image_of_injective _ Fin.val_injective]
      apply card_le_card
      intro b hb
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
      have eq := ((hx i hi).2.2 _ u.isLt).mp (mem_filter.mp hu).2
      have mem := (blockOf_mem C u.isLt).2
      rwa [eq] at mem
    _ ≤ (9*∑ b ∈ range A.N, A.W b)*H := pivot_total_length S a e v.residue
      (fun i hi => (mem_blockEnds.mp (hx i hi).1).1) dis (fun i hi => (hx i hi).2.1)
      (fun i hi => (block_membership (hx i hi).1).2.2.2.2)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 v.weights)

theorem live_count (v : V) (wt : ∀ j : A.P, 0<A.W (A.bin j))
    (S : Finset (Fin k)) (id : Fin k → ℕ) (inj : Function.Injective id)
    (live : ∀ i ∈ S, ∃ j : A.P, A.block H j=id i) :
    ∑ i ∈ S, blockSampleCount n (A.cols H digitRounds (id i)).card H ≤ liveLimit n q := by
  have dis : (S : Set (Fin k)).PairwiseDisjoint fun i => A.pivots H (id i) := by
    intro i _ l _ ne
    exact disjoint_left.mpr fun j hj h =>
      ne (inj (((mem_filter.mp hj).2).symm.trans (mem_filter.mp h).2))
  have piv : ∑ i ∈ S, (A.pivots H (id i)).card ≤ q := by
    rw [←card_biUnion dis]
    apply le_trans _ v.basis.size
    simpa using card_le_univ (S.biUnion fun i => A.pivots H (id i))
  unfold blockSampleCount liveLimit
  rw [←sum_mul,←sum_mul]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  calc
    _ ≤ ∑ i ∈ S, ((A.pivots H (id i)).card + (A.bins H (id i)).card * (digitRounds*2^digitDepth n)) := by
      refine sum_le_sum fun i _ => (A.cols_card H _ _ v.repCount).trans (Nat.add_le_add_left ?_ _)
      rw [←smul_eq_mul,←sum_const]
      exact sum_le_sum fun a _ => Nat.mul_le_mul_left _ (min_le_right _ _)
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_mul]
      exact Nat.add_le_add piv (Nat.mul_le_mul_right _ (live_bins v wt S id inj live))

end XYSort.RAM.PCols
end

-- Solutions.SignedPack
section
namespace XYSort.RAM.FP
open MS DV
variable {n a p m i : ℕ} {s z : Data}
theorem pack_safe : ClockSafe pack := by rfl

theorem pack_det : ClockDeterministic pack := by rfl

end XYSort.RAM.FP
end

-- Solutions.SignedMatrix
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM.Multi Finset
variable {S : Scheme} {d p m a b o u K n : ℕ} {s z : Data} {A B : MatZ S d}
theorem product_safe {cmd : Cmd} (safe : ClockSafe cmd) : ClockSafe (product cmd) :=
  Bool.and_eq_true_iff.mpr ⟨safe,pack_safe⟩

theorem product_det {cmd : Cmd} (det : ClockDeterministic cmd) : ClockDeterministic (product cmd) :=
  Bool.and_eq_true_iff.mpr ⟨det,pack_det⟩

end XYSort.RAM.FP
end

-- Solutions.PivotGramRaw
section
namespace XYSort.RAM.PJ.GP
open Matrix Finset MS Pivot.Project
variable {n q p a b k N : ℕ} [NeZero p] {s v : Data}
omit [NeZero p] in
theorem span_row (q : ℕ) (i : Fin k) : i.val*q+q≤k*q := by
  rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ i.isLt

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramRAM
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix Cross Signed Gap.OpMap
variable {n q M k w b a d : ℕ}
theorem build_safe : ClockSafe build := rfl

theorem build_det : ClockDeterministic build := rfl

theorem cell_end (i : Fin k) (j : Fin q) (a w : ℕ) :
    a+i.val*(q*w)+j.val*w+w≤a+k*q*w := by
  have le : i.val*q+j.val+1≤k*q :=
    (show i.val*q+j.val+1≤ i.val*q+q by omega).trans (span_row q i)
  calc
    _ = a+(i.val*q+j.val+1)*w := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

end XYSort.RAM.PJ.GP
end

-- Solutions.GramExact
section
namespace XYSort.GramBatch
open Matrix Schur RAM.FP
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {a l d h k b : ℕ}
theorem bits_pos (k h : ℕ) : 0 < bits k h := by unfold bits requiredBits;omega

end
end XYSort.GramBatch
end

-- Solutions.GramCertified
section
namespace XYSort.GramBatch
open Matrix Schur RAM.FP
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n d q k M : ℕ}
theorem gram_small {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    (hn : 2≤n) (hq : q ≤ 2*n) (hg : ∀ i j, (g (e i) j).natAbs ≤ n^4)
    (i j : Fin k) : (gramZ g e i j).natAbs ≤ n^50 := by
  simp only [gramZ,Matrix.of_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin q, n^4*n^4 := Finset.sum_le_sum fun u _ => by
      rw [Int.natAbs_mul];exact Nat.mul_le_mul (hg i u) (hg j u)
    _ = q*(n^4*n^4) := by simp
    _ ≤ n^2*(n^4*n^4) := Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ n^50 := by rw [← pow_add,← pow_add];exact Nat.pow_le_pow_right (by omega) (by decide)

end
end XYSort.GramBatch
end

-- Solutions.PColExact
section
namespace XYSort.RAM.PCols
open Finset Blocks Matrix PJ.GP GramBatch
variable {n M q m : ℕ} {good J : Finset (Fin M)}
    {g : Fin M → Fin q → ℤ} {α : Fin M → Fin M → ℚ}
theorem den_bounds (basis : PivotBasis (ratRows g) good J α)
    (hn : 0<n) (mass : ∀ t ∈ good, Forest.mass (g t) ≤ n^4) :
    0<den g J ∧ (den g J:ℝ)<2^(q*(10*ell n)+1) := by
  obtain ⟨ind,b,_⟩ := Gram.data basis hn mass
  refine ⟨Gram.delta_pos ind _ le_rfl,(Gram.bits_range ind _ le_rfl).2.trans_le ?_⟩
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.add_le_add_right ((Gram.bits_bound ind b _ le_rfl).trans
    (Nat.mul_le_mul_right _ basis.size)) _

theorem den_size (basis : PivotBasis (ratRows g) good J α)
    (hn : 0<n) (mass : ∀ t ∈ good, Forest.mass (g t) ≤ n^4) :
    (den g J).natAbs<2^ratioHeight n q := by
  obtain ⟨pos,h⟩ := den_bounds basis hn mass
  have hp : 1≤ell n := Nat.clog_pos (by decide) (by omega)
  have lt : |(den g J:ℝ)|<2^ratioHeight n q := by
    rw [abs_of_pos (by exact_mod_cast pos)]
    apply h.trans_le
    apply pow_le_pow_right₀ (by norm_num)
    unfold ratioHeight
    nlinarith
  rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at lt
  exact_mod_cast lt

end XYSort.RAM.PCols
end

-- Solutions.SchurDispatch
section
namespace XYSort.RAM.FP
open MS
variable {n t u v : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {s z w : Data} {c d : Cmd}
namespace Branches
theorem safe (B : Branches) (hf : ClockSafe B.leaf) (hp : ClockSafe B.push)
    (hr : ClockSafe B.right) (hj : ClockSafe B.join) : ClockSafe B.loop := by
  simp only [ClockSafe,loop,Cmd.clockSafe,Bool.and_eq_true] at *
  exact ⟨⟨hf,hp⟩,hr,hj⟩

theorem det (B : Branches) (hf : ClockDeterministic B.leaf) (hp : ClockDeterministic B.push)
    (hr : ClockDeterministic B.right) (hj : ClockDeterministic B.join) :
    ClockDeterministic B.loop := by
  simp only [ClockDeterministic,loop,Cmd.clockDeterministic,Bool.and_eq_true] at *
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,hf,hp⟩,⟨rfl,rfl⟩,hr,hj⟩

end Branches
end XYSort.RAM.FP
end

-- Solutions.SchurStack
section
namespace XYSort.RAM.FP.Stack
open MS
theorem pop_safe : ClockSafe pop := by rfl

theorem pop_det : ClockDeterministic pop := by rfl

variable {a n l d : ℕ} {B : Link}
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem descend_safe (right : Bool) : ClockSafe (descend right) := by cases right <;> rfl

theorem descend_det (right : Bool) : ClockDeterministic (descend right) := by cases right <;> rfl

end XYSort.RAM.FP.Stack
end

-- Solutions.SignedRectCopy
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM
variable {S : Scheme} {n x y p d a b r c : ℕ}
  {A : Matrix (Fin x) (Fin y) ℤ} {B : MatZ S d}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
end XYSort.RAM.FP
namespace XYSort.RAM.FP
open XYSort.Fast FM.Multi
theorem rectCost_le (S : Scheme) (K d m : ℕ) :
    rectCost S d (K^m) ≤ charge S K d m := by
  unfold rectCost charge
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (by omega) _)
  apply Nat.mul_le_mul_right
  exact (show 100*(d+1)+100≤2000*(d+m+1) by omega).trans
    (Nat.mul_le_mul_right _ (by omega))

end XYSort.RAM.FP
end

-- Solutions.FastMatStart
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem matStart_safe (S : Scheme) (K : ℕ) : ClockSafe (matStart S K) := rfl

theorem matStart_det (S : Scheme) (K : ℕ) : ClockDeterministic (matStart S K) := rfl

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatTables
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem loadTables_safe (S : Scheme) (K : ℕ) : ClockSafe (loadTables S K) := by
  have ok {R : ℕ} (M : Mat R ℤ) : (install M).clockSafe=true := install_safe _
  unfold ClockSafe loadTables put
  simp only [Cmd.clockSafe,ok]
  rfl

theorem loadTables_det (S : Scheme) (K : ℕ) : ClockDeterministic (loadTables S K) := by
  have ok {R : ℕ} (M : Mat R ℤ) : (install M).clockDeterministic=true := install_det _
  unfold ClockDeterministic loadTables put
  simp only [Cmd.clockDeterministic,ok]
  rfl

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatProduct
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
theorem product_safe (S : Scheme) (K : ℕ) : ClockSafe (product S K) :=
  Bool.and_eq_true_iff.mpr ⟨matStart_safe _ _,Bool.and_eq_true_iff.mpr ⟨loadTables_safe _ _,matrix_safe⟩⟩

theorem product_det (S : Scheme) (K : ℕ) : ClockDeterministic (product S K) :=
  Bool.and_eq_true_iff.mpr ⟨matStart_det _ _,Bool.and_eq_true_iff.mpr ⟨loadTables_det _ _,matrix_det⟩⟩

end XYSort.RAM.FM.Multi
end

-- Solutions.FastSlack
section
namespace XYSort.Fast
theorem depth_bounds {K l : ℕ} (hk : 2≤K) (hl : 0<l) :
    0<depth K l ∧ l≤K^depth K l ∧ K^depth K l≤K*l := by
  unfold depth
  refine ⟨by omega,(Nat.le_pow_clog hk _).trans (Nat.pow_le_pow_right (by omega)
    (le_max_right _ _)),?_⟩
  by_cases h : 1<l
  · have pos := Nat.clog_pos hk h
    rw [max_eq_right pos,← Nat.succ_pred_eq_of_pos pos,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self hk h).le
  · have e : Nat.clog K l≤0 := Nat.clog_le_of_le_pow (by simp; omega)
    rw [max_eq_left (by omega),pow_one]
    exact Nat.le_mul_of_pos_right _ hl

theorem power_ratio {A B p q : ℕ} (hq : 0<q) (h : A^q≤B^p) :
    (A:ℝ) ≤ (B:ℝ)^((p:ℝ)/q) := by
  have le : (A:ℝ)^q ≤ (B:ℝ)^p := by exact_mod_cast h
  rw [← Real.rpow_natCast (B:ℝ)] at le
  apply le_of_pow_le_pow_left₀ hq.ne' (by positivity : 0 ≤ (B:ℝ)^((p:ℝ)/q))
  conv_rhs => rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),div_mul_cancel₀ _ (by positivity)]
  exact le

theorem padded_rate {K l A p q : ℕ} (hk : 2≤K) (hl : 0<l)
    (hq : 0<q) (h : A^q≤K^p) :
    ((A^depth K l : ℕ):ℝ) ≤ (K:ℝ)^((p:ℝ)/q) * (l:ℝ)^((p:ℝ)/q) := by
  have h' : (A^depth K l)^q≤(K*l)^p := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    apply (Nat.pow_le_pow_left h _).trans
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (depth_bounds hk hl).2.2 p
  simpa only [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] using
    power_ratio hq h'

theorem precision_rate {K l q : ℕ} (hk : 4^q≤K) (hq : 0<q) (hl : 0<l) :
    (((depth K l+1)*(2*K)^depth K l : ℕ):ℝ) ≤
      (K:ℝ)^(((q+1:ℕ):ℝ)/q)*(l:ℝ)^(((q+1:ℕ):ℝ)/q) := by
  have k : 2≤K :=
    (show 2≤4 by decide).trans ((Nat.le_self_pow hq.ne' 4).trans hk)
  have h : (4*K)^q ≤ K^(q+1) := by
    rw [mul_pow,pow_succ']
    exact Nat.mul_le_mul_right _ hk
  refine le_trans ?_ (padded_rate k hl hq h)
  apply Nat.cast_le.mpr
  rw [show 4*K=2*(2*K) by omega,mul_pow 2 (2*K)]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self

theorem room_polynomial {P : Program} {K d p n : ℕ} (hk : 2≤K) (hd : 0<d)
    (bound : K^d ≤ (n+1)^p) (f : p*factor K ≤ P.factor+1) :
    4*((2*K)^d)^3+2<radix P n ∧ scale K ^ d * ((2*K)^d)^2 < radix P n := by
  have lim : (2^factor K)^d < radix P n := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    have h := (Nat.pow_le_pow_left hk d).trans bound
    apply (Nat.pow_le_pow_left h _).trans_lt
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) f).trans_lt (radix_lower P n)
  have le := Nat.le_pow_clog (by decide : 1<2) (max (6*(2*K)^3) (scale K*(2*K)^2))
  obtain ⟨l,r⟩ := max_le_iff.mp le
  constructor
  · apply lt_of_le_of_lt _ ((Nat.pow_le_pow_left l d).trans_lt lim)
    rw [mul_pow 6,← pow_mul (2*K) 3,Nat.mul_comm 3 d,pow_mul (2*K) d]
    have h6 := Nat.le_self_pow hd.ne' 6
    have hv : 0 < ((2*K)^d)^3 := by positivity
    exact le_trans (by omega : 4*((2*K)^d)^3+2≤6*((2*K)^d)^3) (Nat.mul_le_mul_right _ h6)
  · apply lt_of_le_of_lt _ ((Nat.pow_le_pow_left r d).trans_lt lim)
    rw [mul_pow (scale K),← pow_mul (2*K) 2,Nat.mul_comm 2 d,pow_mul]

end XYSort.Fast
end

-- Solutions.FastMatRate
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast
open Filter Topology
theorem scheme_bound (S : Scheme) : (S.R:ℝ)<(S.n:ℝ)^(12/5:ℝ) := by
  have h : (S.R:ℝ)^5 < (S.n:ℝ)^12 := by exact_mod_cast S.rate
  apply lt_of_not_ge
  intro neg
  have le := pow_le_pow_left₀ (by positivity) neg 5
  rw [← Real.rpow_mul_natCast (by positivity)] at le
  norm_num at le
  exact h.not_ge le

private theorem absorb_depth {a b : ℝ} (ha : 0≤a) (hab : a<b) (d : ℕ) :
    ((d:ℝ)+1)*a^d ≤ (b/(b-a))*b^d := by
  let c := b/(b-a)
  have hp := sub_pos.mpr hab
  have hc : 1≤c := (le_div_iff₀ hp).mpr (by linarith)
  have hcb : c*(b-a)=b := div_mul_cancel₀ _ hp.ne'
  refine (mul_le_mul_of_nonneg_right (add_le_add_right hc (d:ℝ)) (pow_nonneg ha d)).trans ?_
  change ((d:ℝ)+c)*a^d ≤ c*b^d
  induction d with
  | zero => simp
  | succ d ih =>
    have le : ((d:ℝ)+1+c)*a ≤ ((d:ℝ)+c)*b := by
      have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hp.le
      linarith
    rw [Nat.cast_succ,pow_succ a,pow_succ b]
    calc
      _ = (((d:ℝ)+1+c)*a)*a^d := by ring
      _ ≤ (((d:ℝ)+c)*b)*a^d := mul_le_mul_of_nonneg_right le (by positivity)
      _ = (((d:ℝ)+c)*a^d)*b := by ring
      _ ≤ (c*b^d)*b := mul_le_mul_of_nonneg_right ih (ha.trans hab.le)
      _ = _ := by ring

theorem dimension_rate (S : Scheme) {p : ℝ} (hp : 0≤p) (rate : (S.R:ℝ)<(S.n:ℝ)^p)
    {m : ℕ} (hm : 0<m) :
    (((depth S.n m+1)*S.R^depth S.n m:ℕ):ℝ) ≤ dimCost S p*(m:ℝ)^p := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  apply (absorb_depth (Nat.cast_nonneg _) rate _).trans
  unfold dimCost
  rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul_natCast (by positivity), mul_comm p, Real.rpow_natCast_mul (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) (sub_nonneg.mpr rate.le))
  apply Real.rpow_le_rpow (by positivity) _ hp
  exact_mod_cast (depth_bounds S.hn hm).2.2

theorem charge_rate_of (S : Scheme) {K q m l : ℕ} {p : ℝ} (hp : 0≤p)
    (rate : (S.R:ℝ)<(S.n:ℝ)^p) (hk : 4^q≤K) (hq : 0<q) (hm : 0<m) (hl : 0<l) :
    (charge S K (depth S.n m) (depth K l):ℝ) ≤
      rateCost S K p q*(l:ℝ)^(((q+1:ℕ):ℝ)/q)*(m:ℝ)^p := by
  let d := depth S.n m
  let e := depth K l
  let c := 100*(S.R*S.R+(2*K)*(2*K))+2000
  have le : charge S K d e ≤ c*(((d+1)*S.R^d)*((e+1)*(2*K)^e)) := by
    have f : d+e+1≤(d+1)*(e+1) := by nlinarith
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c f))).trans_eq ?_
    ring
  have dm := dimension_rate S hp rate hm
  have prec := precision_rate hk hq hl
  apply (Nat.cast_le.mpr le).trans
  rw [Nat.cast_mul,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul dm prec (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans dm)) (Nat.cast_nonneg c)).trans_eq
  unfold rateCost c
  ring

end XYSort.RAM.FM.Multi
end

-- Solutions.SignedProductRate
section
namespace XYSort.RAM.FP
open XYSort.Fast FM.Multi
variable {S : Scheme} {K d m q order l : ℕ}
private theorem R_pos (S : Scheme) : 0<S.R := by
  have hn : 0<S.n := by have := S.hn; omega
  exact (Nat.mul_pos hn hn).trans_le S.width

private theorem charge_lower (S : Scheme) (hk : 2≤K) (d m : ℕ) :
    100*(S.R*S.R+(2*K)*(2*K))+2000*(S.R^d*(2*K)^m) ≤ charge S K d m := by
  let c := 100*(S.R*S.R+(2*K)*(2*K))
  let w := S.R^d*(2*K)^m
  have hw : 0<w := Nat.mul_pos (Nat.pow_pos (R_pos S)) (Nat.pow_pos (by omega))
  change c+2000*w ≤ (c+2000)*(d+m+1)*S.R^d*(2*K)^m
  calc
    _ ≤ c*w+2000*w := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hw) _
    _ = (c+2000)*w := (Nat.add_mul _ _ _).symm
    _ ≤ ((c+2000)*(d+m+1))*w := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
    _ = _ := by unfold w; ring

theorem productCost_le (S : Scheme) (hk : 2≤K) (d m : ℕ) :
    productCost S K d m ≤ 2*charge S K d m := by
  have h := charge_lower S hk d m
  have lo := Nat.mul_le_mul_left (S.R^d) (Nat.pow_le_pow_left (show K≤2*K by omega) m)
  have pos := Nat.mul_pos (Nat.pow_pos (n:=d) (R_pos S)) (Nat.pow_pos (n:=m) (by omega : 0<2*K))
  unfold productCost
  omega

end XYSort.RAM.FP
end

-- Solutions.SignedProductRoom
section
namespace XYSort.RAM.FP
open XYSort.Fast FM.Multi
variable {S : Scheme} {K d m q order l n p : ℕ} {P : Program}
private theorem pow_bound {a b t : ℕ} (ha : 2≤a) (size : a^t≤(n+1)^p) :
    b^t ≤ (n+1)^(p*Nat.clog 2 b) := by
  apply (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) b) t).trans
  rw [←pow_mul,Nat.mul_comm,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left ha t).trans size) _

private theorem combined_bound (S : Scheme) (hk : 2≤K)
    (dimension : S.n^d≤(n+1)^p) (precision : K^m≤(n+1)^p) :
    rankBase S^d * bitsBase K^m ≤ (n+1)^(p*productFactor S K) := by
  rw [productFactor,Nat.mul_add,pow_add]
  exact Nat.mul_le_mul (pow_bound S.hn dimension) (pow_bound hk precision)

private theorem rough_bound (S : Scheme) (hk : 2≤K) (hd : 0<d) (hm : 0<m) :
    let B := (2*K)^m
    let L := rankBase S^d * bitsBase K^m
    4*B^3+2≤L ∧ S.D^d*scale K^m*(S.n^d*B^2)≤L ∧
      2*(B*(S.n^d*B^2))+2≤L ∧ workspace S K d m ≤ L := by
  let X := rankBase S^d
  let Y := bitsBase K^m
  let B := (2*K)^m
  have hn : 0<S.n := by have := S.hn; omega
  have hr : 0<S.R := (Nat.mul_pos hn hn).trans_le S.width
  have rx : (S.D*S.n)^d ≤ X := Nat.pow_le_pow_left (le_max_left _ _) _
  have nx : S.n^d ≤ X := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left S.n S.hd) d).trans rx
  have px : 0<X := (Nat.pow_pos hn).trans_le nx
  have bx : S.R*S.R ≤ X := (Nat.le_self_pow hd.ne' _).trans (Nat.pow_le_pow_left (le_max_right _ _) d)
  have ax : S.R^d ≤ X := Nat.pow_le_pow_left
    ((Nat.le_mul_of_pos_left S.R hr).trans (le_max_right _ _)) _
  have pb : 0<B := Nat.pow_pos (by omega)
  have bb : (2*K)*(2*K) ≤ B^3 := by
    have hh := Nat.le_self_pow hm.ne' (2*K)
    rw [← pow_two]
    exact (Nat.pow_le_pow_left hh 2).trans (Nat.pow_le_pow_right pb (by decide))
  have by₁ : 12*B^3 ≤ Y := by
    apply le_trans _ (Nat.pow_le_pow_left (le_max_left _ _) m)
    rw [mul_pow 12,← pow_mul (2*K) 3,Nat.mul_comm 3 m,pow_mul (2*K) m]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow hm.ne' _)
  have by₂ : (scale K*(2*K)^2)^m ≤ Y := Nat.pow_le_pow_left (le_max_right _ _) _
  have max₁ : 12*(X*B^3) ≤ X*Y := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ by₁
  have max₂ : X ≤ X*B^3 := Nat.le_mul_of_pos_right _ (by positivity)
  have max₃ : B^3 ≤ X*B^3 := Nat.le_mul_of_pos_left _ px
  have max₄ : S.n^d*B^3 ≤ X*B^3 := Nat.mul_le_mul_right _ nx
  have max₅ : S.R^d*B ≤ X*B^3 := Nat.mul_le_mul ax (Nat.le_self_pow (by decide) _)
  have max₆ : B ≤ B^3 := Nat.le_self_pow (by decide) _
  change 4*B^3+2≤X*Y ∧ S.D^d*scale K^m*(S.n^d*B^2)≤X*Y ∧
    2*(B*(S.n^d*B^2))+2≤X*Y ∧ workspace S K d m ≤ X*Y
  refine ⟨by omega,?_,?_,?_⟩
  · apply le_trans _ (Nat.mul_le_mul rx by₂)
    rw [mul_pow S.D,mul_pow (scale K),←pow_mul (2*K) 2,Nat.mul_comm 2 m,pow_mul (2*K) m]
    unfold B
    exact le_of_eq (by ring)
  · rw [show B*(S.n^d*B^2)=S.n^d*B^3 by ring]
    omega
  · change 3*(S.R*S.R)+2*((2*K)*(2*K))+2*B+B*(3*S.R^d) ≤ X*Y
    rw [show B*(3*S.R^d) = 3*(S.R^d*B) by ring]
    omega

theorem enough_of_powers (hk : 2≤K) (hd : 0<d) (hm : 0<m)
    (dimension : S.n^d≤(n+1)^p) (precision : K^m≤(n+1)^p)
    (factor : p*productFactor S K ≤ P.factor+1) : Enough S K d m (radix P n) := by
  obtain ⟨a,b,c,_⟩ := rough_bound S hk hd hm
  have lim := (combined_bound S hk dimension precision).trans_lt
    ((Nat.pow_le_pow_right (by omega) factor).trans_lt (radix_lower P n))
  exact ⟨hk,hd,hm,a.trans_lt lim,b.trans_lt lim,c.trans_lt lim⟩

theorem enough_of_bounds (S : Scheme) (hk : 2≤K) (ho : 0<order) (hl : 0<l)
    (dimension : S.n*order≤(n+1)^p) (precision : K*l≤(n+1)^p)
    (factor : p*productFactor S K ≤ P.factor+1) :
    Enough S K (depth S.n order) (depth K l) (radix P n) := by
  obtain ⟨hd,_,bd⟩ := depth_bounds S.hn ho
  obtain ⟨hm,_,bm⟩ := depth_bounds hk hl
  exact enough_of_powers hk hd hm (bd.trans dimension) (bm.trans precision) factor

theorem workspace_of_bounds (S : Scheme) (hk : 2≤K) (ho : 0<order) (hl : 0<l)
    (dimension : S.n*order≤(n+1)^p) (precision : K*l≤(n+1)^p) :
    workspace S K (depth S.n order) (depth K l) ≤ (n+1)^(p*productFactor S K) := by
  obtain ⟨hd,_,bd⟩ := depth_bounds S.hn ho
  obtain ⟨hm,_,bm⟩ := depth_bounds hk hl
  exact (rough_bound S hk hd hm).2.2.2.trans
    (combined_bound S hk (bd.trans dimension) (bm.trans precision))

end XYSort.RAM.FP
end

-- Solutions.SignedGridMul
section
namespace XYSort.RAM.FP.GridMul
open XYSort.Fast MS FM.Multi
theorem mul_safe (S : Scheme) (K : ℕ) : ClockSafe (mul S K) := by
  have k : ClockSafe (kernel S K) :=
    Bool.and_eq_true_iff.mpr ⟨rfl,FP.product_safe (FM.Multi.product_safe _ _)⟩
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨k,rfl⟩⟩⟩

theorem mul_det (S : Scheme) (K : ℕ) : ClockDeterministic (mul S K) := by
  have k : ClockDeterministic (kernel S K) :=
    Bool.and_eq_true_iff.mpr ⟨rfl,FP.product_det (FM.Multi.product_det _ _)⟩
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨k,rfl⟩⟩⟩

end XYSort.RAM.FP.GridMul
end

-- Solutions.SignedGridDepth
section
namespace XYSort.RAM.FP.GridMul
open XYSort.Fast MS
theorem measure_safe (S : Scheme) : ClockSafe (measure S) := rfl

theorem measure_det (S : Scheme) : ClockDeterministic (measure S) := rfl

end XYSort.RAM.FP.GridMul
end

-- Solutions.SchurSetup
section
namespace XYSort.RAM.FP.Stack
open MS XYSort.Fast
variable {C : Arena} {n a l r t R : ℕ} {s z : Data}
theorem prepare_safe (S : Scheme) : ClockSafe (prepare S) := by rfl

theorem prepare_det (S : Scheme) : ClockDeterministic (prepare S) := by rfl

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurScalarMachine
section
namespace XYSort.RAM.FP.Stack
open MS XYSort.Fast
variable {a R r n : ℕ} {C : Arena} {M : SquareZ 1}
theorem scalar_safe (K : ℕ) : ClockSafe (scalar K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,DV.leaf_safe K⟩

theorem scalar_det (K : ℕ) : ClockDeterministic (scalar K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,DV.leaf_det K⟩

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurRAM
section
namespace XYSort.RAM.FP.Stack
open MS
private theorem safe_seq {c d : Cmd} (hc : ClockSafe c) (hd : ClockSafe d) :
    ClockSafe (.seq c d) := Bool.and_eq_true_iff.mpr ⟨hc,hd⟩

private theorem det_seq {c d : Cmd} (hc : ClockDeterministic c) (hd : ClockDeterministic d) :
    ClockDeterministic (.seq c d) := Bool.and_eq_true_iff.mpr ⟨hc,hd⟩

theorem inverse_safe (S : Fast.Scheme) (K : ℕ) : ClockSafe (inverse S K) := by
  have a : ClockSafe (rightCmd S K) :=
    safe_seq (prepare_safe _) (safe_seq (safe_seq (by rfl) (GridMul.mul_safe S K))
      (safe_seq (by rfl) (safe_seq (safe_seq (by rfl) (GridMul.mul_safe S K)) (by rfl))))
  have b : ClockSafe (combineCmd S K) :=
    safe_seq (safe_seq (prepare_safe _) (safe_seq (safe_seq (by rfl) (GridMul.mul_safe S K))
      (safe_seq (safe_seq (by rfl) (GridMul.mul_safe S K))
        (safe_seq (by rfl) (GridMul.mul_safe S K))))) (by rfl)
  exact safe_seq (by rfl) ((body S K).machine.safe (safe_seq (scalar_safe _) pop_safe)
    (by rfl) (safe_seq a (descend_safe _)) (safe_seq b pop_safe))

theorem inverse_det (S : Fast.Scheme) (K : ℕ) : ClockDeterministic (inverse S K) := by
  have a : ClockDeterministic (rightCmd S K) :=
    det_seq (prepare_det _) (det_seq (det_seq (by rfl) (GridMul.mul_det S K))
      (det_seq (by rfl) (det_seq (det_seq (by rfl) (GridMul.mul_det S K)) (by rfl))))
  have b : ClockDeterministic (combineCmd S K) :=
    det_seq (det_seq (prepare_det _) (det_seq (det_seq (by rfl) (GridMul.mul_det S K))
      (det_seq (det_seq (by rfl) (GridMul.mul_det S K))
        (det_seq (by rfl) (GridMul.mul_det S K))))) (by rfl)
  exact det_seq (by rfl) ((body S K).machine.det (det_seq (scalar_det _) pop_det)
    (by rfl) (det_seq a (descend_det _)) (det_seq b pop_det))

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurRAMCost
section
namespace XYSort.RAM.FP.Stack
open XYSort.Fast FM.Multi
variable {C : Arena} {n l r q K L : ℕ} {p A B : ℝ}
theorem node_charge (C : Arena) (hk : 2≤C.K) (hl : 0<l) :
    3*inside C l+60 ≤ 200*FM.Multi.charge C.S C.K (C.d l) C.m := by
  let d := C.d l
  have hd := (depth_bounds C.S.hn hl).2.1
  have size : l*l≤C.S.R^d := by
    apply (Nat.mul_le_mul hd hd).trans
    rw [←mul_pow]
    exact Nat.pow_le_pow_left C.S.width _
  have pos := (Nat.mul_pos hl hl).trans_le size
  have qp : 0<C.q := Nat.pow_pos (by omega)
  have sq := Nat.le_mul_of_pos_right (l*l) qp
  have lo : 2000*(d+1)*(C.S.R^d*C.q)≤FM.Multi.charge C.S C.K d C.m := by
    rw [FM.Multi.charge,←mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
      (Nat.pow_le_pow_left (by omega) _)
  have ld := (Nat.mul_le_mul_right C.q size).trans
    (Nat.le_mul_of_pos_left _ (show 0<2000*(d+1) by omega))
  have ll := (Nat.mul_le_mul_left (2000*(d+1))
    (show 1≤C.S.R^d*C.q from Nat.mul_pos pos qp)).trans lo
  rw [mul_one] at ll
  have lm : 2000*(C.q*(l*l))≤FM.Multi.charge C.S C.K d C.m := by
    rw [mul_comm C.q]
    exact (Nat.mul_le_mul (by omega : 2000≤2000*(d+1)) (Nat.mul_le_mul_right _ size)).trans lo
  have copy := rectCost_le C.S C.K d C.m
  have prod := productCost_le C.S hk d C.m
  unfold inside GridMul.cost Update.cost GridMul.measureCost
  rw [show 16+(15*C.q+16)+3=15*C.q+35 by omega,add_mul (15*C.q) 35,mul_assoc 15 C.q]
  rw [mul_comm (l*l) C.q] at sq
  dsimp only [d] at ll lm copy prod
  omega

theorem split_power (hp : 2≤p) (hl : 1<l) :
    ((l/2:ℕ):ℝ)^p+((l-l/2:ℕ):ℝ)^p ≤ (2/3:ℝ)*(l:ℝ)^p := by
  have bound (k : ℕ) (hk : 0<k) (h : 3*k≤2*l) :
      (k:ℝ)^p ≤ (k:ℝ)*(2/3)*(l:ℝ)^(p-1) := by
    have sub : (k:ℝ)≤l := by exact_mod_cast (show k≤l by omega)
    have top : (3:ℝ)*k≤2*l := by exact_mod_cast h
    have ratio : (k:ℝ)≤(2/3)*l := by linarith
    calc
      _ = (k:ℝ) * (k*(k:ℝ)^(p-2)) := by
        conv_lhs => rw [show p=p-2+1+1 by ring,Real.rpow_add_one (by positivity : (k:ℝ)≠0),
          Real.rpow_add_one (by positivity : (k:ℝ)≠0)]
        ring
      _ ≤ (k:ℝ)*(((2/3)*l)*(l:ℝ)^(p-2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ratio
          (Real.rpow_le_rpow (by positivity) sub (by linarith)) (by positivity) (by positivity))
          (by positivity)
      _ = _ := by
        rw [show p-1=p-2+1 by ring,Real.rpow_add_one (by positivity : (l:ℝ)≠0)]
        ring
  have ha := bound (l/2) (by omega) (by omega)
  have hb := bound (l-l/2) (by omega) (by omega)
  have sum : ((l/2:ℕ):ℝ)+((l-l/2:ℕ):ℝ)=l := by exact_mod_cast (show l/2+(l-l/2)=l by omega)
  apply (add_le_add ha hb).trans_eq
  rw [←add_mul,←add_mul,sum]
  conv_rhs => rw [show p=p-1+1 by ring,Real.rpow_add_one (by positivity : (l:ℝ)≠0)]
  ring

theorem recurrence (hp : 2≤p) (ha : 0≤A)
    (nodes : ∀ l, 1<l → ((3*inside C l+60:ℕ):ℝ) ≤ A*(l:ℝ)^p)
    (hl : 0<l) (size : l≤2^r) :
    (treeTime C r l:ℝ) ≤ ((leafTime C+11:ℕ):ℝ)*l+3*A*(l:ℝ)^p := by
  have leaf {l : ℕ} (hl : 0<l) (h : l≤1) : ((leafTime C+11:ℕ):ℝ) ≤ ((leafTime C+11:ℕ):ℝ)*l+3*A*(l:ℝ)^p := by
    have e : l=1 := by omega
    rw [e,Nat.cast_one,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  induction r generalizing l with
  | zero => rw [treeTime];exact leaf hl size
  | succ r ih =>
    rw [treeTime]
    split
    · exact leaf hl (by assumption)
    · rename_i h
      rw [pow_succ] at size
      push_cast
      have h' : 1<l := by omega
      have a := ih (l:=l/2) (by omega) (by omega)
      have b := ih (l:=l-l/2) (by omega) (by omega)
      have e := mul_le_mul_of_nonneg_left (split_power hp h') ha
      have sum : ((l/2:ℕ):ℝ)+((l-l/2:ℕ):ℝ)=l := by exact_mod_cast (show l/2+(l-l/2)=l by omega)
      have node := nodes l h'
      have ea := a
      have eb := b
      push_cast at node ea eb
      linarith only [node,ea,eb,e,congrArg (fun z => ((leafTime C:ℝ)+11)*z) sum]

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurRate
section
namespace XYSort.RAM.FP.Stack
open Fast FM.Multi
noncomputable section
variable {C : Arena} {l r q K L : ℕ} {p : ℝ}
theorem scalar_rate (C : Arena) (hk : 8^q≤C.K) (hq : 0<q) (hl : 0<L)
    (hm : C.m=depth C.K L) :
    ((leafTime C+20:ℕ):ℝ) ≤
      (scalarFactor C.K:ℝ)*(C.K:ℝ)^exponent q*(L:ℝ)^exponent q := by
  have k : 2≤C.K := (show 2≤8 by decide).trans ((Nat.le_self_pow hq.ne' 8).trans hk)
  have h : (8*C.K)^q ≤ C.K^(q+1) := by
    rw [mul_pow,pow_succ']
    exact Nat.mul_le_mul_right _ hk
  have scalar : leafTime C+20≤scalarFactor C.K*(8*C.K)^C.m := by
    have bd : (C.m+1)^2*(2*C.K)^C.m≤(8*C.K)^C.m := by
      rw [show 8*C.K=4*(2*C.K) by omega,mul_pow 4 (2*C.K)]
      have ht : C.m+1 ≤ 2^C.m := Nat.lt_two_pow_self
      have e : (2^C.m)^2=4^C.m := by rw [←pow_mul,Nat.mul_comm C.m,pow_mul];rfl
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left ht 2).trans_eq e)
    let c := (100*C.K*C.K+1300)*(20+3*C.K)
    have hi := Nat.mul_le_mul_left c bd
    have pos : 0<(8*C.K)^C.m := Nat.pow_pos (by omega)
    change 100+2*(c*(C.m+1)^2*(2*C.K)^C.m)+20≤(120+2*c)*(8*C.K)^C.m
    rw [mul_assoc c,add_mul 120,mul_assoc 2 c]
    omega
  apply (Nat.cast_le.mpr scalar).trans
  rw [Nat.cast_mul,hm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (padded_rate k hl hq h) (by positivity)

theorem runtime_rate (C : Arena) (hp : 2≤p) (rate : (C.S.R:ℝ)<(C.S.n:ℝ)^p)
    (hk : 8^q≤C.K) (hq : 0<q) (hl : 0<L) (hm : C.m=depth C.K L)
    (ho : 0<l) (size : l≤2^r) :
    (runtime C r l:ℝ) ≤ fixedCost C.S C.K p q*(L:ℝ)^exponent q*(l:ℝ)^p := by
  have h4 := (Nat.pow_le_pow_left (show 4≤8 by decide) q).trans hk
  have k : 2≤C.K := (show 2≤8 by decide).trans ((Nat.le_self_pow hq.ne' 8).trans hk)
  let A := 200*rateCost C.S C.K p q*(L:ℝ)^exponent q
  have nodes (j : ℕ) (hj : 1<j) : ((3*inside C j+60:ℕ):ℝ) ≤ A*(j:ℝ)^p := by
    apply (Nat.cast_le.mpr (node_charge C k (by omega : 0<j))).trans
    rw [Nat.cast_mul,hm]
    apply (mul_le_mul_of_nonneg_left
      (charge_rate_of C.S (by linarith : 0≤p) rate h4 hq (by omega : 0<j) hl)
      (Nat.cast_nonneg 200)).trans_eq
    unfold A exponent
    push_cast
    ring
  have nonneg : 0≤A := by
    have v := nodes 2 (by decide)
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans v) (by positivity)
  have recBound := recurrence hp nonneg nodes ho size
  have leaf := scalar_rate C hk hq hl hm
  have one : (1:ℝ)≤l := by exact_mod_cast ho
  have ple : (l:ℝ)≤(l:ℝ)^p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one (by linarith : (1:ℝ)≤p)
  have el := mul_le_mul leaf ple (by positivity) (by positivity)
  have le : ((leafTime C+11:ℕ):ℝ)*l+9 ≤ ((leafTime C+20:ℕ):ℝ)*l := by
    push_cast
    linarith
  rw [runtime,Nat.cast_add,Nat.cast_add]
  have eq : fixedCost C.S C.K p q*(L:ℝ)^exponent q*(l:ℝ)^p =
      ((scalarFactor C.K:ℝ)*(C.K:ℝ)^exponent q*(L:ℝ)^exponent q)*(l:ℝ)^p+
      3*A*(l:ℝ)^p := by unfold fixedCost A;ring
  rw [eq]
  norm_num only [Nat.cast_ofNat]
  linarith only [recBound,le,el]

end
end XYSort.RAM.FP.Stack
end

-- Solutions.SchurMachineSolve
section
namespace XYSort.RAM.FP.Stack
open XYSort.Fast Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C : Arena} {a n e h input q d : ℕ} {p : ℝ}
theorem Arena.room_of_bounds {P : Program} {w : ℕ} (C : Arena)
    (hk : 2≤C.K) (hm : C.m=depth C.K (8*C.b+16)) (hd : 0<C.D) (cap : C.limit<radix P n)
    (step : 3+C.D*C.D*C.q+12*C.q+3*C.B+2*((2*C.K)*(2*C.K)) ≤ C.step)
    (dimension : C.S.n*C.D≤(n+1)^w) (precision : C.K*(8*C.b+16)≤(n+1)^w)
    (factor : w*productFactor C.S C.K ≤ P.factor+1)
    (lo : C.zero+C.q≤a) (space : C.slot a (4*Schur.depth C.D+10)≤C.scratch)
    (last : C.scratch+3*(n+1)^(w*productFactor C.S C.K)≤C.limit) :
    C.Room (radix P n) a (Schur.depth C.D) C.D := by
  have pos : 0<8*C.b+16 := by omega
  obtain ⟨dm,lb,_⟩ := depth_bounds hk pos
  refine ⟨⟨hk,hm.symm ▸ dm,by unfold Arena.q;rw [hm];exact lb,hd,cap,step,?_⟩,
    hd,le_rfl,lo,space⟩
  intro l hl le
  have dim := (Nat.mul_le_mul_left C.S.n le).trans dimension
  have enough := enough_of_bounds C.S hk hl pos dim precision factor
  have ws := workspace_of_bounds C.S hk hl pos dim precision
  rw [← hm] at enough ws
  refine ⟨enough,?_⟩
  have area : C.S.R^(depth C.S.n l)*C.K^C.m ≤ FM.Multi.workspace C.S C.K (depth C.S.n l) C.m := by
    have h := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : C.K≤2*C.K) C.m)
      (show C.S.R^(depth C.S.n l)≤3*C.S.R^(depth C.S.n l) by omega)
    rw [mul_comm] at h
    unfold FM.Multi.workspace
    omega
  unfold Arena.work GridMul.size Arena.d
  omega

end
end XYSort.RAM.FP.Stack
end

-- Solutions.WLSClock
section
namespace XYSort.RAM.FP.WLS
open Stack
theorem Clean.seq {c d : Cmd} (f : Clean c) (g : Clean d) : Clean (.seq c d) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨f.1,g.1⟩,Bool.and_eq_true_iff.mpr ⟨f.2,g.2⟩⟩

theorem mul_clean (S : Fast.Scheme) (K : ℕ) : Clean (GridMul.mul S K) :=
  ⟨GridMul.mul_safe _ _,GridMul.mul_det _ _⟩

theorem invert_clean (S : Fast.Scheme) (K : ℕ) : Clean (invert S K) :=
  Clean.seq ⟨rfl,rfl⟩ (Clean.seq ⟨inverse_safe S K,inverse_det S K⟩ ⟨rfl,rfl⟩)

end XYSort.RAM.FP.WLS
end

-- Solutions.ScaleBlocks
section
namespace XYSort.RAM.AllBlocks
open Filter Finset
set_option exponentiation.threshold 6000
variable {n : ℕ}
theorem unit_pow (n j : ℕ) :
    unit n^j = (n:ℝ)^((j:ℝ)/1000) := by
  rw [unit,←Real.rpow_mul_natCast (by positivity),one_div,inv_mul_eq_div]

theorem unit_id (n : ℕ) : unit n^1000=(n:ℝ) := by rw [unit_pow]; norm_num

structure Growth (n : ℕ) : Prop where
  hn : 120000000 ≤ n
  big : 100000000 ≤ unit n
  log : (ell n:ℝ) ≤ unit n
  hpar : (Hpar n:ℝ) ≤ 2*unit n

theorem growth : ∀ᶠ n : ℕ in atTop, Growth n := by
  filter_upwards [eventually_ge_atTop 120000000,eventually_ge_atTop (100000000^1000),
    eventually_polylog 1 1000 (by decide)] with n hn hc hl
  have large : 100000000 ≤ unit n := by
    apply le_of_pow_le_pow_left₀ (by decide : 1000≠0) (by unfold unit;positivity)
    rw [unit_id]
    exact_mod_cast hc
  have log : (ell n:ℝ) ≤ unit n := by
    apply le_of_pow_le_pow_left₀ (by decide : 1000≠0) (by unfold unit;positivity)
    rw [unit_id]
    exact_mod_cast (show (ell n)^1000≤n by omega)
  refine ⟨hn,large,log,?_⟩
  obtain ⟨pos,_,lt,_⟩ := rootCeil_bounds (show 16≤n by omega) (by decide : 8≤1000)
  have h : (↑(Hpar n-1:ℕ):ℝ)≤unit n := by
    apply le_of_pow_le_pow_left₀ (by decide : 1000≠0) (by unfold unit;positivity)
    rw [unit_id]
    exact_mod_cast lt.le
  have hp : (Hpar n:ℝ)=(↑(Hpar n-1:ℕ):ℝ)+1 := by
    exact_mod_cast (show Hpar n=Hpar n-1+1 from (Nat.sub_add_cancel pos).symm)
  linarith

theorem Growth.one (h : Growth n) : 1≤unit n := (by norm_num : (1:ℝ)≤100000000).trans h.big

theorem Growth.inc (h : Growth n) {i j : ℕ} (le : i≤j) : unit n^i≤unit n^j :=
  pow_le_pow_right₀ h.one le

theorem Growth.small (h : Growth n) :
    ((5000*(Hpar n)^4*(ell n)^2 : ℕ):ℝ) ≤ unit n^10 := by
  push_cast
  have a := h.hpar
  have b := h.log
  have c : 80000 ≤ unit n := (by norm_num : (80000:ℝ)≤100000000).trans h.big
  have m := h.one
  calc
    _ ≤ 5000*(2*unit n)^4*(unit n)^2 := by gcongr
    _ = 80000*unit n^6 := by ring
    _ ≤ unit n*unit n^6 := by gcongr
    _ = unit n^7 := (pow_succ' _ _).symm
    _ ≤ _ := h.inc (by decide)

theorem Growth.overhead (h : Growth n) (t : ℕ) (j : ℕ)
    (budget : (t:ℝ)≤unit n^j) :
    ((2*t+101*(t+t):ℕ):ℝ)*(ell n:ℝ) ≤ unit n^(j+2) := by
  have one := h.one
  have big := h.big
  have he := h.log
  push_cast
  calc
    _ = 204*(t:ℝ)*(ell n:ℝ) := by ring
    _ ≤ unit n*unit n^j*unit n := by gcongr;linarith
    _ = _ := by rw [pow_succ,pow_succ']

end XYSort.RAM.AllBlocks
end

-- Solutions.GramInvert
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C : Arena} {n a k l j x y r t d h i R : ℕ} {s z : Data} {g : Grid} {A : SquareZ l}
theorem launch_clean (S : Fast.Scheme) (K src : ℕ) (ok : Clean (copy src 7)) : Clean (launch S K src) :=
  Clean.seq ok (invert_clean _ _)

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramPair
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a k l j x y r t d h i R : ℕ} {s z : Data}
theorem outer_clean (S : Fast.Scheme) (K : ℕ) : Clean (outer S K) :=
  (launch_clean S K 110 ⟨rfl,rfl⟩).seq ⟨rfl,rfl⟩

theorem inner_clean (S : Fast.Scheme) (K : ℕ) : Clean (launch S K 150) :=
  launch_clean _ _ _ ⟨rfl,rfl⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramShift
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R : ℕ} {s z : Data} {M N : SquareZ l}
theorem scaleDown_clean (S : Fast.Scheme) (K : ℕ) : Clean (scaleDown S K) :=
  by unfold scaleDown MulPins.run;exact Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K)) ⟨rfl,rfl⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramPut
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p : ℕ} {s z : Data} {u v : ℤ}
theorem put_clean : Clean put := ⟨rfl,rfl⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramAccumulate
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d : ℕ} {s z : Data} {u v w : ℤ}
theorem accumulate_clean (S : Fast.Scheme) (K : ℕ) : Clean (accumulate S K) :=
  Clean.seq ⟨rfl,rfl⟩ ((scaleDown_clean _ _).seq put_clean)

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramInitBounds
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
theorem prec_cap (hn : 5000≤n) (hq : q≤2*n) (hk : k≤q)
    (work : 100000*ell n^2 ≤ n) :
    8*bits k (height n q)+16 ≤ n^2 := by
  let u := n*ell n
  have p : 1≤ell n := Nat.clog_pos (by decide) (by omega)
  have un : n≤u := Nat.le_mul_of_pos_right _ p
  have ue : ell n≤u := Nat.le_mul_of_pos_left _ (by omega)
  have h : height n q≤300*u := by
    unfold height u
    rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have d : Schur.depth k ≤ ell n := Nat.clog_mono_right 2 (by omega)
  have a : (8+8*(height n q+1+Schur.depth k+1))*Schur.depth k ≤ 2500*u*ell n :=
    Nat.mul_le_mul (by omega) d
  have le : u ≤ u*ell n := Nat.le_mul_of_pos_right _ p
  have big : 100000*(u*ell n) ≤ n^2 := by
    rw [show 100000*(u*ell n)=100000*ell n^2*n by unfold u;ring,sq n]
    exact Nat.mul_le_mul_right _ work
  unfold bits Schur.requiredBits accuracy
  rw [Nat.mul_assoc 2500] at a
  omega

theorem cap_powers (hn : 5000≤n) :
    5000*n≤n^2 ∧ 5000*n^2≤n^3 ∧ 5000*n^3≤n^4 ∧ 5000*n^4≤n^5 ∧
    5000*n^5≤n^6 ∧ 5000*n^6≤n^7 ∧ 5000*n^7≤n^8 ∧ 5000*n^8≤n^9 ∧
    5000*n^9≤n^10 ∧ 5000*n^10≤n^11 := by
  have h (i : ℕ) : 5000*n^i≤n^(i+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ hn
  exact ⟨by simpa using h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10⟩

set_option maxHeartbeats 1350000 in
theorem initSpace (S : Fast.Scheme) (K : ℕ) (hk : 2≤K) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : Program), capFactor S K≤U.factor →
      ∀ {q k : ℕ}, q≤2*n → 0<k → k≤q → InitSpace S K n q k (radix U n) := by
  filter_upwards [eventually_ge_atTop 5000,eventually_ge_atTop K,eventually_ge_atTop S.n,
    eventually_polylog 100000 2 (by decide)] with n hn kb nb work
  intro U hf q k hq pos dim
  have ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  unfold capFactor at hf
  have p := prec_cap hn hq dim work
  let C := arena S K n q k
  let b := bits k (height n q)
  have ub : K*(8*b+16)≤n^3 :=
    (Nat.mul_le_mul kb p).trans_eq (by ring)
  have dm : S.n*k≤n^3 :=
    (Nat.mul_le_mul nb (dim.trans hq)).trans (by rw [show n*(2*n)=2*n^2 by ring];omega)
  have up : n^3≤(n+1)^3 := Nat.pow_le_pow_left (by omega) _
  have dep := Fast.depth_bounds hk (show 0<8*b+16 by omega)
  have lo : 8*b+16≤C.q := dep.2.1
  have small : C.q≤n^3 := dep.2.2.trans ub
  have bound : C.B≤n^6 := by
    apply le_trans _ ((Nat.pow_le_pow_left small 2).trans_eq (show (n^3)^2=n^6 by ring))
    change (2*K)^C.m ≤ (K^C.m)^2
    rw [←pow_mul,Nat.mul_comm C.m 2,pow_mul]
    exact Nat.pow_le_pow_left (show 2*K ≤ K^2 by rw [sq];exact Nat.mul_le_mul_right _ hk) _
  have area := (Nat.mul_le_mul (Nat.mul_le_mul (dim.trans hq) hq) small)
  rw [show 2*n*(2*n)*n^3=4*n^5 by ring] at area
  have word := radix_power_lt U n (by omega : 11≤U.factor+1)
  have cap : C.limit<radix U n := by
    have big := radix_power_lt U n (by omega : 3*productFactor S K+2≤U.factor+1)
    have big' := radix_power_lt U n (by omega : 13≤U.factor+1)
    have est := Nat.pow_le_pow_left (show 2≤n by omega) 2
    have hp : 4*n^11≤n^13 := by rw [show n^13=n^2*n^11 by ring];exact Nat.mul_le_mul_right _ est
    have high : 4*(n+1)^(3*productFactor S K) < radix U n := by
      apply lt_of_le_of_lt _ ((Nat.pow_le_pow_right (by omega)
        (by omega : 3*productFactor S K+2≤U.factor+1)).trans_lt (radix_lower U n))
      rw [pow_add,mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2≤n+1) 2)
    change n^11+3*(n+1)^(3*productFactor S K)<_
    omega
  have step : 3+C.D*C.D*C.q+12*C.q+3*C.B+2*((2*C.K)*(2*C.K)) ≤ C.step := by
    have a := (Nat.mul_le_mul_right C.q (Nat.mul_le_mul_left k dim)).trans area
    have v := Nat.mul_le_mul (Nat.mul_le_mul_left 2 kb) (Nat.mul_le_mul_left 2 kb)
    rw [show 2*n*(2*n)=4*n^2 by ring] at v
    change 3+k*k*C.q+12*C.q+3*C.B+2*((2*K)*(2*K))≤n^8
    omega
  have slot : C.slot (origin C) (4*(Schur.depth k+2)+10) ≤ C.scratch := by
    have dc : Schur.depth k≤ell n := Nat.clog_mono_right _ (by omega)
    have := (Request.ell_space (by omega : 32≤n)).2
    have lim := Nat.mul_le_mul_right (n^8)
      (show 4*(Schur.depth k+2)+10≤20*n by omega)
    rw [show 20*n*n^8=20*n^9 by ring] at lim
    change n^6+C.q+(4*(Schur.depth k+2)+10)*n^8 ≤ n^11
    omega
  have r := Arena.room_of_bounds (P:=U) (n:=n) (w:=3) (a:=origin C) C hk rfl pos cap step
    (dm.trans up) (ub.trans up) (by change 3*productFactor S K≤_;omega) le_rfl
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show
      4*Schur.depth C.D+10≤4*(Schur.depth k+2)+10 by change 4*Schur.depth k+10≤_;omega)) _) slot)
    le_rfl
  refine ⟨hn,hk,kb,pos,dim,hq,p,word,⟨r.fixed,pos,le_rfl,le_rfl,slot⟩,?_,small,bound,by change 313*n^5+k*q*C.q≤n^6;omega⟩
  have h : height n q≤b := by unfold b bits Schur.requiredBits accuracy;omega
  rw [show 200*(q+1)*ell n=2*height n q by unfold height;ring]
  change 2*height n q+32≤C.q
  have := bits_pos k (height n q)
  unfold b at lo h
  unfold bits Schur.requiredBits accuracy at lo h
  omega

end XYSort.RAM.FP.GB
end

-- Solutions.GramSizing
section
namespace XYSort.RAM.FP.GB
open GramBatch Cross Filter PrefixHash
variable {n k q : ℕ}
theorem hpar_400 (hn : 2^400≤n) : (Hpar n)^400 ≤ n := by
  have hn' : 16≤n := le_trans (by decide : 16≤2^400) hn
  have ht := (rootCeil_bounds hn' (by decide : 8≤1000)).2.2.1
  by_cases sm : Hpar n≤2
  · exact (Nat.pow_le_pow_left sm _).trans hn
  have hi : 2 ≤ Hpar n-1 := by omega
  calc
    _ ≤ (2*(Hpar n-1))^400 := Nat.pow_le_pow_left (by omega) _
    _ ≤ ((Hpar n-1)*(Hpar n-1))^400 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hi) _
    _ = (Hpar n-1)^800 := by rw [← sq,←pow_mul]
    _ ≤ (Hpar n-1)^1000 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := ht.le

theorem src_base (hn : 16≤n) :
    sourceLimit n ≤ 176*(ell n)^2*lightR n*(Hpar n)^2 := by
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hc := clog_four n
  have hl : Nat.log 2 (4*n) ≤ 2*ell n := (Nat.log_le_clog 2 (4*n)).trans (by omega)
  have hr : roundCount n ≤ 5*ell n := by unfold roundCount;omega
  have hi := (lightR_range (show 0<n by omega)).1
  have hp : 0<lightR n := Nat.succ_pos _
  have hh : 0<Hpar n := (rootCeil_bounds hn (by decide : 8≤1000)).1
  have term : 8*n*Nat.log 2 (4*n)/lightR n ≤ 16*(ell n)^2*lightR n*(Hpar n)^2 := by
    apply Nat.le_of_mul_le_mul_right _ hp
    apply (Nat.div_mul_le_self _ _).trans
    calc
      _ ≤ 8*(lightR n)^2*(2*ell n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hl
      _ = 16*ell n*(lightR n)^2 := by ring
      _ ≤ 16*(ell n)^2*(lightR n)^2*(Hpar n)^2 :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2≠0) _))).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
      _ = _ := by ring
  unfold sourceLimit volumeLimit
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)))) term).trans_eq
  ring

set_option maxHeartbeats 1500000 in
theorem src_limit (K : ℕ) (hk : 0<K) : ∀ᶠ n : ℕ in atTop,
    (K*sourceLimit n*(ell n)^2)^200 ≤ n^102 := by
  filter_upwards [eventually_ge_atTop (2^400),
    eventually_polylog ((K*176)^200*4^100) 800 (by positivity)] with n hn hp
  have hn' : 16≤n := le_trans (by decide : 16≤2^400) hn
  have hl := (lightR_range (show 0<n by omega)).2.2
  calc
    _ ≤ (K*(176*(ell n)^2*lightR n*(Hpar n)^2)*(ell n)^2)^200 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (src_base hn'))) _
    _ = (K*176)^200*(ell n)^800*((lightR n)^2)^100*(Hpar n)^400 := by ring
    _ ≤ (K*176)^200*(ell n)^800*(4*n)^100*n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)) (hpar_400 hn)
    _ = ((K*176)^200*4^100*(ell n)^800)*n^101 := by ring
    _ ≤ n*n^101 := Nat.mul_le_mul_right _ hp
    _ = _ := by ring

end XYSort.RAM.FP.GB
end

-- Solutions.GramSizes
section
namespace XYSort.RAM.FP.GB
open GramBatch Cross Filter Fast
variable {n k q K : ℕ}
def lengthBits (n q k : ℕ) := 8*bits k (height n q)+16

theorem length_cap (hn : 2≤n) (hq : q≤2*n) (hk : k≤q) (hp : 0<q) :
    lengthBits n q k ≤ 100000*q*ell n^2 := by
  let u := q*ell n
  have p : 1≤ell n := Nat.clog_pos (by decide) (by omega)
  have un : q≤u := Nat.le_mul_of_pos_right _ p
  have ue : ell n≤u := Nat.le_mul_of_pos_left _ hp
  have h : height n q≤200*u := by
    unfold height u
    rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have d : Schur.depth k ≤ ell n := Nat.clog_mono_right 2 (by omega)
  have a : (8+8*(height n q+1+Schur.depth k+1))*Schur.depth k ≤ 2500*u*ell n :=
    Nat.mul_le_mul (by omega) d
  have le : u ≤ u*ell n := Nat.le_mul_of_pos_right _ p
  rw [show 100000*q*ell n^2=100000*(u*ell n) by unfold u; ring]
  unfold lengthBits bits Schur.requiredBits accuracy
  rw [Nat.mul_assoc 2500] at a
  omega

theorem source_51 : ∀ᶠ n : ℕ in atTop, (sourceLimit n:ℝ)≤(n:ℝ)^(51/100:ℝ) := by
  filter_upwards [src_limit 1 (by decide),eventually_ge_atTop 2] with n hs hn
  have he : 0<ell n := Nat.clog_pos (by decide) (by omega)
  rw [one_mul] at hs
  have h := power_ratio (by decide : 0<200)
    ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (show 0<ell n^2 by positivity)) _).trans hs)
  norm_num at h
  exact h

theorem length_51 (K : ℕ) (hk : 2≤K) : ∀ᶠ n : ℕ in atTop, ∀ q k : ℕ,
    q ≤ sourceLimit n → 0<k → k≤q →
    (K*lengthBits n q k : ℕ) ≤ (n:ℝ)^(51/100:ℝ) := by
  filter_upwards [src_limit (K*100000) (by positivity),eventually_ge_atTop 2,
    source_two_le] with n hs hn hq
  intro q k size pos le
  have h := power_ratio (by decide : 0<200) hs
  norm_num only [Nat.cast_ofNat] at h
  apply le_trans _ h
  apply Nat.cast_le.mpr
  refine (Nat.mul_le_mul_left K (length_cap hn (size.trans hq) le (by omega))).trans ?_
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  gcongr

theorem width_51 (S : Scheme) (K : ℕ) (hk : 2≤K) : ∀ᶠ n : ℕ in atTop, ∀ q k : ℕ,
    q ≤ sourceLimit n → 0<k → k≤q →
    ((arena S K n q k).q : ℝ) ≤ (n:ℝ)^(51/100:ℝ) := by
  filter_upwards [length_51 K hk] with n h
  intro q k size pos le
  exact (Nat.cast_le.mpr (depth_bounds hk (by unfold lengthBits;omega : 0<lengthBits n q k)).2.2).trans
    (h q k size pos le)

end XYSort.RAM.FP.GB
end

-- Solutions.GramLive
section
namespace XYSort.RAM.PCols
open FP.GB Filter PrefixHash Cross
variable {n q : ℕ}
set_option exponentiation.threshold 6000
theorem live_base (hn : 16≤n) (hq : q≤sourceLimit n) :
    liveLimit n q ≤ 100000000*(ell n)^5*lightR n*(Hpar n)^6 := by
  have he : 0<ell n := Nat.clog_pos (by decide) (by omega)
  obtain ⟨hh,_,hd⟩ := digit_params hn
  have step : q ≤ q*ell n*(Hpar n)^3 :=
    (Nat.le_mul_of_pos_right _ he).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have top := hq.trans (src_base hn)
  unfold liveLimit digitRounds
  calc
    _ ≤ (q*ell n*(Hpar n)^3+((9*(q*(8*ell n)))*Hpar n)*(2500*(2*(Hpar n)^2)))*
        Hpar n*(ell n)^2 := by gcongr <;> omega
    _ = 360001*q*(ell n)^3*(Hpar n)^4 := by ring
    _ ≤ 360001*(176*(ell n)^2*lightR n*(Hpar n)^2)*(ell n)^3*(Hpar n)^4 := by gcongr
    _ = 63360176*(ell n)^5*lightR n*(Hpar n)^6 := by ring
    _ ≤ _ := by gcongr;norm_num

theorem hpar_pow (hn : 16≤n) : (Hpar n)^1000 ≤ 2^1000*n := by
  have ht : (Hpar n-1)^1000 < n := (rootCeil_bounds hn (by decide : 8≤1000)).2.2.1
  by_cases sm : Hpar n ≤ 2
  · exact (Nat.pow_le_pow_left sm _).trans (Nat.le_mul_of_pos_right _ (by omega))
  calc
    _ ≤ (2*(Hpar n-1))^1000 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_left _ ht.le

set_option maxHeartbeats 2400000 in
theorem live_power : ∀ᶠ n : ℕ in atTop, ∀ q≤sourceLimit n, (liveLimit n q)^1000 ≤ n^507 := by
  filter_upwards [eventually_ge_atTop 16,
    eventually_polylog (100000000^1000*4^500*(2^1000)^6) 5000 (by positivity)] with n hn hp
  intro q hq
  have hl := (lightR_range (show 0<n by omega)).2.2
  calc
    _ ≤ (100000000*(ell n)^5*lightR n*(Hpar n)^6)^1000 :=
      Nat.pow_le_pow_left (live_base hn hq) _
    _ = 100000000^1000*(ell n)^5000*((lightR n)^2)^500*((Hpar n)^1000)^6 := by
      rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
    _ ≤ 100000000^1000*(ell n)^5000*(4*n)^500*(2^1000*n)^6 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
        (Nat.pow_le_pow_left (hpar_pow hn) _)
    _ = (100000000^1000*4^500*(2^1000)^6*(ell n)^5000)*n^506 := by
      rw [mul_pow 4,mul_pow (2^1000),show n^506=n^500*n^6 from pow_add n 500 6]
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    _ ≤ n*n^506 := Nat.mul_le_mul_right _ hp
    _ = _ := (pow_succ' n 506).symm

theorem live_rate : ∀ᶠ n : ℕ in atTop, ∀ q≤sourceLimit n,
    (liveLimit n q:ℝ) ≤ (n:ℝ)^(507/1000:ℝ) ∧ liveLimit n q≤n := by
  filter_upwards [eventually_ge_atTop 16,live_power] with n hn hs
  intro q hq
  have le := hs q hq
  exact ⟨by simpa using Fast.power_ratio (by decide : 0<1000) le,
    (Nat.pow_le_pow_iff_left (by decide : 1000≠0)).mp
      (le.trans (Nat.pow_le_pow_right (by omega) (by decide)))⟩

end XYSort.RAM.PCols
end

-- Solutions.AllEstimates
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Blocks Filter PCols Cross
open scoped Classical
noncomputable section
set_option exponentiation.threshold 4000
variable {M n l q k : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
theorem Estimate.shuffle (h : Estimate n k F y live) (e : F.Order) :
    Estimate n k (F.shuffle e) y live := by
  refine ⟨h.piv,h.num,h.tot,h.rows,?_,?_,?_⟩
  · simpa only [bits_shuffle,hot] using (show
      ((∑ i∈hot F live,bits (F.shuffle e) n y i : ℕ):ℝ) ≤ unit n^509 by
        simp only [bits_shuffle];exact h.prec)
  · simp only [bits_shuffle];exact h.total
  · intro i
    have eq : minorRatio ((F.shuffle e).sampled y i) = minorRatio (F.sampled y i) :=
      Family.minor_unchanged (F.sampled y i) (e i)
    rw [eq]; exact h.sizes i

theorem Growth.rpow (h : Growth n) {a : ℕ} (ha : (a:ℝ) ≤ unit n^507) :
    (a:ℝ) ≤ (n:ℝ)^(507/1000:ℝ) := by
  simpa only [unit_pow,Nat.cast_ofNat] using ha

theorem mk_sizes (h : Growth n) (F : Family M) (y : F.Tape n) (live : Fin F.ℓ → Bool)
    (pos : ∀ i, 0<F.q i)
    (rows : ((∑ i∈hot F live,BlockDraw.count n F i : ℕ):ℝ) ≤ unit n^507)
    (prec : ((∑ i∈hot F live,bits F n y i : ℕ):ℝ) ≤ unit n^509)
    (small : ∀ i, live i=false → (BlockDraw.count n F i:ℝ) ≤ unit n^10 ∧
       (bits F n y i:ℝ) ≤ unit n^12) (i : Fin F.ℓ) :
    Sizes n (BlockDraw.count n F i) (F.q i) (Hpar n) (minorRatio (F.sampled y i)) (live i) := by
  have hn := h.hn
  have data : (BlockDraw.count n F i:ℝ) ≤ unit n^507 ∧ (bits F n y i:ℝ) ≤ unit n^520 := by
    cases eq : live i with
    | false => exact ⟨(small i eq).1.trans (h.inc (by decide)),(small i eq).2.trans (h.inc (by decide))⟩
    | true =>
      have mem : i ∈ hot F live := mem_filter.mpr ⟨mem_univ _,eq⟩
      exact ⟨(Nat.cast_le.mpr (single_le_sum (fun _ _ => Nat.zero_le _) mem)).trans rows,
        (Nat.cast_le.mpr (single_le_sum (fun _ _ => Nat.zero_le _) mem)).trans (prec.trans (h.inc (by decide)))⟩
  refine ⟨pos _,samples_cover (by omega) _,rfl,h.rpow data.1,?_,?_⟩
  · intro eq
    exact (small i eq).1.trans_eq (by rw [unit_pow];norm_num)
  · exact data.2.trans_eq (by rw [unit_pow];norm_num)

end
end XYSort.RAM.AllBlocks
end

-- Solutions.WLSInputSize
section
namespace XYSort.RAM.FP.WLS.Block
open Projection NormalSolve TrialParams Filter
noncomputable section
variable {m q n H B : ℕ} {D : ℝ} {active : Bool}
theorem Sizes.basic (s : Sizes n m q H D active) (hn : 32≤n) :
    0<m ∧ m≤n ∧ 0<H ∧ H≤n ∧ ell n≤minorBits n D := by
  have rows := s.rows.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1≤n by omega)) (by norm_num : (507/1000:ℝ)≤1))
  rw [Real.rpow_one] at rows
  obtain ⟨pos,_,_,ub⟩ := rootCeil_bounds (show 16≤n by omega) (by decide : 8≤1000)
  rw [←show H= rootCeil n 1000 from s.height] at pos ub
  exact ⟨s.pos.trans_le s.columns,Nat.cast_le.mp rows,pos,
    (Nat.le_self_pow (by decide : 4≠0) _).trans ub,Nat.le_add_right _ _⟩

theorem pow_step (hm : 0<m) : ((2:ℝ)^TrialParams.exponent m)≤16*Real.sqrt m := by
  have h := (eta_range hm).1
  unfold eta at h
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul] at h
  exact h

theorem length_le (hm : 0<m) :
    (length m B H:ℝ)≤8192*B*H*Real.sqrt m := by
  unfold length
  push_cast
  apply (mul_le_mul_of_nonneg_left (pow_step hm) (by positivity : (0:ℝ)≤512*B*H)).trans_eq
  ring

theorem input_bound (hn : 32≤n) (hm : 0<m) (hmn : m≤n) (hh : 0<H) (hb : ell n≤B) :
    (inputWidth n m B H:ℝ)≤2000000*B*H*Real.sqrt m := by
  have hlog : Nat.clog 2 m≤B := (Nat.clog_mono_right 2 (by omega : m≤2*n)).trans hb
  have h₁ := (parameter_bounds (show 2≤n by omega)).1
  have hB : 0<B := by omega
  have ht : 0<length m B H := by unfold length;positivity
  have base : B≤length m B H := by
    unfold length
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    exact (Nat.le_mul_of_pos_left B (by decide : 0<512)).trans (Nat.le_mul_of_pos_right _ hh)
  have cap : inputWidth n m B H≤200*length m B H := by
    have := (padded_bounds ht).2
    unfold inputWidth inputFrac inputBits startBits bits
    omega
  have hcap : (inputWidth n m B H:ℝ)≤200*(length m B H:ℝ) := by exact_mod_cast cap
  apply hcap.trans
  apply (mul_le_mul_of_nonneg_left (length_le hm) (by positivity : (0:ℝ)≤200)).trans
  have h : (0:ℝ) ≤ B*H*Real.sqrt m := by positivity
  linarith

theorem height_rpow (hn : 32≤n) : (Hpar n:ℝ)≤2*(n:ℝ)^(1/1000:ℝ) := by
  obtain ⟨pos,_,lt,_⟩ := rootCeil_bounds (show 16≤n by omega) (by decide : 8≤1000)
  have hp : (Hpar n:ℝ)=(↑(Hpar n-1:ℕ):ℝ)+1 := by
    exact_mod_cast (show Hpar n=Hpar n-1+1 from (Nat.sub_add_cancel pos).symm)
  have a : (↑(Hpar n-1:ℕ):ℝ)^1000≤n := by exact_mod_cast lt.le
  have le := Real.rpow_le_rpow (by positivity) a (by norm_num : (0:ℝ)≤1/1000)
  rw [←Real.rpow_natCast_mul (by positivity),show ((1000:ℕ):ℝ)*(1/1000)=1 by norm_num,
    Real.rpow_one] at le
  have one := Real.one_le_rpow (by exact_mod_cast (show 1≤n by omega) : (1:ℝ)≤n)
    (by norm_num : (0:ℝ)≤1/1000)
  linarith

theorem input_exponent (hn : 32≤n) (s : Sizes n m q H D active) (lo : ell n≤B)
    (hi : B≤2*minorBits n D) {α β : ℝ} (hm : (m:ℝ)≤(n:ℝ)^α)
    (hd : (minorBits n D:ℝ)≤(n:ℝ)^β)
    (big : (8000000:ℝ)≤(n:ℝ)^(1/1000:ℝ)) :
    (inputWidth n m B H:ℝ)≤(n:ℝ)^(1/1000+β+1/1000+α*(1/2):ℝ) := by
  have ok := s.basic hn
  have he := input_bound hn ok.1 ok.2.1 ok.2.2.1 lo
  have b : (B:ℝ)≤2*(n:ℝ)^β := (show (B:ℝ)≤2*minorBits n D by exact_mod_cast hi).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))
  have h := height_rpow hn
  rw [←s.height] at h
  have root := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_eq_rpow ((n:ℝ)^α),← Real.rpow_mul (by positivity)] at root
  have pos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  calc
    _ ≤ _ := he
    _ ≤ 2000000*(2*(n:ℝ)^β)*(2*(n:ℝ)^(1/1000:ℝ))*(n:ℝ)^(α*(1/2)) := by gcongr
    _ = 8000000*(n:ℝ)^β*(n:ℝ)^(1/1000:ℝ)*(n:ℝ)^(α*(1/2)) := by ring
    _ ≤ _ := by rw [Real.rpow_add pos,Real.rpow_add pos,Real.rpow_add pos];gcongr

theorem width_eventual : ∀ᶠ n : ℕ in atTop, WidthOK n := by
  have grows : Tendsto (fun n : ℕ => (n:ℝ)^(1/1000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 32,grows.eventually (eventually_ge_atTop 8000000)]
    with n hn big
  have pos : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have np : (0:ℝ)<n := by linarith
  intro m q H B D active s lo hi
  have p : (inputWidth n m B H:ℝ)≤(n:ℝ)^(8/10:ℝ) :=
    (input_exponent hn s lo hi s.rows s.bits big).trans
      (Real.rpow_le_rpow_of_exponent_le pos (by norm_num))
  refine ⟨p,?_,fun small bits => (input_exponent hn s lo hi (s.small small) bits big).trans
    (Real.rpow_le_rpow_of_exponent_le pos (by norm_num))⟩
  have hq := (Nat.cast_le.mpr s.columns).trans s.rows
  have mass : (m:ℝ)*q*inputWidth n m B H≤(n:ℝ)^2 := by
    apply (mul_le_mul (mul_le_mul s.rows hq (by positivity) (by positivity))
      p (by positivity) (by positivity)).trans
    rw [←Real.rpow_add np,←Real.rpow_add np,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le pos (by norm_num)
  exact_mod_cast mass

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.GramInit
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
theorem initial_safe (S : Fast.Scheme) (K : ℕ) : ClockSafe (initial S K) := rfl

theorem initial_det (S : Fast.Scheme) (K : ℕ) : ClockDeterministic (initial S K) := rfl

end XYSort.RAM.FP.GB
end

-- Solutions.GramStep
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
theorem one_clean (S : Fast.Scheme) (K : ℕ) : Clean (one S K) :=
  Clean.seq ⟨rfl,rfl⟩ ((inner_clean _ _).seq (accumulate_clean _ _))

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramGroup
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
theorem group_clean (S : Fast.Scheme) (K : ℕ) : Clean (group S K) :=
  Clean.seq ⟨rfl,rfl⟩ (Clean.seq ⟨rfl,rfl⟩ (outer_clean _ _))

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramLoop
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Finset
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
theorem cycle_clean (S : Fast.Scheme) (K : ℕ) : Clean (cycle S K) := by
  have f := group_clean S K
  have g : Clean (choose S K) := ⟨Bool.and_eq_true_iff.mpr ⟨f.1,rfl⟩,by
    simp only [ClockDeterministic,choose,Cmd.clockDeterministic,show (group S K).clockDeterministic=true from f.2]
    rfl⟩
  have h : Clean (advance S K) :=
    Clean.seq ⟨rfl,rfl⟩ ((one_clean _ _).seq ⟨rfl,rfl⟩)
  have step := g.seq h
  exact ⟨step.1,Bool.and_eq_true_iff.mpr ⟨rfl,step.2⟩⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramStart
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
theorem init_clean (S : Fast.Scheme) : Clean (init S) := ⟨rfl,rfl⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.PivotTarget
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix Fast
variable {S : Scheme} {n q k a d u K m : ℕ}
theorem target_safe (S : Scheme) (K : ℕ) : ClockSafe (target S K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨GridMul.measure_safe _,
    Bool.and_eq_true_iff.mpr ⟨rfl,GridMul.mul_safe _ _⟩⟩⟩

theorem target_det (S : Scheme) (K : ℕ) : ClockDeterministic (target S K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨GridMul.measure_det _,
    Bool.and_eq_true_iff.mpr ⟨rfl,GridMul.mul_det _ _⟩⟩⟩

end XYSort.RAM.PJ.GP
end

-- Solutions.GramPlace
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Finset Signed Gap.OpMap Matrix WLS
variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {L : Vertex n → Fin q → ℤ} {J : Finset (Fin M)}
theorem place_safe (S : Fast.Scheme) (K : ℕ) : ClockSafe (place S K) :=
  Bool.and_eq_true_iff.mpr ⟨initial_safe _ _,PJ.GP.build_safe⟩

theorem place_det (S : Fast.Scheme) (K : ℕ) : ClockDeterministic (place S K) :=
  Bool.and_eq_true_iff.mpr ⟨initial_det _ _,PJ.GP.build_det⟩

end XYSort.RAM.FP.GB
end

-- Solutions.GramInitialize
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem determinants_clean (S : Fast.Scheme) (K : ℕ) : Clean (determinants S K) :=
  (init_clean _).seq (cycle_clean _ _)

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramFinal
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
theorem rebuild_clean (S : Fast.Scheme) (K : ℕ) : Clean (rebuild S K) :=
  Clean.seq ⟨rfl,rfl⟩ ((launch_clean S K 110 ⟨rfl,rfl⟩).seq ⟨rfl,rfl⟩)

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramResult
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
theorem compute_clean (S : Fast.Scheme) (K : ℕ) : Clean (compute S K) :=
  (determinants_clean _ _).seq ((rebuild_clean _ _).seq (scaleDown_clean _ _))

end
end XYSort.RAM.FP.GB
end

-- Solutions.RecoverySpace
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
noncomputable def permute (D : HeavyData n M K) (T : RoundTape n) :=
  (orderedSrc D T).trans (sources D T).equivFin

theorem matrix_eq (i : Fin M) (j : Fin (sources D T).card) :
    matrixRows tag P Q D T hp i j = inputs tag P Q D T hp i (permute D T j) := by
  have eq : coordOf (sources D T) (permute D T j)=(orderedSrc D T j).val := by
    simp [coordOf,permute]
  rw [inputs,Cross.compactInputs,eq]
  rfl

theorem Selection.mass (h : Selection tag P Q D T hp J α) (i : Fin M)
    (hi : i∈goodRows tag P Q D T hp) : Forest.mass (matrixRows tag P Q D T hp i) ≤ n^4 := by
  have eq : Forest.mass (matrixRows tag P Q D T hp i) = Forest.mass (inputs tag P Q D T hp i) := by
    unfold Forest.mass
    simp only [matrix_eq]
    exact (permute D T).sum_comp (fun j => (inputs tag P Q D T hp i j).natAbs)
  exact eq.trans_le ((Nat.le_add_right _ _).trans (h.system.mass i hi))

end XYSort.RAM.Request
end

-- Solutions.GramMachine
section
namespace XYSort.RAM.Gram
open MS Finset Blocks
variable {n M k q Q : ℕ} {s z : Data} {e : Fin k → Fin M} {g : Fin M → Fin q → ℤ}
    {good J : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
theorem safe : ClockSafe cmd := rfl

theorem det : ClockDeterministic cmd := rfl

end XYSort.RAM.Gram
end

-- Solutions.DigitStage
section
namespace XYSort.RAM.Paths
open Finset
variable {n m t k K d : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {C : Context P X Y m t} {f : Fin m → ℕ} {w : ℝ}
theorem Stage.inner (h : Stage C w K k f) (e : Extremes C f k)
    (p : 0<k) (mid : k<K) (sep : ∀ i, 2*K ≤ C.addr i)
    (inj : Function.Injective C.addr) : Stage C w K (k+1) (e.edit K) := by
  refine ⟨?_,split_width h e p mid sep inj⟩
  obtain ⟨S,hS,ok⟩ := h.labels
  refine ⟨S,by omega,?_⟩
  intro i
  rw [Extremes.edit]
  by_cases eq : f i=k
  · rw [if_pos eq,Extremes.child,if_neg mid.not_ge]
    left
    unfold Active
    split <;> omega
  · rw [if_neg eq]
    rcases ok i with active|done
    · unfold Active at active
      exact Or.inl (by unfold Active;omega)
    · exact Or.inr done

theorem Stage.leaf (h : Stage C w (2^d) k f) (e : Extremes C f k)
    (leaf : 2^d ≤ k) (hk : k < 2*(2^d)) (sep : ∀ i, 2*(2^d) ≤ C.addr i)
    (pos : 0≤w) : Stage C w (2^d) (k+1) (e.edit (2^d)) := by
  by_cases exist : ∃ i, f i=k
  case neg =>
    have eq : e.edit (2^d)=f := by
      funext i;rw [Extremes.edit,if_neg (fun a => exist ⟨i,a⟩)]
    rw [eq]
    obtain ⟨S,hS,ok⟩ := h.labels
    refine ⟨⟨S,by omega,?_⟩,h.width⟩
    intro i
    rcases ok i with active|done
    · have ne : f i ≠ k := fun a => exist ⟨i,a⟩
      unfold Active at active
      exact Or.inl (by unfold Active;omega)
    · exact Or.inr done
  obtain ⟨i,hi⟩ := exist
  obtain ⟨l,u,lo,_,hl,_,span⟩ := e.resolve hi
  have term (j) : e.edit (2^d) j = if f j=k then C.addr l else f j := by
    simp [Extremes.edit,Extremes.child,leaf,lo]
  obtain ⟨S,hS,ok⟩ := h.labels
  refine ⟨⟨insert l S,by have := card_insert_le l S;omega,?_⟩,?_⟩
  · intro j
    rw [term]
    split
    next hj =>
      refine Or.inr ⟨l,mem_insert_self _ _,rfl,sub_nonneg.mpr (span j hj).1,?_⟩
      have small := h.width j l (by omega) (hj.trans hl.symm)
      rw [hj] at small
      refine small.trans (div_le_div_of_nonneg_left pos (by positivity) ?_)
      rw [Nat.cast_pow,Nat.cast_ofNat]
      apply pow_le_pow_right₀ (by norm_num)
      exact (Nat.log_pow (by decide : 1<2) d).symm.trans_le (Nat.log_mono_right leaf)
    next hj =>
      rcases ok j with act|⟨r,hr,eq,hc⟩
      · unfold Active at act
        exact Or.inl (by unfold Active;omega)
      · exact Or.inr ⟨r,mem_insert_of_mem hr,eq,hc⟩
  · intro x y lt eq
    rw [term] at lt
    rw [term,term] at eq
    rw [term]
    have := sep l
    split_ifs at lt eq ⊢ <;> first | omega | exact h.width x y lt eq

theorem Stage.step (h : Stage C w (2^d) k f) (e : Extremes C f k)
    (p : 0<k) (hk : k < 2*(2^d)) (sep : ∀ i, 2*(2^d) ≤ C.addr i)
    (inj : Function.Injective C.addr) (pos : 0≤w) :
    Stage C w (2^d) (k+1) (e.edit (2^d)) := by
  rcases lt_or_ge k (2^d) with mid|leaf
  · exact h.inner e p mid sep inj
  · exact h.leaf e leaf hk sep pos

theorem Stage.done (h : Stage C w K (2*K) f) :
    ∃ r : Fin m → Fin m, (univ.image r).card ≤ min m K ∧
      ∀ i, f i=C.addr (r i) ∧ Close C w K i (r i) := by
  obtain ⟨S,hS,ok⟩ := h.labels
  have close (i) := (ok i).resolve_left (by unfold Active;omega)
  choose r hr spec using close
  refine ⟨r,le_min (by simpa using card_le_univ (univ.image r)) ?_,spec⟩
  refine (card_le_card ?_).trans (show S.card ≤ K by omega)
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact hr j

end XYSort.RAM.Paths
end

-- Solutions.DigitHeap
section
namespace XYSort.RAM.Paths
open MS Finset
variable {n m t a d : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {C : Context P X Y m t} {s z : Data} {w : ℝ}
def heapCost (t m K : ℕ) := (nodeCost t m + 3)*(2*K-1)+2

theorem heap_flags : ClockSafe (heap t) ∧ ClockDeterministic (heap t) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨node_flags.1,rfl⟩,
   Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨node_flags.2,rfl⟩⟩⟩

def Const (s z : Data) := ∀ j, j<100 → (j<2 ∨ j=9 ∨ j=17 ∨ 19≤j) → z.reg j=s.reg j

theorem Const.base (h : Const s z) (b : Base n s) : Base n z :=
  ⟨(h 0 (by decide) (by decide)).trans b.1,(h 1 (by decide) (by decide)).trans b.2.1,
   (h 9 (by decide) (by decide)).trans b.2.2⟩

def GoodRound (C : Context P X Y m t) (a d : ℕ) (w : ℝ) (z : Data) :=
  ∃ r : Fin m → Fin m, (univ.image r).card ≤ min m (2^d) ∧
    ∀ i, z.mem (a+i.val)=C.addr (r i) ∧ Close C w (2^d) i (r i)

set_option maxHeartbeats 1450000 in
theorem heap_run (v : View C a (fun _ => 1) s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (ha : 0<a) (p : Params a m 1 s)
    (sep : ∀ i, C.addr i+1+t < a) (stop : s.reg 21=2^d)
    (last : s.reg 22=2*(2^d)-1) (space : 4*(2^d)+1 < radix P n)
    (inj : Function.Injective C.addr) (high : ∀ i, 2*(2^d) ≤ C.addr i)
    (pos : 0≤w) (width : ∀ i j, C.valAt i-C.valAt j ≤ w) :
    ∃ r ≤ heapCost t m (2^d), ∃ z, Exec P X Y tape (heap t) s r z ∧ Const s z ∧
      Frame s z a m ∧ GoodRound C a d w z := by
  let K := 2^d
  let I := fun j b => Const s b ∧ Frame s b a m ∧
    ∃ f, View C a f b ∧ Stage C w K (1+j) f
  have hp : 0<K := by unfold K;positivity
  have start : I 0 s := ⟨fun _ _ _ => rfl,fun _ _ => rfl,_,v,stage_one hp width⟩
  change 4*K+1<radix P n at space
  change s.reg 22=2*K-1 at last
  obtain ⟨r,z,run,_,time,_,_,_,hold,frame,f,out,done⟩ :=
    exec_range_bounds (cur:=16) (last:=22) (one:=1) (base:=1) (m:=2*K-1)
      P X Y tape s (node t) I (fun _ => 0) (fun _ => nodeCost t m)
      (by decide) (by decide) (by omega) (by omega) p.key (by omega) base.2.1 start (by
        intro j hj b w' now lim one inv
        obtain ⟨hold,fr,f,view,stage⟩ := inv
        have params : Params a m (1+j) b := ⟨(hold 20 (by decide) (by decide)).trans p.start,
          (hold 19 (by decide) (by decide)).trans p.last,
          (hold 17 (by decide) (by decide)).trans p.size,now⟩
        obtain ⟨q,hq,y,ey,fix,new,e,yv⟩ := node_run view w' (hold.base base) ha params
          sep ((hold 21 (by decide) (by decide)).trans stop) (by omega) inj
        refine ⟨q,y,ey,Nat.zero_le _,hq,
          (fix 16 (by decide) (by decide) (by decide)).trans now,
          (fix 22 (by decide) (by decide) (by decide)).trans lim,
          (fix 1 (by decide) (by decide) (by decide)).trans one,
          fun j' hj' ok => Eq.trans (if_neg (by omega : j'≠16))
            ((fix j' hj' (by omega) (by omega)).trans (hold j' hj' ok)),
          fun l hl => (new l hl).trans (fr l hl),_,yv.copy rfl,?_⟩
        exact stage.step e (by omega) (by change 1+j<2*K;omega) high inj pos)
  rw [rangeCost_const] at time
  rw [show 1+(2*K-1)=2*K by omega] at done
  obtain ⟨rep,cnt,close⟩ := done.done
  exact ⟨r,time,z,run,hold,frame,rep,cnt,fun i =>
    ⟨(out.atLabel i).trans (close i).1,(close i).2⟩⟩

end XYSort.RAM.Paths
end

-- Solutions.DigitStart
section
namespace XYSort.RAM.Paths
open MS Endpt
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n} {rep : ℕ → Fin m → Fin m}
def Stable (s z : Data) := ∀ j, j<100 → (j<2 ∨ j=9 ∨ j=17 ∨ j=20 ∨ j=21 ∨ 23≤j) →
  z.reg j=s.reg j

theorem Stable.base (k : Stable s z) (h : Base n s) : Base n z :=
  ⟨(k 0 (by decide) (by decide)).trans h.1,(k 1 (by decide) (by decide)).trans h.2.1,
    (k 9 (by decide) (by decide)).trans h.2.2⟩

theorem Stable.trans {y : Data} (h : Stable s y) (g : Stable y z) : Stable s z :=
  fun j hj ok => (g j hj ok).trans (h j hj ok)

theorem BinStart.transfer (h : BinStart P s U V a b) (k : Stable s z)
    (pointers : ∀ i : Fin m, z.mem (a+m+i.val)=s.mem (a+m+i.val))
    (same : ∀ i : Fin m, ∀ l<2, z.mem (record b i+l)=s.mem (record b i+l)) :
    BinStart P z U V a b :=
  ⟨k.base h.base,h.pos,(k 17 (by decide) (by decide)).trans h.size,
   (k 20 (by decide) (by decide)).trans h.start,(k 21 (by decide) (by decide)).trans h.depth,
   h.sep,h.room,h.fits,h.capacity,fun i => (pointers i).trans (h.pointers i),
   fun i => (same i 0 (by decide)).trans (h.left i),
   fun i => (same i 1 (by decide)).trans (h.right i)⟩

theorem record_bounds (i : Fin m) (r : ℕ) (hr : r<2+digitRounds) :
    b ≤ record b i+r ∧ record b i+r < b+(2+digitRounds)*m := by
  have := Nat.mul_le_mul_left (2+digitRounds) i.isLt
  rw [Nat.mul_succ] at this
  unfold record
  omega

theorem record_inj (m b : ℕ) : Function.Injective (record (m:=m) b) := by
  intro i j e
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2+digitRounds) (Nat.add_left_cancel e))

theorem BinStart.move (h : BinStart P s U V a b) (k : Stable s z)
    (frame : Frame s z a m) : BinStart P z U V a b := by
  apply h.transfer k (fun i => frame _ (Or.inr (by omega)))
  intro i l hl
  exact frame _ (Or.inl ((record_bounds i _ (by omega)).2.trans_le h.room))

theorem BinStart.pos_a (h : BinStart P s U V a b) : 0<a := by
  have := h.room
  have := h.sep
  have : 0<2^digitDepth n := by positivity
  omega

theorem init_flags : ClockSafe initLabels ∧ ClockDeterministic initLabels := ⟨rfl,rfl⟩

set_option maxHeartbeats 1300000 in
theorem setup_run (h : BinStart P s U V a b) (tape : ℕ → Fin (radix P n))
    (X Y : Fin n → ℝ) :
    ∃ z, Exec P X Y tape (straight setupList) s 6 z ∧ z.mem=s.mem ∧ Stable s z ∧
      z.reg 18=a ∧ z.reg 19=a+m-1 ∧ z.reg 22=2*(2^digitDepth n)-1 ∧ z.reg 16=1 := by
  let z := calculate P X Y tape s setupList
  have ha := h.pos_a
  have f := h.fits
  have k := h.capacity
  have K : 0 < 2^digitDepth n := by positivity
  have minus (x : ℕ) (lo : 0<x) (hi : x<radix P n) :
      (x+radix P n-1)%radix P n=x-1 := by
    rw [show x+radix P n-1=radix P n+(x-1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  refine ⟨z,straight_exec P X Y _ _ _,rfl,?_,?_⟩
  · intro j _ ok
    simp [z,calculate,setupList,Prim.eval,Data.write,show j≠16 by omega,show j≠18 by omega,
      show j≠19 by omega,show j≠22 by omega]
  · simp [z,calculate,setupList,Prim.eval,Op.eval,Data.write,h.start,h.size,h.depth,h.base.2.1,
      h.base.2.2,Nat.mod_eq_of_lt (by omega : a<radix P n),
      Nat.mod_eq_of_lt (by omega : a+m<radix P n),Nat.mod_eq_of_lt (by omega : 1<radix P n),
      ← two_mul,Nat.mod_eq_of_lt (by omega : 2*(2^digitDepth n)<radix P n),
      minus (a+m) (by omega) (by omega),minus (2*(2^digitDepth n)) (by omega) (by omega)]

theorem init_run (h : BinStart P s U V a b) (tape : ℕ → Fin (radix P n))
    (X Y : Fin n → ℝ) :
    ∃ z, Exec P X Y tape initLabels s (6+(4*m+2)) z ∧ Stable s z ∧
      Frame s z a m ∧ (∀ i : Fin m, z.mem (a+i.val)=1) ∧
      z.reg 19=a+m-1 ∧ z.reg 22=2*(2^digitDepth n)-1 ∧ z.reg 16=1 := by
  obtain ⟨u,eu,mem,keep,cur,last,endpt,key⟩ := setup_run h tape X Y
  let I := fun j y => Stable s y ∧ Frame s y a m ∧ (∀ i<j, y.mem (a+i)=1) ∧
    y.reg 22=2*(2^digitDepth n)-1 ∧ y.reg 16=1
  have room := h.fits
  have start : I 0 u := ⟨keep,fun i _ => congrFun mem i,fun _ hi => by omega,endpt,key⟩
  obtain ⟨r,z,run,low,high,_,stop,_,k,fr,done,e,f⟩ :=
    exec_range_bounds (cur:=18) (last:=19) (one:=1) (base:=a) (m:=m)
      P X Y (dropTape tape 6) u (.store 18 1) I (fun _ => 1) (fun _ => 1)
      (by decide) (by decide) (by have := h.pos;omega) (by omega) cur last (keep.base h.base).2.1 start
      (by
        intro j hj y w now lim one inv
        obtain ⟨stable,fm,filled,r22,r16⟩ := inv
        refine ⟨1,_,.prim (.store 18 1),le_rfl,le_rfl,now,lim,one,?_,?_,?_,r22,r16⟩
        · intro x hx ok;exact Eq.trans (if_neg (by omega : x≠18)) (stable x hx ok)
        · intro i hi
          simp [Prim.eval,Data.write,Data.store,now,show i≠a+j by omega,fm _ hi]
        · intro i hi
          simp only [Prim.eval,Data.write,Data.store,now,one]
          split
          · rfl
          · exact filled i (by omega))
  rw [rangeCost_const] at low high
  have eq : r=4*m+2 := by omega
  subst r
  exact ⟨z,.seq eu run,k,fr,fun i => done _ i.isLt,stop,e,f⟩

end XYSort.RAM.Paths
end

-- Solutions.DigitSave
section
namespace XYSort.RAM.Paths
open MS Endpt
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n}
theorem save_flags : ClockSafe (save t) ∧ ClockDeterministic (save t) := ⟨rfl,rfl⟩

def Outside (b m t : ℕ) (j : ℕ) := ∀ i : Fin m, j≠record b i+(2+t)

theorem Outside.before (i : Fin m) {l : ℕ} (lt : l<2+t) (ht : t<digitRounds) :
    Outside b m t (record b i+l) := by
  intro j eq
  have bound (x y : Fin m) (e : x.val<y.val) :
      record b x+(2+digitRounds) ≤ record b y := by
    unfold record
    rw [add_assoc,← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _
  rcases lt_trichotomy i.val j.val with h|h|h
  · have := bound i j h;omega
  · obtain rfl := Fin.ext h;omega
  · have := bound j i h;omega

theorem other_record {i j : Fin m} (ne : i≠j) :
    record b i+(2+t) ≠ record b j+(2+t) :=
  fun e => ne (record_inj m b (Nat.add_right_cancel e))

theorem Outside.right {j : ℕ} (ht : t<digitRounds) (hj : b+(2+digitRounds)*m≤j) :
    Outside b m t j := by
  intro i e
  have := record_bounds (b:=b) i (2+t) (by omega)
  omega

set_option maxHeartbeats 900000 in
theorem save_step (h : BinStart P s U V a b) (ht : t<digitRounds)
    (tape : ℕ → Fin (radix P n)) (X Y : Fin n → ℝ) (i : Fin m)
    (cur : s.reg 18=a+i.val) (fit : s.mem (a+i.val)<radix P n) :
    ∃ z, Exec P X Y tape (straight (saveList t)) s 6 z ∧
      (∀ j, j≠7 → j≠8 → z.reg j=s.reg j) ∧
      ∀ j, z.mem j=if j=record b i+(2+t) then s.mem (a+i.val) else s.mem j := by
  have := record_bounds (b:=b) i (2+t) (by omega)
  have := h.room
  have := h.fits
  refine ⟨_,straight_exec P X Y (saveList t) tape s,?_,?_⟩
  · intro j j7 j8
    simp [calculate,saveList,Data.write,Prim.eval,Data.store,j7,j8]
  · intro j
    simp [calculate,saveList,Data.write,Prim.eval,Data.store,cur,h.size,Op.eval,
      show a+i.val+m=a+m+i.val by omega,Nat.mod_eq_of_lt (by omega : a+m+i.val<radix P n),
      h.pointers,Nat.mod_eq_of_lt (by omega : record b i < radix P n),
      Nat.mod_eq_of_lt (by omega : 2+t<radix P n),Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (by omega : record b i+(2+t)<radix P n)]

set_option maxHeartbeats 1400000 in
theorem save_run (h : BinStart P s U V a b) (ht : t<digitRounds)
    (tape : ℕ → Fin (radix P n)) (X Y : Fin n → ℝ) (last : s.reg 19=a+m-1)
    (fit : ∀ i : Fin m, s.mem (a+i.val)<radix P n) :
    ∃ z, Exec P X Y tape (save t) s (1+(9*m+2)) z ∧ Stable s z ∧
      (∀ j, Outside b m t j → z.mem j=s.mem j) ∧
      ∀ i : Fin m, z.mem (record b i+(2+t))=s.mem (a+i.val) := by
  let I := fun j z => Stable s z ∧ (∀ l, Outside b m t l → z.mem l=s.mem l) ∧
    ∀ i : Fin m, i.val<j → z.mem (record b i+(2+t))=s.mem (a+i.val)
  let u := s.write (radix P n) 18 (s.reg 20+s.reg 9)
  have room := h.room
  have enough := h.fits
  have cur : u.reg 18=a := by
    simp [u,Data.write,h.start,h.base.2.2,Nat.mod_eq_of_lt (by omega : a<radix P n)]
  have init : I 0 u := ⟨fun l _ ok => if_neg (by omega),fun _ _ => rfl,fun _ hi => by omega⟩
  obtain ⟨r,z,run,low,high,_,_,_,hold,frame,out⟩ :=
    exec_range_bounds (cur:=18) (last:=19) (one:=1) (base:=a) (m:=m)
      P X Y (dropTape tape 1) u (straight (saveList t)) I (fun _ => 6) (fun _ => 6)
      (by decide) (by decide) (by have := h.pos;omega) (by omega) cur last h.base.2.1 init
      (by
        intro j hj y w now lim one inv
        obtain ⟨keep,mem,stored⟩ := inv
        let i : Fin m := ⟨j,hj⟩
        have bstart := h.transfer keep (fun x => mem _ (Outside.right ht (by omega)))
          (fun x l hl => mem _ (Outside.before x (by omega) ht))
        have src := mem (a+i.val) (Outside.right ht (by omega))
        obtain ⟨v,ev,k,mv⟩ := save_step bstart ht w X Y i now (src.trans_lt (fit i))
        refine ⟨6,v,ev,le_rfl,le_rfl,(k 18 (by decide) (by decide)).trans now,
          (k 19 (by decide) (by decide)).trans lim,(k 1 (by decide) (by decide)).trans one,
          fun l hl ok => Eq.trans (if_neg (by omega : l≠18))
            ((k l (by omega) (by omega)).trans (keep l hl ok)),?_,?_⟩
        · intro l hl
          change v.mem l=_
          rw [mv,if_neg (hl i),mem l hl]
        · intro x hx
          change v.mem _=_
          rw [mv]
          by_cases eq : x=i
          · subst x;rw [if_pos rfl,src]
          · have : x.val≠j := fun h => eq (Fin.ext h)
            rw [if_neg (other_record eq),stored x (by omega)])
  rw [rangeCost_const] at low high
  have eq : r=9*m+2 := by omega
  subst r
  exact ⟨z,.seq (.prim (.bin 18 .add 20 9)) run,hold,frame,fun i => out i i.isLt⟩

end XYSort.RAM.Paths
end

-- Solutions.DigitRound
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n} {ε w : ℝ}
theorem round_flags : ClockSafe (execRound t) ∧ ClockDeterministic (execRound t) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨init_flags.1,Bool.and_eq_true_iff.mpr ⟨heap_flags.1,save_flags.1⟩⟩,
   Bool.and_eq_true_iff.mpr ⟨init_flags.2,Bool.and_eq_true_iff.mpr ⟨heap_flags.2,save_flags.2⟩⟩⟩

theorem time_round {K r : ℕ} (hm : 0<m) (hk : 0<K) (hr : r ≤ heapCost t m K) :
    6+(4*m+2)+(r+(1+(9*m+2))) ≤ roundCharge t*K*m := by
  have h := Nat.mul_le_mul_left (nodeCost t m+3) (Nat.sub_le (2*K) 1)
  unfold heapCost at hr
  unfold nodeCost peakTime sweepCost at h hr
  unfold roundCharge
  have h1 : m ≤ K*m := Nat.le_mul_of_pos_left _ hk
  have h2 : K ≤ K*m := Nat.le_mul_of_pos_right _ hm
  nlinarith [Nat.zero_le (queryCost t*K*m)]

set_option maxHeartbeats 1650000 in
theorem round_run (h : BinStart P s U V a b) (ht : t<digitRounds)
    (tape : ℕ → Fin (radix P n)) (hn : 3 ≤ n) (cap : queryArity*n^2 < radix P n)
    (pert : Perturbation X Y queryArity ε) (rep : ℕ → Fin m → Fin m)
    (links : ∀ j<t, ∀ i, s.mem (record b i+(2+j))=record b (rep j i)) (pos : 0 ≤ w) :
    let R := residual (gapsAt U V (perturbX X ε) (perturbY Y ε)) rep t
    (∀ i j, R i-R j ≤ w) →
    ∃ r ≤ roundCharge t*(2^digitDepth n)*m, ∃ z, Exec P X Y tape (execRound t) s r z ∧
      Stable s z ∧ (∀ j, (j<a ∨ a+m≤j) → Outside b m t j → z.mem j=s.mem j) ∧
      ∃ g : Fin m → Fin m, (univ.image g).card ≤ min m (2^digitDepth n) ∧
        ∀ i, z.mem (record b i+(2+t))=record b (g i) ∧
          0 ≤ R i-R (g i) ∧ R i-R (g i) ≤ w/(2:ℝ)^digitDepth n := by
  intro R width
  have room := h.room
  have fits := h.fits
  have sep := h.sep
  have hp : 0<2^digitDepth n := by positivity
  have high (i : Fin m) : 2*(2^digitDepth n) ≤ record b i := by unfold record;omega
  have low (i : Fin m) : record b i+1+t < a := by
    have := record_bounds (b:=b) i (1+t) (by omega)
    omega
  let C : Context P X Y m t :=
    ⟨U,V,record b,rep,ε,fun i => by have := high i;omega,hn,cap,pert,ht⟩
  obtain ⟨u,eu,k,f,init,last,stop,key⟩ := init_run h tape X Y
  have u0 := h.move k f
  have size : n^2 ≤ radix P n := (Nat.le_mul_of_pos_left _ (show 0<queryArity by
    unfold queryArity;exact Nat.add_pos_left (by decide) _)).trans cap.le
  have read : C.Readable u := by
    refine ⟨fun i => (low i).trans (by omega),size,u0.left,u0.right,?_⟩
    intro j hj i
    exact (f _ (Or.inl ((record_bounds i _ (by omega)).2.trans_le room))).trans (links j hj i)
  have v : View C a (fun _ => 1) u := by
    refine ⟨read,by omega,fun _ => by omega,init,?_⟩
    intro i
    rw [show a+i.val+m=a+m+i.val by omega]
    exact u0.pointers i
  let tape' := dropTape tape (6+(4*m+2))
  obtain ⟨r,hr,y,ey,keep,frame,g,card,spec⟩ :=
    heap_run v tape' u0.base h.pos_a ⟨u0.start,last,u0.size,key⟩ low u0.depth stop h.capacity
      (record_inj m b) high pos width
  have st : Stable u y := fun j hj ok => keep j hj (by omega)
  have y0 := u0.move st frame
  have fit (i : Fin m) : y.mem (a+i.val)<radix P n := by
    rw [(spec i).1]
    change record b (g i)<_
    have := low (g i)
    omega
  obtain ⟨z,ez,sk,sm,put⟩ := save_run y0 ht (dropTape tape' r) X Y
    ((keep 19 (by decide) (by decide)).trans last) fit
  refine ⟨_,time_round h.pos hp hr,z,.seq eu (.seq ey ez),k.trans (st.trans sk),
    fun j hj out => (sm j out).trans ((frame j hj).trans (f j hj)),g,card,?_⟩
  intro i
  refine ⟨(put i).trans (spec i).1,(spec i).2.1,?_⟩
  have hh := (spec i).2.2
  push_cast at hh
  exact hh

end XYSort.RAM.Paths
end

-- Solutions.DigitRounds
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n} {ε w : ℝ}
theorem rounds_flags (t : ℕ) : ClockSafe (rounds t) ∧ ClockDeterministic (rounds t) := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    exact ⟨Bool.and_eq_true_iff.mpr ⟨ih.1,round_flags.1⟩,
      Bool.and_eq_true_iff.mpr ⟨ih.2,round_flags.2⟩⟩

theorem residual_eq_before (δ : Fin m → ℝ) (rep : ℕ → Fin m → Fin m) (g : Fin m → Fin m)
    {j : ℕ} (hj : j≤t) : residual δ (Function.update rep t g) j = residual δ rep j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [residual,residual,ih (by omega),Function.update_of_ne (show j ≠ t by omega)]

def RecordFrame (s z : Data) (a b m : ℕ) :=
  ∀ j, (j<a ∨ a+m ≤ j) → (j<b ∨ b+(2+digitRounds)*m≤j) → z.mem j=s.mem j

structure Achieved (δ : Fin m → ℝ) (rep : ℕ → Fin m → Fin m) (w : ℝ)
    (b k t : ℕ) (z : Data) : Prop where
  links : ∀ j<t, ∀ i, z.mem (record b i+(2+j))=record b (rep j i)
  count : ∀ j<t, (univ.image (rep j)).card ≤ min m (2^k)
  width : ∀ i j, residual δ rep t i-residual δ rep t j ≤ w/((2:ℝ)^k)^t
  size : 0<t → ∀ i, 0 ≤ residual δ rep t i ∧ residual δ rep t i ≤ w/((2:ℝ)^k)^t

set_option maxHeartbeats 1200000 in
theorem achieved_succ {δ : Fin m → ℝ} {rep : ℕ → Fin m → Fin m} {g : Fin m → Fin m} {k : ℕ}
    (ht : t<digitRounds) (ha : b+(2+digitRounds)*m ≤ a)
    (prev : Achieved δ rep w b k t s)
    (fr : ∀ j, (j<a ∨ a+m≤j) → Outside b m t j → z.mem j=s.mem j)
    (num : (univ.image g).card ≤ min m (2^k))
    (out : ∀ i, z.mem (record b i+(2+t))=record b (g i) ∧
      0 ≤ residual δ rep t i-residual δ rep t (g i) ∧
      residual δ rep t i-residual δ rep t (g i) ≤ w/((2:ℝ)^k)^t/2^k) :
    Achieved δ (Function.update rep t g) w b k (t+1) z := by
  have bound (i : Fin m) : 0 ≤ residual δ (Function.update rep t g) (t+1) i ∧
      residual δ (Function.update rep t g) (t+1) i ≤ w/((2:ℝ)^k)^(t+1) := by
    rw [residual,residual_eq_before δ rep g le_rfl,Function.update_self,pow_succ,← div_div]
    exact (out i).2
  refine ⟨?_,?_,fun i j => (sub_le_self _ (bound j).1).trans (bound i).2,fun _ => bound⟩
  · intro j hj i
    by_cases e : j=t
    · subst j;rw [Function.update_self];exact (out i).1
    rw [Function.update_of_ne e]
    exact (fr _ (Or.inl ((record_bounds i _ (by omega)).2.trans_le ha))
      (Outside.before i (by omega) ht)).trans (prev.links j (by omega) i)
  · intro j hj
    by_cases e : j=t
    · subst j;rw [Function.update_self];exact num
    rw [Function.update_of_ne e]
    exact prev.count j (by omega)

end XYSort.RAM.Paths
end

-- Solutions.DigitFinish
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n} {ε w : ℝ}
set_option maxHeartbeats 1700000 in
theorem rounds_run (h : BinStart P s U V a b) (ht : t≤digitRounds)
    (tape : ℕ → Fin (radix P n)) (hn : 3 ≤ n) (cap : queryArity*n^2 < radix P n)
    (pert : Perturbation X Y queryArity ε) (pos : 0 ≤ w) :
    let δ := gapsAt U V (perturbX X ε) (perturbY Y ε)
    (∀ i j, δ i-δ j ≤ w) →
    ∃ r ≤ charge t*(2^digitDepth n)*m, ∃ z, Exec P X Y tape (rounds t) s r z ∧
      Stable s z ∧ RecordFrame s z a b m ∧ BinStart P z U V a b ∧
      ∃ rep, Achieved δ rep w b (digitDepth n) t z := by
  intro δ width
  induction t with
  | zero =>
    refine ⟨0,Nat.zero_le _,s,.skip,fun _ _ _ => rfl,fun _ _ _ => rfl,h,fun _ => id,
      fun _ hj => by omega,fun _ hj => by omega,?_,fun ht => by omega⟩
    simpa only [residual,pow_zero,div_one] using width
  | succ t ih =>
    obtain ⟨r,hr,y,ey,k,frame,h0,rep,ok⟩ := ih (by omega)
    have ht' : t<digitRounds := ht
    obtain ⟨u,hu,z,ez,keep,fr,g,num,out⟩ :=
      round_run h0 ht' (dropTape tape r) hn cap pert rep ok.links
        (show 0 ≤ w/((2:ℝ)^digitDepth n)^t by positivity) ok.width
    have room := h.room
    refine ⟨r+u,?_,z,.seq ey ez,k.trans keep,?_,?_,_,
      achieved_succ ht' room ok fr num out⟩
    · rw [charge,add_mul,add_mul];exact Nat.add_le_add hr hu
    · intro j hj other
      refine (fr j hj ?_).trans (frame j hj other)
      rcases other with hj|hj
      · intro i e
        have := record_bounds (b:=b) i (2+t) (by omega)
        omega
      · exact Outside.right ht' hj
    · refine h0.transfer keep (fun i => fr _ (Or.inr (by omega)) (Outside.right ht' (by omega))) ?_
      intro i l hl
      exact fr _ (Or.inl ((record_bounds i _ (by omega)).2.trans_le room))
        (Outside.before i (by omega) ht')

theorem digits_correct : BinSpec (rounds digitRounds) (charge digitRounds) := by
  refine ⟨(rounds_flags _).1,(rounds_flags _).2,?_⟩
  intro n m P X Y tape s U V a b ε w hn cap pert h δ pos width
  obtain ⟨r,hr,z,ez,k,fr,_,rep,ok⟩ := rounds_run h (le_refl digitRounds) tape hn cap pert pos width
  exact ⟨r,hr,z,ez,fun j hj ok => k j hj (by omega),fr,rep,ok.links,ok.count,ok.size (by decide)⟩

end XYSort.RAM.Paths
end

-- Solutions.BinCutPrep
section
namespace XYSort.RAM.Bins
open MS Finset
set_option exponentiation.threshold 1100
variable {n M q : ℕ} {P : Program} {s z : Data} {good J F : Finset (Fin M)}
    {δ : Fin M → ℝ} {L : Layout (enumTimes F) δ}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ}
theorem prep_safe : ClockSafe prep := rfl

theorem prep_det : ClockDeterministic prep := rfl

end XYSort.RAM.Bins
end

-- Solutions.BinReady
section
namespace XYSort.RAM.Bins
open MS Finset Endpt GapQueries Blocks
set_option exponentiation.threshold 1100
variable {n M q : ℕ} {P : Program} {s z : Data} {good J G F : Finset (Fin M)}
    {δ : Fin M → ℝ} {L : Layout (enumTimes F) δ}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ}
    {U V : Fin M → Cell n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {g : Fin M → Fin q → ℤ} {c : Fin M → ↥(G∪J) → ℤ} {u : Fin q → ℝ}
theorem solveAux_safe {body : Cmd} (h : ClockSafe body) : ClockSafe (solveAux body) :=
  Bool.and_eq_true_iff.mpr ⟨pipeline_safe h,
    Bool.and_eq_true_iff.mpr ⟨prep_safe,Cut.choose_safe⟩⟩

theorem solveAux_det {body : Cmd} (h : ClockDeterministic body) : ClockDeterministic (solveAux body) :=
  Bool.and_eq_true_iff.mpr ⟨pipeline_det h,
    Bool.and_eq_true_iff.mpr ⟨prep_det,Cut.choose_det⟩⟩

theorem solve_safe : ClockSafe solve :=
  solveAux_safe (body:=Paths.rounds digitRounds) Paths.digits_correct.1

theorem solve_det : ClockDeterministic solve :=
  solveAux_det (body:=Paths.rounds digitRounds) Paths.digits_correct.2.1

end XYSort.RAM.Bins
end

-- Solutions.GramPlan
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed
set_option exponentiation.threshold 1100
variable {n M K W q : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program}
theorem formPlan_safe : ClockSafe formPlan :=
  Bool.and_eq_true_iff.mpr ⟨Gram.safe,Bins.solve_safe⟩

theorem formPlan_det : ClockDeterministic formPlan :=
  Bool.and_eq_true_iff.mpr ⟨Gram.det,Bins.solve_det⟩

end XYSort.RAM.Request
end

-- Solutions.GramDirect
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Finset Signed Gap.OpMap Matrix WLS
variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {L : Vertex n → Fin q → ℤ} {J : Finset (Fin M)}
noncomputable section
theorem direct_clean (S : Fast.Scheme) (K : ℕ) : Clean (direct S K) :=
  Clean.seq ⟨place_safe _ _,place_det _ _⟩ ((compute_clean _ _).seq
    (Clean.seq ⟨PJ.GP.target_safe _ _,PJ.GP.target_det _ _⟩ ⟨rfl,rfl⟩))

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramRank
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Finset Signed Gap.OpMap Matrix WLS
variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {L : Vertex n → Fin q → ℤ} {J : Finset (Fin M)}
noncomputable section
theorem splitRank_clean (S : Fast.Scheme) (K : ℕ) : Clean (splitRank S K) :=
  Clean.seq ⟨rfl,rfl⟩ ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(direct_clean _ _).1⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,(direct_clean _ _).2⟩⟩⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramRate
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch FM.Multi Finset
noncomputable section
variable {C : Arena} {n a l j h i R p d k B t L : ℕ}
def per (C : Arena) (l : ℕ) := runtime C (Schur.depth l) l + 3*Stack.inside C l+60

def overhead (C : Arena) (k : ℕ) := 3+setupTime C k+2+2+rebuildCost C k+(mulTime C k+mapTime C k)

theorem accounting (C : Arena) (l : ℕ) :
    groupCost C l ≤ per C l ∧ oneCost C l+12 ≤ per C l+per C 1 ∧ overhead C l ≤ per C l := by
  unfold per overhead groupCost oneCost rebuildCost accCost launchCost invertTime setupTime
    Stack.inside mulTime mapTime
  omega

theorem factor_nonneg (C : Arena) (t : ℕ) : 0≤factor C.S C.K t := by unfold factor;positivity

theorem per_rate (C : Arena) (hk : 8^t≤C.K) (ht : 0<t) (hl : 0<L)
    (hm : C.m=Fast.depth C.K L) (ho : 0<l) :
    (per C l:ℝ) ≤ factor C.S C.K t*(L:ℝ)^exponent t*(l:ℝ)^(12/5:ℝ) := by
  have h4 := (Nat.pow_le_pow_left (show 4≤8 by decide) t).trans hk
  have k : 2≤C.K := (show 2≤8 by decide).trans ((Nat.le_self_pow ht.ne' 8).trans hk)
  have rate := scheme_bound C.S
  have cost := runtime_rate C (by norm_num : (2:ℝ)≤12/5) rate hk ht hl hm ho
    (Nat.le_pow_clog (by decide : 1<2) l)
  have node : ((3*Stack.inside C l+60:ℕ):ℝ) ≤
      200*rateCost C.S C.K (12/5) t*(L:ℝ)^exponent t*(l:ℝ)^(12/5:ℝ) := by
    apply (Nat.cast_le.mpr (node_charge C k ho)).trans
    rw [Nat.cast_mul,hm]
    apply (mul_le_mul_of_nonneg_left
      (charge_rate_of C.S (by norm_num : (0:ℝ)≤12/5) rate h4 ht ho hl) (Nat.cast_nonneg 200)).trans_eq
    unfold exponent
    push_cast
    ring
  rw [per,add_assoc,Nat.cast_add]
  apply (add_le_add cost node).trans
  rw [factor,add_mul,add_mul]
  gcongr <;> exact le_abs_self _

theorem per_mono {x : ℕ} {F : ℝ} (hf : 0≤F)
    (bound : ∀ m : ℕ, 0<m → (per C m:ℝ)≤F*(m:ℝ)^(12/5:ℝ)) (hx : 0<x) (le : x≤l) :
    (per C x:ℝ)≤F*(l:ℝ)^(12/5:ℝ) := by
  apply (bound x hx).trans
  gcongr

theorem all_rate {F : ℝ} (hf : 0≤F) (hk : 0<k) (hb : 0<B)
    (bound : ∀ m : ℕ, 0<m → (per C m:ℝ)≤F*(m:ℝ)^(12/5:ℝ)) :
    (duration C k B : ℝ) ≤
    ((groups k 0 B:ℝ)+1)*(F*(k:ℝ)^(12/5:ℝ)) + (k:ℝ)*(2*(F*(B:ℝ)^(12/5:ℝ))) := by
  have large_le : (large C k:ℝ) ≤ F*(k:ℝ)^(12/5:ℝ) := by
    obtain ⟨m,hm,e⟩ := exists_mem_eq_sup (s:=Icc 1 k) (nonempty_Icc.mpr hk) (groupCost C)
    unfold large;rw [e]
    exact (Nat.cast_le.mpr (accounting C m).1).trans (per_mono hf bound
      (mem_Icc.mp hm).1 (mem_Icc.mp hm).2)
  have small_le : (small C B:ℝ)+12 ≤ 2*(F*(B:ℝ)^(12/5:ℝ)) := by
    obtain ⟨m,hm,e⟩ := exists_mem_eq_sup (s:=Icc 1 B) (nonempty_Icc.mpr hb) (oneCost C)
    unfold small;rw [e,two_mul]
    have cost := (accounting C m).2.1
    have le : (oneCost C m:ℝ)+12 ≤ (per C m:ℝ)+per C 1 := by exact_mod_cast cost
    exact le.trans (add_le_add (per_mono hf bound (mem_Icc.mp hm).1 (mem_Icc.mp hm).2)
      (per_mono hf bound (by decide) hb))
  have oh := (Nat.cast_le.mpr (accounting C k).2.2).trans (bound k hk)
  have eq : duration C k B=groups k 0 B*large C k+overhead C k+k*(small C B+12) := by
    unfold duration detCost fuel overhead;rw [Nat.sub_zero];omega
  rw [eq,add_mul,one_mul]
  push_cast
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left large_le (by positivity)) oh)
    (mul_le_mul_of_nonneg_left small_le (by positivity))

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramPad
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch FM.Multi Filter Cross
noncomputable section
variable {C : Arena} {n k B : ℕ}
set_option exponentiation.threshold 1000
theorem chunk_size (hn : 2^300≤n) :
    (n:ℝ)^(3/10:ℝ) ≤ (chunk n:ℝ) ∧ (chunk n:ℝ) ≤ (n:ℝ)^(31/100:ℝ) := by
  have hn' : 16≤n := (by decide : 16≤2^300).trans hn
  obtain ⟨hp,lo,hi,_⟩ := rootCeil_bounds hn' (show 8≤10 by decide)
  have tenth : (rootCeil n 10)^10 ≤ 2^10*n := by
    by_cases small : rootCeil n 10≤2
    · exact (Nat.pow_le_pow_left small _).trans (Nat.le_mul_of_pos_right _ (by omega))
    exact (Nat.pow_le_pow_left (show rootCeil n 10≤2*(rootCeil n 10-1) by omega) 10).trans
      (by rw [mul_pow];exact Nat.mul_le_mul_left _ hi.le)
  have u : chunk n^100 ≤ n^31 := by
    calc
      _ = ((rootCeil n 10)^10)^30 := by unfold chunk;rw [←pow_mul,←pow_mul]
      _ ≤ (2^10*n)^30 := Nat.pow_le_pow_left tenth _
      _ = 2^300*n^30 := by rw [mul_pow,← pow_mul]
      _ ≤ n*n^30 := Nat.mul_le_mul_right _ hn
      _ = _ := (pow_succ' n 30).symm
  have v : n^3 ≤ chunk n^10 := by
    unfold chunk
    rw [←pow_mul,Nat.mul_comm 3,pow_mul]
    exact Nat.pow_le_pow_left lo _
  refine ⟨?_,by simpa using Fast.power_ratio (by decide : 0<100) u⟩
  apply le_of_pow_le_pow_left₀ (show (10:ℕ)≠0 by decide) (by positivity)
  rw [←Real.rpow_mul_natCast (by positivity),show (3/10:ℝ)*(↑(10:ℕ))=↑(3:ℕ) by norm_num,
    Real.rpow_natCast]
  exact_mod_cast v

theorem groups_rate (hn : 2^300≤n) (hk : (k:ℝ) ≤ (n:ℝ)^(51/100:ℝ)) :
    (groups k 0 (chunk n):ℝ)+1 ≤ 3*(n:ℝ)^(21/100:ℝ) := by
  have hn' : 16≤n := (by decide : 16≤2^300).trans hn
  have hpos : 0<chunk n := Nat.pow_pos (rootCeil_bounds hn' (by decide : 8≤10)).1
  have lo := (chunk_size hn).1
  have mul : groups k 0 (chunk n)*chunk n ≤ k+chunk n :=
    (Nat.div_mul_le_self _ _).trans (by omega)
  have h : (groups k 0 (chunk n):ℝ) ≤ (n:ℝ)^(21/100:ℝ)+1 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<chunk n)
    rw [add_mul,one_mul]
    have e : (n:ℝ)^(21/100:ℝ)*(n:ℝ)^(3/10:ℝ)=(n:ℝ)^(51/100:ℝ) := by
      rw [←Real.rpow_add (by positivity)];norm_num
    have first := (mul_le_mul_of_nonneg_left lo (by positivity : 0≤(n:ℝ)^(21/100:ℝ)))
    rw [e] at first
    exact (show (groups k 0 (chunk n):ℝ)*chunk n≤k+chunk n by exact_mod_cast mul).trans
      (add_le_add (hk.trans first) le_rfl)
  have one : (1:ℝ) ≤ (n:ℝ)^(21/100:ℝ) := Real.one_le_rpow
    (by exact_mod_cast (show 1≤n by omega)) (by norm_num)
  linarith

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramTime
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch FM.Multi Filter Cross
noncomputable section
variable {C : Arena} {n k q B L K : ℕ}
private theorem power_bound {u v : ℝ} (hn : 1≤n)
    (le : u + (51/100:ℝ)*exponent 100 + v*(12/5:ℝ) ≤ 2) :
    (n:ℝ)^u*((n:ℝ)^(51/100:ℝ))^exponent 100*((n:ℝ)^v)^(12/5:ℝ) ≤ (n:ℝ)^2 := by
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  rw [← Real.rpow_mul pos.le,←Real.rpow_mul pos.le,←Real.rpow_add pos,←Real.rpow_add pos]
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) le).trans_eq
    (by norm_num)

set_option exponentiation.threshold 1100
set_option maxHeartbeats 1600000 in
theorem duration_le (hn : 2^300 ≤ n) (hk : 0<k) (bound : (k:ℝ)≤(n:ℝ)^(51/100:ℝ))
    (hk' : 8^100≤C.K) (hl : 0<L)
    (len : (L:ℝ) ≤ (n:ℝ)^(51/100:ℝ)) (hm : C.m=Fast.depth C.K L) :
    duration C k (chunk n) ≤ gramFactor C.S C.K*n^2 := by
  let F := factor C.S C.K 100
  have hf : 0≤F := factor_nonneg _ _
  have hn' : 16≤n := (by decide : 16≤2^300).trans hn
  have hp : 0<chunk n := Nat.pow_pos (rootCeil_bounds hn' (by decide : 8≤10)).1
  have hp' : 0≤exponent 100 := by unfold exponent;positivity
  have rate : ∀ m : ℕ, 0<m → (per C m:ℝ) ≤
      F*((n:ℝ)^(51/100:ℝ))^exponent 100*(m:ℝ)^(12/5:ℝ) := by
    intro m pos
    apply (per_rate C hk' (by decide) hl hm pos).trans
    change F * _ * _ ≤ _
    gcongr
  have total := all_rate (by positivity) hk hp rate
  have bound₁ := groups_rate hn bound
  have bound₂ := (chunk_size hn).2
  have big := power_bound (n:=n) (u:=21/100) (v:=51/100) (by omega) (by unfold exponent;norm_num)
  have little := power_bound (n:=n) (u:=51/100) (v:=31/100) (by omega) (by unfold exponent;norm_num)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply total.trans
  let N := (n:ℝ)
  let D := F*(N^(51/100:ℝ))^exponent 100
  have hd : 0≤D := by unfold D N;positivity
  calc
    _ ≤ 3*N^(21/100:ℝ)*(D*(N^(51/100:ℝ))^(12/5:ℝ))+
        N^(51/100:ℝ)*(2*(D*(N^(31/100:ℝ))^(12/5:ℝ))) := by
      dsimp only [D,N]
      gcongr
    _ ≤ 3*F*N^2+2*F*N^2 := by
      have b := mul_le_mul_of_nonneg_left big (show (0:ℝ)≤3*F by positivity)
      have c := mul_le_mul_of_nonneg_left little (show (0:ℝ)≤2*F by positivity)
      dsimp only [D,N]
      linarith only [b,c]
    _ = (5*F)*N^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

theorem duration_eventual (S : Fast.Scheme) (K : ℕ) (base : 8^100≤K) :
    ∀ᶠ n : ℕ in atTop, ∀ q k, q≤sourceLimit n → 0<k → k≤q →
      duration (arena S K n q k) k (chunk n) ≤ gramFactor S K*n^2 := by
  have hk : 2≤K := (by decide : 2≤8^100).trans base
  filter_upwards [source_51,length_51 K hk,eventually_ge_atTop (2^300)] with n size len hn
  intro q k hq pos le
  have b := (show (k:ℝ) ≤ sourceLimit n by exact_mod_cast le.trans hq).trans size
  have l : (lengthBits n q k:ℝ) ≤ (n:ℝ)^(51/100:ℝ) :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega : 0<K))).trans (len q k hq pos le)
  exact duration_le (C:=arena S K n q k) hn pos b base (by unfold lengthBits;omega) l rfl

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramPricing
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Filter Cross
noncomputable section
variable {C : Arena} {n k q w L K M : ℕ}
theorem sublinear (hn : 1≤n) (h : (q:ℝ)≤(n:ℝ)^(51/100:ℝ)) : q≤n ∧ q^3≤n^2 := by
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  constructor
  · have up := Real.rpow_le_rpow_of_exponent_le one (by norm_num : (51/100:ℝ)≤1)
    rw [Real.rpow_one] at up
    exact_mod_cast h.trans up
  · have le := pow_le_pow_left₀ (by positivity) h 3
    rw [←Real.rpow_mul_natCast (by positivity)] at le
    have e := le.trans (Real.rpow_le_rpow_of_exponent_le one
      (by norm_num : (51/100:ℝ)*(↑(3:ℕ))≤↑(2:ℕ)))
    rw [Real.rpow_natCast] at e
    exact_mod_cast e

theorem place_le (hn : 1≤n) (hk : k≤q) (hq : (q:ℝ)≤(n:ℝ)^(51/100:ℝ))
    (hw : (w:ℝ)≤(n:ℝ)^(51/100:ℝ)) : placeTime n k q w ≤ 100000*n^2 := by
  let x := max q w
  have hx : (x:ℝ)≤(n:ℝ)^(51/100:ℝ) := by dsimp [x];rw [Nat.cast_max];exact max_le hq hw
  obtain ⟨size,cube⟩ := sublinear hn hx
  have kx : k≤x := hk.trans (le_max_left _ _)
  have qx : q≤x := le_max_left _ _
  have wx : w≤x := le_max_right _ _
  have hn2 : n≤n^2 := Nat.le_self_pow (by decide) _
  have sqk : k^2≤n^2 := Nat.pow_le_pow_left (kx.trans size) _
  have sm : k*q≤n^2 := by rw [pow_two n];exact Nat.mul_le_mul (kx.trans size) (qx.trans size)
  have km : n*k≤n^2 := by rw [pow_two n];exact Nat.mul_le_mul_left _ (kx.trans size)
  have t1 : k^2*q≤n^2 := le_trans (b:=x^3) (by rw [pow_succ x 2];gcongr) cube
  have t2 : k^2*w≤n^2 := le_trans (b:=x^3) (by rw [pow_succ x 2];gcongr) cube
  have t3 : k*q*w≤n^2 := le_trans (b:=x^3) (by rw [pow_succ x 2,pow_two];gcongr) cube
  unfold placeTime PJ.GP.buildTime Gap.OpMap.rawPCost Gap.OpMap.oracleCost PJ.GP.launchTime
    PJ.GP.gramTime PJ.GP.marshalTime PJ.GP.encodeTime PJ.tabTime PJ.GP.dotTime
  ring_nf at *
  omega

theorem target_le (C : Arena) (hn : 1≤n) (hq : (q:ℝ)≤(n:ℝ)^(51/100:ℝ))
    (hk : 8^100≤C.K) (pos : 0<q) (hl : 0<L)
    (len : (L:ℝ)≤(n:ℝ)^(51/100:ℝ)) (hm : C.m=Fast.depth C.K L) :
    PJ.GP.targetTime C.S C.K C.m q ≤ gramFactor C.S C.K*n^2 := by
  have base : PJ.GP.targetTime C.S C.K C.m q ≤ per C q := by
    unfold PJ.GP.targetTime per Stack.inside Arena.d
    omega
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have hf := factor_nonneg C 100
  have hh : 0≤exponent 100 := by unfold exponent;positivity
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply ((Nat.cast_le.mpr base).trans (per_rate C hk (by decide) hl hm pos)).trans
  let F := factor C.S C.K 100
  have e : F≤(gramFactor C.S C.K:ℝ) := (show F≤5*F by unfold F;linarith).trans (Nat.le_ceil _)
  calc
    _ ≤ F*((n:ℝ)^(51/100:ℝ))^exponent 100*((n:ℝ)^(51/100:ℝ))^(12/5:ℝ) := by
      unfold F;gcongr
    _ ≤ _ := by
      rw [mul_assoc,← Real.rpow_mul (by positivity),←Real.rpow_mul (by positivity),
        ←Real.rpow_add (by positivity)]
      have b := Real.rpow_le_rpow_of_exponent_le one
        (by unfold exponent;norm_num :
          (51/100:ℝ)*exponent 100+51/100*(12/5) ≤ ↑(2:ℕ))
      rw [Real.rpow_natCast] at b
      exact mul_le_mul e b (by positivity) (hf.trans e)

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramPriced
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Filter Cross
noncomputable section
theorem direct_rate (S : Fast.Scheme) (K : ℕ) (hk : 8^100≤K) :
    ∀ᶠ n : ℕ in atTop, ∀ q k, q≤sourceLimit n → 0<k → k≤q →
      directTime (arena S K n q k) n k q ≤ directFactor S K*n^2 ∧
      (k+1)*(arena S K n q k).q ≤ 2*n^2 := by
  have base : 2≤K := (by decide : 2≤8^100).trans hk
  filter_upwards [duration_eventual S K hk,source_51,width_51 S K base,length_51 K base,
    eventually_ge_atTop 2] with n dur src wid len hn
  intro q k hq pos le
  let C := arena S K n q k
  have qbound : (q:ℝ)≤(n:ℝ)^(51/100:ℝ) := (Nat.cast_le.mpr hq).trans src
  have wbound : (C.q:ℝ)≤(n:ℝ)^(51/100:ℝ) := wid q k hq pos le
  have l : (lengthBits n q k:ℝ) ≤ (n:ℝ)^(51/100:ℝ) :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega : 0<K))).trans (len q k hq pos le)
  have u := place_le (by omega) le qbound wbound
  have v := dur q k hq pos le
  have t := target_le C (by omega) qbound hk (by omega)
    (by unfold lengthBits;omega : 0<lengthBits n q k) l rfl
  have small := (sublinear (by omega) qbound).1
  have wsmall := (sublinear (by omega) wbound).1
  constructor
  · change directTime C _ _ _ ≤ _
    have ht : PJ.GP.targetTime C.S C.K C.m q ≤ gramFactor S K*n^2 := t
    have hv : duration C k (chunk n) ≤ gramFactor S K*n^2 := v
    have pn : n≤n^2 := Nat.le_self_pow (by decide) _
    unfold directTime directFactor
    rw [add_mul,mul_assoc 2]
    omega
  · change (k+1)*C.q ≤ _
    rw [pow_two,← mul_assoc]
    exact Nat.mul_le_mul (by omega) wsmall

end
end XYSort.RAM.FP.GB
end

-- Solutions.ColSample
section
namespace XYSort.RAM.Cut.Columns
open MS Blocks Finset Filter
variable {M n k : ℕ} {G : Type} {good : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {A : Plan M G} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k}
    {e : Order A n} {s : Data}
set_option exponentiation.threshold 1100
theorem draw_eventual : ∀ᶠ n : ℕ in atTop, DrawOK n := by
  filter_upwards [BlockDraw.eventually_bounds,all_block_samples,eventually_ge_atTop 16] with n fit gen hn
  refine ⟨fit,?_⟩
  intro M D P Q hm red
  have hH := (digit_params hn).1
  obtain ⟨bad,bound,ok⟩ := gen D.ℓ (Hpar n) (red.number.trans hm) hH D.m D.q
    red.positive (red.size.trans hm) red.colpos D.mat
  refine ⟨bad,bound,?_⟩
  intro y hy x few
  have le : Hpar n * (∑ i, (D.errors x i).card) ≤ M :=
    (ok y hy (fun i j => (x i j : ℝ)) few).trans red.size
  rw [Nat.mul_comm] at le
  exact (Nat.le_div_iff_mul_le hH).mpr le

end XYSort.RAM.Cut.Columns
end

-- Solutions.GramPhase
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Cross GapQueries Endpt
set_option exponentiation.threshold 1100
theorem buildPlan_clean (S : Fast.Scheme) (K : ℕ) : WLS.Clean (buildPlan S K) :=
  (splitRank_clean _ _).seq (WLS.Clean.seq ⟨rfl,rfl⟩ ⟨Request.formPlan_safe,Request.formPlan_det⟩)

theorem Phase.eventual (S : Fast.Scheme) (K : ℕ) (hk : 8^100≤K) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : Program), capFactor S K≤U.factor → Phase S K n U := by
  filter_upwards [initSpace S K ((by decide : 2≤8^100).trans hk),direct_rate S K hk,
    eventually_ge_atTop (2^1000),eventually_ge_atTop S.n,eventually_ge_atTop queryArity,
    Gap.matching_bound_eventual,Cut.window_eventual,source_two_le,Cut.Columns.draw_eventual,
    eventually_polylog 100000 2 (by decide)] with n go rate hn nb ar hc win hs dr work
  intro U hf
  have cap : 70≤U.factor := (le_max_left _ _).trans hf
  have radix' := radix_power_lt U n (by omega : 11≤U.factor+1)
  have budget := Nat.mul_le_mul_right (ell n^2) (by decide : 10≤100000)
  refine ⟨hn,hf,radix',nb,hc,win,hs,?_,dr,BlockDraw.space_of (by omega) cap (budget.trans work),
    go U hf,rate,work⟩
  have e := Nat.mul_le_mul_right (n^2) ar
  rw [show n*n^2=n^3 by ring] at e
  exact e.trans_lt (radix_power_lt U n (by omega))

theorem Phase.big (h : Phase S K n U) : 5000≤n := (by decide : 5000 ≤ 2^1000).trans h.hn

theorem Phase.order (h : Phase S K n U) (hq : q≤sourceLimit n) (dim : k≤q) :
    let W := fullWidth S K n q k
    (k+1)*W≤2*n^2 ∧ 200*(q+1)*ell n+32≤W ∧
    300*n^5+(k+1)*W<radix U n ∧ splitTime S K n q k≤12+directFactor S K*n^2 := by
  intro W
  have src := hq.trans h.few
  have hn := h.big
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  have cap := h.cap
  by_cases hk : k=0
  · subst k
    have eq : W=n^2 := if_pos rfl
    have pos : 1≤ell n := Nat.clog_pos (by decide) (by omega)
    have sq : ell n≤ell n^2 := Nat.le_self_pow (by decide) _
    have limit := (Nat.mul_le_mul_left 100000 sq).trans h.small
    have a := Nat.mul_le_mul (by omega : 200*(q+1)≤1000*n) (le_refl (ell n))
    have b := Nat.mul_le_mul_left n limit
    rw [show n*(100000*ell n)=100*(1000*n*ell n) by ring,show n*n=n^2 by ring] at b
    rw [eq,zero_add,one_mul]
    refine ⟨by omega,by omega,by omega,?_⟩
    simp [splitTime]
  · have ⟨time,width⟩ := h.rate _ _ hq (by omega) dim
    have wide := (h.init src (by omega : 0<k) dim).wide
    rw [show W=(arena S K n q k).q from if_neg hk]
    refine ⟨width,wide,by omega,?_⟩
    rw [splitTime,if_neg hk]
    exact Nat.add_le_add_left time _

end XYSort.RAM.FP.GB
end

-- Solutions.RecoveredPlan
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS Cut.Columns
open scoped Classical
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
theorem Recovered.extended (recov : Recovered U s B D T hp G J α)
    (hn : 16≤n) (hs : sourceLimit n≤2*n) :
    System P Q D T (goodRows tag P Q D T hp) (G ∪ J) (transforms tag P Q D T hp) := by
  have h := recov.selection
  have bound := h.system.inputCount
  have sys := h.system.transfer recov.gaps.1 (recov.gaps.2.1.trans (by omega)) hn hs
  exact sys.addPivots recov.gaps.2.1 (h.basis.size.trans (by omega)) hn hs

end XYSort.RAM.Request
end

-- Solutions.GramSample
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
theorem Sampled.matrix (h : Sampled S H s z tag P Q D T hp G J α L rowsPart e y)
    (old : Recovered U s B D T hp G J α) :
    Valid A₀ n (Hpar n) (digitDepth n) digitRounds F₀ Subtype.val
      (matrixRows tag P Q D T hp) C₀ :=
  {h.input with basis := old.selection.order}

theorem sampleStage_clean : FP.WLS.Clean sampleStage :=
  FP.WLS.Clean.seq ⟨BlockDraw.safe,BlockDraw.det⟩ ⟨rfl,rfl⟩

end
end XYSort.RAM.Request
end

-- Solutions.PColList
section
namespace XYSort.RAM.PCols
open MS Finset BlockDraw
variable {n M k R : ℕ} {D : Model n M k} {s z : Data}
theorem gather_safe : ClockSafe gather := rfl

theorem gather_det : ClockDeterministic gather := rfl

end XYSort.RAM.PCols
end

-- Solutions.PColProduct
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data}
theorem execute_safe (S : Scheme) (K : ℕ) : ClockSafe (execute S K) :=
  Bool.and_eq_true_iff.mpr ⟨rawSamples_safe,Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,GridMul.mul_safe S K⟩⟩⟩⟩

theorem execute_det (S : Scheme) (K : ℕ) : ClockDeterministic (execute S K) :=
  Bool.and_eq_true_iff.mpr ⟨rawSamples_det,Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,GridMul.mul_det S K⟩⟩⟩⟩

end XYSort.RAM.PCols
end

-- Solutions.PColLimits
section
namespace XYSort.RAM.PCols
open MS FP Fast FP.GB Cross Filter
variable {n K k q x p m N : ℕ} {S : Scheme}
theorem span_of (P : Program) (f : capFactor S K≤P.factor)
    (h : InitSpace S K n q k (radix P n))
    (s : S.n≤n) (hx : 0<x) (le : x≤n) (w : (arena S K n q k).q≤n) :
    Span S K n x q k (arena S K n q k).m (radix P n) := by
  have hn := h.hn
  have pos := h.order
  have hk := h.par
  have hq := h.source
  have kb := h.kb
  have lim := h.prec
  have hm := h.dim
  have ub : K*(lengthBits n q k)≤n^3 := (Nat.mul_le_mul kb lim).trans_eq (by ring)
  have dm : S.n*(x+q)≤n^3 := by
    have hs : n*(3*n)≤n^3 := by
      rw [show n*(3*n)=3*n^2 by ring,pow_succ' n 2]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (Nat.mul_le_mul s (by omega : x+q≤3*n)).trans hs
  have up : n^3≤(n+1)^3 := Nat.pow_le_pow_left (by omega) _
  have po : 0<x+q := by omega
  have po' : 0<lengthBits n q k := by unfold lengthBits;omega
  unfold capFactor at f
  have hh := enough_of_bounds (P:=P) S hk po po' (dm.trans up) (ub.trans up) (by omega)
  have ws := workspace_of_bounds S hk po po' (dm.trans up) (ub.trans up)
  refine ⟨hn,hx,le,pos,hm,hq,Nat.pow_pos (by omega),w,h.word,hh,?_⟩
  let d := depth S.n (x+q)
  let m := depth K (lengthBits n q k)
  have area : S.R^d*K^m ≤ FM.Multi.workspace S K d m := by
    have b := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : K≤2*K) m)
      (show S.R^d≤3*S.R^d by omega)
    rw [mul_comm] at b
    unfold FM.Multi.workspace;omega
  have high : 4*(n+1)^(3*productFactor S K) < radix P n := by
    apply lt_of_le_of_lt _ ((Nat.pow_le_pow_right (by omega)
      (by omega : 3*productFactor S K+2≤P.factor+1)).trans_lt (radix_lower P n))
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2≤n+1) 2)
  have high' : 4*n^6 < radix P n := by
    apply lt_of_le_of_lt _ (radix_power_lt P n (by omega : 8≤P.factor+1))
    rw [show n^8=n^2*n^6 by ring]; exact Nat.mul_le_mul_right _ (by nlinarith)
  change FM.Multi.workspace S K d m≤_ at ws
  change n^6+(2*(S.R^d*K^m)+FM.Multi.workspace S K d m)<_
  omega

theorem span_eventual (S : Scheme) (K : ℕ) (hk : 2≤K) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Program, capFactor S K≤P.factor →
      ∀ q k x, q≤sourceLimit n → 0<k → k≤q → 0<x → x≤liveLimit n q →
        Span S K n x q k (arena S K n q k).m (radix P n) := by
  filter_upwards [eventually_ge_atTop S.n, eventually_ge_atTop 2,source_two_le,
    initSpace S K hk,width_51 S K hk,live_rate] with n ns hn q2 space prec live
  intro P hf q k x hq pos dim hx le
  have w : ((arena S K n q k).q:ℝ) ≤ (n:ℝ)^((1:ℝ)) :=
    (prec q k hq pos dim).trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1≤n)) (by norm_num))
  rw [Real.rpow_one] at w
  exact span_of P hf (space P hf (hq.trans q2) pos dim) ns hx
    (le.trans (live q hq).2) (Nat.cast_le.mp w)

end XYSort.RAM.PCols
end

-- Solutions.PColBuild
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
theorem build_safe (S : Scheme) (K : ℕ) : ClockSafe (build S K) :=
  Bool.and_eq_true_iff.mpr ⟨gather_safe,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨execute_safe S K,rfl⟩⟩⟩⟩

theorem build_det (S : Scheme) (K : ℕ) : ClockDeterministic (build S K) :=
  Bool.and_eq_true_iff.mpr ⟨gather_det,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨execute_det S K,rfl⟩⟩⟩⟩⟩

end XYSort.RAM.PCols
end

-- Solutions.PColRate
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset Filter Cross FP.GB
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
set_option exponentiation.threshold 1300
theorem live_plus : ∀ᶠ n : ℕ in atTop, ∀ q≤sourceLimit n,
    ((liveLimit n q+q:ℕ):ℝ)≤(n:ℝ)^(51/100:ℝ) := by
  filter_upwards [live_power,eventually_ge_atTop (2^1000)] with n live hn
  intro q hq
  have hp : 16≤n := by omega
  have hb := (digit_params hp).1
  have he : 0<ell n := Nat.clog_pos (by decide) (by omega)
  have lo : q≤liveLimit n q := by
    unfold liveLimit
    exact (Nat.le_add_right _ _).trans
      ((Nat.le_mul_of_pos_right _ hb).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have pow : (liveLimit n q+q)^1000≤n^510 := calc
    _ ≤ (2*liveLimit n q)^1000 := Nat.pow_le_pow_left (by omega) _
    _ ≤ n*n^507 := by rw [mul_pow];exact Nat.mul_le_mul hn (live q hq)
    _ ≤ n^510 := by rw [←pow_succ'];exact Nat.pow_le_pow_right (by omega) (by decide)
  have h := Fast.power_ratio (by decide : 0<1000) pow
  norm_num at h ⊢
  convert h using 2

theorem pre_cost (hn : 1≤n) (h : ((x+q:ℕ):ℝ)≤(n:ℝ)^(51/100:ℝ))
    (w : (m:ℝ)≤(n:ℝ)^(51/100:ℝ)) :
    rawSamplesCost n q x + preTime x q m ≤ 50000*n^2 := by
  let y := max (x+q) m
  have hy : (y:ℝ)≤(n:ℝ)^(51/100:ℝ) := by rw [show y=max (x+q) m from rfl,Nat.cast_max];exact max_le h w
  obtain ⟨size,cube⟩ := sublinear hn hy
  have xy := (Nat.le_add_right x q).trans (le_max_left (x+q) m)
  have qy := (Nat.le_add_left q x).trans (le_max_left (x+q) m)
  have my : m≤y := le_max_right _ _
  have xx : x≤y := xy
  have qq : q≤y := qy
  have t1 : x*q*m≤n^2 := le_trans (b:=y^3) (by rw [pow_succ y 2,pow_two];gcongr) cube
  have t2 : n*x≤n^2 := by rw [pow_two];exact Nat.mul_le_mul_left _ (by omega)
  have t3 : x*q≤n^2 := by rw [pow_two];exact Nat.mul_le_mul (by omega) (by omega)
  have hn2 : n≤n^2 := Nat.le_self_pow (by decide) _
  unfold rawSamplesCost Gap.OpMap.oracleCost preTime marshalTime encodeTime PJ.tabTime
  ring_nf at *
  omega

set_option maxHeartbeats 1300000 in
theorem build_rate (S : Scheme) (K : ℕ) (hk : 8^100≤K) :
    ∀ᶠ n : ℕ in atTop, ∀ q k x, q≤sourceLimit n → k≤q → (0<x → 0<k) →
      x≤liveLimit n q → buildTime S K n x q (arena S K n q k).m ≤ buildFactor S K*n^2 := by
  have base : 2≤K := (by decide : 2≤8^100).trans hk
  filter_upwards [live_plus,width_51 S K base,length_51 K base,eventually_ge_atTop 2]
    with n plus wid len hn
  intro q k x hq dim pos le
  have pn : 0<n^2 := by positivity
  unfold buildTime buildFactor
  rw [add_mul]
  split
  · omega
  next ne =>
    have po := pos (by omega)
    let C := arena S K n q k
    have l : (lengthBits n q k:ℝ) ≤ (n:ℝ)^(51/100:ℝ) :=
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega : 0<K))).trans (len q k hq po dim)
    have h : ((x+q:ℕ):ℝ)≤(n:ℝ)^(51/100:ℝ) :=
      (Nat.cast_le.mpr (Nat.add_le_add_right le q)).trans (plus q hq)
    have a := pre_cost (by omega) h (wid q k hq po dim)
    have t : targetTime S K C.m (x+q) ≤ gramFactor S K*n^2 :=
      target_le C (by omega) h hk (by omega) (by unfold lengthBits;omega) l rfl
    change rawSamplesCost n q x+preTime x q (K^C.m)≤_ at a
    change 100*n^2+(2+sessionTime S K n x q C.m)≤_
    unfold sessionTime executeTime prodTime
    unfold targetTime at t
    omega

end XYSort.RAM.PCols
end

-- Solutions.PColFinal
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset Filter Cross FP.GB
open Cut Cut.Columns Blocks
variable {n K k q m M W T : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
theorem admissible_eventual (S : Scheme) (K : ℕ) (hk : 8^100≤K) :
    ∀ᶠ n : ℕ in atTop, Admissible S K n := by
  have h : 2≤K := (by decide : 2≤8^100).trans hk
  filter_upwards [span_eventual S K h,build_rate S K hk,width_51 S K h,eventually_ge_atTop 1]
    with n a b c d
  exact ⟨a,b,fun q k hq pos le => (sublinear d (c q k hq pos le)).1⟩

section
end
end XYSort.RAM.PCols
end

-- Solutions.GramPivot
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
theorem Supported.eventual (S : Fast.Scheme) (H : ℕ) (hh : 8^100≤H) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Program, capFactor S H≤U.factor → Supported S H n U := by
  filter_upwards [Phase.eventual S H hh,PCols.admissible_eventual S H hh,PCols.live_rate] with n ph ad rate
  exact fun U hf => ⟨ph U hf,ad,fun u hu => (rate u hu).2⟩

theorem Supported.large (h : Supported S H n U) : 50000≤n :=
  (by decide : 50000≤2^1000).trans h.hn

end
end XYSort.RAM.Request
end

-- Solutions.DualCompiler
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
theorem compile_safe : ClockSafe compile := by rfl

theorem compile_det : ClockDeterministic compile := by rfl

end XYSort.RAM.Gap.Dual
end

-- Solutions.GapColAssemble
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw Gap
variable {n M m q p : ℕ} {s z : Data} {D : Model n M m q}
theorem safe : ClockSafe generate := by rfl

theorem det : ClockDeterministic generate := by rfl

end XYSort.RAM.GCols
end

-- Solutions.GramDual
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
theorem Sampled.mass (_h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y)
    (ph : Supported S H n U) (old : Recovered U s B D T hp G J α) :
    ∀ i∈F₀, Forest.mass (g₀ i)+Forest.mass (C₀ i)≤n^4 := by
  have hn := ph.large
  have sys := old.extended (by omega) ph.few
  intro i hi
  have eq : Forest.mass (g₀ i) = Forest.mass (inputs tag P Q D T hp i) := by
    unfold Forest.mass
    simp only [matrix_eq]
    exact (permute D T).sum_comp (fun j => (inputs tag P Q D T hp i j).natAbs)
  rw [eq]
  exact sys.mass i hi

end
end XYSort.RAM.Request
end

-- Solutions.GramBoth
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
theorem both_clean (S : Fast.Scheme) (H : ℕ) : FP.WLS.Clean (both S H) :=
  FP.WLS.Clean.seq ⟨PCols.build_safe S H,PCols.build_det S H⟩
    (FP.WLS.Clean.seq ⟨Dual.compile_safe,Dual.compile_det⟩
      (FP.WLS.Clean.seq ⟨rfl,rfl⟩ (FP.WLS.Clean.seq ⟨GCols.safe,GCols.det⟩ ⟨rfl,rfl⟩)))

end
end XYSort.RAM.Request
end

-- Solutions.GramDelivered
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
open Endpt
def FitsDelivered (body : Cmd) (d f e : ℕ) : Prop :=
  ClockSafe body ∧ ClockDeterministic body ∧
  ∀ᶠ n : ℕ in atTop, ∀ (U : Program), f ≤ U.factor → ∀ (M : ℕ), M ≤ sampleLength n →
    ∀ (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
      (∀ i j, tag i=tag j → P i=P j → i=j) →
      (∀ i j, tag i=tag j → Q i=Q j → i=j) →
      ∀ (X Y : Fin n → ℝ) (ε : ℝ), Perturbation X Y queryArity ε →
      let a := fun t : Input n => if t.1 then perturbY Y ε t.2 else perturbX X ε t.2
      (∀ i, 0 < gap P Q a i) → Monotone (gap P Q a) →
      ∀ T : RoundTape n, Useful tag P Q T →
      ∀ (K : ℕ) (B : Batches tag P Q (lightR n) K) (D : HeavyData n M K) (hp : 0<n)
        (G J : Finset (Fin M)) (α : Fin M → Fin M → ℚ), HeavyOK tag P Q (lightR n) D →
      (∃ s, Recovered U s B D T hp G J α) →
      ∃ bad : Finset (BlockDraw.Coins U n),
        (bad.card:ℝ) / Fintype.card (BlockDraw.Coins U n) ≤ (e:ℝ)/(n:ℝ)^5 ∧
        ∀ v ∉ bad, ∀ s, Recovered U s B D T hp G J α → BlockDraw.Seed v s →
        ∀ (tape : ℕ → Fin (radix U n)),
        ∃ t ≤ d*budget n, ∃ z, Exec U X Y tape body s t z ∧
          Delivered P Q s z

end XYSort.RAM.Request
end

-- Solutions.AllPlanBounds
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Blocks Filter PCols Cross
open scoped Classical
noncomputable section
set_option exponentiation.threshold 4000
variable {n M q l : ℕ} {good : Finset (Fin M)} {G : Type} [Fintype G]
    {A : Plan M G} {g : Fin M → Fin q → ℤ} {time : G → Fin M} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
local notation "H" => (Hpar n)
local notation "V" => Valid A n H (digitDepth n) digitRounds good time g c
local notation "F" => (plain n A c R)
theorem count_le {F' : Family M} (hc : ∀ i, 1≤F'.q i) (S : Finset (Fin F'.ℓ)) :
    S.card ≤ ∑ i∈S, F'.q i := by
  simpa using sum_le_sum (s:=S) (f:=fun _ => 1) (g:=F'.q) (fun i _ => hc i)

theorem count_mono (h : Growth n) (q : ℕ) : q≤liveLimit n q := by
  have hn := h.hn
  have hp : 0<ell n := Nat.clog_pos (by decide) (by omega)
  exact (Nat.le_add_right q _).trans ((Nat.le_mul_of_pos_right _ (digit_params (n:=n) (by omega)).1).trans
    (Nat.le_mul_of_pos_right _ (pow_pos hp 2)))

structure GoodRates (n : ℕ) : Prop extends Growth n where
  rate : ∀ q≤sourceLimit n, (liveLimit n q:ℝ) ≤ unit n^507

theorem good_rates : ∀ᶠ n : ℕ in atTop, GoodRates n := by
  filter_upwards [growth,live_rate] with n h p
  exact ⟨h,fun q hq => (p q hq).1.trans_eq (by rw [unit_pow];norm_num)⟩

set_option maxHeartbeats 950000 in
theorem estimates (v : V) (h : GoodRates n) (hq : q≤sourceLimit n) (lim : q≤2*n)
    (size : q + Fintype.card G < n^50)
    (mass : ∀ i ∈ good, Forest.mass (g i) + Forest.mass (c i) ≤ n^4)
    (hw : A.w=Gram.weights n g A.P)
    (pos : ∀ i, 1≤(F).q i)
    (total : (∑ i,(F).q i)≤30002*n)
    (y : (F).Tape n) :
    Estimate n A.P.card F y (fun i => active A n (R.id i)) := by
  let live := fun i => active A n (R.id i)
  let S := hot F live
  have hn := h.hn
  have num : l≤30002*n := by
    simpa only [card_univ,Fintype.card_fin] using (count_le (F':=F) pos univ).trans total
  have p := v.basis.size.trans (count_mono h.toGrowth q)
  have wt := weight_pos v (by omega) (fun i hi => (Nat.le_add_right _ _).trans (mass i hi)) hw
  have sel : ∀ i∈S, ∃ j : A.P, A.block H j=R.id i := fun i hi =>
    show hasPivot A n (R.id i) from of_decide_eq_true ((mem_filter.mp hi).2 : live i=true)
  have b : (∑ i∈S, BlockDraw.count n F i)≤liveLimit n q := live_count v wt S _ R.inj sel
  have col := le_trans (sum_le_sum (s:=S) (f:=(F).q) (g:=BlockDraw.count n F)
    (fun _ _ => samples_cover (by omega) _)) b
  have len := (count_le (F':=F) pos S).trans col
  have le := (Nat.cast_le.mpr b).trans (h.rate q hq)
  have prec : ((∑ i∈S,bits F n y i : ℕ):ℝ) ≤ unit n^509 := by
    apply le_trans _ (h.toGrowth.overhead (liveLimit n q) 507 (h.rate q hq))
    rw [←Nat.cast_mul]
    apply Nat.cast_le.mpr
    refine (bits_selected v (by omega) size mass y S).1.trans ?_
    exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left 2 len) (Nat.mul_le_mul_left 101 (Nat.add_le_add p col)))
  have all : (∑ i,bits F n y i)≤5000000*n*ell n := by
    apply (bits_selected v (by omega) size mass y univ).1.trans
    rw [card_univ,Fintype.card_fin]
    have := v.basis.size
    exact Nat.mul_le_mul_right _ ((Nat.add_le_add (Nat.mul_le_mul_left 2 num) (Nat.mul_le_mul_left 101 (Nat.add_le_add (this.trans lim) total))).trans (by omega))
  refine ⟨(Nat.cast_le.mpr p).trans (h.rate q hq),num,total,le,prec,all,
    mk_sizes h.toGrowth F y live pos le prec ?_⟩
  intro i ei
  have nop : ¬hasPivot A n (R.id i) := of_decide_eq_false ei
  have sm : (BlockDraw.count n F i : ℝ)≤unit n^10 :=
    (Nat.cast_le.mpr (short_samples (R:=R) v (by omega) i nop)).trans h.toGrowth.small
  refine ⟨sm,?_⟩
  have smallCols : (F).q i ≤ BlockDraw.count n F i := samples_cover (by omega) _
  have posi := pos i
  have few := (bits_selected v (by omega) size mass y {i}).2
    (fun j hj => by rw [mem_singleton.mp hj];exact nop)
  rw [sum_singleton,card_singleton,sum_singleton] at few
  apply le_trans _ (h.toGrowth.overhead (BlockDraw.count n F i) 10 sm)
  rw [←Nat.cast_mul]
  exact Nat.cast_le.mpr (few.trans (Nat.mul_le_mul_right _ (by omega)))

end
end XYSort.RAM.AllBlocks
end

-- Solutions.DivSlack
section
namespace XYSort.RAM.DV
open XYSort.Fast
theorem precision_rate {K l q : ℕ} (hk : 8^q≤K) (hq : 0<q) (hl : 0<l) :
    ((divCost K (depth K l) : ℕ):ℝ) ≤
      ((100*K*K+1300)*(20+3*K):ℕ)*((K:ℝ)^(((q+1:ℕ):ℝ)/q)*(l:ℝ)^(((q+1:ℕ):ℝ)/q)) := by
  have k : 2≤K := (show 2≤8 by decide).trans ((Nat.le_self_pow hq.ne' 8).trans hk)
  have h : (8*K)^q ≤ K^(q+1) := by
    rw [mul_pow,pow_succ']
    exact Nat.mul_le_mul_right _ hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (padded_rate k hl hq h) (Nat.cast_nonneg _))
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  rw [divCost,Nat.mul_assoc _ (_^2),show 8*K=2^2*(2*K) by omega,mul_pow (2^2),← pow_mul,
    mul_comm 2 (depth K l),pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (show depth K l+1≤2^depth K l from Nat.lt_two_pow_self) _))

end XYSort.RAM.DV
end

-- Solutions.RatioRate
section
namespace XYSort.RAM.Ratio
open Filter Fast
variable {C : Config} {n K : ℕ}
theorem basic_cost (C : Config) (hk : 2≤C.K) :
    C.Q ≤ DV.divCost C.K C.d ∧ C.stop ≤ C.base+C.time ∧ C.Q≤C.time := by
  have w := Nat.pow_le_pow_left (show C.K≤2*C.K by omega) C.d
  change C.Q≤C.wide at w
  have pos : 0<C.wide := Nat.pow_pos (by omega)
  have e : (100*C.K*C.K+1300)*C.wide ≤ DV.divCost C.K C.d := by
    apply Nat.mul_le_mul_right
    exact (Nat.le_mul_of_pos_right _ (show 0<20+3*C.K by omega)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have small := (Nat.le_mul_of_pos_right _ pos).trans e
  have lo : 1300*C.wide≤DV.divCost C.K C.d :=
    (Nat.mul_le_mul_right C.wide (Nat.le_add_left _ _)).trans e
  unfold Config.stop Config.tables Config.addr Config.time
  rw [show 2*((2*C.K)*(2*C.K))=8*(C.K*C.K) by ring]
  rw [Nat.mul_assoc] at small
  omega

noncomputable def rate (K : ℕ) : ℝ :=
  ((100*K*K+1300)*(20+3*K):ℕ)*((K:ℝ)^(11/10:ℝ)*(20:ℝ)^(11/10:ℝ))

end XYSort.RAM.Ratio
end

-- Solutions.RatioRate9
section
namespace XYSort.RAM.Ratio
open Filter Fast
variable {C : Config} {n K : ℕ}
theorem ratio_cost9 (hn : 1≤n) (hk : 8^10≤C.K)
    (hw : C.h+2≤C.W) (hp : C.B+C.u+2≤C.p)
    (lw : (C.W:ℝ)≤(n:ℝ)^(4/5:ℝ)) (lp : (C.p:ℝ)≤(n:ℝ)^(4/5:ℝ)) :
    (C.time:ℝ)≤(2002*rate C.K+4000)*(n:ℝ)^(88/100:ℝ) := by
  have k : 2≤C.K := (show 2≤8^10 by decide).trans hk
  have pos : 0<C.digits := by unfold Config.digits;omega
  have eq : depth C.K C.digits=C.d := max_eq_right (Nat.clog_pos k (by unfold Config.digits;omega))
  have bound := DV.precision_rate hk (show 0<10 by decide) pos
  rw [eq] at bound
  norm_num only [Nat.cast_ofNat] at bound
  have nn : (1:ℝ)≤n := by exact_mod_cast hn
  have a : (1:ℝ)≤(n:ℝ)^(4/5:ℝ) := Real.one_le_rpow nn (by norm_num)
  have b : (n:ℝ)^(4/5:ℝ)≤(n:ℝ)^(88/100:ℝ) := Real.rpow_le_rpow_of_exponent_le nn (by norm_num)
  have size : (C.digits:ℝ)≤20*(n:ℝ)^(4/5:ℝ) := by
    have v : (C.digits:ℝ) ≤ 2*C.W+2*C.p+15 := by
      exact_mod_cast (show C.digits≤2*C.W+2*C.p+15 by unfold Config.digits;omega)
    linarith
  have cost : (DV.divCost C.K C.d:ℝ)≤rate C.K*(n:ℝ)^(88/100:ℝ) := by
    apply bound.trans
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg C.digits) size
        (by norm_num : (0:ℝ)≤11/10)) (by positivity : (0:ℝ)≤(C.K:ℝ)^(11/10:ℝ)))
      (Nat.cast_nonneg ((100*C.K*C.K+1300)*(20+3*C.K))))
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤20) (by positivity),←Real.rpow_mul (by positivity),
      show (4/5:ℝ)*(11/10)=88/100 by norm_num]
    unfold rate
    exact le_of_eq (by ring)
  have le : (C.Q:ℝ)≤DV.divCost C.K C.d := Nat.cast_le.mpr (basic_cost C k).1
  unfold Config.time
  push_cast
  linarith

theorem eventually_room9 (K : ℕ) (hk : 8^1000≤K) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Program, Fast.factor K≤U.factor+1 →
    ∀ C : Config, C.K=K → C.h+2≤C.W → C.B+C.u+2≤C.p →
    (C.W:ℝ)≤(n:ℝ)^(4/5:ℝ) → (C.p:ℝ)≤(n:ℝ)^(4/5:ℝ) →
    C.x+C.W≤C.base → C.y+C.W≤C.base → C.out+C.p≤C.base → C.base+n<radix U n →
    C.Room (radix U n) ∧ (C.time:ℝ)≤(n:ℝ)^(9/10:ℝ) ∧ C.stop≤C.base+n ∧
      C.time≤⌊(n:ℝ)^(9/10:ℝ)⌋₊ := by
  have tend : Tendsto (fun n : ℕ => (n:ℝ)^(2/100:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,tend.eventually (eventually_ge_atTop (2002*rate K+4000))]
    with n hn large
  intro U fac C eq hw hp lw lp x y out cap
  subst K
  have k10 : 8^10≤C.K := (Nat.pow_le_pow_right (by decide : 0<8) (by decide : 10≤1000)).trans hk
  have k : 2≤C.K := (show 2≤8^10 by decide).trans k10
  have time : (C.time:ℝ)≤(n:ℝ)^(9/10:ℝ) := by
    apply (ratio_cost9 hn k10 hw hp lw lp).trans
    apply (mul_le_mul_of_nonneg_right large (by positivity : 0≤(n:ℝ)^(88/100:ℝ))).trans
    change (n:ℝ)^((2:ℝ)/100)*(n:ℝ)^(88/100:ℝ)≤_
    rw [←Real.rpow_add (by positivity),show (2/100:ℝ)+88/100=9/10 by norm_num]
  have nn : (1:ℝ)≤n := by exact_mod_cast hn
  have t : C.time≤n := Nat.cast_le (α:=ℝ) |>.mp (time.trans ((Real.rpow_le_rpow_of_exponent_le nn (by norm_num : (9/10:ℝ)≤1)).trans_eq (Real.rpow_one _)))
  have l := basic_cost C k
  have stop : C.stop≤C.base+n := l.2.1.trans (Nat.add_le_add_left t _)
  have dp : 0<C.d := Nat.clog_pos k (by unfold Config.digits;omega)
  obtain ⟨space,room⟩ := room_polynomial k dp (by rw [pow_one];exact l.2.2.trans (by omega) :
    C.K^C.d≤(n+1)^1) (by simpa using fac : 1*factor C.K≤U.factor+1)
  exact ⟨⟨k,hw,hp,x,y,out,stop.trans_lt cap,space,room⟩,time,stop,Nat.le_floor time⟩

end XYSort.RAM.Ratio
end

-- Solutions.RatioMath
section
namespace XYSort.RAM.Ratio
open FP MS
variable {Q h B u : ℕ} {x D : ℤ}
theorem source_fit (hx : x.natAbs<2^h) (hw : h+2≤Q) : Fits Q x := by
  have lt : |x|<(2:ℤ)^h := by rw [← Int.natCast_natAbs]; exact_mod_cast hx
  have le : (2:ℤ)^h ≤ 2^(Q-1) := pow_le_pow_right₀ (by decide) (by omega)
  exact ⟨(abs_lt.mp (lt.trans_le le)).1.le,(abs_lt.mp (lt.trans_le le)).2⟩

end XYSort.RAM.Ratio
end

-- Solutions.PColTrial
section
namespace XYSort.RAM.PCols
open MS FP Fast Finset Filter
open scoped Classical
variable {n K k q W M N : ℕ} {s z : Data} {D : Model n M k} {i : Fin D.F.ℓ}
set_option exponentiation.threshold 5000 in
theorem ratio_eventual (K : ℕ) (hk : 8^1000≤K) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Program, Fast.factor K≤U.factor+1 → ratioRoom n K (radix U n) := by
  filter_upwards [Ratio.eventually_room9 K hk] with n h
  intro U f C a b c d e x y u v
  obtain ⟨p,_,r⟩ := h U f C a b c d e x y u v
  exact ⟨p,r⟩

namespace Trial
end Trial
end XYSort.RAM.PCols
end

-- Solutions.RestoreKernel
section
namespace XYSort.RAM.Restore
open FP Blocks GramBatch Finset PCols
variable {n M q k u : ℕ} {good J : Finset (Fin M)} {g : Fin M → Fin q → ℤ}
  {α : Fin M → Fin M → ℚ}
theorem kernel_size (basis : PivotBasis (ratRows g) good J α)
    (hn : 2≤n) (hq : q≤2*n) (mass : ∀ t∈good,Forest.mass (g t)≤n^4)
    (i : Fin q) (j : Fin J.card) : (kernel g J i j).natAbs<2^ratioHeight n q := by
  let ord := J.orderEmbOfFin rfl
  have card : Fintype.card (Fin J.card)≤q := (Fintype.card_fin _).le.trans basis.size
  have size : q≤n^50 := hq.trans ((show 2*n≤n^2 by rw [sq];exact Nat.mul_le_mul_right _ hn).trans
    (Nat.pow_le_pow_right (by omega) (by decide)))
  have small (i : Fin J.card) (j : Fin q) : (g (ord i) j).natAbs ≤ n^4 :=
    (single_le_sum (f:=fun p => (g (ord i) p).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (mass _ (basis.subset (J.orderEmbOfFin_mem rfl i)))
  have adj := (pivot_height hn card size (gramZ g ord) (gram_small hn hq small)).2
  have pow : 2*n≤2^ell n := Nat.le_pow_clog (by decide) _
  have pow4 : n^4≤2^(4*ell n) := by
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have he : 1≤ell n := Nat.clog_pos (by decide) (by omega)
  unfold kernel
  rw [Matrix.mul_apply]
  apply (Int.natAbs_sum_le _ _).trans_lt
  calc
    _ ≤ ∑ _ : Fin J.card, n^4*2^(100*q*ell n) := Finset.sum_le_sum fun t _ => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (small t i) (adj t j)
    _ = J.card*(n^4*2^(100*q*ell n)) := by simp
    _ ≤ 2^ell n*(2^(4*ell n)*2^(100*q*ell n)) :=
      Nat.mul_le_mul (basis.size.trans (hq.trans pow)) (Nat.mul_le_mul_right _ pow4)
    _ < _ := by
      rw [←pow_add,←pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      unfold ratioHeight
      rw [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc 200,Nat.mul_assoc 100]
      omega

end XYSort.RAM.Restore
end

-- Solutions.VirtualAPI
section
namespace XYSort.RAM.Virtual
def ptr (n k : ℕ) := n^6+3*k

def dir (n j : ℕ) := n^7+j/2

structure Pins (n a k : ℕ) (s : Data) : Prop where
  cur : s.reg (a+3)=ptr n k
  start : s.reg (a+4)=n^6
  base : s.reg (a+5)=n^7
  one : s.reg (a+15)=1
  zero : s.reg (a+16)=0
  two : s.reg (a+17)=2

structure Layout (n R k : ℕ) (mem : ℕ → ℕ) : Prop where
  gap : ∀ i, ptr n k≤ i → i<n^7 → mem i=0
  dirs : ∀ i, n^7≤ i → mem i≠0 → ∃ x<k, mem i=ptr n x ∧ mem (ptr n x+2)=i
  back : ∀ x<k, n^7≤mem (ptr n x+2) ∧ mem (ptr n x+2)<R ∧ mem (mem (ptr n x+2))=ptr n x

def view (n : ℕ) (m : ℕ → ℕ) (j : ℕ) :=
  if n^6≤ j then
    if m (dir n j)=0 then 0 else m (m (dir n j)+j%2)
  else m j

def Matches (n R : ℕ) (m v : ℕ → ℕ) := ∀ j<R, view n m j=v j

variable {n R k a i j : ℕ} {m z v : ℕ → ℕ}
theorem Layout.init (blank : ∀ i, n^6≤ i → m i=0) (hn : 100≤n) :
    Layout n R 0 m := by
  have h : n^6≤n^7 := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨fun i hi _ => blank i hi,fun i hi ne => (ne (blank i (by omega))).elim,
    fun _ hx => by omega⟩

theorem Matches.init (blank : ∀ i, n^6≤ i → m i=0) (hn : 100≤n) : Matches n R m m := by
  have h : n^6≤n^7 := Nat.pow_le_pow_right (by omega) (by decide)
  intro j hj
  unfold view
  split
  next hi => rw [blank _ hi,blank _ (by unfold dir;omega),if_pos rfl]
  next => rfl

theorem Matches.low (h : Matches n R m v) (lt : i<n^6) (cap : n^6≤R) : m i=v i :=
  (if_neg (Nat.not_le.mpr lt) : view n m i=m i).symm.trans (h _ (by omega))

theorem Layout.empty (h : Layout n R 0 m) (i : ℕ) (hi : n^6≤ i) : m i=0 := by
  by_cases lt : i<n^7
  · exact h.gap i hi lt
  by_contra ne
  obtain ⟨x,hx,_⟩ := h.dirs i (by omega) ne
  omega

theorem ptr_room (hn : 100≤n) (hk : k≤n^4) : ptr n k+3<n^7 := by
  have lo : n^4≤n^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have pos : 0<n^6 := by positivity
  have bound := Nat.mul_le_mul_right (n^6) hn
  rw [←pow_succ',show 6+1=7 by rfl] at bound
  unfold ptr;omega

theorem Layout.pop (h : Layout n R (k+1) m) (hn : 100≤n) (hk : k≤n^4)
    (eq : ∀ i, z i=if i=m (ptr n k+2) ∨ i=ptr n k ∨ i=ptr n k+1 ∨ i=ptr n k+2 then 0 else m i) :
    Layout n R k z := by
  have fit := ptr_room hn hk
  obtain ⟨start,end',p⟩ := h.back k (by omega)
  refine ⟨?_,?_,?_⟩
  · intro i hi lt
    rw [eq];split
    · rfl
    · exact h.gap i (by unfold ptr at *;omega) lt
  · intro i hi ne
    rw [eq] at ne
    split at ne
    · contradiction
    rename_i keep
    obtain ⟨x,hx,ex,bx⟩ := h.dirs i hi ne
    have lt : x<k := by
      by_contra bad
      have e : x=k := by omega
      subst x;omega
    refine ⟨x,lt,?_,?_⟩
    · rw [eq,if_neg keep,ex]
    · rw [eq,if_neg (by unfold ptr at *;omega),bx]
  · intro x hx
    obtain ⟨lo,up,w⟩ := h.back x (by omega)
    have ne : m (ptr n x+2)≠m (ptr n k+2) := by
      intro e;rw [e,p] at w
      unfold ptr at w;omega
    rw [eq,if_neg (by unfold ptr at *;omega)]
    refine ⟨lo,up,?_⟩
    rw [eq,if_neg (by unfold ptr at *;omega),w]

def lookup (a addr : ℕ) : List Prim :=
  [.bin (a+6) .div addr (a+17),.bin (a+6) .add (a+5) (a+6),
   .load (a+7) (a+6),.bin (a+8) .rem addr (a+17)]

def found (a : ℕ) := Prim.bin (a+9) .add (a+7) (a+8)

def read (a dst addr : ℕ) :=
  Cmd.ifLE (a+4) addr (.seq (straight (lookup a addr))
    (.ifLE (a+7) (a+16) (.prim (.const dst 0)) (straight [found a,.load dst (a+9)])))
    (.prim (.load dst addr))

def alloc (a src : ℕ) : List Prim :=
  [.store (a+6) (a+3),.bin (a+9) .add (a+3) (a+17),.store (a+9) (a+6),
   .bin (a+10) .add (a+3) (a+8),.store (a+10) src,.bin (a+3) .add (a+9) (a+15)]

def write (a addr src : ℕ) :=
  Cmd.ifLE (a+4) addr (.seq (straight (lookup a addr))
    (.ifLE (a+7) (a+16) (straight (alloc a src)) (straight [found a,.store (a+9) src])))
    (.prim (.store addr src))

end XYSort.RAM.Virtual
end

-- Solutions.VirtualLimit
section
namespace XYSort.RAM.Virtual
def topArgs : List (Bool × ℕ) → ℕ
  | [] => 0
  | (_,j)::xs => max (j+1) (topArgs xs)

def top : Prim → ℕ
  | .const d _ | .random d => d+1
  | .bin d _ x y => max (d+1) (max (x+1) (y+1))
  | .load d x | .store d x => max (d+1) (x+1)
  | .query d l r => max (d+1) (max (topArgs l) (topArgs r))

def limit : Cmd → ℕ
  | .skip => 500
  | .prim p => max 500 (top p)
  | .seq c d => max (limit c) (limit d)
  | .ifLE x y c d => max (max (x+1) (y+1)) (max (limit c) (limit d))
  | .whileLE x y c => max (max (x+1) (y+1)) (limit c)

def Below (a : ℕ) (c : Cmd) := limit c≤a

theorem below_limit (c : Cmd) : Below (limit c) c := le_rfl

theorem limit_large (c : Cmd) : 500 ≤ limit c := by
  induction c <;> simp only [limit] <;> omega

variable {a n : ℕ} {s v : Data}
theorem arg_lt {l : List (Bool × ℕ)} (h : topArgs l≤a)
    (p : Bool × ℕ) (hp : p∈l) : p.2<a := by
  induction l with
  | nil => cases hp
  | cons x xs ih =>
    simp only [topArgs] at h
    rcases List.mem_cons.mp hp with rfl|hp
    · omega
    · exact ih (by omega) hp

theorem query_eq (h : ∀ i<a, v.reg i=s.reg i) (X Y : Fin n → ℝ)
    {l : List (Bool × ℕ)} (hl : topArgs l≤a) :
    readSum X Y (v.atPC 0) l=readSum X Y (s.atPC 0) l := by
  unfold readSum
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨side,j⟩ hj
  simp only [Data.atPC,h j (arg_lt hl (side,j) hj)]
  rfl

end XYSort.RAM.Virtual
end

-- Solutions.VirtualStart
section
namespace XYSort.RAM.Virtual
variable {n a k : ℕ} {s v z : Data}
def initOps (a : ℕ) : List Prim :=
  [.const (a+15) 1,.const (a+16) 0,.const (a+17) 2,.bin (a+6) .mul 0 0,
   .bin (a+7) .mul (a+6) (a+6),.bin (a+4) .mul (a+6) (a+7),
   .bin (a+5) .mul (a+4) 0,.bin (a+3) .add (a+4) (a+16)]

def init (a : ℕ) := straight (initOps a)

theorem init_safe (ha : 500≤a) : ClockSafe (init a) := by
  simp [ClockSafe,init,initOps,straight,Cmd.clockSafe,Prim.clockSafe]
  <;> omega

theorem init_det (ha : 500≤a) : ClockDeterministic (init a) := by
  simp [ClockDeterministic,init,initOps,straight,Cmd.clockDeterministic,Prim.clockDeterministic,clockOrdinary]
  <;> omega

theorem capacity (P : Program) (hn : 100≤n) (hf : 70≤P.factor) :
    3*n^7<radix P n := by
  refine (Nat.mul_le_mul_right _ (show 3≤n by omega)).trans_lt ?_
  rw [←pow_succ'];exact radix_power_lt P n (by omega)

set_option maxHeartbeats 500000 in
theorem init_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 100≤n) (cap : 3*n^7<radix P n) (a : ℕ) (len : s.reg 0=n) :
    ∃ z, Exec P X Y tape (init a) s 8 z ∧ z.mem=s.mem ∧ (∀ j<a, z.reg j=s.reg j) ∧ Pins n a 0 z := by
  have cap7 : n^7<radix P n := by omega
  have cap6 := (Nat.pow_le_pow_right (by omega) (by decide : 6≤7)).trans_lt cap7
  have cap4 := (Nat.pow_le_pow_right (by omega) (by decide : 4≤7)).trans_lt cap7
  have cap2 := (Nat.pow_le_pow_right (by omega) (by decide : 2≤7)).trans_lt cap7
  have b := Nat.le_self_pow (by decide : 7≠0) n
  have h2 : 2<radix P n := by omega
  have h1 : 1<radix P n := by omega
  refine ⟨_,straight_exec P X Y (initOps a) tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [calculate,initOps,Prim.eval,Data.write,show j≠a+15 by omega,show j≠a+16 by omega,
      show j≠a+17 by omega,show j≠a+6 by omega,show j≠a+7 by omega,show j≠a+4 by omega,
      show j≠a+5 by omega,show j≠a+3 by omega,if_false]
  · constructor <;>
      simp (config:={decide:=true}) only [calculate,initOps,Prim.eval,Data.write,Op.eval,ptr,
        Nat.add_left_cancel_iff,show 0≠a+15 by omega,show 0≠a+16 by omega,show 0≠a+17 by omega,
        show 0≠a+6 by omega,show 0≠a+7 by omega,show 0≠a+4 by omega,if_false,if_true,len,
        Nat.zero_mod,Nat.mul_zero,Nat.add_zero,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
        show n^2*n^4=n^6 by ring,show n^6*n=n^7 by ring,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,
        Nat.mod_eq_of_lt cap2,Nat.mod_eq_of_lt cap4,Nat.mod_eq_of_lt cap6,Nat.mod_eq_of_lt cap7]

end XYSort.RAM.Virtual
end

-- Solutions.VirtualPop
section
namespace XYSort.RAM.Virtual
variable {n a k N : ℕ} {s v z : Data}
def popOps (a : ℕ) : List Prim :=
  [.bin (a+3) .sub (a+3) (a+15),.load (a+7) (a+3),.store (a+7) (a+16),
   .store (a+3) (a+16),.bin (a+3) .sub (a+3) (a+15),.store (a+3) (a+16),
   .bin (a+3) .sub (a+3) (a+15),.store (a+3) (a+16)]

def pop (a : ℕ) := straight (popOps a)

def cleanLoop (a : ℕ) := Cmd.whileLE (a+6) (a+3) (pop a)

def clean (a : ℕ) := Cmd.seq (.bin (a+6) .add (a+4) (a+15)) (cleanLoop a)

theorem clean_safe (ha : 500≤a) : ClockSafe (clean a) := by
  simp [ClockSafe,clean,cleanLoop,pop,popOps,straight,Cmd.clockSafe,Prim.clockSafe]
  <;> omega

theorem clean_det (ha : 500≤a) : ClockDeterministic (clean a) := by
  simp [ClockDeterministic,clean,cleanLoop,pop,popOps,straight,Cmd.clockDeterministic,Prim.clockDeterministic,clockOrdinary]
  <;> omega

theorem back_one {x y : ℕ} (h : x=y+1) (hy : y<N) : (x+N-1)%N=y := by
  rw [show x+N-1=y+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hy]

set_option maxHeartbeats 1000000 in
theorem pop_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 100≤n) (cap : 3*n^7<radix P n) (hk : k≤n^4) (pins : Pins n a (k+1) s)
    (state : Layout n (radix P n) (k+1) s.mem) :
    ∃ z, Exec P X Y tape (pop a) s 8 z ∧ (∀ j<a, z.reg j=s.reg j) ∧ z.reg (a+6)=s.reg (a+6) ∧
      Pins n a k z ∧ Layout n (radix P n) k z.mem ∧ ∀ i, i<n^6 → z.mem i=s.mem i := by
  obtain ⟨lo,hi,key⟩ := state.back k (by omega)
  have room := ptr_room hn hk
  have h2 := back_one (show ptr n (k+1)=ptr n k+2+1 by unfold ptr;omega)
    (show ptr n k+2<radix P n by omega)
  have h1 := back_one (show ptr n k+2=ptr n k+1+1 by omega)
    (show ptr n k+1<radix P n by omega)
  have h0 := back_one (show ptr n k+1=ptr n k+1 by rfl)
    (show ptr n k<radix P n by omega)
  let z := calculate P X Y tape s (popOps a)
  have eq (i : ℕ) : z.mem i =
      if i=s.mem (ptr n k+2) ∨ i=ptr n k ∨ i=ptr n k+1 ∨ i=ptr n k+2 then 0 else s.mem i := by
    simp (config:={decide:=true}) only [z,calculate,popOps,Prim.eval,Data.write,Data.store,
      Op.eval,Nat.add_left_cancel_iff,if_false,if_true,pins.cur,pins.one,pins.zero,h2,h1,h0,
      Nat.mod_eq_of_lt hi]
    split_ifs <;> first | rfl | exfalso; tauto
  refine ⟨z,straight_exec P X Y (popOps a) tape s,?_,?_,?_,state.pop hn hk eq,?_⟩
  · intro j hj
    simp only [z,calculate,popOps,Prim.eval,Data.write,Data.store,
      show j≠a+3 by omega,show j≠a+7 by omega,if_false]
  · simp (config:={decide:=true}) only [z,calculate,popOps,Prim.eval,Data.write,Data.store,
      Nat.add_left_cancel_iff,if_false]
  · constructor <;> simp (config:={decide:=true}) only [z,calculate,popOps,Prim.eval,Data.write,
      Data.store,Op.eval,Nat.add_left_cancel_iff,if_false,if_true,pins.cur,pins.start,pins.base,
      pins.one,pins.zero,pins.two,h2,h1,h0]
  · intro i lt
    have := Nat.pow_le_pow_right (show 0<n by omega) (by decide : 6≤7)
    rw [eq,if_neg (by unfold ptr at lo ⊢;omega)]

end XYSort.RAM.Virtual
end

-- Solutions.VirtualClean
section
namespace XYSort.RAM.Virtual
variable {n a k : ℕ} {s : Data}
theorem cleanLoop_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 100≤n) (cap : 3*n^7<radix P n) (hk : k≤n^4) (pins : Pins n a k s)
    (state : Layout n (radix P n) k s.mem) (test : s.reg (a+6)=n^6+1) :
    ∃ z, Exec P X Y tape (cleanLoop a) s (10*k+2) z ∧ (∀ j<a, z.reg j=s.reg j) ∧
      (∀ i, i<n^6 → z.mem i=s.mem i) ∧ ∀ i, n^6≤ i → z.mem i=0 := by
  induction k generalizing tape s with
  | zero =>
    have no : ¬s.reg (a+6)≤s.reg (a+3) := by rw [test,pins.cur];unfold ptr;omega
    exact ⟨s,.whileFalse no,fun _ _ => rfl,fun _ _ => rfl,state.empty⟩
  | succ k ih =>
    have yes : s.reg (a+6)≤s.reg (a+3) := by rw [test,pins.cur];unfold ptr;omega
    obtain ⟨v,ev,reg,cur,p,lay,lo⟩ := pop_run P X Y (dropTape tape 1) hn cap (by omega) pins state
    obtain ⟨z,ez,rz,mz,zero⟩ := ih (s:=v) (dropTape tape (1+8+1)) (by omega) p lay (cur.trans test)
    rw [show 10*(k+1)+2=1+8+1+(10*k+2) by omega]
    exact ⟨z,.whileTrue yes ev ez,fun j hj => (rz j hj).trans (reg j hj),
      fun i hi => (mz i hi).trans (lo i hi),zero⟩

theorem clean_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 100≤n) (cap : 3*n^7<radix P n) (hk : k≤n^4) (pins : Pins n a k s)
    (state : Layout n (radix P n) k s.mem) :
    ∃ z, Exec P X Y tape (clean a) s (1+(10*k+2)) z ∧ (∀ j<a, z.reg j=s.reg j) ∧
      (∀ i, i<n^6 → z.mem i=s.mem i) ∧ ∀ i, n^6≤ i → z.mem i=0 := by
  let op := Prim.bin (a+6) .add (a+4) (a+15)
  let v := op.eval P X Y s (tape 0)
  have pv : Pins n a k v := by
    constructor <;> simp (config:={decide:=true}) only [v,op,Prim.eval,Data.write,Nat.add_left_cancel_iff,
      if_false,pins.cur,pins.start,pins.base,pins.one,pins.zero,pins.two]
  have test : v.reg (a+6)=n^6+1 := by
    have := ptr_room hn hk
    simp only [v,op,Prim.eval,Data.write,Op.eval,if_true,pins.start,pins.one]
    exact Nat.mod_eq_of_lt (by unfold ptr at *;omega)
  obtain ⟨z,ez,reg,low,zero⟩ := cleanLoop_run P X Y (dropTape tape 1) hn cap hk pv state test
  refine ⟨z,.seq (.prim op) ez,?_,low,zero⟩
  intro j hj
  rw [reg j hj]
  simp only [v,op,Prim.eval,Data.write,if_neg (show j≠a+6 by omega)]

end XYSort.RAM.Virtual
end

-- Solutions.VirtualSim
section
namespace XYSort.RAM.Virtual
def instr (a : ℕ) : Prim → Cmd
  | .load d x => read a d x
  | .store x y => write a x y
  | p => .prim p

def translate (a : ℕ) : Cmd → Cmd
  | .skip => .skip
  | .prim p => instr a p
  | .seq c d => .seq (translate a c) (translate a d)
  | .ifLE x y c d => .ifLE x y (translate a c) (translate a d)
  | .whileLE x y c => .whileLE x y (translate a c)

structure Access {n : ℕ} (P : Program) (X Y : Fin n → ℝ) : Prop where
  reads : ∀ {a k d x : ℕ} {v : Data} {m : ℕ → ℕ} (tape : ℕ → Fin (radix P n)),
    100≤n → 3*n^7<radix P n → k<n^4 → Pins n a k v → Layout n (radix P n) k v.mem →
    Matches n (radix P n) v.mem m → x<a → d<a → v.reg x<radix P n →
    ∃ t≤32, ∃ z, Exec P X Y tape (read a d x) v t z ∧ Pins n a k z ∧ z.mem=v.mem ∧
      ∀ i<a, z.reg i=if i=d then m (v.reg x)%radix P n else v.reg i
  writes : ∀ {a k x y : ℕ} {v : Data} {m : ℕ → ℕ} (tape : ℕ → Fin (radix P n)),
    100≤n → 3*n^7<radix P n → k<n^4 → Pins n a k v → Layout n (radix P n) k v.mem →
    Matches n (radix P n) v.mem m → x<a → y<a → v.reg x<radix P n →
    ∃ t≤32, ∃ z, Exec P X Y tape (write a x y) v t z ∧ ∃ k'≤k+1, Pins n a k' z ∧
      Layout n (radix P n) k' z.mem ∧
      Matches n (radix P n) z.mem (fun i => if i=v.reg x then v.reg y else m i) ∧
      ∀ i<a, z.reg i=v.reg i

structure Sim (n R a k : ℕ) (s v : Data) : Prop where
  reg : ∀ i<a, v.reg i=s.reg i
  fit : ∀ i<a, clockOrdinary i=true → v.reg i<R
  pins : Pins n a k v
  layout : Layout n R k v.mem
  matchMem : Matches n R v.mem s.mem

variable {a n R k d x : ℕ} {s v w z : Data} {P : Program} {X Y : Fin n → ℝ}
    {tape : ℕ → Fin (radix P n)} {c : Cmd} {t : ℕ}
theorem Sim.set (h : Sim n R a k s v) (pos : 0<R) (pins : Pins n a k w)
    (mem : w.mem=v.mem) (reg : ∀ i<a, w.reg i=if i=d then x%R else v.reg i) :
    Sim n R a k (s.write R d x) w := by
  refine ⟨?_,?_,pins,mem.symm ▸ h.layout,mem.symm ▸ h.matchMem⟩
  · intro i hi
    simp only [reg i hi,h.reg i hi,Data.write]
  · intro i hi ord
    rw [reg i hi];split
    · exact Nat.mod_lt _ pos
    · exact h.fit i hi ord

theorem Sim.put (h : Sim n R a k s v) (pos : 0<R) (hd : d<a) (value : ℕ) :
    Sim n R a k (s.write R d value) (v.write R d value) := by
  refine h.set (w:=v.write R d value) (d:=d) (x:=value) pos ?_ rfl (fun _ _ => rfl)
  constructor <;> simp only [Data.write,show a+3≠d by omega,show a+4≠d by omega,
    show a+5≠d by omega,show a+15≠d by omega,show a+16≠d by omega,show a+17≠d by omega,
    if_false,h.pins.cur,h.pins.start,h.pins.base,h.pins.one,h.pins.zero,h.pins.two]

theorem sim_instr (api : Access P X Y) (hn : 100≤n) (cap : 3*n^7<radix P n)
    (p : Prim) (top' : top p≤a) (det : p.clockDeterministic=true)
    (hk : k<n^4) (h : Sim n (radix P n) a k s v) (coin : Fin (radix P n))
    (other : ℕ → Fin (radix P n)) :
    ∃ u≤32, ∃ w, Exec P X Y other (instr a p) v u w ∧
      ∃ l≤k+1, Sim n (radix P n) a l (p.eval P X Y s coin) w := by
  have pos : 0<radix P n := by omega
  cases p with
  | const d x =>
    simp only [top] at top'
    exact ⟨1,by decide,_,.prim _,k,by omega,h.put pos (by omega) x⟩
  | bin d op x y =>
    simp only [top] at top'
    refine ⟨1,by decide,_,.prim _,k,by omega,?_⟩
    simp only [Prim.eval,h.reg x (by omega),h.reg y (by omega)]
    exact h.put pos (by omega) _
  | query d l r =>
    simp only [top] at top'
    refine ⟨1,by decide,_,.prim _,k,by omega,?_⟩
    simp only [Prim.eval,query_eq h.reg X Y (show topArgs l≤a by omega),
      query_eq h.reg X Y (show topArgs r≤a by omega)]
    exact h.put pos (by omega) _
  | random d => cases det
  | load d x =>
    simp only [top] at top'
    obtain ⟨u,hu,w,ew,pw,mw,rw⟩ := api.reads (d:=d) (x:=x) other hn cap hk h.pins h.layout
      h.matchMem (by omega) (by omega) (h.fit x (by omega) det)
    refine ⟨u,hu,w,ew,k,by omega,h.set pos pw mw ?_⟩
    intro i hi
    rw [rw _ hi,h.reg x (by omega)]
  | store x y =>
    simp only [top] at top'
    have hx : clockOrdinary x=true := (Bool.and_eq_true_iff.mp det).1
    obtain ⟨u,hu,w,ew,l,hl,pw,lw,mw,rw⟩ := api.writes (x:=x) (y:=y) other hn cap hk h.pins
      h.layout h.matchMem (by omega) (by omega) (h.fit x (by omega) hx)
    refine ⟨u,hu,w,ew,l,hl,fun i hi => (rw i hi).trans (h.reg i hi),?_,pw,lw,?_⟩
    · intro i hi ord;rw [rw _ hi];exact h.fit i hi ord
    · rw [h.reg x (by omega),h.reg y (by omega)] at mw
      exact mw

end XYSort.RAM.Virtual
end

-- Solutions.VirtualBasic
section
namespace XYSort.RAM.Virtual
variable {n a k R addr dst src j : ℕ} {s z : Data}
theorem read_safe (ha : 500≤a) (hd : clockOrdinary dst=true) (addr : ℕ) :
    ClockSafe (read a dst addr) := by
  simp only [clockOrdinary,Bool.and_eq_true,bne_iff_ne] at hd
  simp [ClockSafe,Cmd.clockSafe,Prim.clockSafe,read,straight,lookup,found] <;> omega

theorem read_det (ha : 500≤a) (hd : clockOrdinary addr=true) (dst : ℕ) :
    ClockDeterministic (read a dst addr) := by
  simp only [clockOrdinary,Bool.and_eq_true,bne_iff_ne] at hd
  simp [ClockDeterministic,Cmd.clockDeterministic,Prim.clockDeterministic,clockOrdinary,
    read,straight,lookup,found] <;> omega

theorem write_safe (ha : 500≤a) (addr src : ℕ) : ClockSafe (write a addr src) := by
  simp [ClockSafe,Cmd.clockSafe,Prim.clockSafe,write,straight,lookup,alloc,found] <;> omega

theorem write_det (ha : 500≤a) (hd : clockOrdinary addr=true) (hs : clockOrdinary src=true) :
    ClockDeterministic (write a addr src) := by
  simp only [clockOrdinary,Bool.and_eq_true,bne_iff_ne] at hd hs
  simp [ClockDeterministic,Cmd.clockDeterministic,Prim.clockDeterministic,clockOrdinary,
    write,straight,lookup,found,alloc] <;> omega

theorem Pins.keep (h : Pins n a k s)
    (same : ∀ i, i=a+3 ∨ i=a+4 ∨ i=a+5 ∨ i=a+15 ∨ i=a+16 ∨ i=a+17 →
      z.reg i=s.reg i) : Pins n a k z := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  constructor <;> rw [same _ (by omega)] <;> assumption

theorem dir_ok (cap : 3*n^7<R) (fit : j<R) : dir n j<R := by unfold dir;omega

theorem dir_val (hn : 100≤n) (hk : k<n^4) (p : Layout n R k s.mem) :
    s.mem (dir n j)+j%2<n^7 := by
  have h := ptr_room hn hk.le
  by_cases ne : s.mem (dir n j)=0
  · rw [ne];omega
  obtain ⟨x,hx,ex,_⟩ := p.dirs (dir n j) (by unfold dir;omega) ne
  rw [ex];unfold ptr at *;omega

structure Selected (n a j : ℕ) (s : Data) : Prop where
  dir' : s.reg (a+6)=dir n j
  ptr' : s.reg (a+7)=s.mem (dir n j)
  bit : s.reg (a+8)=j%2

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
theorem lookup_run (hn : 100≤n) (cap : 3*n^7<radix P n) (hk : k<n^4)
    (pins : Pins n a k s) (phys : Layout n (radix P n) k s.mem)
    (ha : addr<a) (fit : s.reg addr<radix P n) :
    ∃ z, Exec P X Y tape (straight (lookup a addr)) s 4 z ∧ Pins n a k z ∧
      z.mem=s.mem ∧ (∀ i<a,z.reg i=s.reg i) ∧ Selected n a (s.reg addr) z := by
  let i := s.reg addr
  have d : n^7+i/2<radix P n := dir_ok cap fit
  have f : i/2<radix P n := by omega
  have v := dir_val (j:=i) hn hk phys
  have r : i%2<radix P n := by omega
  have l : s.mem (n^7+i/2)<radix P n := by unfold dir at v;omega
  have start : s.reg addr=i := rfl
  refine ⟨_,straight_exec P X Y _ tape s,pins.keep ?_,rfl,?_,?_⟩
  · intro i hi
    simp only [calculate,lookup,Prim.eval,Data.write,show i≠a+6 by omega,show i≠a+7 by omega,
      show i≠a+8 by omega,if_false]
  · intro i hi
    simp only [calculate,lookup,Prim.eval,Data.write,show i≠a+6 by omega,show i≠a+7 by omega,
      show i≠a+8 by omega,if_false]
  constructor <;> simp [calculate,lookup,Prim.eval,Data.write,Op.eval,
    pins.two,pins.base,start,dir,show addr≠a+6 by omega,show addr≠a+7 by omega,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt r,Nat.mod_eq_of_lt l]

end XYSort.RAM.Virtual
end

-- Solutions.VirtualExec
section
namespace XYSort.RAM.Virtual
variable {a n k : ℕ} {s v z : Data} {P : Program} {X Y : Fin n → ℝ}
    {tape : ℕ → Fin (radix P n)} {c : Cmd} {t : ℕ}
theorem instr_safe (ha : 500≤a) (p : Prim) (h : p.clockSafe=true) : ClockSafe (instr a p) := by
  cases p with
  | load d x => exact read_safe ha (dst:=d) h x
  | store x y => exact write_safe ha x y
  | _ => exact h

theorem instr_det (ha : 500≤a) (p : Prim) (h : p.clockDeterministic=true) :
    ClockDeterministic (instr a p) := by
  cases p with
  | load d x => exact read_det ha (addr:=x) h d
  | store x y => exact write_det ha (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2
  | _ => exact h

theorem translate_safe (ha : 500≤a) (h : ClockSafe c) : ClockSafe (translate a c) := by
  induction c with
  | skip => rfl
  | prim p => exact instr_safe ha p h
  | seq c d ih jh | ifLE _ _ c d ih jh =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ih u,jh v⟩
  | whileLE x y c ih => exact ih h

theorem translate_det (ha : 500≤a) (h : ClockDeterministic c) :
    ClockDeterministic (translate a c) := by
  induction c with
  | skip => rfl
  | prim p => exact instr_det ha p h
  | seq c d ih jh =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ih u,jh v⟩
  | ifLE x y c d ih jh =>
    obtain ⟨g,body⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp body
    exact Bool.and_eq_true_iff.mpr ⟨g,Bool.and_eq_true_iff.mpr ⟨ih u,jh v⟩⟩
  | whileLE x y c ih =>
    obtain ⟨g,u⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨g,ih u⟩

set_option maxHeartbeats 1000000 in
theorem simulate (api : Access P X Y) (hn : 100≤n) (cap : 3*n^7<radix P n)
    (ex : Exec P X Y tape c s t z) (below : Below a c) (det : ClockDeterministic c)
    (room : k+t≤n^4) (h : Sim n (radix P n) a k s v) (other : ℕ → Fin (radix P n)) :
    ∃ u≤32*t, ∃ w, Exec P X Y other (translate a c) v u w ∧
      ∃ l≤k+t, Sim n (radix P n) a l z w := by
  induction ex generalizing v k other with
  | skip => exact ⟨0,by omega,v,.skip,k,by omega,h⟩
  | @prim tape s p =>
    simp only [Below,limit] at below
    rw [Nat.mul_one]
    exact sim_instr api hn cap p (by omega) det (by omega) h (tape 0) other
  | seq _ _ ih jh =>
    obtain ⟨u,v'⟩ := Bool.and_eq_true_iff.mp det
    simp only [Below,limit,max_le_iff] at below
    obtain ⟨x,hx,m,em,l,hl,sm⟩ := ih below.1 u (by omega) h other
    obtain ⟨y,hy,w,ew,r,hr,sw⟩ := jh below.2 v' (by omega) sm (dropTape other x)
    exact ⟨x+y,by omega,w,.seq em ew,r,by omega,sw⟩
  | @ifTrue _ x y _ _ _ _ _ yes _ ih =>
    simp only [Below,limit,max_le_iff] at below
    have d := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp det).2).1
    have g : v.reg x≤v.reg y := by rw [h.reg x (by omega),h.reg y (by omega)];exact yes
    obtain ⟨u,hu,w,ew,l,hl,sw⟩ := ih below.2.1 d (by omega) h (dropTape other 1)
    exact ⟨1+u,by omega,w,.ifTrue g ew,l,by omega,sw⟩
  | @ifFalse _ x y _ _ _ _ _ no _ ih =>
    simp only [Below,limit,max_le_iff] at below
    have d := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp det).2).2
    have g : ¬v.reg x≤v.reg y := by rw [h.reg x (by omega),h.reg y (by omega)];exact no
    obtain ⟨u,hu,w,ew,l,hl,sw⟩ := ih below.2.2 d (by omega) h (dropTape other 1)
    exact ⟨1+u+1,by omega,w,.ifFalse g ew,l,by omega,sw⟩
  | @whileFalse _ x y _ _ no =>
    simp only [Below,limit,max_le_iff] at below
    have g : ¬v.reg x≤v.reg y := by rw [h.reg x (by omega),h.reg y (by omega)];exact no
    exact ⟨2,by omega,v,.whileFalse g,k,by omega,h⟩
  | @whileTrue _ x y _ _ _ _ _ _ yes _ _ ih jh =>
    have bc := below
    simp only [Below,limit,max_le_iff] at bc
    have g : v.reg x≤v.reg y := by rw [h.reg x (by omega),h.reg y (by omega)];exact yes
    obtain ⟨u,hu,m,em,l,hl,sm⟩ := ih bc.2 (Bool.and_eq_true_iff.mp det).2 (by omega) h (dropTape other 1)
    obtain ⟨p,hp,w,ew,r,hr,sw⟩ := jh below det (by omega) sm (dropTape other (1+u+1))
    exact ⟨1+u+1+p,by omega,w,.whileTrue g em ew,r,by omega,sw⟩

end XYSort.RAM.Virtual
end

-- Solutions.VirtualMemory
section
namespace XYSort.RAM.Virtual
variable {n R k i j x : ℕ} {m z v : ℕ → ℕ}
def active (n : ℕ) (m : ℕ → ℕ) (j : ℕ) := j<n^6 ∨ m (dir n j)≠0

def cell (n : ℕ) (m : ℕ → ℕ) (j : ℕ) :=
  if n^6≤ j then m (dir n j)+j%2 else j

theorem active.view_eq (h : active n m j) : view n m j=m (cell n m j) := by
  unfold active at h
  unfold view cell
  split
  · rw [if_neg (by omega)]
  · rfl

theorem active.region (h : active n m j) (p : Layout n R k m) :
    cell n m j<ptr n k ∧ ∀ i<k, cell n m j≠ptr n i+2 := by
  unfold active at h
  unfold cell
  split
  · obtain ⟨x,hx,ex,_⟩ := p.dirs (dir n j) (by unfold dir;omega) (by omega)
    rw [ex];unfold ptr;constructor
    · omega
    intro i hi;omega
  · unfold ptr;constructor
    · omega
    intro i hi;omega

theorem active.inj (a : active n m i) (b : active n m j) (p : Layout n R k m)
    (same : cell n m i=cell n m j) : i=j := by
  unfold active at a b
  unfold cell at same
  by_cases li : i<n^6
  · rw [if_neg (by omega)] at same
    by_cases lj : j<n^6
    · rw [if_neg (by omega)] at same;exact same
    obtain ⟨y,hy,ey,_⟩ := p.dirs (dir n j) (by unfold dir;omega) (by omega)
    rw [if_pos (by omega),ey] at same
    unfold ptr at same;omega
  obtain ⟨x,hx,ex,bx⟩ := p.dirs (dir n i) (by unfold dir;omega) (by omega)
  rw [if_pos (by omega),ex] at same
  by_cases lj : j<n^6
  · rw [if_neg (by omega)] at same;unfold ptr at same;omega
  obtain ⟨y,hy,ey,by'⟩ := p.dirs (dir n j) (by unfold dir;omega) (by omega)
  rw [if_pos (by omega),ey] at same
  have e : y=x := by unfold ptr at same;omega
  subst y
  rw [bx] at by'
  unfold dir at by'
  omega

theorem update_live (p : Layout n R k m) (sim : Matches n R m v)
    (ht : ptr n k≤n^7) (a : active n m j)
    (eq : ∀ l, z l=if l=cell n m j then x else m l) :
    Layout n R k z ∧ Matches n R z (fun i => if i=j then x else v i) := by
  obtain ⟨b,link⟩ := a.region p
  have outside (l : ℕ) (hl : ptr n k≤l) : z l=m l := by rw [eq,if_neg (by omega)]
  have same (i : ℕ) := outside (dir n i) (by unfold dir;omega)
  have back (i : ℕ) (hi : i<k) : z (ptr n i+2)=m (ptr n i+2) := by rw [eq,if_neg (link i hi).symm]
  refine ⟨⟨fun l hl hu => (outside l hl).trans (p.gap _ hl hu),?_,?_⟩,?_⟩
  · intro l hl ne
    rw [outside _ (by omega)] at ne
    obtain ⟨i,hi,ei,bi⟩ := p.dirs l hl ne
    exact ⟨i,hi,(outside _ (by omega)).trans ei,(back i hi).trans bi⟩
  · intro i hi
    obtain ⟨lo,up,bi⟩ := p.back i hi
    rw [back i hi,outside _ (by omega)]
    exact ⟨lo,up,bi⟩
  intro i hi
  by_cases live : active n m i
  · have after : active n z i := by unfold active;rw [same];exact live
    have ec : cell n z i=cell n m i := by unfold cell;rw [same]
    have iff : cell n m i=cell n m j ↔ i=j := ⟨live.inj a p,by intro h;rw [h]⟩
    simp only [after.view_eq,ec,eq,iff,←live.view_eq,sim i hi]
  have ne : i≠j := fun h => live (h ▸ a)
  dsimp only
  rw [if_neg ne,←sim i hi]
  unfold active at live
  unfold view
  simp only [same,if_pos (by omega : n^6≤ i),if_pos (by omega : m (dir n i)=0)]

def expand (n k : ℕ) (m : ℕ → ℕ) (j : ℕ) (i : ℕ) :=
  if i=ptr n k+2 then dir n j else if i=dir n j then ptr n k else m i

theorem allocate (p : Layout n R k m) (sim : Matches n R m v)
    (ht : ptr n k+3<n^7) (hp : 0<ptr n k) (fit : dir n j<R) (empty : m (dir n j)=0) :
    let u := expand n k m j
    Layout n R (k+1) u ∧ Matches n R u v ∧ u (dir n j)=ptr n k := by
  intro u
  have lo : n^7≤dir n j := by unfold dir;omega
  have entry : u (dir n j)=ptr n k := by unfold u expand;rw [if_neg (by omega),if_pos rfl]
  have backlink : u (ptr n k+2)=dir n j := by unfold u expand;rw [if_pos rfl]
  have below (i : ℕ) (hi : i<ptr n k+2) : u i=m i := by
    unfold u expand;rw [if_neg (by omega),if_neg (by omega)]
  have other (i : ℕ) (hi : n^7≤ i) (ne : i≠dir n j) : u i=m i := by
    unfold u expand;rw [if_neg (by omega),if_neg ne]
  refine ⟨⟨?_,?_,?_⟩,?_,entry⟩
  · intro i hi hu
    have h : ptr n k+2< i := by unfold ptr at *;omega
    unfold u expand
    rw [if_neg (by omega),if_neg (by omega),p.gap _ (by omega) hu]
  · intro i hi nz
    by_cases e : i=dir n j
    · subst i;exact ⟨k,by omega,entry,backlink⟩
    rw [other _ hi e] at nz
    obtain ⟨x,hx,ex,bx⟩ := p.dirs _ hi nz
    exact ⟨x,by omega,(other _ hi e).trans ex,(below _ (by unfold ptr;omega)).trans bx⟩
  · intro x hx
    by_cases e : x=k
    · subst x;rw [backlink];exact ⟨lo,fit,entry⟩
    obtain ⟨a,b,c⟩ := p.back x (by omega)
    have ne : m (ptr n x+2)≠dir n j := by
      intro h;rw [h,empty] at c
      have pp : 0<n^6 := by
        by_contra bad;have hp' : n=0 := by by_contra nz;exact bad (by positivity)
        subst n;norm_num at ht
      unfold ptr at c;omega
    rw [below _ (by unfold ptr;omega),other _ a ne]
    exact ⟨a,b,c⟩
  intro i hi
  rw [←sim _ hi]
  unfold view
  split
  · by_cases e : dir n i=dir n j
    · rw [e,entry,empty,if_neg hp.ne',if_pos rfl,below _ (by omega),
        p.gap _ (by omega) (by omega)]
    rw [other _ (by unfold dir;omega) e]
    split
    · rfl
    rename_i nz
    obtain ⟨x,hx,ex,_⟩ := p.dirs (dir n i) (by unfold dir;omega) nz
    rw [ex,below _ (by unfold ptr;omega)]
  · exact below _ (by unfold ptr;omega)

end XYSort.RAM.Virtual
end

-- Solutions.VirtualRun
section
namespace XYSort.RAM.Virtual
variable {n a k R addr dst src j : ℕ} {s z : Data} {m : ℕ → ℕ}
variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
theorem read_run (hn : 100≤n) (cap : 3*n^7<radix P n) (hk : k<n^4)
    (pins : Pins n a k s) (phys : Layout n (radix P n) k s.mem)
    (sim : Matches n (radix P n) s.mem m)
    (ha : addr<a) (hd : dst<a) (fit : s.reg addr<radix P n) :
    ∃ t≤32, ∃ z, Exec P X Y tape (read a dst addr) s t z ∧ Pins n a k z ∧ z.mem=s.mem ∧
      ∀ i<a, z.reg i=if i=dst then m (s.reg addr)%radix P n else s.reg i := by
  have val := sim _ fit
  by_cases high : n^6≤s.reg addr
  swap
  · rw [view,if_neg high] at val
    refine ⟨3,by decide,_,.ifFalse (by rw [pins.start];exact high) (.prim _),pins.keep ?_,rfl,?_⟩
    · intro i hi;exact if_neg (by omega : i≠dst)
    intro i hi
    simp only [Prim.eval,Data.write,val]
  rw [view,if_pos high] at val
  obtain ⟨u,eu,pu,mu,su,hit⟩ := lookup_run P X Y (dropTape tape 1) hn cap hk pins phys ha fit
  have e := hit.ptr'.trans (congrFun mu _)
  by_cases empty : s.mem (dir n (s.reg addr))=0
  · rw [if_pos empty] at val
    refine ⟨7,by decide,_,.ifTrue (by rw [pins.start];exact high)
      (.seq eu (.ifTrue (by rw [e,empty,pu.zero]) (.prim _))),pu.keep ?_,mu,?_⟩
    · intro i hi;exact if_neg (by omega : i≠dst)
    intro i hi;simp [Prim.eval,Data.write,←val,su _ hi]
  rw [if_neg empty] at val
  have b := dir_val (j:=s.reg addr) hn hk phys
  have lim : s.mem (dir n (s.reg addr))+s.reg addr%2<radix P n := by omega
  refine ⟨9,by decide,_,.ifTrue (by rw [pins.start];exact high)
    (.seq eu (.ifFalse (by rw [e,pu.zero];omega)
      (straight_exec P X Y [found a,.load dst (a+9)] _ u))),pu.keep ?_,mu,?_⟩
  · intro i hi
    simp only [calculate,found,Prim.eval,Data.write,show i≠dst by omega,show i≠a+9 by omega,if_false]
  intro i hi
  simp [calculate,found,Prim.eval,Data.write,Op.eval,e,hit.bit,Nat.mod_eq_of_lt lim,
    mu,val,show i≠a+9 by omega,su i hi]

set_option maxHeartbeats 1600000 in
theorem alloc_run (hn : 100≤n) (cap : 3*n^7<radix P n) (hk : k<n^4)
    (pins : Pins n a k s) (hit : Selected n a j s) (hs : src<a) (fit : j<radix P n) :
    ∃ z, Exec P X Y tape (straight (alloc a src)) s 6 z ∧
      Pins n a (k+1) z ∧ (∀ i<a,z.reg i=s.reg i) ∧
      ∀ i, z.mem i=if i=ptr n k+j%2 then s.reg src else expand n k s.mem j i := by
  have ht := ptr_room hn hk.le
  have v1 : ptr n k+2<radix P n := by omega
  have v2 : ptr n k+j%2<radix P n := by omega
  have v3 : ptr n k+2+1<radix P n := by omega
  have next : ptr n k+2+1=ptr n (k+1) := by unfold ptr;omega
  refine ⟨_,straight_exec P X Y _ tape s,?_,?_,?_⟩
  · constructor <;> simp [calculate,alloc,Prim.eval,Data.write,Data.store,Op.eval,pins.cur,
      pins.two,pins.one,pins.zero,pins.start,pins.base,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v3]
    exact next
  · intro i hi
    simp only [calculate,alloc,Prim.eval,Data.write,Data.store,if_false,
      show i≠a+9 by omega,show i≠a+10 by omega,show i≠a+3 by omega]
  · intro i
    simp [calculate,alloc,Prim.eval,Data.write,Data.store,Op.eval,pins.cur,pins.two,hit.bit,
      hit.dir',Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,show src≠a+9 by omega,
      show src≠a+10 by omega,expand]

set_option maxHeartbeats 1600000 in
theorem write_run (hn : 100≤n) (cap : 3*n^7<radix P n) (hk : k<n^4)
    (pins : Pins n a k s) (phys : Layout n (radix P n) k s.mem)
    (sim : Matches n (radix P n) s.mem m)
    (ha : addr<a) (hd : src<a) (fit : s.reg addr<radix P n) :
    ∃ t≤32, ∃ z, Exec P X Y tape (write a addr src) s t z ∧ ∃ k'≤k+1,
      Pins n a k' z ∧ Layout n (radix P n) k' z.mem ∧
      Matches n (radix P n) z.mem (fun i => if i=s.reg addr then s.reg src else m i) ∧
      ∀ i<a, z.reg i=s.reg i := by
  have ht := ptr_room hn hk.le
  by_cases high : n^6≤s.reg addr
  swap
  · have act : active n s.mem (s.reg addr) := .inl (by omega)
    have eq : ∀ i,(s.store addr src).mem i=
        if i=cell n s.mem (s.reg addr) then s.reg src else s.mem i := by
      intro i;rw [cell,if_neg high];rfl
    obtain ⟨p,v⟩ := update_live phys sim (by omega) act eq
    refine ⟨3,by decide,_,.ifFalse (by rw [pins.start];exact high) (.prim _),
      k,by omega,⟨pins.cur,pins.start,pins.base,pins.one,pins.zero,pins.two⟩,p,v,fun _ _ => rfl⟩
  obtain ⟨u,eu,pu,mu,su,hit⟩ := lookup_run P X Y (dropTape tape 1) hn cap hk pins phys ha fit
  have e := hit.ptr'.trans (congrFun mu _)
  let τ := dropTape (dropTape (dropTape tape 1) 4) 1
  by_cases empty : s.mem (dir n (s.reg addr))=0
  · have pp : 0<ptr n k := by unfold ptr;positivity
    obtain ⟨p,v,w⟩ := allocate phys sim ht pp (dir_ok cap fit) empty
    obtain ⟨z,ez,pz,sz,mz⟩ := alloc_run P X Y τ hn cap hk pu hit hd fit
    let y := expand n k s.mem (s.reg addr)
    have live : active n y (s.reg addr) := .inr (by unfold y;rw [w];omega)
    have eq : ∀ i,z.mem i=if i=cell n y (s.reg addr) then s.reg src else y i := by
      intro i
      rw [mz,mu,su _ hd,cell,if_pos high]
      unfold y;rw [w]
    obtain ⟨a',b'⟩ := update_live p v (by unfold ptr at *;omega) live eq
    exact ⟨12,by decide,z,.ifTrue (by rw [pins.start];exact high)
      (.seq eu (.ifTrue (by rw [e,empty,pu.zero]) ez)),k+1,le_rfl,pz,a',b',
        fun i hi => (sz i hi).trans (su i hi)⟩
  have b := dir_val (j:=s.reg addr) hn hk phys
  have lim : s.mem (dir n (s.reg addr))+s.reg addr%2<radix P n := by omega
  let z := calculate P X Y τ u [found a,.store (a+9) src]
  have live : active n s.mem (s.reg addr) := .inr empty
  have eq : ∀ i,z.mem i=if i=cell n s.mem (s.reg addr) then s.reg src else s.mem i := by
    intro i
    simp [z,calculate,found,Prim.eval,Data.write,Data.store,Op.eval,e,hit.bit,
      Nat.mod_eq_of_lt lim,mu,show src≠a+9 by omega,su src hd,cell,high]
  obtain ⟨p,v⟩ := update_live phys sim (by omega) live eq
  refine ⟨9,by decide,z,.ifTrue (by rw [pins.start];exact high)
    (.seq eu (.ifFalse (by rw [e,pu.zero];omega)
      (straight_exec P X Y [found a,.store (a+9) src] _ u))),k,by omega,pu.keep ?_,p,v,?_⟩
  · intro i hi
    simp only [z,calculate,found,Prim.eval,Data.write,Data.store,show i≠a+9 by omega,if_false]
  intro i hi
  simp only [z,calculate,found,Prim.eval,Data.write,Data.store,show i≠a+9 by omega,if_false,su i hi]

end XYSort.RAM.Virtual
end

-- Solutions.VirtualWrap
section
namespace XYSort.RAM.Virtual
def wrap (a : ℕ) (cmd : Cmd) := Cmd.seq (init a) (.seq (translate a cmd) (clean a))

variable {a n : ℕ} {cmd : Cmd}
theorem wrap_safe (ha : 500≤a) (hc : ClockSafe cmd) : ClockSafe (wrap a cmd) :=
  Bool.and_eq_true_iff.mpr ⟨init_safe ha,Bool.and_eq_true_iff.mpr
    ⟨translate_safe ha hc,clean_safe ha⟩⟩

theorem wrap_det (ha : 500≤a) (hc : ClockDeterministic cmd) : ClockDeterministic (wrap a cmd) :=
  Bool.and_eq_true_iff.mpr ⟨init_det ha,Bool.and_eq_true_iff.mpr
    ⟨translate_det ha hc,clean_det ha⟩⟩

theorem access (P : Program) (X Y : Fin n → ℝ) : Access P X Y := by
  constructor
  · intro a k d x v m tape
    exact read_run P X Y tape
  · intro a k x y v m tape
    exact write_run P X Y tape

set_option linter.unusedVariables false in
theorem wrap_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    {s z : Data} {a t : ℕ} {cmd : Cmd} (hn : 100≤n) (hf : 70≤P.factor)
    (ha : 500≤a) (below : Below a cmd) (safe : ClockSafe cmd) (det : ClockDeterministic cmd)
    (sz : t≤n^4) (len : s.reg 0=n)
    (reg : ∀ j<a, clockOrdinary j=true → s.reg j<radix P n)
    (zero : ∀ j, n^6≤j → s.mem j=0)
    (ex : Exec P X Y tape cmd s t z) :
    ∃ u ≤ 100*(t+1), ∃ y, Exec P X Y tape (wrap a cmd) s u y ∧
      (∀ j<a, y.reg j=z.reg j) ∧ (∀ j, j<n^6 → y.mem j=z.mem j) ∧
      (∀ j, n^6≤j → y.mem j=0) := by
  have cap := capacity P hn hf
  obtain ⟨v,ev,mv,rv,pv⟩ := init_run P X Y tape hn cap a len
  have sm : Sim n (radix P n) a 0 s v := by
    refine ⟨rv,?_,pv,?_,?_⟩
    · intro j hj ho;rw [rv _ hj];exact reg _ hj ho
    · rw [mv];exact Layout.init zero hn
    · rw [mv];exact Matches.init zero hn
  obtain ⟨u,hu,w,ew,l,hl,sw⟩ := simulate (access P X Y) hn cap ex below det (by omega)
    sm (dropTape tape 8)
  obtain ⟨y,ey,ry,my,blank⟩ := clean_run P X Y (dropTape (dropTape tape 8) u) hn cap
    (by omega : l≤n^4) sw.pins sw.layout
  have le : n^6≤radix P n := by
    have := Nat.pow_le_pow_right (show 0<n by omega) (by decide : 6≤7)
    omega
  exact ⟨8+(u+(1+(10*l+2))),by omega,y,.seq ev (.seq ew ey),
    fun j hj => (ry j hj).trans (sw.reg j hj),
    fun j hj => (my j hj).trans (sw.matchMem.low hj le),blank⟩

end XYSort.RAM.Virtual
end

-- Solutions.DeliveredReset
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS Endpt
open scoped Classical
variable {n K M k : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n} {U : Program}
    {J G : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
namespace Reset
def retain (j : ℕ) := j=0 ∨ j=1 ∨ j=9 ∨ j=34 ∨ j=81 ∨ j=40 ∨ j=41 ∨ j=42

instance (j : ℕ) : Decidable (retain j) := by unfold retain;infer_instance

def wipe : ℕ → Cmd
  | 0 => .skip
  | j+1 => if retain j then wipe j else .seq (wipe j) (.const j 0)

theorem safe (k : ℕ) : ClockSafe (wipe k) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [wipe]
    split
    · exact ih
    next h =>
      apply Bool.and_eq_true_iff.mpr
      unfold retain at h
      exact ⟨ih,by simp [Cmd.clockSafe,Prim.clockSafe];omega⟩

theorem det (k : ℕ) : ClockDeterministic (wipe k) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [wipe]
    split
    · exact ih
    · exact Bool.and_eq_true_iff.mpr ⟨ih,rfl⟩

structure Done (s z : Data) (k : ℕ) : Prop where
  mem : z.mem=s.mem
  reg : ∀ j, retain j → z.reg j=s.reg j
  zero : ∀ j<k, ¬ retain j → z.reg j=0

theorem run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data) (k : ℕ) :
    ∃ t≤k, ∃ z, Exec P X Y tape (wipe k) s t z ∧ Done s z k := by
  induction k with
  | zero => exact ⟨0,le_rfl,s,.skip,rfl,fun _ _ => rfl,fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨t,ht,v,ev,h⟩ := ih
    rw [wipe]
    split
    next keep =>
      exact ⟨t,by omega,v,ev,h.mem,h.reg,fun j hj no =>
        h.zero j (by have ne : j≠k := fun e => no (e.symm ▸ keep);omega) no⟩
    next no =>
      refine ⟨t+1,by omega,_,.seq ev (.prim (.const k 0)),h.mem,?_,?_⟩
      · intro j hj
        have ne : j≠k := by rintro rfl;contradiction
        exact Eq.trans (if_neg ne) (h.reg _ hj)
      · intro j hj hn
        by_cases e : j=k
        · subst j;simp [Prim.eval,Data.write]
        exact Eq.trans (if_neg e) (h.zero j (by omega) hn)

set_option maxHeartbeats 1000000 in
theorem Done.recovered (h : Done s z k) (hn : 100≤n) (hm : M≤n^2)
    (r : Recovered U s B D T hp G J α) : Recovered U z B D T hp G J α := by
  have mem (i) := congrFun h.mem i
  obtain ⟨y,prep,flow⟩ := r.prep
  refine ⟨⟨(h.reg _ (by decide)).trans r.base.1,(h.reg _ (by decide)).trans r.base.2.1,
    (h.reg _ (by decide)).trans r.base.2.2⟩,(h.reg _ (by decide)).trans r.count,
    (h.reg _ (by decide)).trans r.variables,r.selection,r.chosen,
    ⟨y,prep,fun _ hi => (mem _).trans (flow _ hi)⟩,
    r.compiled.copy (by omega) hm (fun i _ => mem i) (fun i _ _ => mem i) (fun i _ _ => mem i),
    links_move r.links hm (by omega) (fun i _ => mem i),
    ⟨r.gaps.1,r.gaps.2.1,fun i => (mem _).trans (r.gaps.2.2 i)⟩,
    ⟨fun i => (mem _).trans (r.pivots.flag i),(mem _).trans r.pivots.count,
      fun i => (mem _).trans (r.pivots.list i)⟩,
    ⟨fun i => by rw [h.mem];exact r.marks.gap i,fun i => by rw [h.mem];exact r.marks.pivot i⟩,
    fun i => by rw [h.mem];exact r.status i,
    fun i => (mem _).trans_lt (r.fits i),r.small,?_,fun i a b c d => (mem _).trans (r.fresh i a b c d)⟩
  rw [h.mem];exact r.meta

theorem Done.bounds (h : Done s z k) (hn : 100≤n) (hf : 70≤U.factor)
    (hm : M≤n^2) (r : Recovered U z B D T hp G J α) :
    ∀ j<k, clockOrdinary j=true → z.reg j<radix U n := by
  intro j hj ord
  have rad := radix_power_lt U n (by omega : 2≤U.factor+1)
  have sq : 2*n≤n^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  by_cases keep : retain j
  · simp only [clockOrdinary,Bool.and_eq_true,bne_iff_ne] at ord
    rcases keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [r.base.1];omega
    · rw [r.base.2.1];omega
    · rw [r.base.2.2];omega
    · rw [r.count];omega
    · rw [r.variables];have := r.small;omega
    all_goals omega
  rw [h.zero _ hj keep];omega

theorem fresh (hn : 1000≤n) (hm : M≤n^2) (r : Recovered U s B D T hp G J α) :
    Blank n s := by
  have size : 1000*n^5≤n^6 := by rw [pow_succ' n 5];exact Nat.mul_le_mul_right _ hn
  have low : n^2≤n^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have small : n≤n^2 := Nat.le_self_pow (by decide) _
  intro i hi
  exact r.fresh i (by omega) (by omega) (by omega) (by omega)

end Reset
end XYSort.RAM.Request
end

-- Solutions.FinishDelivered
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS Endpt
open scoped Classical
variable {n K M k : ℕ} {s v z y : Data} {P Q : Fin M → IndexPair n}
namespace Reset
theorem output (hn : 120000000≤n) (hk : 500≤k)
    (mem : v.mem=s.mem) (out : Delivered P Q v z)
    (reg : ∀ j<k, y.reg j=z.reg j) (eq : ∀ j, j<n^6 → y.mem j=z.mem j)
    (blank : Blank n y) : ∃ A B, RowOutput P Q s y A B := by
  obtain ⟨A,B,pos,inj,len,loss,sample,base,lo,hi,arr⟩ := out
  have n2 : n≤n^2 := Nat.le_self_pow (by decide) _
  have n3 : 60*n^2≤n^3 := by rw [pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
  have n4 : 60*n^3≤n^4 := by rw [pow_succ' n 3];exact Nat.mul_le_mul_right _ (by omega)
  have n5 : n^4≤n^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have n6 : 2*n^5≤n^6 := by rw [pow_succ' n 5];exact Nat.mul_le_mul_right _ (by omega)
  have bound : 400000000*n^2≤n^4 := by
    rw [show n^4=n^2*n^2 by ring]
    exact Nat.mul_le_mul_right _ ((by decide : 400000000≤120000000^2).trans (Nat.pow_le_pow_left hn 2))
  refine ⟨A,B,pos,inj,len,loss,?_,
    ⟨(reg _ (by omega)).trans base.1,(reg _ (by omega)).trans base.2.1,
      (reg _ (by omega)).trans base.2.2⟩,
    ⟨n^3,n^4,by omega,by omega,n5,(reg _ (by omega)).trans lo,(reg _ (by omega)).trans hi,?_⟩,blank⟩
  · intro j hj
    have := sampleLength_le (by omega : 2≤n)
    rw [eq _ (by omega),sample _ hj,mem]
  · intro i ht j hj
    have le := Nat.mul_le_mul_right (3*n) ht.le
    unfold WT.blocks at le
    rw [show (120000000*n+6)*(3*n)=360000000*n^2+18*n by ring] at le
    exact (eq _ (by omega)).trans (arr i ht j hj)

def guarded (body : Cmd) :=
  Cmd.seq (wipe (Virtual.limit body)) (Virtual.wrap (Virtual.limit body) body)

theorem size {t d : ℕ} (hn : 0<n) (hd : d≤n) (ht : t≤d*budget n) : t≤n^4 := by
  have b : budget n≤n^3 := by
    rw [budget,pow_succ n 2]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt
      ((Nat.log_le_self 2 (Nat.log 2 n)).trans_lt (Nat.log_lt_self 2 hn.ne')))
  rw [pow_succ' n 3]
  exact ht.trans (Nat.mul_le_mul hd b)

set_option maxHeartbeats 1900000 in
theorem apply {body : Cmd} {d f e : ℕ} (h : FitsDelivered body d f e) :
    FitsRecovered (guarded body) (Virtual.limit body+100*(d+1)) (max 70 f) e := by
  obtain ⟨sf,dt,go⟩ := h
  have hk := Virtual.limit_large body
  refine ⟨Bool.and_eq_true_iff.mpr ⟨safe _,Virtual.wrap_safe hk sf⟩,
    Bool.and_eq_true_iff.mpr ⟨det _,Virtual.wrap_det hk dt⟩,?_⟩
  filter_upwards [go,eventually_ge_atTop 120000000,eventually_ge_atTop d] with n solve hn hd
  intro U hU M hm tag P Q p q X Y ε pert a pos mono T useful K B D hp G J α heavy ex
  obtain ⟨bad,risk,run⟩ := solve U (by omega) M hm tag P Q p q X Y ε pert pos mono
    T useful K B D hp G J α heavy ex
  refine ⟨bad,risk,?_⟩
  intro w hw s recov seed tape
  have hM := hm.trans (sampleLength_le (by omega : 2≤n))
  obtain ⟨u,hu,v,ev,hv⟩ := Reset.run U X Y tape s (Virtual.limit body)
  have rec' := hv.recovered (by omega) hM recov
  have seed' : BlockDraw.Seed w v := fun i => (congrFun hv.mem _).trans (seed i)
  let τ := dropTape tape u
  obtain ⟨t,ht,z,ez,out⟩ := run w hw v rec' seed' τ
  obtain ⟨b,hb,y,ey,reg,mem,blank⟩ := Virtual.wrap_correct U X Y τ
    (by omega) (by omega) hk (Virtual.below_limit body) sf dt (size hp hd ht) rec'.base.1
    (hv.bounds (by omega) (by omega) hM rec') (fresh (by omega) hM rec') ez
  refine ⟨u+b,?_,y,.seq ev ey,output hn hk hv.mem out reg mem blank⟩
  have bg : 1≤budget n := Nat.mul_pos (Nat.pow_pos hp) (Nat.succ_pos _)
  have c := Nat.le_mul_of_pos_right (Virtual.limit body) bg
  rw [Nat.add_mul,Nat.mul_assoc 100,Nat.add_mul d,one_mul]
  omega

end Reset
theorem finish_delivered (h : ∃ body d f e, FitsDelivered body d f e) :
    ∃ body d f e, FitsRecovered body d f e := by
  obtain ⟨body,d,f,e,ok⟩ := h
  exact ⟨_,_,_,_,Reset.apply ok⟩

end XYSort.RAM.Request
end

-- Solutions.GramSettled
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
theorem gather_clean (S : Fast.Scheme) (H : ℕ) : FP.WLS.Clean (gather S H) :=
  (buildPlan_clean _ _).seq (FP.WLS.Clean.seq ⟨Cut.Columns.safe,Cut.Columns.det⟩ sampleStage_clean)

end
end XYSort.RAM.Request
end

-- Solutions.GramAfter
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
local notation "live₀" => (fun i => AllBlocks.active A₀ n (rowsPart.id i))
local notation "ker₀" => (PCols.kernel g₀ J)
local notation "den₀" => (PCols.den g₀ J)
variable {h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y}
theorem Panel.stored (p : Panel h z) (hn : 5000≤n) :
    FP.Code z wid₀ (300*n^5+J.card*wid₀) den₀ ∧
      FP.Rect z wid₀ (312*n^5) (J.card*wid₀) wid₀ ker₀ := by
  obtain ⟨p1,p2,p3,p4,p5,_⟩ := cap_powers hn
  have b := h.survey.keep
  constructor
  · intro t ht
    have le : (J.card+1)*wid₀≤2*n^2 := b.size
    rw [add_mul,one_mul] at le
    rw [p.frame _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact b.dets J.card le_rfl t ht
  · intro i j t ht
    have cell := PJ.GP.cell_end i j (312*n^5) wid₀
    have le : q₀*J.card*wid₀≤4*n^3 := b.areas
    rw [p.frame _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact b.target i j t ht

set_option maxHeartbeats 1200000 in
theorem Panel.post (p : Panel h z) (old : Recovered U s B D T hp G J α)
    (ph : Supported S H n U) (rates : AllBlocks.GoodRates n) : Post h z := by
  have hn := ph.large
  have sys := old.extended (by omega) ph.few
  have qle := sys.inputCount.le
  have q := old.small
  have mass := h.mass ph old
  have gm := old.selection.mass
  have basis := old.selection.order
  have v := h.matrix old
  have est := AllBlocks.estimates (R:=rowsPart) v rates qle q sys.size mass rfl
    h.reduced.colpos h.total y
  have goal := est.shuffle (perm n A₀ C₀ rowsPart e)
  have ln : (A₀).N≤14*n := L.size.trans (sys.gapCount.trans (by omega))
  have height : PCols.ratioHeight n q₀+2≤wid₀ :=
    (Nat.add_le_add_left (by decide : 2≤32) _).trans
      (ph.toPhase.order qle old.selection.basis.size).2.1
  have kg := Restore.kernel_size basis (by omega : 2≤n) q gm
  obtain ⟨den,ker⟩ := p.stored ph.toPhase.big
  refine ⟨p,sys,v,mass,goal,?_,ln,height,h.survey.keep.size,h.survey.keep.areas,
    (PCols.den_bounds basis hp gm).1,Ratio.source_fit (PCols.den_size basis hp gm) height,
    fun i j => Ratio.source_fit (kg i j) height,den,ker⟩
  intro i
  let j : Fin (rowsPart.m i) := ⟨0,rowsPart.pos i⟩
  rw [←rowsPart.label i j]
  exact (Cut.number_bound _ _).trans_lt ((v.rowBin _
    (mem_sdiff.mp (rowsPart.mem i j)).1).trans_le (ln.trans (by omega)))

theorem Panel.sample (p : Panel h z) (hn : 5000≤n) (j : ℕ) (hj : j<sampleLength n) :
    z.mem (1+4*n^2+j)=s.mem (1+4*n^2+j) := by
  obtain ⟨p1,p2,p3,p4,p5,_⟩ := cap_powers hn
  have := sampleLength_le (by omega : 2≤n)
  rw [p.frame _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact h.survey.frame _ (by omega)

end
end XYSort.RAM.Request
end

-- Solutions.GramReduction
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 4000
variable {n M K H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {body : Cmd} {d f : ℕ}
theorem Delivered.move (h : Delivered P Q v z)
    (keep : ∀ j<sampleLength n, v.mem (1+4*n^2+j)=s.mem (1+4*n^2+j)) :
    Delivered P Q s z := by
  obtain ⟨a,b,pos,inj,len,loss,sample,rest⟩ := h
  exact ⟨a,b,pos,inj,len,loss,fun j hj => (sample j hj).trans (keep j hj),rest⟩

theorem delivered_time {a b c : ℕ}
    (ha : a≤gatherFactor S H*n^2) (hb : b≤bothFactor S H*n^2) (hc : c≤d*budget n) :
    a+(b+c)≤(gatherFactor S H + bothFactor S H + d)*budget n := by
  have le : n^2≤budget n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [Nat.add_mul,Nat.add_mul,← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (ha.trans (Nat.mul_le_mul_left _ le))
    (hb.trans (Nat.mul_le_mul_left _ le))) hc

set_option maxHeartbeats 1800000 in
theorem delivered_of_panel (hh : 8^1000≤H) (solver : FitsPanel S H body d f) :
    FitsDelivered (.seq (gather S H) (.seq (both S H) body))
      (gatherFactor S H + bothFactor S H + d) (max f (max (capFactor S H) (Fast.factor H))) 2 := by
  obtain ⟨safe,det,solve⟩ := solver
  have clean := (gather_clean S H).seq ((both_clean S H).seq (show FP.WLS.Clean body from ⟨safe,det⟩))
  have h100 : 8^100≤H := (Nat.pow_le_pow_right (by decide : 0<8) (by decide : 100≤1000)).trans hh
  refine ⟨clean.1,clean.2,?_⟩
  filter_upwards [solve,Supported.eventual S H h100,AllBlocks.good_rates,FP.WLS.Block.width_eventual,
    PCols.ratio_eventual H hh,width_51 S H ((by decide : 2≤8^100).trans h100)]
      with n run atPhase rates size space width
  intro U hu M hm tag P Q _ _ X Y ε pert point pos mono T useful K B D hp G J α heavy witness
  obtain ⟨enough,hf⟩ := max_le_iff.mp hu
  obtain ⟨hc,hs⟩ := max_le_iff.mp hf
  have ph := atPhase U hc
  have hn := ph.toPhase.big
  have small := hm.trans (sampleLength_le (by omega))
  have room := space U (Nat.le_succ_of_le hs)
  obtain ⟨bad,risk,go⟩ := gather_run U X Y ph.toPhase hm pert mono pos useful heavy witness
  refine ⟨bad,?_,?_⟩
  · push_cast
    exact risk.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast (show 1≤n by omega)) (by decide)))
  intro w hw s old seed tape
  obtain ⟨a,ha,v,ev,L,l,r,e,y,h⟩ := go w hw s old seed tape
  obtain ⟨b,hb,z,ez,p⟩ := h.both_run old ph small X Y (dropTape tape a)
  have post := p.post old ph rates
  have available := post.available X Y old ph small size room width
  obtain ⟨c,hc,out,ex,res⟩ := run U enough ph M small X Y (dropTape (dropTape tape a) b)
    tag P Q K B D T hp G J α (gap P Q point) L l r e y s v z old h post available
  exact ⟨a+(b+c),delivered_time ha hb hc,out,.seq ev (.seq ez ex),res.move (p.sample hn)⟩

end XYSort.RAM.Request
end

-- Solutions.TrialReduction
section
namespace XYSort.RAM.Request
open FP.WLS
set_option exponentiation.threshold 4000
theorem config_exists (fast : MME.matMulExp ℚ < 12/5) : Nonempty Block.Config := by
  obtain ⟨S⟩ := Fast.has_scheme fast
  refine ⟨⟨S,8^1000,FM.Multi.scheme_bound S,le_rfl,3000,?_⟩⟩
  rw [show 8=(2:ℕ)^3 by rfl,←pow_mul]

/-- The construction commits to one bilinear scheme, one interpolation base,
and one finite trial program before quantifying over the input length. -/
theorem main_of_trial (C : Block.Config) {body : Cmd} {k w : ℕ}
    (hc : Clean body) (trial : Block.OneTrial C body k w) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by
  obtain ⟨a,d,f,h⟩ := panel_of_trial C.S C.K C.large C hc trial
  exact main_of_recovered (finish_delivered ⟨_,_,_,_,delivered_of_panel C.large h⟩)

end XYSort.RAM.Request
end

-- Solutions.Sorting
section
namespace XYSort
theorem sort_sums_from_exponent (fast : MME.matMulExp ℚ < 12/5) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by
  obtain ⟨C⟩ := RAM.Request.config_exists fast
  obtain ⟨body,k,w,hc,run⟩ := RAM.FP.WLS.Block.one_trial C
  exact RAM.Request.main_of_trial C hc run

end XYSort
end

open XYSort in
theorem solution :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by
  exact XYSort.sort_sums_from_exponent (lt_trans (mme_omega_lt_2376 (K := ℚ)) (by norm_num))
