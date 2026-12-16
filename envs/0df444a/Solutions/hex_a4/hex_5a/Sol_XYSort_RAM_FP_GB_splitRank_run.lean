-- Prove2me | solution 1 for XYSort.RAM.FP.GB.splitRank_run
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:04:56.284748+00:00
-- url     : https://prove2.me/submissions/8a3c1f78-e6c9-4e68-9983-0eab077c7d14

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_3d.hex_06.Thm_XYSort_RAM_FP_WLS_invert_correct
import Theorems.hex_2c.hex_fe.Thm_XYSort_RAM_FP_GridMul_mul_correct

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

end XYSort.PivotBasis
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

/-- Constant-cost loop body, with exact total running time. -/
theorem exec_range (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (cost : ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ b, Exec P X Y w body a cost b ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ z, Exec P X Y tape (rangeLoop cur last one body) s ((cost+3)*m+2) z ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have step (i) (h : i < m) (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) := body_ok i h a w hc hl ho inv
  obtain ⟨t,z,hz,hlo,hhi,post⟩ := exec_range_bounds P X Y tape s body I
    (fun _ => cost) (fun _ => cost) diff diff' pos space start stop unit init (by
      intro i h a w hc hl ho inv
      obtain ⟨b,hb,rest⟩ := step i h a w hc hl ho inv
      exact ⟨_,b,hb,le_rfl,le_rfl,rest⟩)
  rw [rangeCost_const] at hlo hhi
  exact ⟨z,le_antisymm hhi hlo ▸ hz,post⟩

end XYSort.RAM
end

-- Solutions.OutputLoop
section
namespace XYSort.RAM
variable {n base i : ℕ}
theorem indexCell_div (x : Cell n) : (indexCell n x).val / n = x.1.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_div (Nat.zero_lt_of_lt x.2.isLt),
    Nat.div_eq_of_lt x.2.isLt,Nat.add_zero]

theorem indexCell_rem (x : Cell n) : (indexCell n x).val % n = x.2.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt x.2.isLt]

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

-- Solutions.ProjectionRound
section
namespace XYSort.Projection
open Matrix Finset
open scoped Matrix.Norms.L2Operator
theorem roundDyadic_error (b : ℕ) (x : ℝ) :
    |roundDyadic b x - x| ≤ 1 / (2:ℝ)^b := by
  unfold roundDyadic
  have h : (0:ℝ) < 2^b := by positivity
  rw [abs_sub_comm,sub_div' h.ne',abs_div,abs_of_pos h]
  exact div_le_div_of_nonneg_right ((abs_sub_round _).trans (by norm_num)) h.le

variable {ι κ : Type}
theorem roundMatrix_symm (b : ℕ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (roundMatrix b A).IsSymm :=
  hA.map _

variable [Fintype ι] [Fintype κ] [DecidableEq κ]
/-- Cauchy-Schwarz applied to each row converts a uniform entry bound
into an operator norm bound, also for a rectangular block. -/
theorem opNorm_le_of_entries (A : Matrix ι κ ℝ) {k : ℕ} {δ : ℝ}
    (hrow : Fintype.card ι ≤ k) (hcol : Fintype.card κ ≤ k)
    (hδ : 0 ≤ δ) (hentry : ∀ i j, |A i j| ≤ δ) :
    ‖A‖ ≤ k * δ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  change ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ ι)‖ ≤ k * δ * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  have hrow' : (Fintype.card ι : ℝ) ≤ k := by exact_mod_cast hrow
  have hcol' : (Fintype.card κ : ℝ) ≤ k := by exact_mod_cast hcol
  have row (i : ι) : ∑ j, (A i j)^2 ≤ k * δ^2 := by
    calc
      _ ≤ ∑ _j : κ, δ^2 := by
        apply sum_le_sum
        intro j _
        exact sq_le_sq.mpr ((hentry i j).trans (le_abs_self _))
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcol' (sq_nonneg _)
  have normx : (∑ j, (x.ofLp j)^2) = ‖x‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∑ _i : ι, k * δ^2 * ‖x‖^2 := by
      apply sum_le_sum
      intro i _
      simp only [Real.norm_eq_abs,sq_abs]
      exact (sum_mul_sq_le_sq_mul_sq univ (A i) x.ofLp).trans
        (mul_le_mul (row i) normx.le (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    _ ≤ k * (k * δ^2 * ‖x‖^2) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hrow' (by positivity)
    _ = _ := by ring

theorem roundMatrix_error (b : ℕ) (A : Matrix ι κ ℝ) {k : ℕ}
    (hrow : Fintype.card ι ≤ k) (hcol : Fintype.card κ ≤ k) :
    ‖roundMatrix b A - A‖ ≤ (k:ℝ) / 2^b := by
  rw [div_eq_mul_one_div]
  exact opNorm_le_of_entries _ hrow hcol (by positivity)
    (fun i j => roundDyadic_error b (A i j))

end XYSort.Projection
end

-- Solutions.SchurExact
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def X (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (J : Matrix κ κ ℝ) :=
  fromBlocks A C Cᵀ J

variable {A U : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J V : Matrix κ κ ℝ}
omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pos_A (h : (X A C J).PosDef) : A.PosDef :=
  h.submatrix (Sum.inl_injective (β := κ))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pos_J (h : (X A C J).PosDef) : J.PosDef :=
  h.submatrix (Sum.inr_injective (α := ι))

theorem L_unit (U : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) : IsUnit (L U C) := by
  let W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 (U*C) 0 1
  have hw : W * L U C = 1 := by simp [W,L,fromBlocks_multiply]
  have hw' : L U C * W = 1 := by simp [W,L,fromBlocks_multiply]
  exact ⟨⟨_,W,hw',hw⟩,rfl⟩

theorem eliminate (h : (X A C J).PosDef) :
    X A C J * L A⁻¹ C = fromBlocks A 0 Cᵀ (Y C J A⁻¹) := by
  have hA := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  simp [X,L,fromBlocks_multiply,Y,← Matrix.mul_assoc,hA,sub_eq_neg_add]

theorem diagonalize (h : (X A C J).PosDef) :
    (L A⁻¹ C)ᵀ * X A C J * L A⁻¹ C = middle A (Y C J A⁻¹) := by
  have hA := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  have ht : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_A h).inv.isHermitian.eq
  rw [Matrix.mul_assoc,eliminate h]
  simp [middle,L,fromBlocks_multiply,fromBlocks_transpose,ht,Matrix.mul_assoc,hA]

theorem pos_Y (h : (X A C J).PosDef) : (Y C J A⁻¹).PosDef := by
  have hp := h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (L_unit A⁻¹ C))
  rw [conjTranspose_eq_transpose_of_trivial,diagonalize h] at hp
  exact hp.submatrix (Sum.inr_injective (α := ι))

/-- The displayed block inverse of Claim A.1. -/
theorem inverse_formula (h : (X A C J).PosDef) :
    (X A C J)⁻¹ = combine C A⁻¹ (Y C J A⁻¹)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [combine,← Matrix.mul_assoc,← Matrix.mul_assoc,eliminate h]
  have hA := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  have hV := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_Y h).isUnit)
  have ht : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_A h).inv.isHermitian.eq
  simp [middle,L,fromBlocks_multiply,fromBlocks_transpose,hA,hV,ht]

/-- The lower-right panel is the inverse Schur complement. -/
theorem inverse_22 (h : (X A C J).PosDef) :
    (X A C J)⁻¹.submatrix Sum.inr Sum.inr = (Y C J A⁻¹)⁻¹ := by
  rw [inverse_formula h]
  ext i j
  simp [combine,L,middle,fromBlocks_multiply,fromBlocks_transpose]

end
end XYSort.Schur
end

-- Solutions.SchurBounds
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
private theorem norm_one_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  have h : ‖diagonal (fun _ : ι => (1:ℝ))‖ ≤ 1 := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    exact norm_one.le
  simpa using h

private theorem col_embed_norm (e : κ → ι) (he : Function.Injective e) :
    ‖(1 : Matrix ι ι ℝ).submatrix id e‖ ≤ 1 := by
  let Z := (1 : Matrix ι ι ℝ).submatrix id e
  have gram : Zᴴ * Z = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial]
    unfold Z
    rw [transpose_submatrix,transpose_one,← submatrix_mul _ _ _ _ _ Function.bijective_id,
        Matrix.one_mul,submatrix_one _ he]
  have hh := l2_opNorm_conjTranspose_mul_self Z
  rw [gram] at hh
  change ‖Z‖ ≤ 1
  nlinarith [norm_one_le (ι := κ),sq_nonneg (‖Z‖-1)]

/-- Restricting the domain and codomain to coordinate subsets does not
increase the Euclidean operator norm, including for rectangular blocks. -/
theorem norm_submatrix_le (M : Matrix ι ι ℝ) {e : κ → ι} {f : τ → ι}
    (he : Function.Injective e) (hf : Function.Injective f) :
    ‖M.submatrix e f‖ ≤ ‖M‖ := by
  let R := (1 : Matrix ι ι ℝ).submatrix id e
  let S := (1 : Matrix ι ι ℝ).submatrix id f
  have eq : Rᴴ * M * S = M.submatrix e f := by
    rw [conjTranspose_eq_transpose_of_trivial]
    unfold R S
    rw [transpose_submatrix,transpose_one]
    have el : (1 : Matrix ι ι ℝ).submatrix e id * M = M.submatrix e id := by
      simpa using (submatrix_mul (1 : Matrix ι ι ℝ) M e id id Function.bijective_id).symm
    rw [el,← submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.mul_one]
  have hr : ‖Rᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose _).le.trans (col_embed_norm e he)
  have hs : ‖S‖ ≤ 1 := col_embed_norm f hf
  rw [← eq]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hs).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hr)))

local notation "op₂" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
private theorem inner_nonneg {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ ⟪op₂ A x, x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM,star_trivial]
  simpa only [star_trivial] using ha.dotProduct_mulVec_nonneg x.ofLp

private theorem inner_symm {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (x y : EuclideanSpace ℝ ι) : ⟪op₂ A y, x⟫ = ⟪op₂ A x, y⟫ := by
  have ht : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using ha.isHermitian.eq
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    ofLp_toEuclideanCLM,ofLp_toEuclideanCLM,star_trivial,star_trivial,
    dotProduct_mulVec,← mulVec_transpose,ht,dotProduct_comm]

/-- Norm monotonicity in the positive semidefinite order. The real
polarization inequality follows by testing positivity at x-y. -/
theorem norm_le_of_psd {A B : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (hab : (B-A).PosSemidef) : ‖A‖ ≤ ‖B‖ := by
  have bound (x : EuclideanSpace ℝ ι) (hx : ‖x‖ = 1) :
      ⟪op₂ A x,x⟫ ≤ ‖B‖ := by
    have h := inner_nonneg hab x
    rw [map_sub,_root_.sub_apply,inner_sub_left,sub_nonneg] at h
    refine h.trans ((le_abs_self _).trans ?_)
    have hu := (op₂ B).le_opNorm x
    rw [l2_opNorm_toEuclideanCLM,hx,mul_one] at hu
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by rwa [hx,mul_one])
  rw [← l2_opNorm_toEuclideanCLM A]
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (norm_nonneg _)
  intro x y hx hy
  change ⟪op₂ A x,y⟫ ≤ ‖B‖
  have h := inner_nonneg ha (x-y)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,inner_symm ha x y] at h
  linarith only [h,bound x hx,bound y hy]

variable {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J : Matrix κ κ ℝ} {Λ : ℝ}
/-- The Schur complement is bounded above by the trailing principal block. -/
theorem norm_Y (h : (X A C J).PosDef) :
    ‖Y C J A⁻¹‖ ≤ ‖X A C J‖ := by
  have hj := norm_submatrix_le (X A C J) (Sum.inr_injective (α := ι)) (Sum.inr_injective (α := ι))
  rw [show (X A C J).submatrix Sum.inr Sum.inr = J by rfl] at hj
  refine (norm_le_of_psd (pos_Y h).posSemidef ?_).trans hj
  rw [Y,sub_sub_cancel]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (pos_A h).inv.posSemidef.conjTranspose_mul_mul_same C

/-- The extra term in the top-left block of the inverse is positive semidefinite. -/
theorem inverse_11 (h : (X A C J).PosDef) :
    (X A C J)⁻¹.submatrix Sum.inl Sum.inl =
      A⁻¹ + (A⁻¹*C) * (Y C J A⁻¹)⁻¹ * (A⁻¹*C)ᵀ := by
  rw [inverse_formula h]
  ext i j
  simp [combine,L,middle,fromBlocks_multiply,fromBlocks_transpose]

/-- The inverse of the leading block is bounded above by the leading
block of the inverse. -/
theorem norm_A_inv (h : (X A C J).PosDef) :
    ‖A⁻¹‖ ≤ ‖(X A C J)⁻¹‖ := by
  have ha := norm_submatrix_le (X A C J)⁻¹
    (Sum.inl_injective (β := κ)) (Sum.inl_injective (β := κ))
  refine (norm_le_of_psd (pos_A h).inv.posSemidef ?_).trans ha
  rw [inverse_11 h,add_sub_cancel_left]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (pos_Y h).inv.posSemidef.mul_mul_conjTranspose_same (A⁻¹*C)

theorem norm_Y_inv (h : (X A C J).PosDef) :
    ‖(Y C J A⁻¹)⁻¹‖ ≤ ‖(X A C J)⁻¹‖ := by
  rw [← inverse_22 h]
  exact norm_submatrix_le _ Sum.inr_injective Sum.inr_injective

/-- Exact inheritance of the spectral bounds in Claim A.1 for both
recursive inputs, and a bound for the coupling block. -/
theorem recursive_bounds (h : (X A C J).PosDef)
    (hx : ‖X A C J‖ ≤ Λ) (hi : ‖(X A C J)⁻¹‖ ≤ Λ) :
    A.PosDef ∧ (Y C J A⁻¹).PosDef ∧
    ‖A‖ ≤ Λ ∧ ‖A⁻¹‖ ≤ Λ ∧ ‖Y C J A⁻¹‖ ≤ Λ ∧ ‖(Y C J A⁻¹)⁻¹‖ ≤ Λ ∧ ‖C‖ ≤ Λ := by
  have ha := norm_submatrix_le (X A C J) (Sum.inl_injective (β := κ)) (Sum.inl_injective (β := κ))
  rw [show (X A C J).submatrix Sum.inl Sum.inl = A by rfl] at ha
  have hc := norm_submatrix_le (X A C J) (Sum.inl_injective (β := κ)) (Sum.inr_injective (α := ι))
  rw [show (X A C J).submatrix Sum.inl Sum.inr = C by rfl] at hc
  exact ⟨pos_A h,pos_Y h,ha.trans hx,(norm_A_inv h).trans hi,
    (norm_Y h).trans hx,(norm_Y_inv h).trans hi,hc.trans hx⟩

end
end XYSort.Schur
end

-- Solutions.SchurFactors
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U U' : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {V V' : Matrix κ κ ℝ}
variable {Λ r e₁ e₂ γ : ℝ}
private def euc {α : Type} (v : α → ℝ) : EuclideanSpace ℝ α := WithLp.toLp 2 v

omit [DecidableEq ι] [DecidableEq κ] in
private lemma split_norm (x : ι ⊕ κ → ℝ) :
    ‖euc x‖ ^ 2 = ‖euc (x ∘ Sum.inl)‖ ^ 2 + ‖euc (x ∘ Sum.inr)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  rfl

omit [DecidableEq ι] in
private lemma block_apply_le (h : ‖C‖ ≤ r) (x : κ → ℝ) :
    ‖euc (C *ᵥ x)‖ ^ 2 ≤ r ^ 2 * ‖euc x‖ ^ 2 := by
  have hr := (norm_nonneg _).trans h
  rw [← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mpr
  exact (l2_opNorm_mulVec C (euc x)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private lemma blocks_norm_le {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ‖euc (A *ᵥ x)‖ ^ 2 ≤ r ^ 2 * ‖euc x‖ ^ 2) :
    ‖A‖ ≤ r := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [mul_pow]
  exact h x.ofLp

theorem norm_middle_le (hU : ‖U‖ ≤ r) (hV : ‖V‖ ≤ r) :
    ‖middle U V‖ ≤ r := by
  apply blocks_norm_le ((norm_nonneg U).trans hU)
  intro x
  rw [middle, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    split_norm, split_norm x, mul_add]
  exact add_le_add (block_apply_le hU _) (block_apply_le hV _)

private lemma norm_upper_le (C : Matrix ι κ ℝ) :
    ‖fromBlocks (0 : Matrix ι ι ℝ) C 0 (0 : Matrix κ κ ℝ)‖ ≤ ‖C‖ := by
  apply blocks_norm_le (norm_nonneg _)
  intro x
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_mulVec, zero_add, zero_add,
    split_norm, split_norm x, mul_add]
  have h : euc (0 : κ → ℝ) = 0 := WithLp.toLp_zero 2
  change ‖euc (C *ᵥ (x ∘ Sum.inr))‖ ^ 2 + ‖euc (0 : κ → ℝ)‖ ^ 2 ≤ _
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact (block_apply_le (le_refl ‖C‖) _).trans (le_add_of_nonneg_left (by positivity))

theorem norm_middle_sub_le (hU : ‖U' - U‖ ≤ e₁) (hV : ‖V' - V‖ ≤ e₂) :
    ‖middle U' V' - middle U V‖ ≤ e₁ + e₂ := by
  have eq : middle U' V' - middle U V = middle (U' - U) (V' - V) := by
    simp only [middle,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,neg_zero,add_zero]
  rw [eq]
  exact norm_middle_le (hU.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hV)))
    (hV.trans (le_add_of_nonneg_left ((norm_nonneg _).trans hU)))

private lemma identity_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  have eq := l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℝ)
  rw [conjTranspose_one, Matrix.one_mul] at eq
  nlinarith [sq_nonneg (‖(1 : Matrix ι ι ℝ)‖ - 1)]

theorem norm_L_le (hΛ : 1 ≤ Λ) (hU : ‖U‖ ≤ 2 * Λ) (hC : ‖C‖ ≤ Λ) :
    ‖L U C‖ ≤ 3 * Λ ^ 2 := by
  have eq : L U C =
      (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) +
        fromBlocks (0 : Matrix ι ι ℝ) (-(U*C)) 0 (0 : Matrix κ κ ℝ) := by
    rw [← fromBlocks_one, fromBlocks_add]
    simp [L]
  rw [eq]
  apply (norm_add_le _ _).trans
  have h : ‖U*C‖ ≤ 2 * Λ * Λ :=
    (l2_opNorm_mul U C).trans (mul_le_mul hU hC (norm_nonneg _) ((norm_nonneg _).trans hU))
  have h' := norm_upper_le (-(U*C))
  rw [norm_neg] at h'
  exact (add_le_add identity_le (h'.trans h)).trans (by nlinarith)

theorem norm_L_sub_le (hU : ‖U' - U‖ ≤ e₁) (hC : ‖C‖ ≤ Λ) :
    ‖L U' C - L U C‖ ≤ Λ * e₁ := by
  have eq : L U' C - L U C =
      fromBlocks (0 : Matrix ι ι ℝ) (-((U' - U) * C)) 0 (0 : Matrix κ κ ℝ) := by
    rw [Matrix.sub_mul]
    simp [L,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,add_comm]
  rw [eq, mul_comm Λ]
  apply (norm_upper_le _).trans
  rw [norm_neg]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_mul hU hC (norm_nonneg _) ((norm_nonneg _).trans hU))

private lemma transposed_norm (U : Matrix ι ι ℝ) : ‖Uᵀ‖ = ‖U‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

private lemma mul_norm {A B : Matrix ι ι ℝ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a * b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private lemma change_factors {A B A' B' : Matrix ι ι ℝ} {a b u v : ℝ}
    (hA : ‖A‖ ≤ a) (hA' : ‖A'‖ ≤ a) (hB : ‖B‖ ≤ b) (hB' : ‖B'‖ ≤ b)
    (dA : ‖A' - A‖ ≤ u) (dB : ‖B' - B‖ ≤ v) :
    ‖A' * B' * A'ᵀ - A * B * Aᵀ‖ ≤ u*b*a + a*v*a + a*b*u := by
  have step : A' * B' * A'ᵀ - A * B * Aᵀ =
      ((A' - A) * B' * A'ᵀ + A * (B' - B) * A'ᵀ) + A * B * (A'ᵀ - Aᵀ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have tA' : ‖A'ᵀ‖ ≤ a := (transposed_norm _).trans_le hA'
  have tΔ : ‖A'ᵀ - Aᵀ‖ ≤ u := by rw [← transpose_sub, transposed_norm]; exact dA
  rw [step]
  refine (norm_add_le _ _).trans (add_le_add ?_ (mul_norm (mul_norm hA hB) tΔ))
  exact (norm_add_le _ _).trans
    (add_le_add (mul_norm (mul_norm dA hB') tA') (mul_norm (mul_norm hA dB) tA'))

/-- Error before the last rounding, allowing the second inverse to inherit
the perturbation of its input Schur complement. -/
theorem combine_error (hΛ : 1 ≤ Λ) (hU : ‖U‖ ≤ Λ) (hV : ‖V‖ ≤ Λ) (hC : ‖C‖ ≤ Λ)
    (h₁ : ‖U' - U‖ ≤ e₁) (h₂ : ‖V' - V‖ ≤ e₂ + Λ^2 * (Λ^2 * e₁ + γ))
    (s₁ : e₁ ≤ Λ) (s₂ : e₂ + Λ^2 * (Λ^2 * e₁ + γ) ≤ Λ) :
    ‖combine C U' V' - combine C U V‖ ≤
      12 * Λ^4 * e₁ + 9 * Λ^4 * (e₁ + e₂ + Λ^2 * (Λ^2 * e₁ + γ)) := by
  have u : ‖U‖ ≤ 2 * Λ := by linarith
  have v : ‖V‖ ≤ 2 * Λ := by linarith
  have u' : ‖U'‖ ≤ 2 * Λ := by
    linarith only [norm_le_norm_sub_add U' U, hU, h₁, s₁]
  have v' : ‖V'‖ ≤ 2 * Λ := by
    linarith only [norm_le_norm_sub_add V' V, hV, h₂, s₂]
  exact (change_factors (norm_L_le hΛ u hC) (norm_L_le hΛ u' hC)
    (norm_middle_le u v) (norm_middle_le u' v') (norm_L_sub_le h₁ hC)
    (norm_middle_sub_le h₁ h₂)).trans (le_of_eq (by ring))

end
end XYSort.Schur
end

-- Solutions.SchurPerturb
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {C : Matrix ι κ ℝ} {U U' : Matrix ι ι ℝ}
    {J Z W V' : Matrix κ κ ℝ} {s Λ e₁ e₂ γ : ℝ}
local notation "T" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ)
/-- The first inversion contributes two factors of the off-diagonal block.
Rounding the second input adds γ. -/
theorem input_error (hC : ‖C‖ ≤ Λ) (hU : ‖U' - U‖ ≤ e₁)
    (hr : ‖W - Y C J U'‖ ≤ γ) : ‖W - Y C J U‖ ≤ Λ^2*e₁ + γ := by
  have hCt : ‖Cᵀ‖ ≤ Λ := by
    rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
    exact hC
  have hl := (norm_nonneg _).trans hC
  have hu := (norm_nonneg _).trans hU
  have diff : Y C J U' - Y C J U = Cᵀ * (U-U') * C := by
    unfold Y
    rw [Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_cancel_left]
  have hdiff : ‖Y C J U' - Y C J U‖ ≤ Λ^2*e₁ := by
    rw [diff]
    have h₁ : ‖Cᵀ * (U-U')‖ ≤ Λ*e₁ := (l2_opNorm_mul _ _).trans
      (mul_le_mul hCt ((norm_sub_rev _ _).le.trans hU) (norm_nonneg _) hl)
    exact (l2_opNorm_mul _ _).trans ((mul_le_mul h₁ hC (norm_nonneg _) (mul_nonneg hl hu)).trans_eq
      (by ring))
  rw [← sub_add_sub_cancel W (Y C J U') (Y C J U),add_comm (Λ^2*e₁)]
  exact (norm_add_le _ _).trans (add_le_add hr hdiff)

/-- Specialize the input estimate to b-bit entrywise dyadic rounding.
Using the same rounding rule on both halves preserves symmetry. -/
theorem rounded_input (b : ℕ) {k : ℕ} (hk : Fintype.card κ ≤ k)
    (hJ : Jᵀ = J) (hsym : U'ᵀ = U') (hC : ‖C‖ ≤ Λ) (hU : ‖U' - U‖ ≤ e₁) :
    let W := Projection.roundMatrix b (Y C J U')
    Wᵀ = W ∧ ‖W - Y C J U‖ ≤ Λ^2*e₁ + (k:ℝ)/2^b := by
  have h : (Y C J U')ᵀ = Y C J U' := by
    rw [Y,transpose_sub,hJ,transpose_mul,transpose_mul,hsym,transpose_transpose,Matrix.mul_assoc]
  exact ⟨Projection.roundMatrix_symm b h,
    input_error hC hU (Projection.roundMatrix_error b _ hk hk)⟩

private theorem quadratic_upper (hz : ‖Z‖ ≤ s) (x : EuclideanSpace ℝ κ) :
    ⟪x, T Z x⟫ ≤ s * ‖x‖^2 := by
  have h := (T Z).le_opNorm x
  rw [l2_opNorm_toEuclideanCLM] at h
  have le := h.trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left le (norm_nonneg x)).trans_eq (by ring))

/-- Test positivity on s x − Z⁻¹x to deduce a lower bound on the quadratic
form directly from the inverse norm. -/
theorem quadratic_lower (hs : 0 < s) (hZ : Z.PosDef) (hi : ‖Z⁻¹‖ ≤ s)
    (x : EuclideanSpace ℝ κ) : ‖x‖^2 ≤ s * ⟪x, T Z x⟫ := by
  let y := T Z⁻¹ x
  have hzy : T Z y = x := by
    unfold y
    rw [← mul_apply_eq_comp,← map_mul,mul_nonsing_inv Z ((isUnit_iff_isUnit_det _).mp hZ.isUnit),
      map_one,one_apply_eq_self]
  have hmove : ⟪y, T Z x⟫ = ‖x‖^2 := by
    have h := ContinuousLinearMap.adjoint_inner_right (T Z) y x
    rwa [← ContinuousLinearMap.star_eq_adjoint,← map_star,star_eq_conjTranspose,
      hZ.isHermitian.eq,hzy,real_inner_self_eq_norm_sq] at h
  have hnonneg (z : EuclideanSpace ℝ κ) : 0 ≤ ⟪z, T Z z⟫ := by
    rw [inner_toEuclideanCLM]
    simpa only [star_trivial] using hZ.posSemidef.dotProduct_mulVec_nonneg z.ofLp
  have h := hnonneg (s • x - y)
  rw [map_sub,map_smul,hzy] at h
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    hmove,real_inner_self_eq_norm_sq] at h
  have he : ⟪y,x⟫ ≤ s*‖x‖^2 := (real_inner_comm x y).le.trans (quadratic_upper hi x)
  apply le_of_mul_le_mul_left _ hs
  linarith only [h,he]

private theorem pos_of_quadratic (hs : 0 < s) (hw : Wᵀ = W)
    (h : ∀ x : EuclideanSpace ℝ κ, ‖x‖^2 ≤ s * ⟪x,T W x⟫) :
    W.PosDef ∧ ‖W⁻¹‖ ≤ s := by
  have hW : W.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hw) ?_
    intro v hv
    let x := WithLp.toLp 2 v
    have hx : x ≠ 0 := mt (WithLp.toLp_eq_zero 2).mp hv
    have hpos := (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (h x)
    have he := pos_of_mul_pos_right hpos hs.le
    rw [inner_toEuclideanCLM] at he
    simpa only [star_trivial] using he
  refine ⟨hW,?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hs.le ?_
  intro x
  by_cases hz : T W⁻¹ x = 0
  · rw [hz,norm_zero]
    positivity
  have hq := h (T W⁻¹ x)
  rw [← mul_apply_eq_comp,← map_mul,mul_nonsing_inv W ((isUnit_iff_isUnit_det _).mp hW.isUnit),
    map_one,one_apply_eq_self] at hq
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    _ = ‖T W⁻¹ x‖^2 := (sq _).symm
    _ ≤ _ := hq
    _ ≤ s * (‖T W⁻¹ x‖ * ‖x‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hs.le
    _ = _ := by ring

/-- The next level doubles the allowed norm and inverse norm. This amount
of slack preserves positive definiteness of the rounded Schur complement. -/
theorem perturb_bounds (hs : 1 ≤ s) (hl : 2*s ≤ Λ) (hZ : Z.PosDef)
    (hz : ‖Z‖ ≤ s) (hi : ‖Z⁻¹‖ ≤ s) (hw : Wᵀ = W) (he : ‖W-Z‖ ≤ 1/(2*Λ)) :
    W.PosDef ∧ ‖W‖ ≤ 2*s ∧ ‖W⁻¹‖ ≤ 2*s := by
  have sp : 0 < s := by linarith
  have h2 : 0 < 2*s := by positivity
  have hsmall : ‖W-Z‖ ≤ 1/(2*s) :=
    he.trans (one_div_le_one_div_of_le h2 (by linarith))
  have q (x : EuclideanSpace ℝ κ) : ‖x‖^2 ≤ 2*s * ⟪x,T W x⟫ := by
    have hlo := quadratic_lower sp hZ hi x
    have hup := quadratic_upper ((norm_sub_rev Z W).le.trans hsmall) x
    rw [map_sub,_root_.sub_apply,inner_sub_right] at hup
    have hp := mul_le_mul_of_nonneg_left hup h2.le
    rw [← mul_assoc (2*s) (1/(2*s)),mul_one_div,div_self h2.ne',one_mul] at hp
    linarith only [hp,hlo]
  obtain ⟨hp,hwi⟩ := pos_of_quadratic h2 hw q
  have he1 : 1/(2*s) ≤ 1 := one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans_eq (by simp)
  exact ⟨hp,(norm_le_norm_sub_add W Z).trans (by linarith),hwi⟩

/-- Error in the second inverse relative to the exact Schur complement,
including the recursive error measured on the perturbed input. -/
theorem second_error (hZ : Z.PosDef) (hW : W.PosDef)
    (hz : ‖Z⁻¹‖ ≤ Λ) (hw : ‖W⁻¹‖ ≤ Λ)
    (he : ‖W-Z‖ ≤ Λ^2*e₁+γ) (hv : ‖V' - W⁻¹‖ ≤ e₂) :
    ‖V' - Z⁻¹‖ ≤ e₂ + Λ^2*(Λ^2*e₁+γ) := by
  rw [← sub_add_sub_cancel V' W⁻¹ Z⁻¹]
  apply (norm_add_le _ _).trans
  refine add_le_add hv ?_
  rw [Matrix.inv_sub_inv (iff_of_true hW.isUnit hZ.isUnit)]
  have hp := (norm_nonneg _).trans hw
  have hd := (norm_nonneg _).trans he
  have h₁ : ‖W⁻¹ * (Z-W)‖ ≤ Λ*(Λ^2*e₁+γ) :=
    (norm_mul_le _ _).trans (mul_le_mul hw ((norm_sub_rev _ _).le.trans he) (norm_nonneg _) hp)
  exact (norm_mul_le _ _).trans ((mul_le_mul h₁ hz (norm_nonneg _) (mul_nonneg hp hd)).trans_eq
    (by ring))

end XYSort.Schur
end

-- Solutions.SchurPrecision
section
namespace XYSort.Schur
noncomputable section
def scale (h g : ℕ) := (2:ℝ)^(h+g+1)

theorem scale_one (h g : ℕ) : 1 ≤ scale h g := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem rounding_bits {d a h g b : ℕ} (hd : d ≤ 2^g) (hb : requiredBits a h g ≤ b) :
    budget (scale h g) (gamma d b) g ≤ 1/(2^(a+4)*(scale h g)^4) := by
  let t := h+g+1
  have aux : 3*K (scale h g) ≤ (2:ℝ)^(8+8*t) := by
    rw [pow_add,Nat.mul_comm 8 t,pow_mul]
    change 3*(64*((2:ℝ)^t)^8) ≤ _
    exact (show 3*(64*((2:ℝ)^t)^8) = 192*((2:ℝ)^t)^8 by ring).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have count : (d:ℝ) ≤ (2:ℝ)^g := by exact_mod_cast hd
  have powB : 2^(a+4)*(scale h g)^4 * (2:ℝ)^g * ((2:ℝ)^(8+8*t))^g ≤ 2^b := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb)
    unfold requiredBits scale t
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,Nat.mul_comm 4 (h+g+1)]
  have hpow := pow_le_pow_left₀ (by unfold K; positivity : 0 ≤ 3*K (scale h g)) aux g
  have pos : 0 < scale h g := lt_of_lt_of_le zero_lt_one (scale_one h g)
  rw [budget,gamma,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ = 2^(a+4)*(scale h g)^4 * (d:ℝ) * (3*K (scale h g))^g := by ring
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left count (by positivity)) hpow
      (by unfold K; positivity) (by positivity)).trans powB

theorem dyadic_safe (d a h input : ℕ) :
    Safe (scale h (depth d)) (gamma d (dyadicBits d a h input)) a (depth d) :=
  ⟨scale_one _ _,by unfold gamma; positivity,
    rounding_bits (Nat.le_pow_clog (by decide) _) (le_max_right _ _)⟩

variable {Λ γ e₁ e₂ : ℝ} {a g r j : ℕ}
theorem budget_mono (hl : 1 ≤ Λ) (hg : 0 ≤ γ) : Monotone (budget Λ γ) := by
  have h : 1 ≤ 3*K Λ := by unfold K; linarith only [one_le_pow₀ (n:=8) hl]
  exact fun _ _ hle => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h hle) hg

theorem leaf_bound (hl : 1 ≤ Λ) (hg : 0 ≤ γ) (r : ℕ) : γ ≤ budget Λ γ r := by
  simpa [budget] using budget_mono hl hg (Nat.zero_le r)

theorem root_bound (safe : Safe Λ γ a g) : budget Λ γ g ≤ 1/2^a := by
  apply safe.cap.trans
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right a 4)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ safe.one))

theorem Safe.small (safe : Safe Λ γ a g) (hr : r ≤ g) :
    budget Λ γ r ≤ 1/(16*Λ^4) := by
  apply ((budget_mono safe.one safe.nonneg hr).trans safe.cap).trans
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_right ((show (16:ℝ) = 2^4 by norm_num).trans_le
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))) (by positivity)

/-- The computed Schur complement stays inside the next level's window. -/
theorem perturbation (safe : Safe Λ γ a g) (hr : r ≤ g) (h₁ : e₁ ≤ budget Λ γ r) :
    Λ^2*e₁ + γ ≤ 1/(2*Λ) := by
  have cap := safe.small hr
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  calc
    _ ≤ Λ^2 * (1/(16*Λ^4)) + 1/(16*Λ^4) := add_le_add
      (mul_le_mul_of_nonneg_left (h₁.trans cap) (sq_nonneg _))
      ((leaf_bound safe.one safe.nonneg _).trans cap)
    _ = (Λ^2 + 1)/(16*Λ^4) := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [pow_le_pow_right₀ safe.one (show 3 ≤ 4 by decide),
        pow_le_pow_right₀ safe.one (show 1 ≤ 4 by decide),show 0 ≤ Λ^4 by positivity]

/-- Both approximate diagonal blocks stay below 2Λ, including the error
from inverting the perturbed matrix in the second recursive call. -/
theorem factor_bounds (safe : Safe Λ γ a g) (hr : r ≤ g)
    (h₁ : e₁ ≤ budget Λ γ r) (h₂ : e₂ ≤ budget Λ γ r) :
    e₁ ≤ Λ ∧ e₂ + Λ^2*(Λ^2*e₁+γ) ≤ Λ := by
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  have small : budget Λ γ r ≤ 1/16 := by
    apply (safe.small hr).trans
    exact one_div_le_one_div_of_le (by norm_num)
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ safe.one))
  have hpert := mul_le_mul_of_nonneg_left (perturbation safe hr h₁) (sq_nonneg Λ)
  rw [show Λ^2*(1/(2*Λ)) = Λ/2 by field_simp] at hpert
  constructor <;> linarith only [small,h₁,h₂,hpert,safe.one]

/-- Collect the changes to the three factors, plus the final rounding.
All coefficients are bounded by 64Λ⁸. -/
theorem merge_error (hl : 1 ≤ Λ) (hg : 0 ≤ γ) (n₁ : 0 ≤ e₁) (n₂ : 0 ≤ e₂) :
    12*Λ^4*e₁ + 9*Λ^4*(e₁+e₂+Λ^2*(Λ^2*e₁+γ)) + γ ≤ K Λ*(e₁+e₂+γ) := by
  have a : Λ^4 ≤ Λ^8 := pow_le_pow_right₀ hl (by decide)
  have b : Λ^6 ≤ Λ^8 := pow_le_pow_right₀ hl (by decide)
  have c : 1 ≤ Λ^8 := one_le_pow₀ hl
  have first : 21*Λ^4 + 9*Λ^8 ≤ K Λ := by unfold K; linarith only [a,c]
  have second : 9*Λ^4 ≤ K Λ := by unfold K; linarith only [a,c]
  have round : 9*Λ^6+1 ≤ K Λ := by unfold K; linarith only [b,c]
  linarith only [mul_le_mul_of_nonneg_right first n₁,
    mul_le_mul_of_nonneg_right second n₂,mul_le_mul_of_nonneg_right round hg]

theorem merge_budget (hl : 1 ≤ Λ) (hg : 0 ≤ γ)
    (h₁ : e₁ ≤ budget Λ γ r) (h₂ : e₂ ≤ budget Λ γ r) :
    K Λ*(e₁+e₂+γ) ≤ budget Λ γ (r+1) := by
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂)
    (leaf_bound hl hg r)) (show 0 ≤ K Λ by unfold K; positivity)).trans
  unfold budget
  rw [pow_succ]
  exact le_of_eq (by ring)

end
end XYSort.Schur
end

-- Solutions.SchurStep
section
namespace XYSort.Schur
open Matrix Projection
open scoped Matrix.Norms.L2Operator
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J : Matrix κ κ ℝ}
variable {s Λ : ℝ} {a b d g r : ℕ}
theorem leaf_bound_matrix (b : ℕ) (h : A.PosDef) (hd : Fintype.card ι ≤ d)
    (safe : Safe Λ (gamma d b) a g) (r : ℕ) :
    let Q := roundMatrix b A⁻¹
    Qᵀ = Q ∧ ‖Q - A⁻¹‖ ≤ budget Λ (gamma d b) r := by
  have hsym : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.inv.isHermitian.eq
  exact ⟨roundMatrix_symm b hsym, (roundMatrix_error b A⁻¹ hd hd).trans
    (leaf_bound safe.one safe.nonneg r)⟩

theorem combine_symm (C : Matrix ι κ ℝ) {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hU : Uᵀ = U) (hV : Vᵀ = V) : (combine C U V)ᵀ = combine C U V := by
  have hm : (middle U V)ᵀ = middle U V := by
    simp [middle, fromBlocks_transpose, hU, hV]
  rw [combine, transpose_mul, transpose_mul, transpose_transpose, hm, Matrix.mul_assoc]

/-- If each child is correct in the next spectral window, the parent is
correct in its own window. The second guarantee is applied to the rounded
input actually passed to that call. -/
theorem step_bound (hX : (X A C J).PosDef) (hn : ‖X A C J‖ ≤ s)
    (hi : ‖(X A C J)⁻¹‖ ≤ s) (hs : 1 ≤ s) (hl : 2*s ≤ Λ)
    (hd : Fintype.card (ι ⊕ κ) ≤ d) (safe : Safe Λ (gamma d b) a g) (hr : r+1 ≤ g)
    (solve₁ : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (h₁ : ∀ W : Matrix ι ι ℝ, W.PosDef → ‖W‖ ≤ 2*s → ‖W⁻¹‖ ≤ 2*s →
      (solve₁ W)ᵀ = solve₁ W ∧ ‖solve₁ W - W⁻¹‖ ≤ budget Λ (gamma d b) r)
    (solve₂ : Matrix κ κ ℝ → Matrix κ κ ℝ)
    (h₂ : ∀ W : Matrix κ κ ℝ, W.PosDef → ‖W‖ ≤ 2*s → ‖W⁻¹‖ ≤ 2*s →
      (solve₂ W)ᵀ = solve₂ W ∧ ‖solve₂ W - W⁻¹‖ ≤ budget Λ (gamma d b) r) :
    let Q := step b A C J solve₁ solve₂
    Qᵀ = Q ∧ ‖Q - (X A C J)⁻¹‖ ≤ budget Λ (gamma d b) (r+1) := by
  let U := solve₁ A
  let W := roundMatrix b (Y C J U)
  let V := solve₂ W
  have sle : s ≤ 2*s := by linarith
  have sl := sle.trans hl
  have hr' : r ≤ g := Nat.le_of_succ_le hr
  have hk : Fintype.card κ ≤ d := (Fintype.card_le_of_injective
    (Sum.inr : κ → ι ⊕ κ) Sum.inr_injective).trans hd
  obtain ⟨pa, py, na, ia, ny, iy, nc⟩ := recursive_bounds hX hn hi
  obtain ⟨su, eu⟩ := h₁ A pa (na.trans sle) (ia.trans sle)
  have sj : Jᵀ = J := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_J hX).isHermitian.eq
  obtain ⟨sw, ew⟩ := rounded_input b hk sj su (nc.trans sl) eu
  obtain ⟨pw, nw, iw⟩ := perturb_bounds hs hl py ny iy sw
    (ew.trans (perturbation safe hr' le_rfl))
  obtain ⟨sv, ev⟩ := h₂ W pw nw iw
  have ev' := second_error py pw (iy.trans sl) (iw.trans hl) ew ev
  obtain ⟨s₁, s₂⟩ := factor_bounds safe hr' le_rfl le_rfl
  have err := combine_error safe.one (ia.trans sl) (iy.trans sl) (nc.trans sl) eu ev' s₁ s₂
  have bp := safe.nonneg.trans (leaf_bound safe.one safe.nonneg r)
  have tot := (merge_error safe.one safe.nonneg bp bp).trans
    (merge_budget safe.one safe.nonneg le_rfl le_rfl)
  refine ⟨roundMatrix_symm b (combine_symm C su sv), ?_⟩
  change ‖roundMatrix b (combine C U V) - (X A C J)⁻¹‖ ≤ _
  rw [inverse_formula hX, ← sub_add_sub_cancel _ (combine C U V), add_comm]
  exact (norm_add_le _ _).trans ((add_le_add err (roundMatrix_error b _ hd hd)).trans tot)

end XYSort.Schur
end

-- Solutions.SchurDivide
section
namespace XYSort.Schur
open Matrix Projection
open scoped Matrix.Norms.L2Operator
noncomputable section
theorem halves_card (n : ℕ) : Fintype.card (Halves n) = n :=
  (Fintype.card_congr (splitIndex n)).symm.trans (Fintype.card_fin _)

theorem scalar_eq (b : ℕ) {n : ℕ} (hn : n ≤ 1) (M : Square n) :
    scalar b M = roundMatrix b M⁻¹ := by
  let : Subsingleton (Fin n) := ⟨fun i j => Fin.ext (by omega)⟩
  rw [inv_subsingleton]
  simp only [Ring.inverse_eq_inv,scalar]

theorem split_symm {ι κ : Type} {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (h : M.PosDef) :
    X M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ = M := by
  have sym : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  have eq : M.toBlocks₁₂ᵀ = M.toBlocks₂₁ := by
    ext i j
    exact congrArg (fun N => N (Sum.inr i) (Sum.inl j)) sym
  rw [X,eq,fromBlocks_toBlocks]

end
end XYSort.Schur
end

-- Solutions.SchurReindex
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
variable {I J : Type} (e : I ≃ J) (X : Matrix I I ℝ)
theorem reindex_pos (h : X.PosDef) : (Matrix.reindex e e X).PosDef :=
  h.submatrix e.symm.injective

theorem reindex_back_symm (Y : Matrix J J ℝ) (h : Yᵀ = Y) :
    (Matrix.reindex e.symm e.symm Y)ᵀ = Matrix.reindex e.symm e.symm Y :=
  Matrix.IsSymm.reindex h e.symm

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
theorem reindex_inv : (Matrix.reindex e e X)⁻¹ = Matrix.reindex e e X⁻¹ :=
  Matrix.inv_reindex e e X

omit [DecidableEq I] [DecidableEq J] in
private theorem norm_perm (x : J → ℝ) :
    ‖(WithLp.toLp 2 (x ∘ e) : EuclideanSpace ℝ I)‖ =
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ J)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp e (fun j => ‖x j‖^2)

private theorem reindex_le : ‖Matrix.reindex e e X‖ ≤ ‖X‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro x
  change ‖(WithLp.toLp 2 (Matrix.reindex e e X *ᵥ x.ofLp) : EuclideanSpace ℝ J)‖ ≤ ‖X‖ * ‖x‖
  rw [reindex_apply,submatrix_mulVec_equiv,Equiv.symm_symm,norm_perm e.symm]
  let y : EuclideanSpace ℝ I := WithLp.toLp 2 (x.ofLp ∘ e)
  have hy : ‖y‖ = ‖x‖ := norm_perm e x.ofLp
  exact (Matrix.l2_opNorm_mulVec X y).trans_eq (congrArg (‖X‖ * ·) hy)

theorem reindex_norm : ‖Matrix.reindex e e X‖ = ‖X‖ := by
  refine le_antisymm (reindex_le e X) ?_
  have h := reindex_le e.symm (Matrix.reindex e e X)
  rwa [← Matrix.reindex_symm,Equiv.symm_apply_apply] at h

/-- Transporting an approximate inverse back to the original index type
does not change its error. -/
theorem reindex_error (Y : Matrix J J ℝ) :
    ‖Matrix.reindex e.symm e.symm Y - X⁻¹‖ = ‖Y - (Matrix.reindex e e X)⁻¹‖ := by
  rw [← reindex_norm e (Matrix.reindex e.symm e.symm Y - X⁻¹),reindex_inv]
  change ‖reindexLinearEquiv ℝ ℝ e e (Matrix.reindex e.symm e.symm Y - X⁻¹)‖ = _
  rw [map_sub,coe_reindexLinearEquiv,
    ← Matrix.reindex_symm,Equiv.apply_symm_apply]

end XYSort.Schur
end

-- Solutions.SchurRecursion
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {a b d g h n r : ℕ} {Λ s : ℝ}
/-- Induction invariant of Claim A.1. The spectral bound doubles on
descent. The error budget grows by a factor 3K on ascent. -/
theorem recurse_bound (safe : Safe Λ (gamma d b) a g)
    (hr : r ≤ g) (hd : n ≤ d) (size : n ≤ 2^r) (hs : 1 ≤ s)
    (room : (2:ℝ)^r*s ≤ Λ) (M : Square n) (pd : M.PosDef)
    (norm : ‖M‖ ≤ s) (inv : ‖M⁻¹‖ ≤ s) :
    let Q := recurse b r n M
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ budget Λ (gamma d b) r := by
  induction r generalizing n s with
  | zero =>
    have hn : n ≤ 1 := size
    rw [recurse,scalar_eq b hn]
    exact leaf_bound_matrix b pd (by simpa using hd) safe 0
  | succ r ih =>
    rw [recurse]
    split
    · rename_i hn
      rw [scalar_eq b hn]
      exact leaf_bound_matrix b pd (by simpa using hd) safe (r+1)
    let e := splitIndex n
    let W := reindex e e M
    let A := W.toBlocks₁₁
    let C := W.toBlocks₁₂
    let J := W.toBlocks₂₂
    have pdW : W.PosDef := reindex_pos e M pd
    have eq : X A C J = W := split_symm pdW
    have pn : (X A C J).PosDef := eq.symm ▸ pdW
    have nn : ‖X A C J‖ ≤ s := by rw [eq]; exact (reindex_norm e M).trans_le norm
    have ni : ‖(X A C J)⁻¹‖ ≤ s := by
      rw [eq]
      unfold W
      rw [reindex_inv,reindex_norm]
      exact inv
    have two : (2:ℝ) ≤ 2^(r+1) := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ r+1 by omega)
    have hl : 2*s ≤ Λ := (mul_le_mul_of_nonneg_right two (by linarith : 0 ≤ s)).trans room
    have room' : (2:ℝ)^r*(2*s) ≤ Λ := by rwa [← mul_assoc,← pow_succ]
    have hcard : Fintype.card (Halves n) ≤ d := (halves_card n).trans_le hd
    rw [pow_succ] at size
    have first := ih (n:=n/2) (s:=2*s) (by omega) (by omega) (by omega)
      (by linarith) room'
    have second := ih (n:=n-n/2) (s:=2*s) (by omega) (by omega) (by omega)
      (by linarith) room'
    let Q := step b A C J (recurse b r (n/2)) (recurse b r (n-n/2))
    obtain ⟨sym,err⟩ := step_bound pn nn ni hs hl hcard safe hr
      (recurse b r (n/2)) first (recurse b r (n-n/2)) second
    rw [eq] at err
    exact ⟨reindex_back_symm e Q sym,(reindex_error e M Q).trans_le err⟩

/-- Numerical conclusion of Claim A.1 with no assumption about intermediate
matrices. The recursion only uses scalar reciprocals at leaves, exact block
operations at interior nodes and rounding to one common grid. -/
theorem solve_bound (a h input : ℕ) (M : Square d) (pd : M.PosDef)
    (norm : ‖M‖ ≤ (2:ℝ)^h) (inv : ‖M⁻¹‖ ≤ (2:ℝ)^h) :
    let Q := solve a h input M
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ 1/(2:ℝ)^a := by
  have safe := dyadic_safe d a h input
  have room : (2:ℝ)^(depth d) * 2^h ≤ scale h (depth d) := by
    rw [← pow_add,scale]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨sym,err⟩ := recurse_bound safe le_rfl le_rfl (Nat.le_pow_clog (by decide) _)
    (one_le_pow₀ (by norm_num)) room M pd norm inv
  exact ⟨sym,err.trans (root_bound safe)⟩

end
end XYSort.Schur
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

end XYSort.Claim55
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

-- Solutions.ReplaySample
section
namespace XYSort.RAM
theorem Exec.deterministic_replay {n t : ℕ} {P : Program} {X Y : Fin n → ℝ}
    {tape : ℕ → Fin (radix P n)} {cmd : Cmd} {s z : Data}
    (e : Exec P X Y tape cmd s t z) (det : ClockDeterministic cmd)
    (other : ℕ → Fin (radix P n)) : Exec P X Y other cmd s t z := by
  induction e generalizing other with
  | skip => exact .skip
  | prim p => cases p <;> first | exact .prim _ | cases det
  | seq _ _ first second =>
    obtain ⟨da,db⟩ := (Bool.and_eq_true _ _).mp det
    exact .seq (first da other) (second db _)
  | ifTrue g _ ih =>
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    exact .ifTrue g (ih det.2.1 _)
  | ifFalse g _ ih =>
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    exact .ifFalse g (ih det.2.2 _)
  | whileFalse g => exact .whileFalse g
  | whileTrue g _ _ step loop =>
    have dc := ((Bool.and_eq_true _ _).mp det).2
    exact .whileTrue g (step dc _) (loop det _)

end XYSort.RAM
end

-- Solutions.LightRootRAM
section
namespace XYSort.RAM.Request
open MS
set_option exponentiation.threshold 1100
variable {n : ℕ} {U : Program} {s z : Data}
variable (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data)
theorem iterate (x y : ℕ) (body : Cmd) (c m : ℕ) (I : ℕ → Data → Prop) (init : I 0 s)
    (stop : ∀ z, I m z → ¬z.reg x≤z.reg y)
    (step : ∀ k<m, ∀ a, I k a → a.reg x≤a.reg y ∧ ∀ t, ∃ b,
      Exec U X Y t body a c b ∧ I (k+1) b) :
    ∃ z, Exec U X Y tape (.whileLE x y body) s ((1+c+1)*m+2) z ∧ I m z := by
  have loop (r i : ℕ) (e : i+r=m) (d : Data) (w : ℕ → Fin (radix U n)) (hd : I i d) :
      ∃ z, Exec U X Y w (.whileLE x y body) d ((1+c+1)*r+2) z ∧ I m z := by
    induction r generalizing i d w with
    | zero =>
      rw [Nat.add_zero] at e
      subst i
      exact ⟨d,.whileFalse (stop _ hd),hd⟩
    | succ r ih =>
      obtain ⟨go,run⟩ := step i (by omega) d hd
      obtain ⟨a,ea,ha⟩ := run (dropTape w 1)
      obtain ⟨b,eb,hb⟩ := ih (i+1) (by omega) a (dropTape w (1+c+1)) ha
      rw [Nat.mul_succ,show (1+c+1)*r+(1+c+1)+2=1+c+1+((1+c+1)*r+2) by omega]
      exact ⟨b,.whileTrue go ea eb,hb⟩
  exact loop m 0 (by omega) s tape init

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

-- Solutions.UnionFind
section
namespace XYSort.RAM.UF
open MS
variable {N a x y r h n : ℕ} {s z : Data}
theorem base_eq {k : ℕ} (b : Base n s) (m : Stable s z k) : Base n z :=
  ⟨(m 0 (by omega)).trans b.1,(m 1 (by omega)).trans b.2.1,(m 9 (by omega)).trans b.2.2⟩

end XYSort.RAM.UF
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

-- Solutions.BatchCode
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n m q j : ℕ} {s y z : Data} {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
def Keep (s z : Data) (m : ℕ) := ∀ j, (j < 2 ∨ j=9 ∨ m<j) → j ≠ 35 → z.reg j=s.reg j

theorem Keep.base (u : Keep s z m) (b : Base n s) : Base n z :=
  ⟨(u _ (Or.inl (by decide)) (by decide)).trans b.1,
   (u _ (Or.inl (by decide)) (by decide)).trans b.2.1,
   (u _ (Or.inr (.inl rfl)) (by decide)).trans b.2.2⟩

structure Ptr (n : ℕ) (s : Data) : Prop where
  cnt : s.reg 25=2*n^4
  key : s.reg 26=3*n^4
  endT : s.reg 27=3*n^4+4*n^2
  occ : s.reg 28=4*n^4
  sq : s.reg 29=n^2
  rev : s.reg 30=2*n^4+4*n^3
  mark : s.reg 31=3*n^4+8*n^2

structure Row (s : Data) (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n) (i : Fin M) : Prop where
  p : s.reg 16=(indexCell n (P i)).val
  qid : s.reg 17=(indexCell n (Q i)).val
  tagId : s.reg 18=(tag i).val
  idx : s.reg 19=i.val

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchFeed
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
structure Addr (n : ℕ) (s : Data) : Prop where
  xs : s.reg 21=n^3
  tags : s.reg 22=1+21*n^2
  dest : s.reg 23=1+2*n^2
  cells : s.reg 24=1+4*n^2

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem setup_correct (hn : 30 ≤ n) (space : n^6 < radix A n) (base : Base n s) :
    ∃ z, Exec A X Y tape (straight setupOps) s 25 z ∧ Keep s z 31 ∧
      z.mem=s.mem ∧ z.reg 20=1 ∧ z.reg 35=0 ∧ Ptr n z ∧ Addr n z := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have h0 : 1 < radix A n := by omega
  have h1 : 2 < radix A n := by omega
  have h2 : 3 < radix A n := by omega
  have h3 : 4 < radix A n := by omega
  have h4 : 8 < radix A n := by omega
  have h5 : 21 < radix A n := by omega
  have h6 : n^2 < radix A n := by omega
  have h7 : n^3 < radix A n := by omega
  have h8 : n^4 < radix A n := by omega
  have h9 : 21*n^2 < radix A n := by omega
  have h10 : 1+21*n^2 < radix A n := by omega
  have h11 : 2*n^2 < radix A n := by omega
  have h12 : 1+2*n^2 < radix A n := by omega
  have h13 : 4*n^2 < radix A n := by omega
  have h14 : 1+4*n^2 < radix A n := by omega
  have h15 : 2*n^4 < radix A n := by omega
  have h16 : 3*n^4 < radix A n := by omega
  have h17 : 4*n^4 < radix A n := by omega
  have h18 : 3*n^4+4*n^2 < radix A n := by omega
  have h19 : 4*n^3 < radix A n := by omega
  have h20 : 2*n^4+4*n^3 < radix A n := by omega
  have h21 : 8*n^2 < radix A n := by omega
  have h22 : 3*n^4+8*n^2 < radix A n := by omega
  have res : ∃ z, Exec A X Y tape (straight setupOps) s 25 z ∧ Keep s z 31 ∧
      z.mem=s.mem ∧ z.reg 20=1 ∧ z.reg 35=0 ∧ z.reg 25=2*n^4 ∧ z.reg 26=3*n^4 ∧
      z.reg 27=3*n^4+4*n^2 ∧ z.reg 28=4*n^4 ∧ z.reg 29=n^2 ∧ z.reg 30=2*n^4+4*n^3 ∧
      z.reg 31=3*n^4+8*n^2 ∧ z.reg 21=n^3 ∧ z.reg 22=1+21*n^2 ∧ z.reg 23=1+2*n^2 ∧
      z.reg 24=1+4*n^2 := by
    refine ⟨_,straight_exec A X Y setupOps tape s,?_,rfl,?_⟩
    · intro j hj dj
      simp only [setupOps,calculate,Prim.eval,Data.write,dj,if_false,
        show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,
        show j≠6 by omega,show j≠7 by omega,show j≠20 by omega,show j≠21 by omega,
        show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,
        show j≠26 by omega,show j≠27 by omega,show j≠28 by omega,show j≠29 by omega,
        show j≠30 by omega,show j≠31 by omega]
    simp (config:={decide:=true}) only [setupOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,base.2.1,Nat.zero_mod,show n*n=n^2 by ring,show n^2*n=n^3 by ring,show n^3*n=n^4 by ring,
      Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,
      Nat.mod_eq_of_lt h8,Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10,Nat.mod_eq_of_lt h11,
      Nat.mod_eq_of_lt h12,Nat.mod_eq_of_lt h13,Nat.mod_eq_of_lt h14,Nat.mod_eq_of_lt h15,
      Nat.mod_eq_of_lt h16,Nat.mod_eq_of_lt h17,Nat.mod_eq_of_lt h18,Nat.mod_eq_of_lt h19,
      Nat.mod_eq_of_lt h20,Nat.mod_eq_of_lt h21,Nat.mod_eq_of_lt h22,
      and_self]
  obtain ⟨z,exec,keep,mem,r20,r35,p1,p2,p3,p4,p5,p6,p7,a1,a2,a3,a4⟩ := res
  exact ⟨z,exec,keep,mem,r20,r35,⟨p1,p2,p3,p4,p5,p6,p7⟩,⟨a1,a2,a3,a4⟩⟩

set_option maxHeartbeats 700000 in
theorem load_correct (hn : 30 ≤ n) (space : n^6 < radix A n) (hm : M ≤ n^2)
    (hq : matchingCount n ≤ n) (base : Base n s) (addr : Addr n s) (src : Links s tag P Q)
    (i : Fin M) (r20 : s.reg 20=1+i.val) :
    ∃ z, Exec A X Y tape (straight loadOps) s 12 z ∧ Stable s z 19 ∧
      z.mem=s.mem ∧ Row z tag P Q i := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have len := sampleLength_le (show 2 ≤ n by omega)
  let x := s.mem (n^3+i.val)
  let u := s.mem (1+2*n^2+x)
  obtain ⟨hx,hu,ht,hp,hq'⟩ := src i
  change x < sampleLength n at hx
  change u < sampleLength n at hu
  have tagb := (tag i).isLt.trans_le hq
  have h0 : n^2 < radix A n := by omega
  have h1 : n^3+i.val < radix A n := by omega
  have h2 : x < radix A n := by omega
  have h3 : 1+2*n^2+x < radix A n := by omega
  have h4 : u < radix A n := by omega
  have h5 : 1+21*n^2+x < radix A n := by omega
  have h6 : (tag i).val+1 < radix A n := by omega
  have h7 : 1+4*n^2+u < radix A n := by omega
  have h8 : 1+4*n^2+x < radix A n := by omega
  have h9 := (indexCell n (P i)).isLt.trans h0
  have h10 := (indexCell n (Q i)).isLt.trans h0
  have sub1 : (1+i.val+radix A n-1)%radix A n = i.val := by
    rw [show 1+i.val+radix A n-1=i.val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have sub2 : ((tag i).val+1+radix A n-1)%radix A n = (tag i).val := by
    rw [show (tag i).val+1+radix A n-1=(tag i).val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  unfold u x at h4 h7
  unfold x at h2 h3 h5 h8
  refine ⟨_,straight_exec A X Y loadOps tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [loadOps,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega,
      show j≠16 by omega,show j≠17 by omega,show j≠18 by omega,show j≠19 by omega]
  have row : ∀ z : Data, z.reg 16=(indexCell n (P i)).val → z.reg 17=(indexCell n (Q i)).val →
      z.reg 18=(tag i).val → z.reg 19=i.val → Row z tag P Q i := fun _ => Row.mk
  apply row
  all_goals
    simp (config:={decide:=true}) only [loadOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r20,base.2.1,addr.xs,addr.dest,addr.tags,addr.cells,ht,hp,hq',sub1,sub2,
      Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,
      Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,Nat.mod_eq_of_lt h8,
      Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10]

end XYSort.RAM.Gap.Batch
end

-- Solutions.FastMemory
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem base_keep {s z : Data} {n k : ℕ} (h : Base n s) (f : Stable s z k) : Base n z :=
  ⟨(f 0 (by omega)).trans h.1,(f 1 (by omega)).trans h.2.1,(f 9 (by omega)).trans h.2.2⟩

end XYSort.RAM.FM
end

-- Solutions.DivBorrow
section
namespace XYSort.RAM.DV
open MS
theorem Bits.move {s z : Data} {p a x b m : ℕ}
    (h : Bits s p a x) (fr : Frame s z b m) (sep : Apart a p b m) :
    Bits z p a x := by
  intro i hi
  unfold Apart at sep
  rw [fr _ (by omega),h _ hi]

def diff (p x y c : ℕ) := (x+2^p-(y+c))%2^p

def borrow (x y c : ℕ) := if x<y+c then 1 else 0

variable {p x y c j k : ℕ}
theorem diff_eq (hx : x<2^p) (hy : y<2^p) (hc : c≤1) :
    x+2^p*borrow x y c = y+diff p x y c+c := by
  unfold diff borrow
  split
  next lt =>
    rw [Nat.mod_eq_of_lt (by omega),Nat.mul_one]
    omega
  next ge =>
    rw [show x+2^p-(y+c) = x-(y+c)+2^p by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),Nat.mul_zero]
    omega

def BorrowAt (p x y c j k : ℕ) :=
  k≤1 ∧ x/2^j+2^(p-j)*borrow x y c=y/2^j+diff p x y c/2^j+k

theorem borrow_next (hj : j<p) (h : BorrowAt p x y c j k) :
    let t := (x/2^j%2+2)-(y/2^j%2+k)
    t%2=diff p x y c/2^j%2 ∧ BorrowAt p x y c (j+1) (1-t/2) := by
  obtain ⟨hk,h⟩ := h
  rw [show p-j=p-(j+1)+1 by omega,pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at h
  dsimp only [BorrowAt]
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  omega

theorem borrow_last (hx : x<2^p) (hy : y<2^p) (h : BorrowAt p x y c p k) :
    k=borrow x y c := by
  have hd : diff p x y c < 2^p := Nat.mod_lt _ (by positivity)
  simpa [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hd] using h.2.symm

end XYSort.RAM.DV
end

-- Solutions.DivSubtract
section
namespace XYSort.RAM.DV
open MS
private theorem safe_sub {r a b : ℕ} (h : b≤a) (hi : a<r) :
    (a+r-b)%r=a-b := by
  rw [show a+r-b=a-b+r by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable {n p a b e x y c : ℕ}
set_option maxHeartbeats 800000 in
theorem subtract_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hp : 0<p) (big : 3<radix P n)
    (ha : a+p < radix P n) (hb : b+p < radix P n) (he : e+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p) (rc : s.reg 37=c)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a ∨ a+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (hx : x<2^p) (hy : y<2^p) (hc : c≤1) (vx : Bits s p a x) (vy : Bits s p b y) :
    ∃ z, Exec P X Y tape subtract s (3+((12+3)*p+2)) z ∧ Stable s z 47 ∧
      Frame s z e p ∧ Bits z p e (diff p x y c) ∧ z.reg 37=borrow x y c := by
  let I := fun (j : ℕ) (w : Data) =>
    (∀ l, l<2 ∨ 6<l ∧ l≠37 → w.reg l=s.reg l) ∧ w.reg 4=2 ∧
    Frame s w e j ∧ Bits w j e (diff p x y c) ∧ BorrowAt p x y c j (w.reg 37)
  let z₀ := calculate P X Y tape s subInit
  have ez₀ : Exec P X Y tape (straight subInit) s 3 z₀ := straight_exec P X Y subInit tape s
  have sz₀ (l : ℕ) (h : l<2 ∨ 4<l) : z₀.reg l=s.reg l := by
    simp only [z₀,subInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega]
  have z₀2 : z₀.reg 2=0 := by simp [z₀,subInit,calculate,Prim.eval,Data.write]
  have z₀3 : z₀.reg 3=0+p-1 := by
    simp (config := {decide := true}) only [z₀,subInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rp,base.2.1,safe_sub hp (show p<radix P n by omega),zero_add]
  have start : I 0 z₀ := by
    refine ⟨fun l h => sz₀ l (by omega),Nat.mod_eq_of_lt (show 2<radix P n by omega),
      fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _),?_⟩
    rw [sz₀ _ (by decide),rc]
    simpa [BorrowAt,hc] using diff_eq hx hy hc
  have step (j : ℕ) (hj : j<p) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=0+j) (stop : w.reg 3=0+p-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (straight subOps) w 12 v ∧ v.reg 2=0+j ∧ v.reg 3=0+p-1 ∧
        v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (0+j+1)) := by
    obtain ⟨sw,w4,fw,bw,cw⟩ := inv
    let v := calculate P X Y τ w subOps
    have ev : Exec P X Y τ (straight subOps) w 12 v := straight_exec P X Y subOps τ w
    have sv (l : ℕ) (h : l≠5 ∧ l≠6 ∧ l≠37) : v.reg l=w.reg l := by
      simp only [v,subOps,calculate,Prim.eval,Data.write,Data.store,if_false,h.1,h.2.1,h.2.2]
    have w39 := (sw 39 (by decide)).trans ra
    have w45 := (sw 45 (by decide)).trans rb
    have w46 := (sw 46 (by decide)).trans re
    have w2 := cur.trans (zero_add j)
    have mx := (fw (a+j) (by omega)).trans (vx j hj)
    have my := (fw (b+j) (by omega)).trans (vy j hj)
    let t := (x/2^j%2+2)-(y/2^j%2+w.reg 37)
    have hc' := cw.1
    have t₁ : y/2^j%2+w.reg 37≤x/2^j%2+2 := by omega
    have t₂ : t≤3 := by unfold t; omega
    have vals : v.reg 37=1-t/2 ∧
        ∀ l, v.mem l=if l=e+j then t%2 else w.mem l := by
      have s₁ := safe_sub t₁ (show x/2^j%2+2<radix P n by omega)
      have s₂ := safe_sub (show t/2≤1 by omega) (show 1<radix P n by omega)
      unfold t at s₂ t₂ ⊢
      simp (config := {decide := true}) only [v,subOps,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,w2,w4,w39,w45,w46,unit,mx,my,
        Nat.mod_eq_of_lt (show a+j<radix P n by omega),
        Nat.mod_eq_of_lt (show b+j<radix P n by omega),
        Nat.mod_eq_of_lt (show e+j<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show y/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2+2<radix P n by omega),
        Nat.mod_eq_of_lt (show y/2^j%2+w.reg 37<radix P n by omega),
        s₁,s₂,Nat.mod_eq_of_lt (show ((x/2^j%2+2)-(y/2^j%2+w.reg 37))/2<radix P n by omega),
        Nat.mod_eq_of_lt (show ((x/2^j%2+2)-(y/2^j%2+w.reg 37))%2<radix P n by omega),
        forall_const,and_self]
    have more := borrow_next hj cw
    refine ⟨v,ev,(sv _ (by decide)).trans cur,(sv _ (by decide)).trans stop,
      (sv _ (by decide)).trans unit,?_,(sv _ (by decide)).trans w4,?_,?_,?_⟩
    · intro l hl
      exact (show (v.write (radix P n) 2 (0+j+1)).reg l=v.reg l from if_neg (by omega)).trans
        ((sv _ (by omega)).trans (sw _ hl))
    · intro l hl
      change v.mem l = _
      rw [vals.2,if_neg (by omega),fw _ (by omega)]
    · intro l hl
      change v.mem (e+l) = _
      rw [vals.2]
      split
      next eq => rw [show l=j by omega]; exact more.1
      next ne => exact bw _ (by omega)
    · change BorrowAt p x y c (j+1) (v.reg 37)
      rw [vals.1]
      exact more.2
  obtain ⟨z,ez,_,_,_,sz,_,fz,bz,cz⟩ :=
    exec_range (base:=0) (m:=p) (cur:=2) (last:=3) (one:=1) P X Y (dropTape tape 3)
      z₀ (straight subOps) I 12 (by decide) (by decide) (by omega) (by omega)
      z₀2 z₀3 ((sz₀ 1 (by decide)).trans base.2.1) start step
  exact ⟨z,.seq ez₀ ez,fun i hi => sz i (by omega),fz,bz,borrow_last hx hy cz⟩

end XYSort.RAM.DV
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

theorem install_det (M : Mat R ℤ) : ClockDeterministic (install M) :=
  (installList_props M _).2

end XYSort.RAM.FM
end

-- Solutions.FastMatrix
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem matrix_det : ClockDeterministic matrix := rfl

end XYSort.RAM.FM.Multi
end

-- Solutions.SignedBits
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {p t a c : ℕ} {s z : Data} {x y : ℤ}
theorem cast_res (p : ℕ) (x : ℤ) : (res p x : ℤ) = x % 2^p :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem res_lt (p : ℕ) (x : ℤ) : res p x < 2^p := by
  have h : (res p x : ℤ) < 2^p := by rw [cast_res]; exact Int.emod_lt_of_pos _ (by positivity)
  exact_mod_cast h

theorem res_cast (p x : ℕ) : res p (x : ℤ) = x % 2^p := by
  apply Int.ofNat_inj.mp
  rw [cast_res,Int.natCast_mod, Nat.cast_pow,Nat.cast_ofNat]

theorem res_eq (h : x ≡ y [ZMOD (2:ℤ)^p]) : res p x = res p y := by
  simp only [res,h.eq]

theorem res_mod (p : ℕ) (x : ℤ) : (res p x : ℤ) ≡ x [ZMOD (2:ℤ)^p] := by
  rw [cast_res]
  exact Int.emod_emod _ _

theorem code_move (h : Code s p a x) {d l : ℕ} (fr : Frame s z d l) (sep : Apart a p d l) :
    Code z p a x := Bits.move h fr sep

theorem res_sum (p : ℕ) (x y : ℤ) (c : ℕ) :
    res p (x+y+c) = (res p x+res p y+c)%2^p := by
  rw [←res_cast, Nat.cast_add,Nat.cast_add]
  exact res_eq (((res_mod p x).add (res_mod p y)).add (Int.ModEq.refl _)).symm

theorem res_diff (p : ℕ) (x y : ℤ) (hc : c≤1) :
    res p (x-y-c) = diff p (res p x) (res p y) c := by
  have hy := res_lt p y
  unfold diff
  rw [←res_cast, Nat.cast_sub (by omega : res p y+c ≤ res p x+2^p),Nat.cast_add,
    Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  have key : (2:ℤ)^p ≡ 0 [ZMOD (2:ℤ)^p] := by simp [Int.ModEq]
  have h := ((res_mod p x).add key).sub ((res_mod p y).add (Int.ModEq.refl (↑c : ℤ)))
  rw [add_zero,←sub_sub x y] at h
  exact res_eq h.symm

theorem div_mod (x : ℤ) (k p : ℕ) :
    (x/2^k) ≡ (res (k+p) x : ℤ)/2^k [ZMOD (2:ℤ)^p] := by
  let a : ℤ := 2^k
  let b : ℤ := 2^p
  have ha : a ≠ 0 := by unfold a; positivity
  rw [cast_res,pow_add]
  have split : x / a = x%(a*b) / a + b*(x/(a*b)) := by
    conv_lhs => rw [←Int.emod_add_mul_ediv x (a*b)]
    rw [mul_assoc a b,Int.add_mul_ediv_left _ _ ha]
  change x / a ≡ _ [ZMOD b]
  rw [split]
  exact Int.add_mul_emod_self_left _ _ _

theorem res_shift (x : ℤ) (k p : ℕ) :
    res (k+p) x / 2^k = res p (x/2^k) := by
  have b := res_lt (k+p) x
  rw [pow_add,mul_comm] at b
  have h := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^k)).mpr b
  rw [res_eq (div_mod x k p),show (2:ℤ)^k = ↑((2:ℕ)^k) by simp,←Int.natCast_ediv,res_cast,Nat.mod_eq_of_lt h]

theorem res_prefix (x : ℤ) {p q : ℕ} (lower : p ≤ q) :
    res q x % 2^p = res p x := by
  rw [←res_cast]
  exact res_eq (Int.ModEq.of_dvd (pow_dvd_pow 2 lower) (res_mod q x))

theorem Code.low {q : ℕ} (h : Code s q a x) (hp : p ≤ q) : Code s p a x := by
  intro j hj
  have b := h j (hj.trans_le hp)
  change s.mem (a+j) = _
  rw [b,←res_prefix x hp]
  have ht : 2^j*2 ∣ 2^p := by rw [←pow_succ]; exact pow_dvd_pow _ hj
  have eq (u : ℕ) : (u % 2^p) / 2^j % 2 = u / 2^j % 2 := by
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ ht]
  exact (eq _).symm

theorem Code.shift {k : ℕ} (h : Code s (k+p) a x) : Code s p (a+k) (x/2^k) := by
  intro j hj
  rw [Nat.add_assoc,h _ (by omega),pow_add,←Nat.div_div_eq_div_mul,res_shift]

theorem roundShift_eq (x : ℤ) (k : ℕ) :
    roundShift k x = x / 2^(k+1) + x / 2^k % 2 := by
  rw [roundShift,pow_succ,← Int.ediv_ediv_of_nonneg (by positivity)]
  omega

theorem round_dyadic (b k : ℕ) (x : ℤ) :
    roundDyadic b ((x:ℝ)/2^(b+(k+1))) = (roundShift k x : ℝ)/2^b := by
  have e : 2*((x:ℝ)/2^(b+(k+1))*2^b) = (x:ℝ)/↑((2:ℕ)^k) := by
    push_cast; rw [pow_add,pow_succ]; field_simp
  unfold roundDyadic roundShift
  rw [round_eq_div,e,Int.floor_div_natCast,Int.floor_intCast]
  simp

end XYSort.RAM.FP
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

-- Solutions.UnionReverse
section
namespace XYSort.RAM.UF
open MS Forest Finset FP
variable {N h k m d n : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {b : ℕ} {p : V → ℤ}
def Pres (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 8<j ∧ j≠22 → z.reg j=s.reg j

theorem Pres.base (pr : Pres s z) (base : Base n s) : Base n z :=
  base_eq (k:=22) base (fun i hi => pr i (by omega))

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

-- Solutions.UnionForward
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m d n a p b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {j : ℕ}
variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
variable [NeZero p] {u v : ZMod p}
theorem forward_sub (u v : ZMod p) : (u.val+p-v.val)%p=(u-v).val := by
  have h := v.val_lt
  rw [←ZMod.val_natCast,Nat.cast_sub (by omega : v.val≤u.val+p),Nat.cast_add,
    ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

end XYSort.RAM.UF
end

-- Solutions.UnionSignals
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
theorem bank_one (A : Vertex n → Fin q → ℤ) (i j : Fin q) :
    bank q A (i.val+1) j=if j=i then 1 else 0 := by
  rw [bank,if_pos (show i.val+1≤q from i.isLt)]
  simp [Fin.val_inj]

theorem bank_aux (A : Vertex n → Fin q → ℤ) (x : Vertex n) (j : Fin q) :
    bank q A (q+1+(Propose.enc n x).val) j=A x j := by
  have hx := (Propose.enc n x).isLt
  simp [bank,show ¬ q+1+(Propose.enc n x).val≤q by omega,hx]

section Aux
end Aux
end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLightMap
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
def flipBit (b : Bool) := if b then 1 else (0:ℕ)

theorem flip_lt (b : Bool) : flipBit b ≤ 1 := by cases b <;> decide

end XYSort.RAM.Gap.OpMap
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

-- Solutions.PivotOracle
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
def Protected (n : ℕ) (s z : Data) (a l : ℕ) :=
  ∀ k, k<100*n^5 ∨ 102*n^5≤k → k<a ∨ a+l≤k → z.mem k=s.mem k

def Vector {q p : ℕ} (s : Data) (a : ℕ) (v : Vec q (ZMod p)) :=
  ∀ i, s.mem (a+i.val)=(v i).val

end XYSort.RAM.PJ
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

-- Solutions.UnionContribute
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y : ℕ} {s z : Data} [NeZero p] {u v : ZMod p}
def applySign (b : ℕ) (v : ZMod p) := if b=1 then v else -v

structure Updated (s z : Data) (x w : ℕ) : Prop where
  cell : z.mem x=w
  rest : ∀ j, j≠x → z.mem j=s.mem j

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem plus_run {flag : ℕ} (prime : 2*p<radix A n) (bit : b≤1) (base : Base n s)
    (rf : s.reg flag=b) (r6 : s.reg 6=u.val) (r7 : s.reg 7=v.val) (r24 : s.reg 24=p) :
    ∃ t ≤ 4, ∃ z, Exec A X Y w (plus flag) s t z ∧ z.mem=s.mem ∧ Stable s z 6 ∧
      z.reg 6%p=(u+applySign b v).val := by
  have hu := u.val_lt
  have hv := v.val_lt
  by_cases hb : b=1
  · refine ⟨2,by decide,_,.ifTrue (by rw [rf,hb,base.2.1]) (.prim _),rfl,?_,?_⟩
    · intro j hj
      simp only [Prim.eval,Data.write,show j≠6 by omega,if_false]
    · simp [Prim.eval,Data.write,Op.eval,r6,r7,Nat.mod_eq_of_lt (by omega : u.val+v.val<radix A n),
        applySign,hb,ZMod.val_add]
  have sum : u.val+p<radix A n := by omega
  have sub : (u.val+p+radix A n-v.val)%radix A n=u.val+p-v.val := by
    rw [show u.val+p+radix A n-v.val=u.val+p-v.val+radix A n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨4,by decide,_,.ifFalse (by rw [rf,base.2.1]; omega) (.seq (.prim _) (.prim _)),rfl,?_,?_⟩
  · intro j hj
    simp only [Prim.eval,Data.write,show j≠6 by omega,if_false]
  · simp [Prim.eval,Data.write,Op.eval,r6,r7,r24,Nat.mod_eq_of_lt sum,sub,applySign,hb,forward_sub,
      sub_eq_add_neg]

theorem addWord_run {dst src flag : ℕ} (cd : 7<dst) (cs : 7<src)
    (cf : flag=1 ∨ 7<flag) (prime : 2*p<radix A n) (bit : b≤1) (base : Base n s)
    (rd : s.reg dst=x) (rs : s.reg src=y) (rf : s.reg flag=b) (r24 : s.reg 24=p)
    (old : s.mem x=u.val) (value : s.mem y=v.val) :
    ∃ t ≤ 8, ∃ z, Exec A X Y w (addWord dst src flag) s t z ∧ Stable s z 7 ∧
      Updated s z x (u+applySign b v).val := by
  let m := calculate A X Y w s (readAdd dst src)
  have sm : Stable s m 7 := by
    intro j hj
    simp only [m,readAdd,calculate,Prim.eval,Data.write,show j≠6 by omega,show j≠7 by omega,if_false]
  have m6 : m.reg 6=u.val := by
    simp [m,readAdd,calculate,Prim.eval,Data.write,rd,old,
      Nat.mod_eq_of_lt (u.val_lt.trans (by omega : p<radix A n))]
  have m7 : m.reg 7=v.val := by
    simp [m,readAdd,calculate,Prim.eval,Data.write,show src≠6 by omega,rs,value,
      Nat.mod_eq_of_lt (v.val_lt.trans (by omega : p<radix A n))]
  obtain ⟨t,ht,r,er,mr,sr,r6⟩ := plus_run A X Y (dropTape w 2) prime bit (base_eq base sm)
    ((sm flag (by omega)).trans rf) m6 m7 ((sm 24 (by decide)).trans r24)
  have r24' := (sr 24 (by decide)).trans ((sm 24 (by decide)).trans r24)
  have dr := (sr dst (by omega)).trans ((sm dst (by omega)).trans rd)
  have lim := (u+applySign b v).val_lt.trans (by omega : p<radix A n)
  refine ⟨2+(t+(1+1)),by omega,_,.seq (straight_exec A X Y _ w s)
    (.seq er (.seq (.prim _) (.prim _))),?_,?_,?_⟩
  · intro j hj
    simp only [Prim.eval,Data.store,Data.write,show j≠6 by omega,if_false]
    exact (sr j (by omega)).trans (sm j hj)
  · simp [Prim.eval,Data.write,Data.store,Op.eval,r24',r6,Nat.mod_eq_of_lt lim,show dst≠6 by omega,dr]
  · intro j hj
    simp only [Prim.eval,Data.write,Data.store,show dst≠6 by omega,if_false,dr,if_neg hj]
    exact congrFun mr _

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLoop
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j : ℕ} {s z : Data} {cmd : Cmd}
  {R F : ℕ → Fin q → ℤ}
def Kept (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 15<j ∧ j≠18 → z.reg j=s.reg j

theorem Kept.base (h : Kept s z) (base : Base n s) : Base n z :=
  base_eq (k:=18) base (fun i hi => h i (by omega))

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem loopOver_run {lim : ℕ} (cost : ℕ) (diff : 18<lim) (base : Base n s)
    (fit : k+1<radix A n) (stop : s.reg lim=k) (inv : ℕ → (ℕ → ℕ) → Prop)
    (init : inv 0 s.mem)
    (step : ∀ j<k, ∀ (u : Data) (tape : ℕ → Fin (radix A n)), Kept s u →
      u.reg 18=1+j → inv j u.mem → ∃ t ≤ cost, ∃ z, Exec A X Y tape cmd u t z ∧
        Stable u z 15 ∧ inv (j+1) z.mem) :
    ∃ t ≤ (cost+3)*k+3, ∃ z, Exec A X Y w (loopOver lim cmd) s t z ∧
      Kept s z ∧ inv k z.mem := by
  let pred (i : ℕ) (v : Data) := Kept s v ∧ inv i v.mem
  let v := s.write (radix A n) 18 1
  have iv : pred 0 v := by
    refine ⟨?_,init⟩
    intro i hi;simp only [v,Data.write,if_neg (show i≠18 by omega)]
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix A n))
      (idx : u.reg 18=1+i) (last : u.reg lim=1+k-1) (one : u.reg 1=1) (iu : pred i u) :
      ∃ t z, Exec A X Y tape cmd u t z ∧
        0 ≤ t ∧ t ≤ cost ∧ z.reg 18=1+i ∧ z.reg lim=1+k-1 ∧ z.reg 1=1 ∧
        pred (i+1) (z.write (radix A n) 18 (1+i+1)) := by
    obtain ⟨t,ht,z,ez,sz,post⟩ := step i hi u tape iu.1 idx iu.2
    refine ⟨t,z,ez,by omega,ht,(sz 18 (by decide)).trans idx,(sz lim (by omega)).trans last,
      (sz 1 (by decide)).trans one,?_,post⟩
    intro j hj
    simp only [Data.write,if_neg (show j≠18 by omega)]
    exact (sz j (by omega)).trans (iu.1 j hj)
  obtain ⟨t,z,ez,_,charge,_,_,_,post⟩ :=
    exec_range_bounds (cur:=18) (last:=lim) (one:=1) (base:=1) (m:=k) A X Y
      (dropTape w 1) v cmd pred (fun _ => 0) (fun _ => cost)
      (by omega) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (by rw [iv.1 lim (by omega),stop];omega)
      (iv.1 1 (by decide) |>.trans base.2.1) iv body
  rw [rangeCost_const] at charge
  exact ⟨1+t,by omega,z,.seq (.prim (.const 18 1)) ez,post⟩

structure RegPacket (z : Data) (x y a b t : ℕ) : Prop where
  left : z.reg 11=x
  right : z.reg 12=y
  u : z.reg 13=a
  v : z.reg 14=b
  out : z.reg 15=t

theorem readPacket_run {x y u v : ℕ} (base : Base n s) (code : h+4*(j+1)<radix A n)
    (fit : a+j<radix A n) (room : b+q+4*n<radix A n)
    (r18 : s.reg 18=1+j) (r19 : s.reg 19=h) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (op : Packet n R (F j) x y u v)
    (rx : s.mem (addr h j)=x) (ry : s.mem (addr h j+1)=y)
    (ru : s.mem (addr h j+2)=u) (rv : s.mem (addr h j+3)=v) :
    ∃ z, Exec A X Y w (straight readPacket) s 14 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      RegPacket z (b+x) (b+y) u v (a+j) := by
  obtain ⟨hx,hy,hu,hv,_⟩ := op
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₁ : 4<radix A n := by omega
  have f₂ : 4*j<radix A n := by omega
  have f₃ : h+4*j<radix A n := by omega
  have f₄ : h+4*j+1<radix A n := by omega
  have f₅ : h+4*j+1+1<radix A n := by omega
  have f₆ : h+4*j+1+1+1<radix A n := by omega
  have f₇ : x<radix A n := by omega
  have f₈ : y<radix A n := by omega
  have f₉ : u<radix A n := by omega
  have f₁₀ : v<radix A n := by omega
  have f₁₁ : b+x<radix A n := by omega
  have f₁₂ : b+y<radix A n := by omega
  change s.mem (addr h j+1+1)=u at ru
  change s.mem (addr h j+1+1+1)=v at rv
  unfold addr at rx ry ru rv
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro i hi; simp only [readPacket,calculate,Prim.eval,Data.write,
      show i≠2 by omega,show i≠11 by omega,show i≠12 by omega,show i≠13 by omega,
      show i≠14 by omega,show i≠15 by omega,if_false]
  constructor <;> simp (config:={decide:=true}) only [readPacket,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r18,r19,r23,r25,base.2.1,sub,rx,ry,ru,rv,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,
    Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,
    Nat.mod_eq_of_lt f₈,Nat.mod_eq_of_lt f₉,Nat.mod_eq_of_lt f₁₀,Nat.mod_eq_of_lt f₁₁,
    Nat.mod_eq_of_lt f₁₂,Nat.mod_eq_of_lt fit]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionRegisters
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d : ℕ} {s z : Data}
def workspace (n : ℕ) := 100*n^5+32*n+1

def auxDest (n q : ℕ) := workspace n+q+1

def mainDest (n q : ℕ) := auxDest n q+8*n

def slots (n q : ℕ) := q+1+16*n

def Wide (n q cap : ℕ) :=
  200≤n ∧ 30*n≤n^2 ∧ 30*n^2≤n^3 ∧ 30*n^3≤n^4 ∧ 30*n^4≤n^5 ∧ 102*n^5<cap ∧ q≤6*n^2

theorem wide_of {B : ℕ} (hn : 200≤n) (hq : q≤6*n^2) (hb : n^6<B) : Wide n q B := by
  obtain ⟨a,b,c,d,e⟩ := Batch.spaces (by omega : 30≤n)
  have f : 102*n^5≤n^6 := by rw [show n^6=n*n^5 by ring];exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨hn,a,b,c,d,f.trans_lt hb,hq⟩

structure Loc (n q p a d : ℕ) (s : Data) : Prop where
  base : Base n s
  h₀ : s.reg 50=100*n^5
  h₁ : s.reg 51=101*n^5
  b : s.reg 52=workspace n
  d₀ : s.reg 53=auxDest n q
  d₁ : s.reg 54=mainDest n q
  len : s.reg 55=4*n
  count : s.reg 56=slots n q
  half : s.reg 57=2*n
  prime : s.reg 60=p
  dim : s.reg 61=q
  vec : s.reg 62=a
  src : s.reg 63=d

theorem Loc.move {m : ℕ} (loc : Loc n q p a d s) (st : Stable s z m) (lim : m<50) :
    Loc n q p a d z := by
  have b := base_eq loc.base st
  obtain ⟨_,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩ := loc
  constructor
  · exact b
  all_goals rw [st _ (by omega)];assumption

def codeAt (n : ℕ) (aux : Bool) := if aux then 100*n^5 else 101*n^5

def destAt (n q : ℕ) (aux : Bool) := if aux then auxDest n q else mainDest n q

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 1100000 in
theorem regs_run (wide : Wide n q (radix A n)) (base : Base n s)
    (rp : s.reg 60=p) (rq : s.reg 61=q) (ra : s.reg 62=a) (rd : s.reg 63=d) :
    ∃ z, Exec A X Y w (straight regsOps) s 19 z ∧ z.mem=s.mem ∧ Stable s z 57 ∧ Loc n q p a d z := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have f₁ : n^2<radix A n := by omega
  have f₂ : n^4<radix A n := by omega
  have f₃ : n^5<radix A n := by omega
  have f₄ : 100<radix A n := by omega
  have f₅ : 100*n^5<radix A n := by omega
  have f₆ : 100*n^5+n^5<radix A n := by omega
  have f₇ : 32<radix A n := by omega
  have f₈ : 32*n<radix A n := by omega
  have f₉ : 100*n^5+32*n<radix A n := by omega
  have f₁₀ : 100*n^5+32*n+1<radix A n := by omega
  have f₁₁ : 100*n^5+32*n+1+q<radix A n := by omega
  have f₁₂ : 100*n^5+32*n+1+q+1<radix A n := by omega
  have f₁₃ : 2*n<radix A n := by omega
  have f₁₄ : 4*n<radix A n := by omega
  have f₁₅ : 8*n<radix A n := by omega
  have f₁₆ : 100*n^5+32*n+1+q+1+8*n<radix A n := by omega
  have f₁₇ : 16*n<radix A n := by omega
  have f₁₈ : q+1<radix A n := by omega
  have f₁₉ : q+1+16*n<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,⟨⟨base.1,base.2.1,base.2.2⟩,?_,?_,?_,?_,?_,
    ?_,?_,?_,rp,rq,ra,rd⟩⟩
  · intro j hj; simp only [regsOps,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠50 by omega,show j≠51 by omega,
      show j≠52 by omega,show j≠53 by omega,show j≠54 by omega,show j≠55 by omega,
      show j≠56 by omega,show j≠57 by omega,if_false]
  all_goals simp (config:={decide:=true}) only [regsOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,rq,base.1,base.2.1,workspace,mainDest,auxDest,slots,
    show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
    show n+n=2*n by omega,show 2*n+2*n=4*n by omega,show 4*n+4*n=8*n by omega,show 8*n+8*n=16*n by omega,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
    Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,
    Nat.mod_eq_of_lt f₉,Nat.mod_eq_of_lt f₁₀,Nat.mod_eq_of_lt f₁₁,Nat.mod_eq_of_lt f₁₂,
    Nat.mod_eq_of_lt f₁₃,Nat.mod_eq_of_lt f₁₄,Nat.mod_eq_of_lt f₁₅,Nat.mod_eq_of_lt f₁₆,
    Nat.mod_eq_of_lt f₁₇,Nat.mod_eq_of_lt f₁₈,Nat.mod_eq_of_lt f₁₉]
  all_goals omega

theorem select_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n) (aux : Bool)
    (count : s.mem (sizePtr n (codeAt n aux))≤4*n) :
    ∃ z, Exec A X Y w (straight (selectOps aux)) s 10 z ∧ z.mem=s.mem ∧ Stable s z 25 ∧
      z.reg 19=packetBase n (codeAt n aux) ∧ z.reg 20=codeAt n aux ∧ z.reg 21=destAt n q aux ∧
      z.reg 22=s.mem (sizePtr n (codeAt n aux)) ∧ z.reg 23=destAt n q aux+4*n ∧
      z.reg 24=p ∧ z.reg 25=workspace n := by
  let x := codeAt n aux
  let y := destAt n q aux
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have xr : s.reg (if aux then 50 else 51)=x := by cases aux;exact loc.h₁;exact loc.h₀
  have yr : s.reg (if aux then 53 else 54)=y := by cases aux;exact loc.d₁;exact loc.d₀
  have xl : x≤101*n^5 := by unfold x codeAt; split <;> omega
  have yl : y≤101*n^5 := by unfold y destAt mainDest auxDest workspace;split <;>omega
  have f₁ : x<radix A n := by omega
  have f₂ : y<radix A n := by omega
  have f₃ : y+4*n<radix A n := by omega
  have f₄ : p<radix A n := by omega
  have f₅ : workspace n<radix A n := by unfold workspace;omega
  have f₆ : 16<radix A n := by omega
  have f₇ : 16*n<radix A n := by omega
  have f₈ : x+16*n<radix A n := by omega
  have f₉ : x+16*n+16*n<radix A n := by omega
  have eq : x+16*n+16*n=sizePtr n x := by unfold sizePtr;omega
  rw [eq] at f₉
  have f₁₀ : s.mem (sizePtr n x)<radix A n := count.trans_lt (by omega)
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [selectOps,calculate,Prim.eval,Data.write,show j≠2 by omega,
      show j≠19 by omega,show j≠20 by omega,show j≠21 by omega,show j≠22 by omega,
      show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,if_false]
  have xy : (if aux then 53 else 54) ≠ (20:ℕ) := by split <;> decide
  simp (config:={decide:=true}) only [selectOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,if_neg xy,xr,yr,loc.prime,loc.len,loc.b,loc.base.1,loc.base.2.2,add_zero,packetBase,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
    Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,
    Nat.mod_eq_of_lt f₉,eq,Nat.mod_eq_of_lt f₁₀,and_self,true_and,and_true]
  <;> simp only [x,y,and_self,and_true,true_and]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionWrite
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {cmd : Cmd}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem writeAll (cost : ℕ) (diff : 18<r) (base : Base n s)
    (fit : k+1<radix A n) (stop : s.reg r=k) (f : ℕ → ℕ)
    (step : ∀ j<k, ∀ (u : Data) (tape : ℕ → Fin (radix A n)), Kept s u →
      u.reg 18=1+j → Frame s u a j →
      ∃ t ≤ cost, ∃ z, Exec A X Y tape cmd u t z ∧ Stable u z 15 ∧ Updated u z (a+j) (f j)) :
    ∃ t ≤ (cost+3)*k+3, ∃ z, Exec A X Y w (loopOver r cmd) s t z ∧
      Kept s z ∧ Frame s z a k ∧ ∀ j < k, z.mem (a+j)=f j := by
  let inv (i : ℕ) (mem : ℕ → ℕ) := (∀ j, j<a ∨ a+i≤j → mem j=s.mem j) ∧
    ∀ j < i, mem (a+j)=f j
  apply loopOver_run A X Y w cost diff base fit stop inv ⟨fun _ _ => rfl,fun _ hi => by omega⟩
  intro i hi u tape su idx hu
  obtain ⟨t,ht,z,ez,sz,upd⟩ := step i hi u tape su idx hu.1
  refine ⟨t,ht,z,ez,sz,fun j hj => (upd.rest j (by omega)).trans (hu.1 j (by omega)),?_⟩
  intro j hj
  by_cases eq : j=i
  · subst j;exact upd.cell
  · exact (upd.rest _ (by omega)).trans (hu.2 _ (by omega))

theorem clean_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s) :
    ∃ t ≤ 6*slots n q+3, ∃ z, Exec A X Y w clean s t z ∧
      Stable s z 18 ∧ Frame s z (workspace n) (slots n q) ∧
      ∀ j < slots n q, z.mem (workspace n+j)=0 := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have action (j : ℕ) (hj : j<slots n q) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+j) (_ : Frame s u (workspace n) j) :
      ∃ t ≤ 3, ∃ z, Exec A X Y tape (straight zeroOp) u t z ∧ Stable u z 15 ∧
        Updated u z (workspace n+j) 0 := by
    unfold slots at hj
    have sub : (1+j+radix A n-1)%radix A n=j := by
      rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have fit : workspace n+j<radix A n := by unfold workspace;omega
    have u1 := (su 1 (by decide)).trans loc.base.2.1
    have u9 := (su 9 (by decide)).trans loc.base.2.2
    have u52 := (su 52 (by decide)).trans loc.b
    refine ⟨3,le_rfl,_,straight_exec A X Y _ tape u,?_,?_,?_⟩
    · intro i hi; simp only [zeroOp,calculate,Prim.eval,Data.write,Data.store,show i≠2 by omega,if_false]
    · simp [zeroOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,u52,u1,u9,sub,Nat.mod_eq_of_lt fit]
    · intro i hi
      simp [zeroOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,u52,u1,sub,Nat.mod_eq_of_lt fit,hi]
  obtain ⟨t,ht,z,ez,sz,post⟩ := writeAll A X Y w 3 (by decide) loc.base
    (by unfold slots;omega) loc.count (fun _ => 0) action
  exact ⟨t,ht,z,ez,fun i hi => sz i (by omega),post⟩

theorem transfer_step (base : Base n s) (back : Bool) (ra : s.reg 62=a) (rb : s.reg 52=h)
    (idx : s.reg 18=1+j) (fa : a+j<radix A n) (fb : h+1+j<radix A n)
    (read : s.mem ((if back then h+1 else a)+j)<radix A n) :
    ∃ z, Exec A X Y w (straight (copyOp back)) s 5 z ∧ Stable s z 15 ∧
      Updated s z ((if back then a else h+1)+j) (s.mem ((if back then h+1 else a)+j)) := by
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have eq : h+(1+j)=h+1+j := by omega
  refine ⟨_,straight_exec A X Y _ w s,?_,?_,?_⟩
  · intro i hi
    simp only [copyOp,calculate,Prim.eval,Data.write,Data.store,show i≠2 by omega,
      show i≠3 by omega,show i≠4 by omega,if_false]
  · cases back <;> simp only [if_true,if_false,Bool.false_eq_true] at read <;>
      simp [copyOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,ra,rb,base.2.1,sub,eq,
        Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,Nat.mod_eq_of_lt read]
  · intro i hi
    cases back <;> simp only [if_true,if_false,Bool.false_eq_true] at hi <;>
      simp [copyOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,ra,rb,base.2.1,sub,eq,
        Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,hi]

theorem transfer_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (back : Bool) (lo : a+q≤workspace n)
    (read : ∀ j < q, s.mem ((if back then workspace n+1 else a)+j)<radix A n) :
    let src := if back then workspace n+1 else a
    let dst := if back then a else workspace n+1
    ∃ t ≤ 8*q+3, ∃ z, Exec A X Y w (transfer back) s t z ∧ Stable s z 18 ∧
      Frame s z dst q ∧ ∀ j < q, z.mem (dst+j)=s.mem (src+j) := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  let src := if back then workspace n+1 else a
  let dst := if back then a else workspace n+1
  have top : workspace n+1+q<radix A n := by unfold workspace;omega
  have action (j : ℕ) (hj : j<q) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+j) (mu : Frame s u dst j) :
      ∃ t ≤ 5, ∃ z, Exec A X Y tape (straight (copyOp back)) u t z ∧ Stable u z 15 ∧
        Updated u z (dst+j) (s.mem (src+j)) := by
    have eq : u.mem (src+j)=s.mem (src+j) := mu _ (by unfold src dst;split <;> omega)
    obtain ⟨z,ez,sz,post⟩ := transfer_step A X Y tape (su.base loc.base) back
      ((su 62 (by decide)).trans loc.vec) ((su 52 (by decide)).trans loc.b) idx
      (by omega) (by omega) (eq.trans_lt (read j hj))
    rw [←eq]
    exact ⟨5,le_rfl,z,ez,sz,post⟩
  obtain ⟨t,ht,z,ez,sz,post⟩ := writeAll A X Y w 5 (by decide) loc.base
    (by omega) loc.dim (fun j => s.mem (src+j)) action
  exact ⟨t,ht,z,ez,fun i hi => sz i (by omega),post⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionTwoLayers
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {G B : Vertex n → Fin q → ℤ}
  {v : Fin q → ZMod p}
def Scratch (s z : Data) (n q : ℕ) := Frame s z (workspace n) (slots n q)

theorem Scratch.trans {u : Data} (h : Scratch s u n q) (g : Scratch u z n q) :
    Scratch s z n q := fun i hi => (g i hi).trans (h i hi)

theorem Scratch.code {cap : ℕ} (fr : Scratch s z n q) (wide : Wide n q cap)
    (aux : Bool) (i : ℕ) (lo : codeAt n aux ≤ i) (hi : i≤sizePtr n (codeAt n aux)) :
    z.mem i=s.mem i := by
  obtain ⟨a,b,c,d,e,f,g⟩ := wide
  apply fr
  unfold sizePtr codeAt at *
  unfold workspace slots
  cases aux <;> simp at * <;> omega

theorem Scratch.frame {aux : Bool} (fr : Frame s z (destAt n q aux) (8*n)) :
    Scratch s z n q := by
  intro i hi
  apply fr
  unfold slots at hi
  unfold destAt mainDest auxDest
  split <;> omega

theorem Layer.bound {R : ℕ → Fin q → ℤ} (old : Layer s h R G) :
    s.mem (sizePtr n h)≤4*n := by
  obtain ⟨_,_,_,_,_,_,sz,pr,_⟩ := old
  exact sz.trans_le pr.bound

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionOracle
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M K q h m k b : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G : Vertex n → Fin q → ℤ}
theorem protected_by_frame {u : Data} {a d cap : ℕ} (wide : Wide n q cap)
    (fr : Scratch s u n q) (out : Frame u z a d) : PJ.Protected n s z a d := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  intro i hi hj
  exact (out i hj).trans (fr i (by unfold workspace slots;omega))

theorem reestablish {u : Data} {a d cap : ℕ} (wide : Wide n q cap) (hm : M≤n^2)
    (old : Compiled s tag P Q G) (lo : 20*n^5≤a) (hi : a+d≤30*n^5)
    (fr : Scratch s u n q) (out : Frame u z a d) : Compiled z tag P Q G := by
  apply old.copy (by have := wide.1;omega) hm
  · intro i hj
    exact (out i (by omega)).trans (fr i (by unfold workspace;omega))
  · intro i hj hj'
    exact (out i (by omega)).trans (fr.code wide true i hj hj')
  · intro i hj hj'
    exact (out i (by omega)).trans (fr.code wide false i hj hj')

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionBackward
section
namespace XYSort.RAM.Gap.OpMap
open MS Forest Finset UF
variable {N h k m d n b p : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {v : V → ZMod p}
def addTo (v : V → ZMod p) (x : V) (w : ZMod p) (u : V) := if u=x then v u+w else v u

omit [Fintype V] in
theorem addTo_sum (v : V → ZMod p) (w : ZMod p) (f : V → ZMod p) (hy : y ∈ U) :
    ∑ u ∈ U, addTo v y w u * f u=(∑ u ∈ U, v u*f u)+w*f y := by
  have eq : ∑ u ∈ U, addTo v y w u * f u=
      ∑ u ∈ U, (v u*f u + if u=y then w*f y else 0) := by
    apply sum_congr rfl;intro u _
    by_cases he : u=y <;> simp [addTo,he,add_mul]
  rw [eq,sum_add_distrib,sum_ite_eq' U y,if_pos hy]

omit [Fintype V] in
theorem step_sum (hx : x ∉ U) (hy : y ∈ U)
    (op : Instruction s h enc S e m k x y b) (v : V → ZMod p) (i : I) :
    ∑ u ∈ insert x U, v u * (S.pot u i : ZMod p) =
      (∑ u ∈ U, addTo v y (v x) u * (S.pot u i : ZMod p)) +
      applySign b (v x)*(e (ticket s h k) i : ZMod p) := by
  rw [sum_insert hx,addTo_sum _ _ (fun u => (S.pot u i : ZMod p)) hy]
  have eq := sub_eq_iff_eq_add.mp (op.equation i)
  rw [eq,Int.cast_add]
  by_cases he : b=1 <;> simp [he,signed,applySign] <;> ring

def Weights (s : Data) (d : ℕ) (enc : V ≃ Fin N) (v : V → ZMod p) :=
  ∀ x, s.mem (d+(enc x).val)=(v x).val

def StableBack (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 15<j ∧ j≠22 → z.reg j=s.reg j

theorem StableBack.base (h : StableBack s z) (base : Base n s) : Base n z :=
  base_eq (k:=22) base (fun j hj => h j (by omega))

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
omit [DecidableEq V] [Fintype V] in
private theorem fetchRev_run (op : Instruction s h enc S e m k x y b)
    (code : h+4*(k+1)<radix P n) (room : N<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r22 : s.reg 22=k+1) :
    ∃ z, Exec P X Y w (straight fetchRev) s 10 z ∧ z.mem=s.mem ∧ Pres s z ∧
      z.reg 22=k ∧ z.reg 3=(enc x).val ∧ z.reg 4=(enc y).val ∧ z.reg 5=b := by
  have sub : (k+1+radix P n-1)%radix P n=k := by
    rw [show k+1+radix P n-1=k+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have a : 4<radix P n := by omega
  have b' : 4*k<radix P n := by omega
  have c : h+4*k<radix P n := by omega
  have d : h+4*k+1<radix P n := by omega
  have f : h+4*k+1+1<radix P n := by omega
  have g : h+4*k+1+1+1<radix P n := by omega
  have h₃ := (enc x).isLt.trans room
  have h₄ := (enc y).isLt.trans room
  have h₅ := op.bit.trans_lt (by omega : 1<radix P n)
  have eq₃ := op.child
  have eq₄ := op.par
  have eq₅ : s.mem (addr h k+1+1+1)=b := op.flag
  unfold addr at eq₃ eq₄ eq₅
  refine ⟨_,straight_exec P X Y fetchRev w s,rfl,?_,?_⟩
  · intro j hj
    simp only [fetchRev,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠22 by omega,if_false]
  simp (config := {decide := true}) only [fetchRev,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r22,base.2.1,r20,sub,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b',
    Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt g,
    eq₃,eq₄,eq₅,Nat.mod_eq_of_lt h₃,Nat.mod_eq_of_lt h₄,Nat.mod_eq_of_lt h₅,and_self]

omit [DecidableEq V] [Fintype V] in
theorem pointers_run (room : d+N+k<radix P n) (fit : b<radix P n)
    (base : Base n s) (r21 : s.reg 21=d) (r22 : s.reg 22=k) (r23 : s.reg 23=d+N)
    (r3 : s.reg 3=(enc x).val) (r4 : s.reg 4=(enc y).val) (r5 : s.reg 5=b) :
    ∃ z, Exec P X Y w (straight pointers) s 4 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      z.reg 11=d+(enc x).val ∧ z.reg 12=d+(enc y).val ∧ z.reg 15=d+N+k ∧ z.reg 13=b := by
  have xx : d+(enc x).val<radix P n := by have := (enc x).isLt;omega
  have yy : d+(enc y).val<radix P n := by have := (enc y).isLt;omega
  refine ⟨_,straight_exec P X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [pointers,calculate,Prim.eval,Data.write,
      show j≠11 by omega,show j≠12 by omega,show j≠13 by omega,show j≠15 by omega,if_false]
  simp (config:={decide:=true}) only [pointers,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r3,r4,r5,r21,r22,r23,base.2.2,add_zero,
    Nat.mod_eq_of_lt room,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt xx,Nat.mod_eq_of_lt yy,and_self]

variable [NeZero p]
omit [Fintype V] in
theorem backStep_run (op : Instruction s h enc S e m k x y b) (ne : x≠y)
    (acc : Weights s d enc v) (blank : s.mem (d+N+k)=0)
    (code : h+4*(k+1)<radix P n) (room : d+N+k<radix P n)
    (prime : 2*p<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r21 : s.reg 21=d) (r22 : s.reg 22=k+1)
    (r23 : s.reg 23=d+N) (r24 : s.reg 24=p) :
    ∃ t ≤ 30, ∃ z, Exec P X Y w backStep s t z ∧ StableBack s z ∧ z.reg 22=k ∧
      (∀ j, j<d ∨ d+N≤j ∧ j≠d+N+k → z.mem j=s.mem j) ∧
      z.mem (d+N+k)=(applySign b (v x)).val ∧ Weights z d enc (addTo v y (v x)) := by
  obtain ⟨a,ea,ma,sa,a22,a3,a4,a5⟩ := fetchRev_run P X Y w op code (by omega) base r20 r22
  obtain ⟨c,ec,mc,sc,c11,c12,c15,c13⟩ := pointers_run P X Y (dropTape w 10)
    room (op.bit.trans_lt (by omega : 1<radix P n)) (sa.base base) ((sa 21 (by decide)).trans r21)
    a22 ((sa 23 (by decide)).trans r23) a3 a4 a5
  have bc := base_eq (sa.base base) sc
  have c24 := (sc 24 (by decide)).trans ((sa 24 (by decide)).trans r24)
  have cm := mc.trans ma
  have wc : Weights c d enc v := fun i => (congrFun cm _).trans (acc i)
  obtain ⟨t,ht,u,eu,su,upd⟩ := addWord_run P X Y (dropTape (dropTape w 10) 4)
    (by decide) (by decide) (by decide) prime le_rfl bc c12 c11 bc.2.1 c24 (wc y) (wc x)
  have hy := (enc y).isLt
  have nx : (enc x).val ≠ (enc y).val := fun eq => ne (enc.injective (Fin.ext eq))
  have ze : u.mem (d+N+k)=(0:ZMod p).val := by rw [upd.rest _ (by omega),cm,blank,ZMod.val_zero]
  obtain ⟨r,hr,z,ez,sz,write⟩ := addWord_run P X Y (dropTape (dropTape (dropTape w 10) 4) t)
    (by decide : 7<15) (by decide : 7<11) (by decide : 13=1 ∨ 7<13) prime op.bit (base_eq bc su)
    ((su 15 (by decide)).trans c15) ((su 11 (by decide)).trans c11)
    ((su 13 (by decide)).trans c13) ((su 24 (by decide)).trans c24) ze
    ((upd.rest _ (by omega)).trans (wc x))
  have st : Stable a z 15 := fun j hj => (sz j (by omega)).trans ((su j (by omega)).trans (sc j hj))
  refine ⟨10+(4+(t+r)),by omega,z,.seq ea (.seq ec (.seq eu ez)),
    fun j hj => (st j (by omega)).trans (sa j (by omega)),(st 22 (by decide)).trans a22,
    ?_,by rw [write.cell,zero_add],?_⟩
  · intro j hj; rw [write.rest _ (by omega),upd.rest _ (by omega),cm]
  · intro i
    have := (enc i).isLt
    rw [write.rest _ (by omega)]
    by_cases eq : i=y
    · subst i;simp [upd.cell,addTo,applySign]
    · have diff : (enc i).val≠(enc y).val := fun h => eq (enc.injective (Fin.ext h))
      rw [upd.rest _ (by omega),wc,addTo,if_neg eq]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionPropagate
section
namespace XYSort.RAM.Gap.OpMap
open MS Forest Finset UF
variable {N h k m d n b p : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} [NeZero p] {v : V → ZMod p}
variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
set_option maxHeartbeats 850000 in
theorem backPass_run (pr : Built s h enc S e m k U)
    (zero : ∀ x ∈ roots S, ∀ i, S.pot x i=0) (acc : Weights s d enc v)
    (blank : ∀ j < k, s.mem (d+N+j)=0)
    (code : h+4*k<radix P n) (room : d+N+k<radix P n) (sep : Apart h (4*k) d (N+k))
    (prime : 2*p<radix P n) (base : Base n s) (r20 : s.reg 20=h) (r21 : s.reg 21=d)
    (r22 : s.reg 22=k) (r23 : s.reg 23=d+N) (r24 : s.reg 24=p) :
    ∃ t ≤ 32*k+2, ∃ z, Exec P X Y w backPass s t z ∧ StableBack s z ∧ z.reg 22=0 ∧
      Frame s z d (N+k) ∧ (∃ u, Weights z d enc (u : V → ZMod p)) ∧ ∃ c : ℕ → ZMod p,
        (∀ j < k, z.mem (d+N+j)=(c j).val) ∧
        (∀ i, ∑ x ∈ U, v x * (S.pot x i : ZMod p) =
          ∑ j ∈ range k, c j * (e (ticket s h j) i : ZMod p)) := by
  induction k generalizing s U v w with
  | zero =>
    cases pr with
    | start =>
      refine ⟨2,by decide,s,.whileFalse (by rw [base.2.1,r22]; decide),fun _ _ => rfl,
        r22,fun _ _ => rfl,⟨v,acc⟩,fun _ => 0,fun j hj => by omega,?_⟩
      intro i
      rw [range_zero,sum_empty]
      exact sum_eq_zero (fun x hx => by rw [zero x hx,Int.cast_zero,mul_zero])
  | succ k ih =>
    cases pr with
    | @add _ U x y b old hx hy op =>
      obtain ⟨t,ht,u,eu,su,u22,mu,write,accu⟩ := backStep_run P X Y (dropTape w 1)
        op (by rintro rfl;contradiction) acc (blank k (by omega)) code (by omega)
        prime base r20 r21 r22 r23 r24
      unfold Apart at sep
      have keep (i : ℕ) (hi : h ≤ i) (hi' : i<h+4*k) := mu i (by omega)
      obtain ⟨q,hq,z,ez,sz,z22,mz,weight,c,out,eq⟩ := ih (dropTape w (1+t+1)) (old.move keep)
        accu (fun i hi => (mu _ (by omega)).trans (blank _ (by omega)))
        (by omega) (by omega) (by unfold Apart; omega) (su.base base)
        ((su 20 (by decide)).trans r20) ((su 21 (by decide)).trans r21) u22
        ((su 23 (by decide)).trans r23) ((su 24 (by decide)).trans r24)
      let f := fun j => if j=k then applySign b (v x) else c j
      refine ⟨1+t+1+q,by omega,z,.whileTrue (by rw [base.2.1,r22];omega) eu ez,
        fun j hj => (sz j hj).trans (su j hj),z22,?_,weight,f,?_,?_⟩
      · intro j hj; exact (mz j (by omega)).trans (mu j (by omega))
      · intro j hj; unfold f; split
        next he => subst j; rw [mz _ (by omega),write]
        next he => exact out j (by omega)
      · intro i
        rw [step_sum hx hy op,sum_range_succ,eq]
        congr 1
        · apply sum_congr rfl; intro j hj
          have hj' := mem_range.mp hj
          have tk : ticket u h j=ticket s h j := keep _ (by unfold addr; omega) (by unfold addr; omega)
          simp [f,tk,show j≠k by omega]
        · simp [f]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionScatter
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j : ℕ} {s z : Data}
  {R F : ℕ → Fin q → ℤ} {v : ℕ → ZMod p}
def total (n : ℕ) (R : ℕ → Fin q → ℤ) (v : ℕ → ZMod p) (i : Fin q) :=
  ∑ j ∈ range (q+4*n+1), v j*(R j i : ZMod p)

def BankWords (mem : ℕ → ℕ) (b len : ℕ) (v : ℕ → ZMod p) :=
  ∀ j ≤ len, mem (b+j)=(v j).val

theorem total_add (R : ℕ → Fin q → ℤ) (v : ℕ → ZMod p)
    (x : ℕ) (hx : x≤q+4*n) (w : ZMod p) (i : Fin q) :
    total n R (addTo v x w) i=total n R v i+w*(R x i : ZMod p) :=
  addTo_sum v w (fun x => (R x i : ZMod p)) (mem_range.mpr (by omega))

theorem signs {b : ℕ} (c : ZMod p) (f : ℤ) :
    applySign b c*(f : ZMod p)=c*(signed b f : ZMod p) := by
  by_cases h : b=1 <;> simp [h,applySign,signed]

theorem total_packet {f : Fin q → ℤ} {a c : ℕ}
    (op : Packet n R f x y a c) (v : ℕ → ZMod p) (w : ZMod p) (i : Fin q) :
    total n R (addTo (addTo v x (applySign a w)) y (applySign c w)) i=
      total n R v i+w*(f i : ZMod p) := by
  rw [total_add _ _ _ op.2.1,total_add _ _ _ op.1,signs,signs,op.2.2.2.2,Int.cast_add,
    mul_add,add_assoc]

theorem bank_update {len : ℕ} (old : BankWords s.mem b len v)
    (w : ZMod p) (up : Updated s z (b+x) (v x+w).val) :
    BankWords z.mem b len (addTo v x w) := by
  intro j hj
  by_cases eq : j=x
  · subst j;simp [up.cell,addTo]
  · rw [up.rest _ (by omega),old j hj,addTo,if_neg eq]

variable [NeZero p] (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 700000 in
theorem scatter_run (base : Base n s) (code : h+4*k<radix A n)
    (fit : a+k<radix A n) (room : b+q+4*n<radix A n) (sep : b+q+4*n<a)
    (r18 : s.reg 18=1+j) (r19 : s.reg 19=h) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (r24 : s.reg 24=p) (prime : 2*p<radix A n) (pack : Packets s n h k R F)
    (vals : BankWords s.mem b (q+4*n) v) (hj : j<k)
    (c : ZMod p) (read : s.mem (a+j)=c.val) :
    ∃ t ≤ 30, ∃ z, Exec A X Y w scatter s t z ∧ Stable s z 15 ∧
      Frame s z b (q+4*n+1) ∧ ∃ u : ℕ → ZMod p, BankWords z.mem b (q+4*n) u ∧
        ∀ i, total n R u i=total n R v i+c*(F j i : ZMod p) := by
  have op := pack j hj
  obtain ⟨u,eu,mu,su,ptr⟩ := readPacket_run A X Y w base
    (by omega) (by omega) room r18 r19 r23 r25 op rfl rfl rfl rfl
  have bu := base_eq base su
  have u24 := (su 24 (by decide)).trans r24
  have hu : BankWords u.mem b (q+4*n) v := by rw [mu];exact vals
  have cell := (congrFun mu _).trans read
  obtain ⟨t,ht,l,el,sl,ul⟩ := addWord_run A X Y (dropTape w 14)
    (by decide) (by decide) (by decide) prime op.2.2.1 bu ptr.left ptr.out ptr.u u24
    (hu _ op.1) cell
  have hl := bank_update hu _ ul
  have mx := op.1
  have my := op.2.1
  obtain ⟨r,hr,z,ez,sz,uz⟩ := addWord_run A X Y (dropTape (dropTape w 14) t)
    (by decide : 7<12) (by decide : 7<15) (by decide : 14=1 ∨ 7<14)
    prime op.2.2.2.1 (base_eq bu sl)
    ((sl 12 (by decide)).trans ptr.right) ((sl 15 (by decide)).trans ptr.out)
    ((sl 14 (by decide)).trans ptr.v) ((sl 24 (by decide)).trans u24)
    (hl _ my) ((ul.rest _ (by omega)).trans cell)
  refine ⟨14+(t+r),by omega,z,.seq eu (.seq el ez),
    fun i hi => (sz i (by omega)).trans ((sl i (by omega)).trans (su i hi)),?_,
    _,bank_update hl _ uz,total_packet op v c⟩
  intro i hi; rw [uz.rest _ (by omega),ul.rest _ (by omega),mu]

set_option maxHeartbeats 850000 in
theorem scatterAll_run (base : Base n s) (code : h+4*k+1<radix A n)
    (fit : a+k<radix A n) (room : b+q+4*n<radix A n)
    (sep : b+q+4*n<a) (sepc : Apart h (4*k) b (q+4*n+1))
    (r19 : s.reg 19=h) (r22 : s.reg 22=k) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (r24 : s.reg 24=p) (prime : 2*p<radix A n) (pack : Packets s n h k R F)
    (vals : BankWords s.mem b (q+4*n) v) (c : ℕ → ZMod p)
    (read : ∀ j < k, s.mem (a+j)=(c j).val) :
    ∃ t ≤ 33*k+3, ∃ z, Exec A X Y w (loopOver 22 scatter) s t z ∧ Kept s z ∧
      Frame s z b (q+4*n+1) ∧ ∃ u : ℕ → ZMod p, BankWords z.mem b (q+4*n) u ∧
        ∀ i, total n R u i=total n R v i+∑ j ∈ range k, c j*(F j i : ZMod p) := by
  let inv (k : ℕ) (mem : ℕ → ℕ) := (∀ j, j<b ∨ b+(q+4*n+1)≤j → mem j=s.mem j) ∧
    ∃ u : ℕ → ZMod p, BankWords mem b (q+4*n) u ∧
      ∀ i, total n R u i=total n R v i+∑ j ∈ range k, c j*(F j i : ZMod p)
  have init : inv 0 s.mem := ⟨fun _ _ => rfl,v,vals,fun i => by simp⟩
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+i) (iu : inv i u.mem) :
      ∃ t ≤ 30, ∃ z, Exec A X Y tape scatter u t z ∧ Stable u z 15 ∧ inv (i+1) z.mem := by
    obtain ⟨mu,d,vu,hu⟩ := iu
    unfold Apart at sepc
    have pu := pack.move (z:=u) (fun j _ _ => mu j (by omega))
    obtain ⟨t,ht,z,ez,sz,mz,f,vf,eq⟩ := scatter_run A X Y tape (su.base base)
      (by omega) fit room sep idx ((su 19 (by decide)).trans r19)
      ((su 23 (by decide)).trans r23) ((su 25 (by decide)).trans r25)
      ((su 24 (by decide)).trans r24) prime pu vu hi (c i) ((mu _ (by omega)).trans (read i hi))
    refine ⟨t,ht,z,ez,sz,fun j hj => (mz j hj).trans (mu j hj),f,vf,?_⟩
    intro j;rw [eq,hu,sum_range_succ,add_assoc]
  exact loopOver_run A X Y w 30 (by decide) base (by omega) r22 inv init body

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionTotals
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j d : ℕ} {s z : Data}
  {B G : Vertex n → Fin q → ℤ} {v : ℕ → ZMod p}
theorem total_bank (B : Vertex n → Fin q → ℤ) (v : ℕ → ZMod p) (i : Fin q) :
    total n (bank q B) v i = v (i.val+1) +
      ∑ x, v (q+1+(Propose.enc n x).val)*(B x i : ZMod p) := by
  unfold total
  rw [show q+4*n+1=q+1+4*n by omega,sum_range_add]
  congr 1
  · rw [sum_eq_single (i.val+1)]
    · simp [bank_one]
    · intro j hj ne
      have lim : j≤q := by have := mem_range.mp hj;omega
      simp [bank,lim,Ne.symm ne]
    · intro h
      exact (h (mem_range.mpr (by have := i.isLt;omega))).elim
  · rw [← Fin.sum_univ_eq_sum_range (fun j =>
      v (q+1+j)*((bank q B (q+1+j) i : ℤ) : ZMod p)),← Equiv.sum_comp (Propose.enc n)]
    simp [bank_aux]

theorem total_empty (v : ℕ → ZMod p) (i : Fin q) :
    total n (bank q (fun _ : Vertex n => 0)) v i=v (i.val+1) := by
  simp [total_bank]

noncomputable def activeWeights (n q : ℕ) (v : ℕ → ZMod p) (x : Vertex n) :=
  v (q+1+(Propose.enc n x).val)

theorem asWeights (vals : BankWords s.mem (workspace n) (q+4*n) v) :
    Weights s (auxDest n q) (Propose.enc n) (activeWeights n q v) := by
  intro x
  have := (Propose.enc n x).isLt
  rw [show auxDest n q+(Propose.enc n x).val=workspace n+(q+1+(Propose.enc n x).val)
    by unfold auxDest;omega]
  exact vals _ (by omega)

theorem carry (aux : Bool) (unused : aux=true → B=0)
    (vals : BankWords s.mem (workspace n) (q+4*n) v)
    (fr : Frame s z (destAt n q aux) (8*n))
    (weights : ∃ f : Vertex n → ZMod p, Weights z (destAt n q aux) (Propose.enc n) f) :
    ∃ v' : ℕ → ZMod p, BankWords z.mem (workspace n) (q+4*n) v' ∧
      ∀ i, total n (bank q B) v' i=total n (bank q B) v i := by
  cases aux
  · refine ⟨v,?_,fun _ => rfl⟩
    intro i hi
    exact (fr _ (by simp only [destAt,Bool.false_eq_true,if_false,mainDest,auxDest];omega)).trans
      (vals _ hi)
  · obtain ⟨f,hf⟩ := weights
    change Weights z (auxDest n q) (Propose.enc n) f at hf
    change Frame s z (auxDest n q) (8*n) at fr
    let u (i : ℕ) := if i≤q then v i else
      if h : i-(q+1)<4*n then f ((Propose.enc n).symm ⟨_,h⟩) else 0
    refine ⟨u,?_,?_⟩
    · intro i hi
      by_cases h : i≤q
      · simp only [u,if_pos h]; exact (fr _ (by unfold auxDest;omega)).trans (vals _ hi)
      · have bound : i-(q+1)<4*n := by omega
        rw [show u i=f ((Propose.enc n).symm ⟨_,bound⟩) by simp [u,h,bound]]
        have eq := hf ((Propose.enc n).symm ⟨_,bound⟩)
        rw [Equiv.apply_symm_apply] at eq
        change z.mem (auxDest n q+(i-(q+1)))=_ at eq
        rw [show workspace n+i=auxDest n q+(i-(q+1)) by unfold auxDest;omega,eq]
    · intro i
      have lt := i.isLt
      rw [unused rfl]
      change total n (bank q (fun _ : Vertex n => 0)) u i=total n (bank q (fun _ : Vertex n => 0)) v i
      rw [total_empty,total_empty]
      exact if_pos (show i.val+1≤q from lt)

variable [NeZero p] (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 2000000 in
theorem passBack_run (aux : Bool) (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n) (unused : aux=true → B=0)
    (layer : Layer s (codeAt n aux) (bank q B) G)
    (vals : BankWords s.mem (workspace n) (q+4*n) v)
    (u : Vertex n → ZMod p) (acc : Weights s (destAt n q aux) (Propose.enc n) u)
    (blank : ∀ j < 4*n, s.mem (destAt n q aux+4*n+j)=0) :
    ∃ t ≤ 260*n+25, ∃ z, Exec A X Y w (passBack aux) s t z ∧ Stable s z 25 ∧
      Scratch s z n q ∧ (aux=false → ∀ j < 4*n, z.mem (auxDest n q+4*n+j)=s.mem (auxDest n q+4*n+j)) ∧ ∃ v' : ℕ → ZMod p, BankWords z.mem (workspace n) (q+4*n) v' ∧
        ∀ i, total n (bank q B) v' i=total n (bank q B) v i+
          ∑ x, u x*(G x i : ZMod p) := by
  obtain ⟨x,ex,mx,sx,x19,x20,x21,x22,x23,x24,x25⟩ := select_run A X Y w wide loc prime aux layer.bound
  obtain ⟨S,F,m,k,eq,zero,count,pr,pack⟩ := layer
  have lim := pr.bound
  have wde := wide
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wde
  have room : destAt n q aux+8*n+1<radix A n := by
    unfold destAt mainDest auxDest workspace;split <;> omega
  have sep : workspace n+q+1≤destAt n q aux := by
    unfold destAt mainDest auxDest;split <;> omega
  have code : codeAt n aux+32*n+1<radix A n := by unfold codeAt;split <;> omega
  have apart : Apart (codeAt n aux) (32*n+1) (destAt n q aux) (8*n) := by
    unfold Apart codeAt destAt mainDest auxDest workspace;split <;> omega
  have apart' : Apart (codeAt n aux) (32*n+1) (workspace n) (q+4*n+1) := by
    unfold Apart codeAt workspace;split <;> omega
  unfold Apart at apart apart'
  obtain ⟨r,hr,y,ey,sy,y22,my,weights,c,read,sum⟩ := backPass_run A X Y (dropTape w 10)
    (pr.move (z:=x) (fun _ _ _ => congrFun mx _)) zero (v:=u)
    (fun i => (congrFun mx _).trans (acc i))
    (fun i hi => (congrFun mx _).trans (blank _ (by omega)))
    (by omega) (by omega) (by unfold Apart;omega) prime (base_eq loc.base sx)
    x20 x21 (x22.trans count) x23 x24
  have my' : Frame s y (destAt n q aux) (8*n) :=
    fun j hj => (my _ (by omega)).trans (congrFun mx _)
  have fr := Scratch.frame (aux:=aux) my'
  have stable : Stable s y 25 := fun i hi => (sy i (by omega)).trans (sx i hi)
  obtain ⟨d',vd,eqd⟩ := carry aux unused vals my' weights
  have count' := (fr.code wide aux _ (by unfold sizePtr;omega) le_rfl).trans count
  let tape := dropTape (dropTape w 10) r
  obtain ⟨o,eo,mo,so,o19,o20,o21,o22,o23,o24,o25⟩ := select_run A X Y tape wide
    (loc.move stable (by decide)) prime aux (count'.trans_le lim)
  have pk := pack.move (z:=o) (fun i hi hi' =>
    (congrFun mo i).trans (fr.code wide aux i (by unfold packetBase at hi;omega)
      (by unfold sizePtr;unfold packetBase at hi';omega)))
  obtain ⟨t,ht,z,ez,sz,mz,u',vu',sums⟩ := scatterAll_run A X Y (dropTape tape 10)
    (base_eq (base_eq loc.base stable) so) (by unfold packetBase;omega)
    (by omega) (by omega) (by omega) (by unfold packetBase Apart;omega)
    o19 (o22.trans count') o23 o25 o24 prime pk (v:=d') (by rw [mo];exact vd) c
    (fun j hj => (congrFun mo _).trans (read j hj))
  refine ⟨10+(r+(10+t)),by omega,z,.seq ex (.seq ey (.seq eo ez)),
    fun i hi => (sz i (by omega)).trans ((so i hi).trans (stable i hi)),
    fr.trans ?_,?_,u',vu',?_⟩
  · intro i hi;exact (mz i (by unfold slots at hi;omega)).trans (congrFun mo _)
  · intro he j hj
    subst aux
    change Frame s y (mainDest n q) (8*n) at my'
    rw [mz _ (by unfold auxDest;omega),mo,my' _ (by unfold mainDest;omega)]
  · intro i
    have hs := sum i
    unfold ticket at hs;rw [mx] at hs
    rw [sums,eqd,←eq,hs]
    rfl

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionSeed
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data}
  {G : Vertex n → Fin q → ℤ} {v : Vertex n → ZMod p}
def col (x : IndexPair n) (isY : Bool) : Signed.Input n :=
  (isY,if isY then x.2 else x.1)

def dual (G : Vertex n → Fin q → ℤ) (v : Vertex n → ZMod p) (i : Fin q) :=
  ∑ x, v x*(G x i : ZMod p)

def cellRow (G : Vertex n → Fin q → ℤ) (x : IndexPair n) : Fin q → ℤ :=
  output G (false,x.1)+output G (true,x.2)

variable [NeZero p] (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem seedWord_run {dst : ℕ} (pos : Bool) (base : Base n s) (prime : 2*p<radix A n)
    (x : Vertex n) (cd : 7<dst) (ptr : s.reg dst=h+(Propose.enc n x).val) (r24 : s.reg 24=p)
    (acc : Weights s h (Propose.enc n) v) :
    ∃ t ≤ 8, ∃ z, Exec A X Y w (seedWord dst pos) s t z ∧ Stable s z 7 ∧
      Frame s z h (4*n) ∧ Weights z h (Propose.enc n)
        (addTo v x (applySign (flipBit pos) 1)) := by
  let l := s.write (radix A n) 6 (s.mem (s.reg dst))
  let u := l.write (radix A n) 7 (l.reg 1%l.reg 24)
  have u6 : u.reg 6=(v x).val := by
    simp [u,l,Data.write,ptr,acc x,Nat.mod_eq_of_lt ((v x).val_lt.trans (by omega : p<radix A n))]
  have u7 : u.reg 7=(1:ZMod p).val := by
    have eq : (1:ZMod p).val=1%p := by simpa using (ZMod.val_natCast p 1)
    simp [u,l,Data.write,r24,base.2.1,eq,Nat.mod_eq_of_lt
      ((Nat.mod_lt 1 (NeZero.pos p)).trans (by omega : p<radix A n))]
  have su : Stable s u 7 := by
    intro j hj; simp only [u,l,Data.write,show j≠6 by omega,show j≠7 by omega,if_false]
  have bu := base_eq base su
  have flag : u.reg (if pos then 1 else 9)=flipBit pos := by cases pos;exact bu.2.2;exact bu.2.1
  obtain ⟨t,ht,b,eb,mb,sb,b6⟩ := plus_run A X Y (dropTape (dropTape w 1) 1) prime
    (flip_lt pos) bu flag u6 u7 ((su 24 (by decide)).trans r24)
  have st := fun j (hj : j<2 ∨ j=9 ∨ 7<j) => (sb j (by omega)).trans (su j hj)
  have br := (st 24 (by decide)).trans r24
  have bd := (st dst (by omega)).trans ptr
  have lt := (v x+applySign (flipBit pos) 1).val_lt.trans (by omega : p<radix A n)
  let z := (b.write (radix A n) 6 (b.reg 6%b.reg 24)).store dst 6
  have mem (j : ℕ) : z.mem j=if j=h+(Propose.enc n x).val then
      (v x+applySign (flipBit pos) 1).val else s.mem j := by
    simp only [z,Data.write,Data.store,show dst≠6 by omega,if_false,if_true,bd,br,b6,Nat.mod_eq_of_lt lt,mb]
    rfl
  refine ⟨1+(1+(t+(1+1))),by omega,z,.seq (.prim _) (.seq (.prim _) (.seq eb
    (.seq (.prim _) (.prim _)))),?_,?_,?_⟩
  · intro j hj;simp only [z,Data.write,Data.store,show j≠6 by omega,if_false];exact st j hj
  · intro j hj;have := (Propose.enc n x).isLt;rw [mem,if_neg (by omega)]
  · intro i
    rw [mem,acc]
    by_cases he : i=x
    · subst i;simp [addTo]
    · have ne : (Propose.enc n i).val≠(Propose.enc n x).val :=
        fun g => he ((Propose.enc n).injective (Fin.ext g))
      simp [ne,addTo,he]

omit [NeZero p] in
theorem seedAddr_run (loc : Loc n q p a d s) (fit : mainDest n q+4*n<radix A n)
    (x : IndexPair n) (isY : Bool) (read : s.reg r=(indexCell n x).val) :
    ∃ z, Exec A X Y w (straight (seedAddr r isY)) s 4 z ∧ z.mem=s.mem ∧ Stable s z 11 ∧
      z.reg 10=mainDest n q+(Propose.enc n (false,col x isY)).val ∧
      z.reg 11=mainDest n q+(Propose.enc n (true,col x isY)).val := by
  have xl := x.1.isLt
  have yl := x.2.isLt
  have xa : x.1.val < radix A n := by omega
  have ya : x.2.val < radix A n := by omega
  have yb : n+x.2.val < radix A n := by omega
  have xc : mainDest n q+x.1.val < radix A n := by omega
  have yc : mainDest n q+(n+x.2.val) < radix A n := by omega
  have xd : mainDest n q+x.1.val+2*n < radix A n := by omega
  have yd : mainDest n q+(n+x.2.val)+2*n < radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj;simp only [seedAddr,calculate,Prim.eval,Data.write,
      show j≠10 by omega,show j≠11 by omega,if_false]
  cases isY <;> simp [seedAddr,calculate,Prim.eval,Data.write,Op.eval,read,loc.base.1,loc.base.2.2,
    loc.d₁,loc.half,Propose.enc_val,col,indexCell_div,indexCell_rem,Nat.mod_eq_of_lt xa,
    Nat.mod_eq_of_lt ya,Nat.mod_eq_of_lt yb,Nat.mod_eq_of_lt xc,Nat.mod_eq_of_lt yc,
    Nat.mod_eq_of_lt xd,Nat.mod_eq_of_lt yd] <;> omega

theorem seedPair_run (loc : Loc n q p a d s) (fit : mainDest n q+4*n<radix A n)
    (prime : 2*p<radix A n) (x : IndexPair n) (isY pos : Bool)
    (read : s.reg r=(indexCell n x).val) (r24 : s.reg 24=p)
    (acc : Weights s (mainDest n q) (Propose.enc n) v) (G : Vertex n → Fin q → ℤ) :
    ∃ t ≤ 20, ∃ z, Exec A X Y w (seedPair r isY pos) s t z ∧ Stable s z 11 ∧
      Frame s z (mainDest n q) (4*n) ∧ ∃ u, Weights z (mainDest n q) (Propose.enc n) u ∧
        ∀ i, dual G u i=dual G v i+applySign (flipBit pos) (output G (col x isY) i : ZMod p) := by
  obtain ⟨l,el,ml,sl,l10,l11⟩ := seedAddr_run A X Y w loc fit x isY read
  have bl := base_eq loc.base sl
  have l24 := (sl 24 (by decide)).trans r24
  obtain ⟨t,ht,u,eu,su,mu,au⟩ := seedWord_run A X Y (dropTape w 4) pos bl prime _
    (by decide) l10 l24 (v:=v) (fun i => (congrFun ml _).trans (acc i))
  obtain ⟨k,hk,z,ez,sz,mz,az⟩ := seedWord_run A X Y (dropTape (dropTape w 4) t)
    (!pos) (base_eq bl su) prime _ (by decide : 7<11)
    ((su 11 (by decide)).trans l11) ((su 24 (by decide)).trans l24) au
  refine ⟨4+(t+k),by omega,z,.seq el (.seq eu ez),
    fun j hj => (sz j (by omega)).trans ((su j (by omega)).trans (sl j hj)),
    fun j hj => (mz j hj).trans ((mu j hj).trans (congrFun ml _)),_,az,?_⟩
  intro i
  unfold dual
  rw [addTo_sum _ _ (fun x => (G x i : ZMod p)) (mem_univ _),
    addTo_sum _ _ (fun x => (G x i : ZMod p)) (mem_univ _)]
  cases pos <;> simp [output,flipBit,applySign] <;> ring

theorem seedCell_run (loc : Loc n q p a d s) (fit : mainDest n q+4*n<radix A n)
    (prime : 2*p<radix A n) (x : IndexPair n) (pos : Bool) (hi : 11<r)
    (read : s.reg r=(indexCell n x).val) (r24 : s.reg 24=p)
    (acc : Weights s (mainDest n q) (Propose.enc n) v) (G : Vertex n → Fin q → ℤ) :
    ∃ t ≤ 40, ∃ z, Exec A X Y w (seedCell r pos) s t z ∧ Stable s z 11 ∧
      Frame s z (mainDest n q) (4*n) ∧ ∃ u, Weights z (mainDest n q) (Propose.enc n) u ∧
        ∀ i, dual G u i=dual G v i+applySign (flipBit pos) (cellRow G x i : ZMod p) := by
  obtain ⟨t,ht,u,eu,su,mu,w₁,a₁,e₁⟩ := seedPair_run A X Y w loc fit prime x false pos read r24 acc G
  obtain ⟨k,hk,z,ez,sz,mz,w₂,a₂,e₂⟩ := seedPair_run A X Y (dropTape w t) (loc.move su (by decide))
    fit prime x true pos ((su r (by omega)).trans read) ((su 24 (by decide)).trans r24) a₁ G
  refine ⟨t+k,by omega,z,.seq eu ez,fun j hj => (sz j hj).trans (su j hj),
    fun j hj => (mz j hj).trans (mu j hj),w₂,a₂,?_⟩
  intro i
  rw [e₂,e₁]
  cases pos <;> simp [cellRow,col,applySign,flipBit] <;> ring

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionSeedRow
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M p q a : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G B : Vertex n → Fin q → ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem seedLoad_run (j : Fin M) (loc : Loc n q p a j.val s)
    (prime : 2*p<radix A n) (links : Links s tag P Q)
    (hn : 200≤n) (hm : M≤n^2) (hc : matchingCount n≤n) (cap : n^6<radix A n) :
    ∃ z, Exec A X Y w seedLoad s 39 z ∧ z.mem=s.mem ∧ Stable s z 35 ∧
      z.reg 16=(indexCell n (P j)).val ∧ z.reg 17=(indexCell n (Q j)).val ∧ z.reg 24=p := by
  obtain ⟨m,em,sm,mm,_,_,_,addr⟩ := Batch.setup_correct A X Y w (by omega) cap loc.base
  let u := m.write (radix A n) 20 (m.reg 1+m.reg 63)
  have bu := sm.base loc.base
  have hi := (wide_of hn (Nat.zero_le _ : 0≤6*n^2) cap)
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := hi
  have r20 : u.reg 20=1+j.val := by
    have := j.isLt
    simp [u,Data.write,bu.2.1,sm 63 (by decide) (by decide),loc.src,
      Nat.mod_eq_of_lt (by omega : 1+j.val<radix A n)]
  have su : Stable s u 35 := by
    intro i hi; simp only [u,Data.write,if_neg (show i≠20 by omega)]
    exact sm _ (by omega) (by omega)
  have read : Links u tag P Q := by
    intro i
    have mu : u.mem=s.mem := mm
    rw [mu];exact links i
  have ad : Batch.Addr n u := ⟨addr.xs,addr.tags,addr.dest,addr.cells⟩
  obtain ⟨l,el,sl,ml,row⟩ := Batch.load_correct A X Y (dropTape (dropTape w 25) 1)
    (by omega) cap hm hc (base_eq loc.base su) ad read j r20
  have stable : Stable s l 35 := fun i hi => (sl i (by omega)).trans (su i hi)
  have r60 := (stable 60 (by decide)).trans loc.prime
  have r9 := (stable 9 (by decide)).trans loc.base.2.2
  refine ⟨_,.seq em (.seq (.prim (.bin 20 .add 1 63)) (.seq el (.prim (.bin 24 .add 60 9)))),ml.trans mm,?_,row.p,row.qid,?_⟩
  · intro i hi; simp only [Prim.eval,Data.write,if_neg (show i≠24 by omega)];exact stable i hi
  · simp [Prim.eval,Data.write,Op.eval,r60,r9,Nat.mod_eq_of_lt (by omega : p<radix A n)]

variable [NeZero p]
theorem seedRow_run (j : Fin M) (loc : Loc n q p a j.val s)
    (prime : 2*p<radix A n) (links : Links s tag P Q) (wide : Wide n q (radix A n))
    (hm : M≤n^2) (hc : matchingCount n≤n) (cap : n^6<radix A n)
    (blank : ∀ i < slots n q, s.mem (workspace n+i)=0) (G : Vertex n → Fin q → ℤ) :
    ∃ t ≤ 119, ∃ z, Exec A X Y w seedRow s t z ∧ Stable s z 35 ∧
      Frame s z (mainDest n q) (4*n) ∧
      ∃ u : Vertex n → ZMod p, Weights z (mainDest n q) (Propose.enc n) u ∧
        ∀ i, dual G u i=(PJ.Row P Q (output G) j i : ZMod p) := by
  obtain ⟨l,el,ml,sl,l16,l17,l24⟩ := seedLoad_run A X Y w j loc prime links wide.1 hm hc cap
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have fit : mainDest n q+4*n<radix A n := by unfold mainDest auxDest workspace;omega
  have init : Weights l (mainDest n q) (Propose.enc n) (fun _ => (0 : ZMod p)) := by
    intro x
    have := (Propose.enc n x).isLt
    rw [ml,show mainDest n q+(Propose.enc n x).val=
      workspace n+(q+1+8*n+(Propose.enc n x).val) by unfold mainDest auxDest;omega]
    rw [blank _ (by unfold slots;omega),ZMod.val_zero]
  have ll := loc.move sl (by decide)
  obtain ⟨t,ht,u,eu,su,mu,v,acc,eq⟩ := seedCell_run A X Y (dropTape w 39)
    ll fit prime (P j) true (by decide) l16 l24 init G
  obtain ⟨k,hk,z,ez,sz,mz,v',acc',eq'⟩ := seedCell_run A X Y (dropTape (dropTape w 39) t)
    (ll.move su (by decide)) fit prime (Q j) false (by decide : 11<17)
    ((su 17 (by decide)).trans l17) ((su 24 (by decide)).trans l24) acc G
  refine ⟨39+(t+k),by omega,z,.seq el (.seq eu ez),
    fun i hi => (sz i (by omega)).trans ((su i (by omega)).trans (sl i hi)),
    fun i hi => (mz i hi).trans ((mu i hi).trans (congrFun ml _)),v',acc',?_⟩
  intro i
  rw [eq',eq]
  simp [dual,cellRow,PJ.Row,applySign,flipBit,sub_eq_add_neg]

set_option maxHeartbeats 750000 in
theorem passes_run {d : ℕ} (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n)
    (aux : Layer s (100*n^5) (bank q (fun _ : Vertex n => 0)) B)
    (main : Layer s (101*n^5) (bank q B) G)
    (u : Vertex n → ZMod p) (acc : Weights s (mainDest n q) (Propose.enc n) u)
    (vals : BankWords s.mem (workspace n) (q+4*n) (fun _ => (0:ZMod p)))
    (blank₀ : ∀ j < 4*n, s.mem (auxDest n q+4*n+j)=0)
    (blank₁ : ∀ j < 4*n, s.mem (mainDest n q+4*n+j)=0) :
    ∃ t ≤ 520*n+50, ∃ z, Exec A X Y w passes s t z ∧ Stable s z 25 ∧
      Scratch s z n q ∧ PJ.Vector z (workspace n+1) (dual G u) := by
  obtain ⟨t,ht,x,ex,sx,mx,keep,v,vx,hx⟩ := passBack_run A X Y w false wide loc prime
    (by simp) main vals u acc blank₁
  have f := mx.code wide true
  obtain ⟨k,hk,z,ez,sz,mz,_,v',vz,hz⟩ := passBack_run A X Y (dropTape w t)
    true wide (loc.move sx (by decide)) prime (by intro _;rfl) (aux.move f) vx
    (activeWeights n q v) (asWeights vx) (fun j hj => (keep rfl j hj).trans (blank₀ j hj))
  refine ⟨t+k,by omega,z,.seq ex ez,fun i hi => (sz i hi).trans (sx i hi),mx.trans mz,?_⟩
  intro i
  have hi := i.isLt
  have eq := hx i
  have eq' := hz i
  rw [total_bank] at eq
  rw [total_empty,total_empty] at eq'
  have empty : total n (bank q B) (fun _ => (0:ZMod p)) i=0 := by simp [total]
  rw [empty,zero_add] at eq
  unfold activeWeights at eq'
  rw [eq] at eq'
  rw [show workspace n+1+i.val=workspace n+(i.val+1) by omega,vz _ (by omega),eq']
  rfl

end XYSort.RAM.Gap.OpMap
end

-- Solutions.PivotTab
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
variable {n : ℕ} {s z : Data} {k : ℕ}
theorem base_keep (base : Base n s) (st : Stable s z k) : Base n z :=
  ⟨(st _ (by omega)).trans base.1,(st _ (by omega)).trans base.2.1,(st _ (by omega)).trans base.2.2⟩

theorem dec {m B : ℕ} (hm : 0<m) (fit : m<B) : (m+B-1)%B=m-1 := by
  rw [show m+B-1=m-1+B by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem tabulate_run {m a len dst : ℕ} (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data) (body : Cmd) (c : ℕ) (out : Fin m → ℕ)
    (hl : 21<len) (hd : 21<dst) (base : Base n s) (pos : 0<m) (fit : a+m<radix U n)
    (rl : s.reg len=m) (rd : s.reg dst=a)
    (gen : ∀ (i : Fin m) (w : Data) (τ : ℕ → Fin (radix U n)),
      w.reg 2=i.val → Stable s w 21 → Frame s w a i.val →
      ∃ v, Exec U X Y τ body w c v ∧ v.mem=w.mem ∧ Stable w v 21 ∧
        v.reg 2=i.val ∧ v.reg 3=w.reg 3 ∧ v.reg 4=out i) :
    ∃ z, Exec U X Y tape (tabulate len dst body) s (tabTime m c) z ∧ Stable s z 21 ∧
      Frame s z a m ∧ ∀ i : Fin m, z.mem (a+i.val)=out i := by
  let u := calculate U X Y tape s (tabInit len)
  have eu : Exec U X Y tape (straight (tabInit len)) s 2 u := straight_exec U X Y _ _ _
  have su : Stable s u 21 := by
    intro j hj
    simp only [u,tabInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
  have u2 : u.reg 2=0 := by simp [u,tabInit,calculate,Prim.eval,Data.write]
  have u3 : u.reg 3=0+m-1 := by
    simp (config := {decide:=true}) only [u,tabInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,show len≠2 by omega,rl,base.2.1,dec pos (by omega : m<radix U n),zero_add]
  let I (i : ℕ) (w : Data) := Stable s w 21 ∧ Frame s w a i ∧
    ∀ j : Fin m, j.val < i → w.mem (a+j.val)=out j
  have init : I 0 u := ⟨su,fun _ _ => rfl,fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have step (i : ℕ) (hi : i<m) (w : Data) (τ : ℕ → Fin (radix U n))
      (cur : w.reg 2=0+i) (stop : w.reg 3=0+m-1) (one : w.reg 1=1) (inv : I i w) :
      ∃ z, Exec U X Y τ (.seq body (straight (tabWrite dst))) w (c+2) z ∧
        z.reg 2=0+i ∧ z.reg 3=0+m-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix U n) 2 (0+i+1)) := by
    obtain ⟨sw,fw,done⟩ := inv
    obtain ⟨v,ev,mv,sv,v2,v3,v4⟩ := gen ⟨i,hi⟩ w τ (cur.trans (Nat.zero_add _)) sw fw
    let z := calculate U X Y (dropTape τ c) v (tabWrite dst)
    have ez : Exec U X Y (dropTape τ c) (straight (tabWrite dst)) v 2 z := straight_exec U X Y _ _ _
    have stay (j : ℕ) (hj : j≠5) : z.reg j=v.reg j := by
      simp only [z,tabWrite,calculate,Prim.eval,Data.write,Data.store,if_neg hj]
    have vd := (sv dst (by omega)).trans ((sw dst (by omega)).trans rd)
    have mz (j : ℕ) : z.mem j=if j=a+i then out ⟨i,hi⟩ else w.mem j := by
      simp (config := {decide:=true}) only [z,tabWrite,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,v2,v4,vd,mv,Nat.mod_eq_of_lt (show a+i<radix U n by omega)]
    refine ⟨z,.seq ev ez,(stay _ (by decide)).trans (v2.trans (Nat.zero_add i).symm),
      (stay _ (by decide)).trans (v3.trans stop),
      (stay _ (by decide)).trans ((sv _ (by decide)).trans one),?_,?_,?_⟩
    · intro j hj
      exact (show (z.write (radix U n) 2 (0+i+1)).reg j=z.reg j from if_neg (by omega)).trans
        ((stay j (by omega)).trans ((sv j hj).trans (sw j hj)))
    · intro j hj
      change z.mem j=_
      rw [mz,if_neg (by omega),fw _ (by omega)]
    · intro j hj
      change z.mem (a+j.val)=_
      rw [mz]
      split
      next eq => rw [show j=⟨i,hi⟩ from Fin.ext (by change j.val=i; omega)]
      next ne => exact done j (by omega)
  obtain ⟨z,ez,_,_,_,sz,fz,res⟩ := exec_range (base:=0) (m:=m) (cur:=2) (last:=3) (one:=1)
    U X Y (dropTape tape 2) u _ I (c+2) (by decide) (by decide) (by omega) (by omega)
    u2 u3 base.2.1 init step
  exact ⟨z,.seq eu ez,sz,fz,fun i => res i i.isLt⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotLayout
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
variable {n q M N p k i : ℕ} {s z w : Data}
theorem stable_trans (h : Stable s z k) (g : Stable z w i) {j : ℕ}
    (hk : k≤j) (hi : i≤j) : Stable s w j :=
  fun l hl => (g l (by omega)).trans (h l (by omega))

end XYSort.RAM.PJ
end

-- Solutions.UnionDirect
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M q : ℕ}
variable (A : Program) (X Y : Fin n → ℝ)
set_option maxHeartbeats 1800000 in
theorem reverse_at (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (G : Vertex n → Fin q → ℤ) (hn : 200≤n) (hq : q≤6*n^2) (hm : M≤n^2)
    (hc : matchingCount n≤n) (cap : n^6<radix A n) (p : ℕ) [NeZero p] (prime : 2*p<radix A n)
    (j : Fin M) (w : ℕ → Fin (radix A n)) (s : Data) (base : Base n s)
    (old : Compiled s tag P Q G) (rp : s.reg 60=p) (rq : s.reg 61=q)
    (a : ℕ) (lo : 20*n^5≤a) (hi : a+q≤30*n^5) (ra : s.reg 62=a) (rd : s.reg 63=j.val) :
    ∃ t ≤ oracleCost n q, ∃ z, Exec A X Y w reverse s t z ∧ Stable s z 79 ∧
      Compiled z tag P Q G ∧ PJ.Protected n s z a q ∧
      PJ.Vector z a (fun k => (PJ.Row P Q (output G) j k : ZMod p)) := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide_of hn hq cap
  have wide := wide_of hn hq cap
  have src : a+q≤workspace n := by unfold workspace;omega
  obtain ⟨u,eu,mu,su,lu⟩ := regs_run A X Y w wide base rp rq ra rd
  obtain ⟨t,ht,x,ex,sx,mx,blank⟩ := clean_run A X Y (dropTape w 19) wide lu
  have fx : Scratch s x n q := fun i hi => (mx i hi).trans (congrFun mu _)
  have cx := old.copy (z:=x) (by omega) hm (fun i hi => fx _ (by unfold workspace;omega))
    (fx.code wide true) (fx.code wide false)
  obtain ⟨B,aux,main,links⟩ := cx
  let tape := dropTape (dropTape w 19) t
  have lx := lu.move sx (by decide)
  obtain ⟨k,hk,y,ey,sy,my,v,acc,eq⟩ := seedRow_run A X Y tape j lx prime links wide hm hc cap blank G
  have fy : Scratch x y n q := by
    intro i hi
    apply my
    unfold mainDest auxDest
    unfold slots at hi
    omega
  have vals : BankWords y.mem (workspace n) (q+4*n) (fun _ => (0:ZMod p)) := by
    intro i hi
    rw [my _ (by unfold mainDest auxDest;omega),blank _ (by unfold slots;omega),ZMod.val_zero]
  have z₀ (i : ℕ) (hi : i<4*n) : y.mem (auxDest n q+4*n+i)=0 := by
    rw [my _ (by unfold mainDest;omega),
      show auxDest n q+4*n+i=workspace n+(q+1+4*n+i) by unfold auxDest;omega,
      blank _ (by unfold slots;omega)]
  have z₁ (i : ℕ) (hi : i<4*n) : y.mem (mainDest n q+4*n+i)=0 := by
    rw [my _ (by omega),
      show mainDest n q+4*n+i=workspace n+(q+1+12*n+i) by unfold mainDest auxDest;omega,
      blank _ (by unfold slots;omega)]
  have ly := lx.move sy (by decide)
  obtain ⟨r,hr,o,eo,so,mo,val⟩ := passes_run A X Y (dropTape tape k) wide ly prime
    (aux.move (fy.code wide true)) (main.move (fy.code wide false)) v acc vals z₀ z₁
  obtain ⟨b,hb,z,ez,sz,mz,res⟩ := transfer_run A X Y (dropTape (dropTape tape k) r)
    wide (ly.move so (by decide)) true src
    (fun i hi => (val ⟨i,hi⟩).trans_lt ((dual G v _).val_lt.trans (by omega : p<radix A n)))
  have fr := fx.trans (fy.trans mo)
  change Frame o z a q at mz
  refine ⟨19+(t+(k+(r+b))),?_,z,.seq eu (.seq ex (.seq ey (.seq eo ez))),?_,
    reestablish wide hm old lo hi fr mz,protected_by_frame wide fr mz,?_⟩
  · unfold oracleCost
    unfold slots at ht
    omega
  · intro j hj; rw [sz j (by omega),so j (by omega),sy j (by omega),sx j (by omega),su j (by omega)]
  · intro i;exact (res i.val i.isLt).trans ((val i).trans (congrArg ZMod.val (eq i)))

theorem rowOps_run (w : ℕ → Fin (radix A n)) {s : Data} (J : Finset (Fin M)) (hn : 200≤n)
    (hq : q≤2*n) (hj : J.card≤q) (hm : M≤n^2) (cap : 2*n^10<radix A n)
    (i : Fin J.card) (base : Base n s) (rq : s.reg 81=q) (ri : s.reg 83=1+i.val)
    (list : s.mem (PJ.listBase n+i.val)=(J.orderEmbOfFin rfl i).val) :
    ∃ z, Exec A X Y w (straight rowOps) s 14 z ∧ Stable s z 63 ∧ z.mem=s.mem ∧
      z.reg 60=n^10 ∧ z.reg 61=q ∧ z.reg 62=24*n^5+i.val*q ∧
      z.reg 63=(J.orderEmbOfFin rfl i).val := by
  have cap' : n^6<radix A n := (Nat.pow_le_pow_right (by omega : 0<n)
    (by decide : 6≤10)).trans_lt (by omega)
  have hh := i.isLt
  have lim : i.val*q≤4*n^2 := by nlinarith
  have hi := (J.orderEmbOfFin rfl i).isLt
  obtain ⟨a,b,c,d,e,f,g⟩ := wide_of hn (show q≤6*n^2 by nlinarith) cap'
  have sub : (1+i.val+radix A n-1)%radix A n=i.val := by
    rw [show 1+i.val+radix A n-1=i.val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₁ : n^2<radix A n := by omega
  have f₂ : n^4<radix A n := by omega
  have f₃ : n^5<radix A n := by omega
  have f₄ : n^10<radix A n := by omega
  have f₅ : q<radix A n := by omega
  have f₆ : 29<radix A n := by omega
  have f₇ : 29*n^5<radix A n := by omega
  have f₈ : 29*n^5+i.val<radix A n := by omega
  have f₉ : (J.orderEmbOfFin rfl i).val<radix A n := by omega
  have f₁₀ : 24<radix A n := by omega
  have f₁₁ : 24*n^5<radix A n := by omega
  have f₁₂ : i.val*q<radix A n := by omega
  have f₁₃ : 24*n^5+i.val*q<radix A n := by omega
  unfold PJ.listBase at list
  refine ⟨_,straight_exec A X Y _ w s,?_,rfl,?_⟩
  · intro j hj; simp only [rowOps,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠60 by omega,
      show j≠61 by omega,show j≠62 by omega,show j≠63 by omega,if_false]
  simp (config:={decide:=true}) only [rowOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,rq,ri,base.1,base.2.1,base.2.2,add_zero,sub,list,
    show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
    show n^5*n^5=n^10 by ring,Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,
    Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,
    Nat.mod_eq_of_lt f₈,Nat.mod_eq_of_lt f₉,Nat.mod_eq_of_lt f₁₀,Nat.mod_eq_of_lt f₁₁,
    Nat.mod_eq_of_lt f₁₂,Nat.mod_eq_of_lt f₁₃,and_self]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionRawP
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M q : ℕ}
set_option maxHeartbeats 1900000 in
theorem rawP_run (A : Program) (X Y : Fin n → ℝ)
    (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (G : Vertex n → Fin q → ℤ) (J : Finset (Fin M))
    (hn : 200≤n) (hq : q≤2*n) (hj : J.card≤q) (hm : M≤n^2)
    (hc : matchingCount n≤n) (cap : 2*n^10<radix A n)
    (w : ℕ → Fin (radix A n)) (s : Data) (base : Base n s)
    (old : Compiled s tag P Q G) (out : PJ.Output s n J) (rq : s.reg 81=q)
    (rk : s.reg 141=J.card) :
    ∃ t ≤ rawPCost n q J.card, ∃ z, Exec A X Y w rawP s t z ∧ Stable s z 83 ∧
      z.reg 81=q ∧ Compiled z tag P Q G ∧ PJ.Protected n s z (24*n^5) (J.card*q) ∧
      ∀ i : Fin J.card, ∀ j : Fin q, z.mem (24*n^5+i.val*q+j.val)=
        ((PJ.Row P Q (output G) (J.orderEmbOfFin rfl i) j : ZMod (n^10))).val := by
  have cap' : n^6<radix A n := (Nat.pow_le_pow_right (by omega : 0<n)
    (by decide : 6≤10)).trans_lt (by omega)
  have lim : J.card*q≤4*n^2 := by nlinarith
  have q' : q≤6*n^2 := by nlinarith
  obtain ⟨a,b,c,d,e,f,g⟩ := wide_of hn q' cap'
  have np : NeZero (n^10) := ⟨by positivity⟩
  let row := fun i => PJ.Row P Q (output G) (J.orderEmbOfFin rfl i)
  let inv (k : ℕ) (u : Data) :=
    (∀ j, j<2 ∨ j=9 ∨ 79<j ∧ j≠83 → u.reg j=s.reg j) ∧
    Compiled u tag P Q G ∧ PJ.Protected n s u (24*n^5) (k*q) ∧
    ∀ i : Fin J.card, i.val<k → ∀ j : Fin q,
      u.mem (24*n^5+i.val*q+j.val)=((row i j : ZMod (n^10))).val
  let v := s.write (radix A n) 83 1
  have keep {u z : Data} (cu : Compiled u tag P Q G) (mem : z.mem=u.mem) :
      Compiled z tag P Q G := cu.copy (by omega) hm (fun _ _ => congrFun mem _)
        (fun _ _ _ => congrFun mem _) (fun _ _ _ => congrFun mem _)
  have init : inv 0 v := by
    refine ⟨?_,keep old rfl,fun _ _ _ => rfl,fun i hi => by omega⟩
    intro j hj;simp only [v,Data.write,if_neg (show j≠83 by omega)]
  have body (k : ℕ) (hk : k<J.card) (u : Data) (tape : ℕ → Fin (radix A n))
      (idx : u.reg 83=1+k) (last : u.reg 141=1+J.card-1) (one : u.reg 1=1) (iu : inv k u) :
      ∃ t z, Exec A X Y tape (.seq (straight rowOps) reverse) u t z ∧
        0 ≤ t ∧ t ≤ oracleCost n q+21 ∧ z.reg 83=1+k ∧ z.reg 141=1+J.card-1 ∧ z.reg 1=1 ∧
        inv (k+1) (z.write (radix A n) 83 (1+k+1)) := by
    obtain ⟨su,cu,mu,arr⟩ := iu
    let i : Fin J.card := ⟨k,hk⟩
    have size := Nat.mul_le_mul_right q (show k+1≤J.card from hk)
    rw [Nat.succ_mul] at size
    have list : u.mem (PJ.listBase n+i.val)=(J.orderEmbOfFin rfl i).val := by
      rw [mu _ (by unfold PJ.listBase;change 29*n^5+k<_ ∨ _;omega)
        (by unfold PJ.listBase;omega),out.list]
    have bu := base_eq (k:=83) base (fun j hj => su j (by omega))
    obtain ⟨x,ex,sx,mx,x60,x61,x62,x63⟩ := rowOps_run A X Y tape J hn hq hj hm cap i bu
      ((su 81 (by decide)).trans rq) idx list
    have ik : i.val=k := rfl
    obtain ⟨t,ht,z,ez,sz,cz,mz,post⟩ := reverse_at A X Y tag P Q G hn q' hm hc cap'
      (n^10) cap (J.orderEmbOfFin rfl i) (dropTape tape 14) x (base_eq bu sx)
      (keep cu mx) x60 x61 (24*n^5+k*q) (by omega) (by omega) x62 x63
    have st : Stable u z 79 := fun j hj => (sz j hj).trans (sx j (by omega))
    refine ⟨14+t,z,.seq ex ez,by omega,by omega,(st 83 (by decide)).trans idx,
      (st 141 (by decide)).trans last,(st 1 (by decide)).trans one,?_,keep cz rfl,?_,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠83 by omega)]
      exact (st j (by omega)).trans (su j hj)
    · intro j high low
      rw [show (k+1)*q=k*q+q by ring] at low
      exact (mz j high (by omega)).trans ((congrFun mx _).trans (mu j high (by omega)))
    · intro l hl j
      by_cases eq : l.val=k
      · have li : l=i := Fin.ext eq
        subst l; exact post j
      have bound := Nat.mul_le_mul_right q (show l.val+1≤k by omega)
      rw [Nat.succ_mul] at bound
      have := j.isLt
      exact (mz _ (by omega) (by omega)).trans ((congrFun mx _).trans (arr l (by omega) j))
  obtain ⟨t,z,ez,_,charge,_,_,_,sz,cz,mz,post⟩ :=
    exec_range_bounds (cur:=83) (last:=141) (one:=1) (base:=1) (m:=J.card) A X Y
      (dropTape w 1) v (.seq (straight rowOps) reverse) inv
      (fun _ => 0) (fun _ => oracleCost n q+21) (by decide) (by decide) (by omega)
      (by omega) (Nat.mod_eq_of_lt (by omega)) (by rw [init.1 141 (by decide),rk];omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  rw [rangeCost_const,show oracleCost n q+21+3=oracleCost n q+24 by omega] at charge
  exact ⟨1+t,by unfold rawPCost;omega,z,.seq (.prim (.const 83 1)) ez,fun j hj => sz j (by omega),
    (sz 81 (by decide)).trans rq,cz,mz,fun i => post i i.isLt⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.GramChron
section
namespace XYSort.RAM.Gram
open Blocks Finset Matrix InnerProductSpace
variable {M k q : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem delta_zero (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) :
    delta g e 0 (Nat.zero_le _) = 1 := by simp [delta]

end XYSort.RAM.Gram
end

-- Solutions.SignedAdd
section
namespace XYSort.RAM.FP
open MS DV
private theorem safe_sub {r a b : ℕ} (h : b≤a) (hi : a<r) :
    (a+r-b)%r=a-b := by
  rw [show a+r-b=a-b+r by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable {n p a b e x y c : ℕ}
def sumBits (p x y c : ℕ) := (x+y+c)%2^p

def carry (p x y c : ℕ) := (x+y+c)/2^p

def CarryAt (p x y c j k : ℕ) :=
  k≤1 ∧ x/2^j + y/2^j + k = sumBits p x y c/2^j + 2^(p-j)*carry p x y c

theorem carry_next {j k : ℕ} (hj : j<p) (h : CarryAt p x y c j k) :
    let t := x/2^j%2+y/2^j%2+k
    t%2=sumBits p x y c/2^j%2 ∧ CarryAt p x y c (j+1) (t/2) := by
  obtain ⟨hk,h⟩ := h
  rw [show p-j=p-(j+1)+1 by omega,pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at h
  dsimp only [CarryAt]
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  omega

theorem carry_last {k : ℕ} (hx : x<2^p) (hy : y<2^p) (h : CarryAt p x y c p k) :
    k=carry p x y c := by
  have hd : sumBits p x y c < 2^p := Nat.mod_lt _ (by positivity)
  simpa [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hd] using h.2

set_option maxHeartbeats 800000 in
theorem addition_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hp : 0<p) (big : 3<radix P n)
    (ha : a+p < radix P n) (hb : b+p < radix P n) (he : e+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p) (rc : s.reg 37=c)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a ∨ a+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (hx : x<2^p) (hy : y<2^p) (hc : c≤1) (vx : Bits s p a x) (vy : Bits s p b y) :
    ∃ z, Exec P X Y tape addition s (3+((10+3)*p+2)) z ∧ Stable s z 47 ∧
      Frame s z e p ∧ Bits z p e (sumBits p x y c) ∧ z.reg 37=carry p x y c ∧
      z.reg 35=p ∧ z.reg 36=s.reg 36 ∧ z.reg 46=e := by
  let I := fun (j : ℕ) (w : Data) =>
    (∀ l, l<2 ∨ 6<l ∧ l≠37 → w.reg l=s.reg l) ∧ w.reg 4=2 ∧
    Frame s w e j ∧ Bits w j e (sumBits p x y c) ∧ CarryAt p x y c j (w.reg 37)
  let z₀ := calculate P X Y tape s addInit
  have ez₀ : Exec P X Y tape (straight addInit) s 3 z₀ := straight_exec P X Y addInit tape s
  have sz₀ (l : ℕ) (h : l<2 ∨ 4<l) : z₀.reg l=s.reg l := by
    simp only [z₀,addInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega]
  have z₀2 : z₀.reg 2=0 := by simp [z₀,addInit,calculate,Prim.eval,Data.write]
  have z₀3 : z₀.reg 3=0+p-1 := by
    simp (config := {decide := true}) only [z₀,addInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rp,base.2.1,safe_sub hp (show p<radix P n by omega),zero_add]
  have start : I 0 z₀ := by
    refine ⟨fun l h => sz₀ l (by omega),Nat.mod_eq_of_lt (show 2<radix P n by omega),
      fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _),?_⟩
    rw [sz₀ _ (by decide),rc]
    simpa [CarryAt,hc,sumBits,carry] using (Nat.mod_add_div (x+y+c) (2^p)).symm
  have step (j : ℕ) (hj : j<p) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=0+j) (stop : w.reg 3=0+p-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (straight addOps) w 10 v ∧ v.reg 2=0+j ∧ v.reg 3=0+p-1 ∧
        v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (0+j+1)) := by
    obtain ⟨sw,w4,fw,bw,cw⟩ := inv
    let v := calculate P X Y τ w addOps
    have ev : Exec P X Y τ (straight addOps) w 10 v := straight_exec P X Y addOps τ w
    have sv (l : ℕ) (h : l≠5 ∧ l≠6 ∧ l≠37) : v.reg l=w.reg l := by
      simp only [v,addOps,calculate,Prim.eval,Data.write,Data.store,if_false,h.1,h.2.1,h.2.2]
    have w39 := (sw 39 (by decide)).trans ra
    have w45 := (sw 45 (by decide)).trans rb
    have w46 := (sw 46 (by decide)).trans re
    have w2 := cur.trans (zero_add j)
    have mx := (fw (a+j) (by omega)).trans (vx j hj)
    have my := (fw (b+j) (by omega)).trans (vy j hj)
    let t := x/2^j%2+y/2^j%2+w.reg 37
    have hc' := cw.1
    have t₂ : t≤3 := by unfold t; omega
    have vals : v.reg 37=t/2 ∧
        ∀ l, v.mem l=if l=e+j then t%2 else w.mem l := by
      unfold t at t₂ ⊢
      simp (config := {decide := true}) only [v,addOps,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,w2,w4,w39,w45,w46,mx,my,
        Nat.mod_eq_of_lt (show a+j<radix P n by omega),
        Nat.mod_eq_of_lt (show b+j<radix P n by omega),
        Nat.mod_eq_of_lt (show e+j<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show y/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2+y/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2+y/2^j%2+w.reg 37<radix P n by omega),
        Nat.mod_eq_of_lt (show (x/2^j%2+y/2^j%2+w.reg 37)/2<radix P n by omega),
        Nat.mod_eq_of_lt (show (x/2^j%2+y/2^j%2+w.reg 37)%2<radix P n by omega),
        forall_const,and_self]
    have more := carry_next hj cw
    refine ⟨v,ev,(sv _ (by decide)).trans cur,(sv _ (by decide)).trans stop,
      (sv _ (by decide)).trans unit,?_,(sv _ (by decide)).trans w4,?_,?_,?_⟩
    · intro l hl
      exact (show (v.write (radix P n) 2 (0+j+1)).reg l=v.reg l from if_neg (by omega)).trans
        ((sv _ (by omega)).trans (sw _ hl))
    · intro l hl
      change v.mem l = _
      rw [vals.2,if_neg (by omega),fw _ (by omega)]
    · intro l hl
      change v.mem (e+l) = _
      rw [vals.2]
      split
      next eq => rw [show l=j by omega]; exact more.1
      next ne => exact bw _ (by omega)
    · change CarryAt p x y c (j+1) (v.reg 37)
      rw [vals.1]
      exact more.2
  obtain ⟨z,ez,_,_,_,sz,_,fz,bz,cz⟩ :=
    exec_range (base:=0) (m:=p) (cur:=2) (last:=3) (one:=1) P X Y (dropTape tape 3)
      z₀ (straight addOps) I 10 (by decide) (by decide) (by omega) (by omega)
      z₀2 z₀3 ((sz₀ 1 (by decide)).trans base.2.1) start step
  exact ⟨z,.seq ez₀ ez,fun i hi => sz i (by omega),fz,bz,carry_last hx hy cz,
    (sz _ (by decide)).trans rp,sz _ (by decide),(sz _ (by decide)).trans re⟩

end XYSort.RAM.FP
end

-- Solutions.SignedRound
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {n p a b e c k : ℕ} {s : Data} {x y : ℤ}
theorem Code.bit {q : ℕ} (h : Code s q a x) (hk : k<q) :
    (s.mem (a+k):ℤ) = x / 2^k % 2 := by
  have m := (h.low (show k+1≤q from hk)) k (by omega)
  rw [m,res_shift]
  have b : res 1 (x/2^k)<2 := res_lt 1 _
  rw [Nat.mod_eq_of_lt b,cast_res,pow_one]

theorem Code.nat {q : ℕ} (h : Code s q a x) (hk : k<q) :
    s.mem (a+k)≤1 := by rw [h k hk]; omega

variable (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
theorem arith_correct (sub : Bool) (hp : 0<p) (big : 3<radix P n)
    (ha : a+p < radix P n) (hb : b+p < radix P n) (he : e+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a ∨ a+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (vx : Code s p a x) (vy : Code s p b y) :
    ∃ t ≤ 15*p+6, ∃ z, Exec P X Y tape (arith sub) s t z ∧ Stable s z 47 ∧
      Frame s z e p ∧ Code z p e (if sub then x-y else x+y) := by
  let w := s.write (radix P n) 37 0
  have ew : Exec P X Y tape (.const 37 0) s 1 w := .prim _
  have sw : Stable s w 47 := by
    intro i hi; simp only [w,Data.write,if_neg (show i≠37 by omega)]
  have bw : Base n w := FM.base_keep base sw
  have cw : w.reg 37=0 := Nat.zero_mod _
  cases sub
  · obtain ⟨z,ez,sz,fz,vz,_⟩ := addition_correct P X Y (dropTape tape 1) w hp big ha hb he
      bw rp cw ra rb re sep₁ sep₂ (res_lt p x) (res_lt p y) (by decide) vx vy
    refine ⟨1+(3+((10+3)*p+2)),by omega,z,.seq ew ez,
      fun i hi => (sz i hi).trans (sw i hi),fz,?_⟩
    change Bits z p e (res p (x+y))
    have eq := res_sum p x y 0
    simp only [Nat.cast_zero,add_zero] at eq
    rw [eq]; exact vz
  · obtain ⟨z,ez,sz,fz,vz,_⟩ := subtract_correct P X Y (dropTape tape 1) w hp big ha hb he
      bw rp cw ra rb re sep₁ sep₂ (res_lt p x) (res_lt p y) (by decide) vx vy
    refine ⟨1+(3+((12+3)*p+2)),by omega,z,.seq ew ez,
      fun i hi => (sz i hi).trans (sw i hi),fz,?_⟩
    change Bits z p e (res p (x-y))
    have eq := res_diff p x y (show 0≤1 by decide)
    simp only [Nat.cast_zero,sub_zero] at eq
    rw [eq]; exact vz

end XYSort.RAM.FP
end

-- Solutions.SignedExtend
section
namespace XYSort.RAM.FP
open MS DV
variable {n e p k j : ℕ} {x : ℤ} {s z : Data}
theorem high_bits (f : Fits p x) (ge : p-1≤j) :
    x / (2:ℤ)^j = if x<0 then -1 else 0 := by
  have h := pow_le_pow_right₀ (show (1:ℤ)≤2 by decide) ge
  have pos : 0<(2:ℤ)^j := by positivity
  unfold Fits at f
  have up : x / 2^j < 1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by rw [one_mul]; omega)
  have lo : -1 ≤ x / 2^j := (Int.le_ediv_iff_mul_le pos).mpr (by rw [neg_one_mul]; omega)
  have sg : x / 2^j < 0 ↔ x<0 := by rw [Int.ediv_lt_iff_lt_mul pos,zero_mul]
  split <;> omega

theorem Code.extend (f : Fits p x) (hp : 0<p) (v : Code s p e x)
    (frame : Frame s z (e+p) k) (writes : ∀ i<k, z.mem (e+p+i)=s.mem (e+p-1)) :
    Code z (p+k) e x := by
  intro i hi
  by_cases low : i<p
  · have b := v i low
    rw [frame _ (by omega),b,←res_prefix x (Nat.le_add_right p k)]
    have ht : 2^i*2 ∣ 2^p := by rw [←pow_succ]; exact pow_dvd_pow _ low
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ ht]
  · let r := res (p+k) x
    let v' : Data := ⟨fun _ => 0, fun t => r / 2^t % 2⟩
    have test : Code v' (p+k) 0 x := by intro u hu; rw [zero_add]
    have bit := test.bit hi
    rw [zero_add,high_bits f (by omega)] at bit
    have sign := v.bit (show p-1<p by omega)
    rw [high_bits f le_rfl,show e+(p-1)=e+p-1 by omega] at sign
    rw [show e+i=e+p+(i-p) by omega,writes _ (by omega)]
    exact Int.ofNat_inj.mp (sign.trans bit.symm)

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem sub_one {x b : ℕ} (h : 0<x) (f : x<b) : (x+b-1)%b = x-1 := by
  rw [show x+b-1=x-1+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem sign_correct (base : Base n s) (hp : 0<p) (lim : e+p+k < radix P n)
    (rp : s.reg 35=p) (rk : s.reg 36=k) (re : s.reg 46=e)
    (f : Fits p x) (v : Code s p e x) :
    ∃ z, Exec P X Y tape sign s (5+((1+3)*k+2)) z ∧ Stable s z 5 ∧
      Frame s z (e+p) k ∧ Code z (p+k) e x := by
  let w := calculate P X Y tape s signOps
  have run : Exec P X Y tape (straight signOps) s 5 w := straight_exec P X Y _ _ _
  have sw : Stable s w 5 := by
    intro j hj
    simp only [w,signOps,calculate,Prim.eval,Data.write,show j ≠ 3 by omega,
      show j ≠ 4 by omega,show j ≠ 5 by omega,if_false]
  have h₁ : e+p<radix P n := by omega
  have digit := v.nat (show p-1<p by omega)
  rw [show e+(p-1)=e+p-1 by omega] at digit
  have regs : w.reg 5=e+p ∧ w.reg 3=e+p+k-1 ∧ w.reg 4=s.mem (e+p-1) := by
    simp (config := {decide := true}) only [w,signOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,rp,rk,re,base.2.1,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt lim,
      sub_one (by omega) h₁,sub_one (by omega) lim,
      Nat.mod_eq_of_lt (show s.mem (e+p-1)<radix P n by omega),and_self]
  let I (i : ℕ) (u : Data) := Stable s u 5 ∧ Frame s u (e+p) i ∧
    u.reg 4=s.mem (e+p-1) ∧ ∀ j < i, u.mem (e+p+j)=s.mem (e+p-1)
  have init : I 0 w := ⟨sw,fun _ _ => rfl,regs.2.2,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  have body (i : ℕ) (_hi : i<k) (u : Data) (τ : ℕ → Fin (radix P n))
      (cur : u.reg 5=e+p+i) (stop : u.reg 3=e+p+k-1) (one : u.reg 1=1) (inv : I i u) :
      ∃ z, Exec P X Y τ (.store 5 4) u 1 z ∧
        z.reg 5=e+p+i ∧ z.reg 3=e+p+k-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix P n) 5 (e+p+i+1)) := by
    obtain ⟨st,fr,bit,h⟩ := inv
    refine ⟨_,.prim _,cur,stop,one,?_,?_,bit,?_⟩
    · intro j hj
      simp only [Prim.eval,Data.store,Data.write,if_neg (show j≠5 by omega),st _ hj]
    · intro j hj
      simp only [Prim.eval,Data.store,Data.write,cur,if_neg (show j≠e+p+i by omega)]
      exact fr j (by omega)
    · intro j hj
      simp only [Prim.eval,Data.store,Data.write,cur,bit]
      split
      · rfl
      · exact h j (by omega)
  obtain ⟨z,ez,_,_,_,sz,fz,_,out⟩ :=
    exec_range (cur:=5) (last:=3) (one:=1) P X Y (dropTape tape 5) w (.store 5 4)
      I 1 (by decide) (by decide) (by omega) lim regs.1 regs.2.1 base.2.1 init body
  exact ⟨z,.seq run ez,sz,fz,v.extend f hp fz out⟩

end XYSort.RAM.FP
end

-- Solutions.SignedAccumulate
section
namespace XYSort.RAM.FP
open MS DV
variable {n p a b e k : ℕ} {x y : ℤ}
def fusedSteps (p k : ℕ) := (3+(3+((10+3)*p+2)))+(1+(5+((1+3)*(k+1)+2)))

theorem fused_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hp : 0<p) (big : 3<radix P n)
    (ha : a+(k+1)+p < radix P n) (hb : b+p < radix P n) (he : e+(k+1)+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p) (rk : s.reg 36=k)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a+k+1 ∨ a+k+1+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (vx : Code s (k+1+p) a x) (vy : Code s p b y) (fit : Fits p (y+roundShift k x)) :
    ∃ z, Exec P X Y tape fused s (fusedSteps p k) z ∧ Stable s z 47 ∧
      Frame s z e (k+1+p) ∧ Code z (k+1+p) e (y+roundShift k x) := by
  let w := calculate P X Y tape s truncateOps
  have ew : Exec P X Y tape (straight truncateOps) s 3 w := straight_exec P X Y _ _ _
  have sw : Stable s w 47 := by
    intro i hi
    simp only [w,truncateOps,calculate,Prim.eval,Data.write,
      if_neg (show i≠39 by omega),if_neg (show i≠37 by omega)]
  have hc := vx.nat (show k<k+1+p by omega)
  have values : w.reg 39=a+(k+1) ∧ w.reg 37=s.mem (a+k) := by
    simp (config := {decide := true}) only [w,truncateOps,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,ra,rk,base.2.1,
      Nat.mod_eq_of_lt (show a+k<radix P n by omega),
      Nat.mod_eq_of_lt (show s.mem (a+k)<radix P n by omega),
      Nat.mod_eq_of_lt (show a+(k+1)<radix P n by omega),Nat.add_assoc,and_self]
  obtain ⟨u,eu,su,fu,vu,_,up,uk,ue⟩ := addition_correct P X Y (dropTape tape 3) w hp big ha hb
    (show e+p<radix P n by omega) (FM.base_keep base sw) rp values.2 values.1 rb re
    (by omega) sep₂ (res_lt p (x/2^(k+1))) (res_lt p y) hc vx.shift vy
  have eq := res_sum p (x/2^(k+1)) y (s.mem (a+k))
  rw [vx.bit (by omega),add_comm (x/2^(k+1)) y,add_assoc,←roundShift_eq] at eq
  have code : Code u p e (y+roundShift k x) := by
    unfold Code
    rw [eq]
    exact vu
  have baseu := FM.base_keep (FM.base_keep base sw) su
  let τ := dropTape tape (3+(3+((10+3)*p+2)))
  let v := u.write (radix P n) 36 (u.reg 36 + u.reg 1)
  have ev : Exec P X Y τ (.bin 36 .add 36 1) u 1 v := .prim _
  have sv : Stable u v 47 := by
    intro i hi
    simp only [v,Data.write,if_neg (show i≠36 by omega)]
  have vk : v.reg 36=k+1 := by
    have h : u.reg 36=k := uk.trans rk
    simp [v,Data.write,h,baseu.2.1,Nat.mod_eq_of_lt (show k+1<radix P n by omega)]
  obtain ⟨z,ez,sz,fz,vz⟩ := sign_correct P X Y (dropTape τ 1) v
    (FM.base_keep baseu sv) hp (show e+p+(k+1)<radix P n by omega) up vk ue fit code
  refine ⟨z,.seq (.seq ew eu) (.seq ev ez),fun i hi =>
    (sz i (by omega)).trans ((sv i hi).trans ((su i hi).trans (sw i hi))),?_,?_⟩
  · intro i hi
    exact (fz i (by omega)).trans (fu i (by omega))
  · rw [Nat.add_comm (k+1) p]
    exact vz

end XYSort.RAM.FP
end

-- Solutions.SignedUpdate
section
namespace XYSort.RAM.FP
open MS
namespace Update
def value (u : Update) (k : ℕ) (x y : ℤ) : ℤ :=
  match u with
  | .add => x+y
  | .sub => x-y
  | .shift => y+roundShift k x

def valid (u : Update) (q p k : ℕ) : Prop :=
  0<p ∧ (match u with
    | .shift => q=k+1+p
    | _ => q=p)

variable {n p q a b e k : ℕ} {x y : ℤ}
theorem valid.le {u : Update} (h : u.valid q p k) : p≤q := by
  cases u <;> simp [valid] at h <;> omega

theorem correct (u : Update) (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hp : u.valid q p k) (big : 3<radix P n)
    (ha : a+q < radix P n) (hb : b+q < radix P n) (he : e+q < radix P n)
    (base : Base n s) (rp : s.reg 35=p) (rk : s.reg 36=k)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : Apart a q e q) (sep₂ : Apart b q e q)
    (vx : Code s q a x) (vy : Code s q b y) (fit : u=.shift → Fits p (u.value k x y)) :
    ∃ t ≤ 15*q+16, ∃ z, Exec P X Y tape u.op s t z ∧ Stable s z 47 ∧
      Frame s z e q ∧ Code z q e (u.value k x y) := by
  unfold Apart at sep₁ sep₂
  cases u with
  | add =>
    obtain ⟨hp,h⟩ := hp
    change q=p at h
    subst q
    obtain ⟨t,ht,z,ez,sz,fz,vz⟩ := arith_correct P X Y tape s false hp big ha hb he
      base rp ra rb re (by omega) (by omega) vx vy
    exact ⟨t,by omega,z,ez,sz,fz,vz⟩
  | sub =>
    obtain ⟨hp,h⟩ := hp
    change q=p at h
    subst q
    obtain ⟨t,ht,z,ez,sz,fz,vz⟩ := arith_correct P X Y tape s true hp big ha hb he
      base rp ra rb re (by omega) (by omega) vx vy
    exact ⟨t,by omega,z,ez,sz,fz,vz⟩
  | shift =>
    obtain ⟨hp,h⟩ := hp
    change q=k+1+p at h
    subst q
    obtain ⟨z,ez,sz,fz,vz⟩ := fused_correct P X Y tape s hp big (by omega) (by omega)
      (by omega) base rp rk ra rb re (by omega) (by omega) vx (vy.low (by omega)) (fit rfl)
    exact ⟨_,by unfold fusedSteps; omega,z,ez,sz,fz,vz⟩

end Update
end XYSort.RAM.FP
end

-- Solutions.SignedPack
section
namespace XYSort.RAM.FP
open MS DV
variable {n a p m i : ℕ} {s z : Data}
theorem pack_det : ClockDeterministic pack := by rfl

end XYSort.RAM.FP
end

-- Solutions.SignedMatrix
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM.Multi Finset
variable {S : Scheme} {d p m a b o u K n : ℕ} {s z : Data} {A B : MatZ S d}
theorem product_det {cmd : Cmd} (det : ClockDeterministic cmd) : ClockDeterministic (product cmd) :=
  Bool.and_eq_true_iff.mpr ⟨det,pack_det⟩

end XYSort.RAM.FP
end

-- Solutions.SignedRect
section
namespace XYSort.RAM.FP
open XYSort.Fast MS
def RectFits (x y p a r c N : ℕ) :=
  ∀ (i : Fin x) (j : Fin y), a+i.val*r+j.val*c+p<N

def RectFrame (s z : Data) (x y p a r c : ℕ) :=
  ∀ k, (∀ (i : Fin x) (j : Fin y), k<a+i.val*r+j.val*c ∨ a+i.val*r+j.val*c+p≤k) →
    z.mem k=s.mem k

end XYSort.RAM.FP
end

-- Solutions.SignedGrid
section
namespace XYSort.RAM.FP
open MS
namespace Grid
variable {x y n : ℕ} {s z : Data}
abbrev Room (g : Grid) (x y p N : ℕ) := RectFits x y p g.a g.r g.c N

abbrev Frame (g : Grid) (s z : Data) (x y p : ℕ) := RectFrame s z x y p g.a g.r g.c

def Separate (g h : Grid) (x y p : ℕ) :=
  ∀ (i : Fin x) (j : Fin y) (i' : Fin x) (j' : Fin y),
    Apart (g.atCell i j) p (h.atCell i' j') p

theorem Args.keep {g : Grid} {b : ℕ} (h : g.Args s b) (st : Stable s z 49) (hb : 49<b) :
    g.Args z b :=
  ⟨(st _ (by omega)).trans h.1,(st _ (by omega)).trans h.2.1,(st _ (by omega)).trans h.2.2⟩

theorem fetch_correct {g : Grid} {d r : ℕ} {i : Fin x} {j : Fin y}
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (hd : 35≤d) (hr : d<r) (args : g.Args s r)
    (ri : s.reg 32=i.val) (rj : s.reg 33=j.val) (fit : g.atCell i j<radix P n) :
    ∃ z, Exec P X Y tape (straight (fetch d r)) s 4 z ∧
      (∀ k, k ≠ d → k ≠ 34 → z.reg k=s.reg k) ∧ z.mem=s.mem ∧ z.reg d=g.atCell i j := by
  let z := calculate P X Y tape s (fetch d r)
  have ez : Exec P X Y tape (straight (fetch d r)) s 4 z := straight_exec P X Y _ _ _
  refine ⟨z,ez,?_,rfl,?_⟩
  · intro k hk h
    simp only [z,fetch,calculate,Prim.eval,Data.write,if_neg hk,if_neg h]
  · unfold atCell at fit ⊢
    simp (config := {decide := true}) only [z,fetch,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_neg (show 33 ≠ d by omega),if_neg (show r+2 ≠ d by omega),
      if_neg (show r ≠ d by omega),if_neg (show d ≠ 34 by omega),ri,rj,
      args.1,args.2.1,args.2.2,Nat.mod_eq_of_lt (show i.val*g.r<radix P n by omega),
      Nat.mod_eq_of_lt (show g.a+i.val*g.r<radix P n by omega),
      Nat.mod_eq_of_lt (show j.val*g.c<radix P n by omega),Nat.mod_eq_of_lt fit]

end Grid
namespace Update
structure Args (s : Data) (x y p k : ℕ) (a b e : Grid) : Prop where
  rp : s.reg 50=p
  rk : s.reg 51=k
  rx : s.reg 54=x
  ry : s.reg 55=y
  ra : a.Args s 56
  rb : b.Args s 59
  re : e.Args s 62

structure Room (u : Update) (x y q p k : ℕ) (a b e : Grid) (N : ℕ) : Prop where
  hx : 0<x
  hy : 0<y
  valid : u.valid q p k
  count : x*y<N
  hk : k<N
  big : 3<N
  ha : a.Room x y q N
  hb : b.Room x y q N
  he : e.Room x y q N
  free : e.Free x y q
  sepA : a.Separate e x y q
  sepB : b.Separate e x y q

variable {x y q p k : ℕ} {a b e : Grid} {s z : Data}
theorem Args.keep (args : Args s x y p k a b e) (st : Stable s z 49) :
    Args z x y p k a b e :=
  ⟨(st _ (by decide)).trans args.rp,(st _ (by decide)).trans args.rk,
    (st _ (by decide)).trans args.rx,(st _ (by decide)).trans args.ry,
    args.ra.keep st (by decide),args.rb.keep st (by decide),args.re.keep st (by decide)⟩

end Update
end XYSort.RAM.FP
end

-- Solutions.PivotGramDot
section
namespace XYSort.RAM.PJ.GP
open Matrix Finset MS Pivot.Project
variable {n q p a b : ℕ} [NeZero p]
private def acc (f : Fin q → ZMod p) (l : ℕ) :=
  ∑ j ∈ univ.filter (fun j : Fin q => j.val<l), f j

omit [NeZero p] in
private theorem acc_next (f : Fin q → ZMod p) (j : Fin q) :
    acc f (j.val+1)=acc f j.val+f j := by
  have eq : univ.filter (fun i : Fin q => i.val < j.val+1) =
      insert j (univ.filter (fun i : Fin q => i.val < j.val)) := by
    ext i
    simp only [mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]
    omega
  unfold acc
  rw [eq,sum_insert (by simp),add_comm]

private theorem plus_prod {N : ℕ} (space : p*p+2*p+2<N) (x y z : ZMod p) :
    ((x.val+(y.val*z.val)%N)%N%p)%N=(x+y*z).val := by
  have := ZMod.val_lt x
  have lim := Nat.mul_le_mul (ZMod.val_lt y).le (ZMod.val_lt z).le
  rw [Nat.mod_eq_of_lt (by omega : y.val*z.val<N),Nat.mod_eq_of_lt (by omega : x.val+y.val*z.val<N)]
  rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt (x.val+y.val*z.val) (NeZero.pos p);omega :
    (x.val+y.val*z.val)%p<N)]
  rw [ZMod.val_add,ZMod.val_mul,Nat.add_mod_mod]

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem dot_run (v w : Vec q (ZMod p)) (pos : 0<q)
    (space : p*p+2*p+2<radix U n) (fa : a+q<radix U n) (fb : b+q<radix U n)
    (left : Vector s a v) (right : Vector s b w) (base : Base n s)
    (rq : s.reg 22=q) (rp : s.reg 23=p) (ra : s.reg 11=a) (rb : s.reg 12=b) :
    ∃ z, Exec U X Y tape dot s (dotTime q) z ∧ z.mem=s.mem ∧ Stable s z 21 ∧
      z.reg 2=s.reg 2 ∧ z.reg 3=s.reg 3 ∧ z.reg 4=(v ⬝ᵥ w).val := by
  let u := calculate U X Y tape s dotInit
  have eu : Exec U X Y tape (straight dotInit) s 3 u := straight_exec U X Y _ _ _
  have su (j : ℕ) (hj : j≠4 ∧ j≠6 ∧ j≠7) : u.reg j=s.reg j := by
    simp only [u,dotInit,calculate,Prim.eval,Data.write,if_neg hj.1,if_neg hj.2.1,if_neg hj.2.2]
  have u6 : u.reg 6=0 := by simp [u,dotInit,calculate,Prim.eval,Data.write]
  have u7 : u.reg 7=0+q-1 := by
    simp (config := {decide:=true}) only [u,dotInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rq,base.2.1,dec (by omega : 0<q) (by omega : q<radix U n),zero_add]
  let I (l : ℕ) (u : Data) := u.mem=s.mem ∧ (∀ j, j<2 ∨ j=9 ∨ 10<j → u.reg j=s.reg j) ∧ u.reg 2=s.reg 2 ∧
    u.reg 3=s.reg 3 ∧ u.reg 4=(acc (fun i => v i*w i) l).val
  have init : I 0 u := by
    refine ⟨rfl,fun j hj => su j (by omega),su _ (by decide),su _ (by decide),?_⟩
    simp [u,dotInit,calculate,Prim.eval,Data.write,acc]
  have step (l : ℕ) (hl : l<q) (u : Data) (τ : ℕ → Fin (radix U n))
      (cur : u.reg 6=0+l) (stop : u.reg 7=0+q-1) (one : u.reg 1=1) (inv : I l u) :
      ∃ z, Exec U X Y τ (straight dotOps) u 7 z ∧
        z.reg 6=0+l ∧ z.reg 7=0+q-1 ∧ z.reg 1=1 ∧
        I (l+1) (z.write (radix U n) 6 (0+l+1)) := by
    obtain ⟨mw,sw,w2,w3,w4⟩ := inv
    let z := calculate U X Y τ u dotOps
    have ez : Exec U X Y τ (straight dotOps) u 7 z := straight_exec U X Y _ _ _
    have sz (j : ℕ) (hj : j≠4 ∧ j≠8 ∧ j≠10) : z.reg j=u.reg j := by
      simp only [z,dotOps,calculate,Prim.eval,Data.write,if_neg hj.1,if_neg hj.2.1,if_neg hj.2.2]

    let j : Fin q := ⟨l,hl⟩
    have r11 : u.reg 11=a := by
      have : u.reg 11=s.reg 11 := by exact sw 11 (by decide)
      exact this.trans ra
    have r12 : u.reg 12=b := by exact (sw _ (by decide)).trans rb
    have res : z.reg 4=(acc (fun i => v i*w i) (j.val+1)).val := by
      have eq : u.reg 6=j.val := cur.trans (Nat.zero_add _)
      have vl := ZMod.val_lt (v j)
      have wl := ZMod.val_lt (w j)
      rw [acc_next]
      simp (config := {decide:=true}) only [z,dotOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
        if_false,eq,r11,r12,mw,w4,left j,right j,(sw _ (by decide)).trans rp,
        Nat.mod_eq_of_lt (show a+j.val<radix U n by omega),Nat.mod_eq_of_lt (show b+j.val<radix U n by omega),
        Nat.mod_eq_of_lt (show (v j).val<radix U n by omega),
        Nat.mod_eq_of_lt (show (w j).val<radix U n by omega),plus_prod space]
      all_goals rfl
    refine ⟨z,ez,(sz _ (by decide)).trans cur,(sz _ (by decide)).trans stop,
      (sz _ (by decide)).trans one,mw,?_,(sz _ (by decide)).trans w2,(sz _ (by decide)).trans w3,res⟩
    intro j hj
    exact (show (z.write (radix U n) 6 (0+l+1)).reg j=z.reg j from if_neg (by omega)).trans
      ((sz j (by omega)).trans (sw j hj))
  obtain ⟨z,ez,_,_,_,mz,sz,z2,z3,z4⟩ := exec_range (base:=0) (m:=q) (cur:=6) (last:=7) (one:=1)
    U X Y (dropTape tape 3) u _ I 7 (by decide) (by decide) (by omega) (by omega)
    u6 u7 base.2.1 init step
  unfold acc at z4
  rw [filter_true_of_mem (fun j _ => j.isLt)] at z4
  exact ⟨z,.seq eu ez,mz,fun j hj => sz j (by omega),z2,z3,z4⟩

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramRaw
section
namespace XYSort.RAM.PJ.GP
open Matrix Finset MS Pivot.Project
variable {n q p a b k N : ℕ} [NeZero p] {s v : Data}
def RawMatrix (s : Data) (a p : ℕ) (A : Matrix (Fin k) (Fin q) ℤ) :=
  ∀ i j, s.mem (a+i.val*q+j.val)=(A i j : ZMod p).val

omit [NeZero p] in
theorem span_row (q : ℕ) (i : Fin k) : i.val*q+q≤k*q := by
  rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ i.isLt

omit [NeZero p] in
theorem RawMatrix.move {A : Matrix (Fin k) (Fin q) ℤ} {m : ℕ}
    (r : RawMatrix s a p A) (f : Frame s v b m) (apart : Apart a (k*q) b m) : RawMatrix v a p A := by
  intro i j
  have := span_row q i
  rw [f _ (by unfold Apart at apart;omega),r i j]

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1200000 in
theorem gram_run (A : Matrix (Fin k) (Fin q) ℤ) (pos : 0<q) (hk : 0<k)
    (space : p*p+2*p+2<radix U n) (fa : a+k*q<radix U n) (fb : b+k*k<radix U n)
    (apart : a+k*q≤b) (raw : RawMatrix s a p A) (base : Base n s)
    (rq : s.reg 22=q) (rp : s.reg 23=p) (ra : s.reg 24=a) (rk : s.reg 25=k)
    (rb : s.reg 26=b) (rl : s.reg 27=k*k) :
    ∃ z, Exec U X Y tape gram s (gramTime k q) z ∧ Stable s z 21 ∧ Frame s z b (k*k) ∧
      RawMatrix z b p (A * Aᵀ) := by
  let out (t : Fin (k*k)) :=
    ((A * Aᵀ) (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 : ZMod p).val
  suffices ∃ z, Exec U X Y tape gram s (gramTime k q) z ∧ Stable s z 21 ∧ Frame s z b (k*k) ∧
      ∀ t, z.mem (b+t.val)=out t by
    obtain ⟨z,ez,sz,fz,oz⟩ := this
    refine ⟨z,ez,sz,fz,fun i j => ?_⟩
    have e := oz (finProdFinEquiv (i,j))
    unfold out at e
    rw [Equiv.symm_apply_apply] at e
    rw [Nat.add_assoc,Nat.mul_comm,Nat.add_comm (k*i.val)]
    exact e
  apply tabulate_run U X Y tape s _ _ out (by decide) (by decide) base (Nat.mul_pos hk hk) fb rl rb
  intro t w τ cur sw fw
  let i := (finProdFinEquiv.symm t).1
  let j := (finProdFinEquiv.symm t).2
  have div : t.val/k=i.val := rfl
  have rem : t.val%k=j.val := rfl
  have li := span_row q i
  have lj := span_row q j
  have fk : k<radix U n := (Nat.le_mul_of_pos_right k hk).trans_lt ((Nat.le_add_left _ _).trans_lt fb)
  let v := calculate U X Y τ w addressOps
  have ev : Exec U X Y τ (straight addressOps) w 6 v := straight_exec U X Y _ _ _
  have sv (l : ℕ) (hl : l≠11 ∧ l≠12) : v.reg l=w.reg l := by
    simp only [v,addressOps,calculate,Prim.eval,Data.write,if_neg hl.1,if_neg hl.2]
  have addrs : v.reg 11=a+i.val*q ∧ v.reg 12=a+j.val*q := by
    simp (config:={decide:=true}) only [v,addressOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,cur,(sw _ (by decide)).trans rq,(sw _ (by decide)).trans rk,
      (sw _ (by decide)).trans ra,div,rem,Nat.mod_eq_of_lt (i.isLt.trans fk),
      Nat.mod_eq_of_lt (j.isLt.trans fk),Nat.mod_eq_of_lt (show i.val*q<radix U n by omega),
      Nat.mod_eq_of_lt (show j.val*q<radix U n by omega),Nat.mod_eq_of_lt (show a+i.val*q<radix U n by omega),
      Nat.mod_eq_of_lt (show a+j.val*q<radix U n by omega),and_self]
  have r := raw.move fw (.inl apart)
  have st : Stable s v 21 := fun l hl => (sv _ (by omega)).trans (sw _ hl)
  let row (l : Fin k) := fun u => (A l u : ZMod p)
  obtain ⟨z,ez,mz,sz,z2,z3,z4⟩ := dot_run U X Y (dropTape τ 6) v (row i) (row j) pos space
    (a:=a+i.val*q) (b:=a+j.val*q) (by omega) (by omega) (r i) (r j) (base_keep base st)
    ((st _ (by decide)).trans rq) ((st _ (by decide)).trans rp) addrs.1 addrs.2
  refine ⟨z,.seq ev ez,mz,fun l hl => (sz _ hl).trans (sv _ (by omega)),
    z2.trans ((sv _ (by decide)).trans cur),z3.trans (sv _ (by decide)),z4.trans ?_⟩
  change (row i ⬝ᵥ row j).val=((A * Aᵀ) i j : ZMod p).val
  simp [row,dotProduct,Matrix.mul_apply]

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramBit
section
namespace XYSort.RAM.PJ.GP
open FP
variable {p Q b l : ℕ} {x : ℤ}
def bitDigit (Q l : ℕ) (x : ℤ) := res Q x / 2^l % 2

theorem bit_eq (x : ℤ) (h : l<Q) : bitDigit Q l x=res 1 (x/2^l) := by
  rw [bitDigit,← Nat.mod_mul_right_div_self,← pow_succ,res_prefix x h]
  exact res_shift x l 1

theorem leading (x : ℤ) (h : l<Q) (low : l<b) : bitDigit Q l (2^b*x)=0 := by
  have eq : res (l+1) (2^b*x)=0 := by
    have dv : (2:ℤ)^(l+1) ∣ 2^b*x := dvd_mul_of_dvd_left (pow_dvd_pow _ low) _
    rw [res,Int.emod_eq_zero_of_dvd dv]
    rfl
  rw [bitDigit,← Nat.mod_mul_right_div_self,← pow_succ,res_prefix _ h,eq,Nat.zero_div]

theorem upper (x : ℤ) (h : l<Q) (hi : b≤l) :
    bitDigit Q l (2^b*x) = res 1 (x/2^(l-b)) := by
  have eq : (2:ℤ)^l=2^b*2^(l-b) := by rw [←pow_add,Nat.add_sub_of_le hi]
  rw [bit_eq _ h,eq,Int.mul_ediv_mul_of_pos _ _ (by positivity)]

theorem digit_pos (m j : ℕ) : res 1 (↑m / 2^j)= (m >>> j)%2 := by
  rw [show (2:ℤ)^j=↑((2:ℕ)^j) by simp,←Int.natCast_ediv,res_cast,pow_one,Nat.shiftRight_eq_div_pow]

theorem digit_neg (m j : ℕ) : res 1 (Int.negSucc m / 2^j)= ((m >>> j)+1)%2 := by
  rw [Int.negSucc_ediv m (by positivity),show (2:ℤ)^j=↑((2:ℕ)^j) by simp,
    
    Nat.shiftRight_eq_div_pow,res,pow_one]
  change (-((m:ℤ)/↑((2:ℕ)^j)+1)%2).toNat=_
  rw [←Int.natCast_ediv]
  omega

variable [NeZero p]
def signWord (u p : ℕ) := (u+u)/p

def magWord (u p : ℕ) := if 1≤signWord u p then p-1-u else u

theorem split_signed (h : 2*x.natAbs < p) :
    let u := (x : ZMod p).val
    (signWord u p=0 ∧ x=(magWord u p : ℤ)) ∨
      (signWord u p=1 ∧ x=Int.negSucc (magWord u p)) := by
  intro u
  have e : (u:ℤ)=x%p := ZMod.val_intCast _
  by_cases pos : 0≤x
  · rw [Int.emod_eq_of_lt pos (by omega)] at e
    have d : signWord u p=0 := Nat.div_eq_of_lt (by omega)
    exact .inl ⟨d,by rw [magWord,d,if_neg (by decide)];omega⟩
  · rw [←Int.add_emod_right x p,Int.emod_eq_of_lt (by omega) (by omega)] at e
    have d : signWord u p=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    exact .inr ⟨d,by rw [magWord,d,if_pos le_rfl];omega⟩

theorem decode_digit (h : 2*x.natAbs<p) (hl : l<Q) (hi : b≤l) :
    let u := (x : ZMod p).val
    ((magWord u p >>> (l-b))+signWord u p)%2=bitDigit Q l (2^b*x) := by
  intro u
  rw [upper x hl hi]
  rcases split_signed h with ⟨d,e⟩|⟨d,e⟩
  · change signWord u p=0 at d
    rw [d,add_zero,←digit_pos,e.symm]
  · change signWord u p=1 at d
    rw [d,←digit_neg,e.symm]

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramSign
section
namespace XYSort.RAM.PJ.GP
open FP MS
variable {n p Q a c l r b : ℕ} {x : ℤ} {s z : Data}
def Steady (s z : Data) := ∀ j, j<4 ∨ j=9 ∨ 10<j → z.reg j=s.reg j

theorem Steady.trans {v : Data} (h : Steady s v) (g : Steady v z) : Steady s z :=
  fun j hj => (g j hj).trans (h j hj)

theorem Steady.st (h : Steady s z) : Stable s z 21 := fun j hj => h _ (by omega)

theorem sub_exact {m u N : ℕ} (h : u≤m) (lt : m<N) : (m+N-u)%N=m-u := by
  rw [show m+N-u=m-u+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable [NeZero p] (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 950000 in
theorem read_run (space : 2*p+2<radix U n) (fit : a+c<radix U n) (lt : l<radix U n)
    (base : Base n s) (rp : s.reg 23=p) (rQ : s.reg 140=Q) (ra : s.reg 29=a)
    (div : s.reg 2/Q=c) (rem : s.reg 2%Q=l) (read : s.mem (a+c)=(x : ZMod p).val) :
    let t := (x : ZMod p).val
    ∃ z, Exec U X Y tape readCmd s 9 z ∧ z.mem=s.mem ∧ Steady s z ∧
      z.reg 6=l ∧ z.reg 8=magWord t p ∧ z.reg 10=signWord t p := by
  intro t
  have le : t<p := ZMod.val_lt _
  let v := calculate U X Y tape s readOps
  have ev : Exec U X Y tape (straight readOps) s 6 v := straight_exec U X Y _ _ _
  have sv : Steady s v := by
    intro j hj
    simp only [v,readOps,calculate,Prim.eval,Data.write,if_neg (show j≠6 by omega),
      if_neg (show j≠7 by omega),if_neg (show j≠10 by omega)]
  have sign : (t+t)/p<radix U n := (Nat.div_le_self _ _).trans_lt (by omega)
  have registers : v.reg 6=l ∧ v.reg 7=t ∧ v.reg 10=signWord t p := by
    change s.mem (a+c)=t at read
    simp (config:={decide:=true}) only [v,readOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,rQ,ra,div,rem,rp,read,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (show c<radix U n by omega),
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt (show t<radix U n by omega),
      Nat.mod_eq_of_lt (show t+t<radix U n by omega),Nat.mod_eq_of_lt sign,signWord,and_self]
  obtain ⟨r6,r7,r10⟩ := registers
  have one := (sv 1 (by decide)).trans base.2.1
  by_cases neg : 1≤signWord t p
  · let z := calculate U X Y (dropTape (dropTape tape 6) 1) v invertOps
    have ez : Exec U X Y (dropTape (dropTape tape 6) 1) (straight invertOps) v 2 z :=
      straight_exec U X Y _ _ _
    have sz : Steady v z := by
      intro j hj
      simp only [z,invertOps,calculate,Prim.eval,Data.write,if_neg (show j≠8 by omega)]
    refine ⟨z,.seq ev (.ifTrue (by omega) ez),rfl,sv.trans sz,r6,?_,r10⟩
    simp (config:={decide:=true}) only [z,invertOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,(sv _ (by decide)).trans rp,r7,one,magWord,if_pos neg,
      sub_exact (N:=radix U n) (show 1≤p by omega) (by omega),sub_exact (N:=radix U n) (show t≤p-1 by omega) (by omega)]
  · refine ⟨_,.seq ev (.ifFalse (by omega) (.prim (.bin 8 .add 7 9))),rfl,?_,r6,?_,r10⟩
    · intro j hj
      exact (show (v.write (radix U n) 8 (v.reg 7+v.reg 9)).reg j=v.reg j from if_neg (by omega)).trans
        (sv _ hj)
    · change (v.reg 7+v.reg 9)%radix U n=_
      rw [r7,sv _ (by decide),base.2.2,add_zero,Nat.mod_eq_of_lt (by omega),magWord,if_neg neg]

set_option maxHeartbeats 900000 in
theorem shift_run (space : 2*p+2<radix U n) (lt : l<radix U n)
    (hl : l<Q) (h : 2*x.natAbs<p) (r6 : s.reg 6=l) (r30 : s.reg 30=b)
    (r8 : s.reg 8=magWord (x : ZMod p).val p) (r10 : s.reg 10=signWord (x : ZMod p).val p) :
    ∃ z, Exec U X Y tape shiftCmd s 6 z ∧ z.mem=s.mem ∧ Steady s z ∧
      z.reg 4=bitDigit Q l (2^b*x) := by
  by_cases hi : b≤l
  · refine ⟨_,.ifTrue (by omega) (straight_exec U X Y upperOps _ _),rfl,?_,?_⟩
    · intro j hj
      simp only [upperOps,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega),
        if_neg (show j≠5 by omega),if_neg (show j≠6 by omega)]
    let t := (x : ZMod p).val
    have le : t<p := ZMod.val_lt _
    have sign : signWord t p≤1 := by rcases split_signed h with ⟨d,_⟩|⟨d,_⟩ <;> exact d.le.trans (by decide)
    have mag : magWord t p≤p := by unfold magWord;split <;> omega
    have shift := (Nat.shiftRight_le (magWord t p) (l-b)).trans mag
    have sm : (magWord t p >>> (l-b))+signWord t p<radix U n := by omega
    have fit : ((magWord t p >>> (l-b))+signWord t p)%2<radix U n := (Nat.mod_le _ _).trans_lt sm
    change s.reg 8=magWord t p at r8
    change s.reg 10=signWord t p at r10
    simp (config:={decide:=true}) only [upperOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      r6,r30,r8,r10,sub_exact hi lt,Nat.mod_eq_of_lt (shift.trans_lt (show p<radix U n by omega)),
      Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt (show 2<radix U n by omega),Nat.mod_eq_of_lt fit]
    exact decode_digit h hl hi
  · refine ⟨_,.ifFalse (by omega) (straight_exec U X Y zeros _ _),rfl,?_,?_⟩
    · intro j hj
      simp only [zeros,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega)]
    · exact (Nat.zero_mod _).trans (leading x hl (by omega)).symm

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramEncode
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix
variable {n p Q a d b L k q : ℕ} [NeZero p]
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem encode_flat (f : Fin L → ℤ) (small : ∀ t, 2*(f t).natAbs<p)
    (pos : 0<L) (width : 0<Q) (space : 2*p+2<radix U n)
    (fa : a+L≤d) (fd : d+L*Q<radix U n)
    (raw : ∀ i, s.mem (a+i.val)=(f i : ZMod p).val)
    (base : Base n s) (rp : s.reg 23=p) (rQ : s.reg 140=Q)
    (rl : s.reg 27=L*Q) (rd : s.reg 28=d) (ra : s.reg 29=a) (rb : s.reg 30=b) :
    ∃ z, Exec U X Y tape encode s (encodeTime L Q) z ∧ Stable s z 21 ∧ Frame s z d (L*Q) ∧
      ∀ i : Fin L, Code z Q (d+i.val*Q) (2^b*f i) := by
  let out (t : Fin (L*Q)) :=
    bitDigit Q (finProdFinEquiv.symm t).2.val (2^b*f (finProdFinEquiv.symm t).1)
  suffices ∃ z, Exec U X Y tape encode s (encodeTime L Q) z ∧ Stable s z 21 ∧ Frame s z d (L*Q) ∧
      ∀ t : Fin (L*Q), z.mem (d+t.val)=out t by
    obtain ⟨z,ez,sz,fz,oz⟩ := this
    refine ⟨z,ez,sz,fz,fun i j hj => ?_⟩
    have e := oz (finProdFinEquiv (i,⟨j,hj⟩))
    unfold out at e
    rw [Equiv.symm_apply_apply] at e
    rw [Nat.add_assoc,Nat.mul_comm,Nat.add_comm (Q*i.val)]
    exact e
  apply tabulate_run U X Y tape s _ _ out (by decide) (by decide) base (Nat.mul_pos pos width) fd rl rd
  intro t w τ cur sw fw
  let i := (finProdFinEquiv.symm t).1
  let j := (finProdFinEquiv.symm t).2
  have div : w.reg 2/Q=i.val := by rw [cur];rfl
  have rem : w.reg 2%Q=j.val := by rw [cur];rfl
  have fk : Q<radix U n := (Nat.le_mul_of_pos_left Q pos).trans_lt ((Nat.le_add_left _ _).trans_lt fd)
  have read : w.mem (a+i.val)=(f i : ZMod p).val := (fw _ (by omega)).trans (raw _)
  obtain ⟨v,ev,mv,sv,r6,r8,r10⟩ := read_run U X Y τ w space (by omega : a+i.val<radix U n) (j.isLt.trans fk)
    (base_keep base sw) ((sw _ (by decide)).trans rp) ((sw _ (by decide)).trans rQ)
    ((sw _ (by decide)).trans ra) div rem read
  obtain ⟨z,ez,mz,sz,r4⟩ := shift_run U X Y (dropTape τ 9) v space (j.isLt.trans fk) j.isLt
    (small i) r6 ((sv _ (by decide)).trans ((sw _ (by decide)).trans rb)) r8 r10
  have st := sv.trans sz
  exact ⟨z,.seq ev ez,mz.trans mv,st.st,(st _ (by decide)).trans cur,st _ (by decide),r4⟩

theorem encode_run (A : Matrix (Fin k) (Fin q) ℤ) (small : ∀ i j, 2*(A i j).natAbs<p)
    (pos : 0<k*q) (width : 0<Q) (space : 2*p+2<radix U n)
    (fa : a+k*q≤d) (fd : d+k*q*Q<radix U n) (raw : RawMatrix s a p A)
    (base : Base n s) (rp : s.reg 23=p) (rQ : s.reg 140=Q)
    (rl : s.reg 27=k*q*Q) (rd : s.reg 28=d) (ra : s.reg 29=a) (rb : s.reg 30=b) :
    ∃ z, Exec U X Y tape encode s (encodeTime (k*q) Q) z ∧ Stable s z 21 ∧ Frame s z d (k*q*Q) ∧
      Rect z Q d (q*Q) Q (A.map (fun x => x*2^b)) := by
  let f (t : Fin (k*q)) := A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  have flat (i : Fin (k*q)) : s.mem (a+i.val)=(f i : ZMod p).val := by
    have e := raw (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    have eq := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
    change (finProdFinEquiv.symm i).2.val+q*(finProdFinEquiv.symm i).1.val=i.val at eq
    rw [Nat.add_assoc,Nat.mul_comm,Nat.add_comm (q*_ ),eq] at e
    exact e
  obtain ⟨z,ez,sz,fz,oz⟩ := encode_flat U X Y tape s f (fun _ => small _ _) pos width space
    fa fd flat base rp rQ rl rd ra rb
  refine ⟨z,ez,sz,fz,fun i j => ?_⟩
  have e := oz (finProdFinEquiv (i,j))
  unfold f at e
  rw [Equiv.symm_apply_apply,mul_comm ((2:ℤ)^b)] at e
  rw [show d+i.val*(q*Q)+j.val*Q=d+(j.val+q*i.val)*Q by ring]
  exact e

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramLaunch
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix
variable {n p Q a d b L k q N : ℕ}
structure Capacity (n k q N : ℕ) : Prop where
  hn : 200≤n
  pos : 0<k
  hj : k≤q
  hq : q≤2*n
  width : k*q<n^5
  count : k*k<n^5
  p2 : n^2<n^5
  p4 : n^4<n^5
  small : 26*n^5<N
  big : n^10*n^10+2*n^10+2<N

theorem capacity (hn : 200≤n) (pos : 0<k) (hj : k≤q) (hq : q≤2*n)
    (big : n^10*n^10+2*n^10+2<N) : Capacity n k q N := by
  have hn' : 1<n := by omega
  have width : k*q<n^5 := by
    have t := Nat.mul_le_mul (hj.trans hq) hq
    rw [show 2*n*(2*n)=4*n^2 by ring] at t
    have e := Nat.mul_le_mul_right (n^2) hn
    rw [show n*n^2=n^3 by ring] at e
    have u := Nat.pow_lt_pow_right hn' (by decide : 3<5)
    omega
  have small : 26*n^5<N := by
    have t := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 6≤10)
    rw [show n^6=n*n^5 by ring] at t
    have e := Nat.mul_le_mul_right (n^5) hn
    omega
  exact ⟨hn,pos,hj,hq,width,(Nat.mul_le_mul_left k hj).trans_lt width,
    Nat.pow_lt_pow_right hn' (by decide),Nat.pow_lt_pow_right hn' (by decide),small,big⟩

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1200000 in
theorem launch_run (A : Matrix (Fin k) (Fin q) ℤ) (h : Capacity n k q (radix U n))
    (raw : RawMatrix s (24*n^5) (n^10) A) (base : Base n s) (rq : s.reg 81=q) (rk : s.reg 141=k) :
    ∃ z, Exec U X Y tape launch s (launchTime k q) z ∧ Stable s z 27 ∧
      Frame s z (25*n^5) (k*k) ∧ z.reg 23=n^10 ∧ z.reg 24=24*n^5 ∧ z.reg 26=25*n^5 ∧
      RawMatrix z (25*n^5) (n^10) (A * Aᵀ) := by
  cases h
  have np : NeZero (n^10) := ⟨by positivity⟩
  have sq : n≤n^2 := Nat.le_self_pow (by decide) _
  let v := calculate U X Y tape s startOps
  have ev : Exec U X Y tape (straight startOps) s 11 v := straight_exec U X Y _ _ _
  have sv : Stable s v 27 := by
    intro j hj
    simp only [v,startOps,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
      show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,
      show j≠26 by omega,show j≠27 by omega]
  have regs : v.reg 22=q ∧ v.reg 23=n^10 ∧ v.reg 24=24*n^5 ∧
      v.reg 25=k ∧ v.reg 26=25*n^5 ∧ v.reg 27=k*k := by
    simp (config:={decide:=true}) only [v,startOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,base.1,base.2.2,rq,rk,add_zero,and_self,
      show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,show n^5*n^5=n^10 by ring,
      Nat.mod_eq_of_lt (show n^2<radix U n by omega),Nat.mod_eq_of_lt (show n^4<radix U n by omega),
      Nat.mod_eq_of_lt (show n^5<radix U n by omega),Nat.mod_eq_of_lt (show n^10<radix U n by omega),
      Nat.mod_eq_of_lt (show 24<radix U n by omega),Nat.mod_eq_of_lt (show 25<radix U n by omega),
      Nat.mod_eq_of_lt (show 24*n^5<radix U n by omega),Nat.mod_eq_of_lt (show 25*n^5<radix U n by omega),
      Nat.mod_eq_of_lt (show k<radix U n by omega),Nat.mod_eq_of_lt (show q<radix U n by omega),
      Nat.mod_eq_of_lt (show k*k<radix U n by omega)]
  obtain ⟨r22,r23,r24,r25,r26,r27⟩ := regs
  obtain ⟨z,ez,sz,fz,out⟩ := gram_run U X Y (dropTape tape 11) v A (by omega) (by omega)
    (by assumption : n^10*n^10+2*n^10+2<radix U n)
    (by omega : 24*n^5+k*q<radix U n) (by omega : 25*n^5+k*k<radix U n) (by omega)
    raw (base_keep base sv) r22 r23 r24 r25 r26 r27
  exact ⟨z,.seq ev ez,stable_trans sv sz le_rfl (by decide),fz,(sz _ (by decide)).trans r23,
    (sz _ (by decide)).trans r24,(sz _ (by decide)).trans r26,out⟩

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramMarshal
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix
variable {n p Q a d b k q N src len dst shift : ℕ} [NeZero p] {s z : Data}
def Preset (s z : Data) :=
  ∀ j, (j<2 ∨ j=9 ∨ 21<j) → (j<27 ∨ 30<j) → z.reg j=s.reg j

omit [NeZero p] in
theorem Preset.st (h : Preset s z) : Stable s z 30 := fun j hj => h j (by omega) (by omega)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1000000 in
theorem marshal_run (A : Matrix (Fin k) (Fin q) ℤ) (small : ∀ i j, 2*(A i j).natAbs<p)
    (pos : 0<k*q) (width : 0<Q) (space : 2*p+2<radix U n)
    (fa : a+k*q≤d) (fd : d+k*q*Q<radix U n) (prec : b<Q) (raw : RawMatrix s a p A)
    (base : Base n s) (rp : s.reg 23=p) (rQ : s.reg 140=Q) (rk : s.reg 141=k)
    (rs : s.reg src=a) (rl : s.reg len=q) (rd : s.reg dst=d) (rb : s.reg shift=b)
    (hs : src<27) (hd : 30<dst) (hb : shift<27 ∨ 30<shift) :
    ∃ z, Exec U X Y tape (marshal src len dst shift) s (marshalTime k q Q) z ∧
      Preset s z ∧ Frame s z d (k*q*Q) ∧ Rect z Q d (q*Q) Q (A.map (fun x => x*2^b)) := by
  let v := calculate U X Y tape s (marshalOps src len dst shift)
  have ev : Exec U X Y tape (straight (marshalOps src len dst shift)) s 5 v := straight_exec U X Y _ _ _
  have sv (j : ℕ) (hj : j<27 ∨ 30<j) : v.reg j=s.reg j := by
    simp only [v,marshalOps,calculate,Prim.eval,Data.write,if_false,show j≠27 by omega,
      show j≠28 by omega,show j≠29 by omega,show j≠30 by omega]
  have le := Nat.le_mul_of_pos_left Q pos
  have regs : v.reg 27=k*q*Q ∧ v.reg 28=d ∧ v.reg 29=a ∧ v.reg 30=b := by
    simp (config:={decide:=true}) only [v,marshalOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rk,rl,rQ,rd,rs,rb,base.2.2,add_zero,and_self,show dst≠27 by omega,
      show src≠27 by omega,show src≠28 by omega,show shift≠27 by omega,show shift≠28 by omega,
      show shift≠29 by omega,Nat.mod_eq_of_lt (show k*q<radix U n by omega),
      Nat.mod_eq_of_lt (show k*q*Q<radix U n by omega),Nat.mod_eq_of_lt (show d<radix U n by omega),
      Nat.mod_eq_of_lt (show a<radix U n by omega),Nat.mod_eq_of_lt (show b<radix U n by omega)]
  obtain ⟨r27,r28,r29,r30⟩ := regs
  obtain ⟨z,ez,sz,fz,out⟩ := encode_run U X Y (dropTape tape 5) v A small pos width space fa fd raw
    ⟨base.1,base.2.1,base.2.2⟩ ((sv _ (by decide)).trans rp) ((sv _ (by decide)).trans rQ)
    r27 r28 r29 r30
  exact ⟨z,.seq ev ez,fun j hj hj' => (sz _ hj).trans (sv _ hj'),fz,out⟩

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramRAM
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix Cross Signed Gap.OpMap
variable {n q M k w b a d : ℕ}
theorem gram_small (A : Matrix (Fin k) (Fin q) ℤ) (hn : 200≤n) (hq : q≤2*n)
     (small : ∀ i j, (A i j).natAbs≤n^4) (i j : Fin k) : 2*((A*Aᵀ) i j).natAbs<n^10 := by
  have le : ((A*Aᵀ) i j).natAbs ≤ 2*n^9 := by
    rw [Matrix.mul_apply]
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin q, n^4*n^4 := Finset.sum_le_sum fun t _ => by
        rw [transpose_apply,Int.natAbs_mul]
        exact Nat.mul_le_mul (small i t) (small j t)
      _ = q*(n^4*n^4) := by simp
      _ ≤ 2*n*(n^4*n^4) := Nat.mul_le_mul_right _ hq
      _ = _ := by ring
  exact (Nat.mul_le_mul_left 2 le).trans_lt (by
    rw [←Nat.mul_assoc,show n^10=n*n^9 by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))

theorem cell_end (i : Fin k) (j : Fin q) (a w : ℕ) :
    a+i.val*(q*w)+j.val*w+w≤a+k*q*w := by
  have le : i.val*q+j.val+1≤k*q :=
    (show i.val*q+j.val+1≤ i.val*q+q by omega).trans (span_row q i)
  calc
    _ = a+(i.val*q+j.val+1)*w := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 2000000 in
theorem build_run (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (G : Vertex n → Fin q → ℤ) (J : Finset (Fin M))
    (hn : 200≤n) (hq : q≤2*n) (hj : J.card≤q) (pos : 0<J.card) (hm : M≤n^2)
    (hc : matchingCount n≤n) (cap : n^10*n^10+2*n^10+2<radix U n)
    (base : Base n s) (old : Compiled s tag P Q G) (out : PJ.Output s n J) (rq : s.reg 81=q)
    (rk : s.reg 141=J.card) (rQ : s.reg 140=w) (rb : s.reg 142=b) (ra : s.reg 143=a)
    (rd : s.reg 144=d) (width : 0<w) (prec : b<w) (low : 103*n^5≤a) (apart : a+J.card*q*w≤d)
    (fit : d+J.card*J.card*w<radix U n)
    (small : ∀ i∈J, ∀ j, (PJ.Row P Q (output G) i j).natAbs ≤ n^4) :
    let A := pivot (PJ.Row P Q (output G)) J
    ∃ t≤buildTime n J.card q w, ∃ z, Exec U X Y tape build s t z ∧ Stable s z 83 ∧
      z.reg 81=q ∧ Compiled z tag P Q G ∧ (∀ j, j<24*n^5 ∨ 26*n^5≤j → j<100*n^5 ∨ 102*n^5≤j →
        j<a ∨ a+J.card*q*w≤j → j<d ∨ d+J.card*J.card*w≤j → z.mem j=s.mem j) ∧
      Rect z w a (q*w) w A ∧ Rect z w d (J.card*w) w ((A*Aᵀ).map (fun x => x*2^b)) := by
  intro A
  have np : NeZero (n^10) := ⟨by positivity⟩
  have h := capacity hn pos hj hq cap
  have sm (i : Fin J.card) (j : Fin q) : (A i j).natAbs≤n^4 :=
    small _ (J.orderEmbOfFin_mem rfl i) j
  have sm' (i : Fin J.card) (j : Fin q) : 2*(A i j).natAbs<n^10 := by
    have t := (Nat.mul_le_mul_right (n^4) hn)
    rw [show n*n^4=n^5 by ring] at t
    have := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 5≤10)
    have := sm i j
    have : 0<n^4 := by positivity
    omega
  obtain ⟨l,hl,u,eu,su,uq,cu,fu,praw⟩ := rawP_run U X Y tag P Q G J hn hq hj hm hc
    (by omega) tape s base old out rq rk
  obtain ⟨v,ev,sv,fv,pv,av,gv,graw⟩ := launch_run U X Y (dropTape tape l) u A h praw
    (base_keep base su) uq ((su _ (by decide)).trans rk)
  have kv : Stable s v 83 := stable_trans su sv le_rfl (by decide)
  have vq := (sv _ (by decide)).trans uq
  have vw := (kv _ (by decide)).trans rQ
  have vk := (kv _ (by decide)).trans rk
  have vb := base_keep base kv
  have le := h.width
  have le' := h.count
  have rv : RawMatrix v (24*n^5) (n^10) A :=
    RawMatrix.move praw fv (.inl (by omega))
  let τ := dropTape (dropTape tape l) (launchTime J.card q)
  obtain ⟨y,ey,sy,fy,pbits⟩ := marshal_run U X Y τ v A sm' (Nat.mul_pos pos (by omega))
    width (by omega) (by omega : 24*n^5+J.card*q≤a) (by omega) (by omega : 0<w) rv vb pv vw vk av vq
    ((kv _ (by decide)).trans ra) vb.2.2 (by decide) (by decide) (by decide)
  have ky : Stable s y 83 := stable_trans kv sy.st le_rfl (by decide)
  have ry := graw.move fy (.inl (by omega))
  obtain ⟨z,ez,sz,fz,gbits⟩ := marshal_run U X Y (dropTape τ (marshalTime J.card q w)) y (A*Aᵀ)
    (gram_small A hn hq sm) (Nat.mul_pos pos pos) width (by omega) (by omega : 25*n^5+J.card*J.card≤d)
    fit prec ry (base_keep base ky) ((sy _ (by decide) (by decide)).trans pv)
    ((ky _ (by decide)).trans rQ) ((ky _ (by decide)).trans rk)
    ((sy _ (by decide) (by decide)).trans gv) ((ky _ (by decide)).trans rk)
    ((ky _ (by decide)).trans rd) ((ky _ (by decide)).trans rb) (by decide) (by decide) (by decide)
  refine ⟨_,Nat.add_le_add_right hl _,z,.seq eu (.seq ev (.seq ey ez)),
    stable_trans ky sz.st le_rfl (by decide),
    (sz.st _ (by decide)).trans ((sy.st _ (by decide)).trans vq),?_,?_,?_,gbits⟩
  · have hn2 : 200*n≤n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
    have p2 := h.p2
    have keep (i) (hi : i<24*n^5 ∨ 26*n^5≤ i) (bound : i<103*n^5) : z.mem i=u.mem i := by
      rw [fz i (by omega), fy i (by omega),fv i (by omega)]
    apply cu.copy (by omega) hm
    · intro i hi; exact keep _ (by omega) (by omega)
    · intro i hi bi; unfold sizePtr at bi; exact keep _ (by omega) (by omega)
    · intro i hi bi; unfold sizePtr at bi; exact keep _ (by omega) (by omega)
  · intro j h₁ h₂ h₃ h₄
    rw [fz j h₄,fy j h₃,fv j (by omega),fu j h₂ (by omega)]
  · intro i j
    have e := pbits i j
    simpa using code_move e fz (.inl ((cell_end i j a w).trans apart))

end XYSort.RAM.PJ.GP
end

-- Solutions.InitialGrid
section
namespace XYSort.NormalSolve
open Matrix Finset Projection
open scoped Matrix.Norms.L2Operator
noncomputable section
theorem abs_entry_le {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (i : I) (j : J) : |A i j| ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (PiLp.single 2 j (1:ℝ))
  have hh := (PiLp.norm_apply_le _ i).trans h
  rw [PiLp.norm_single, norm_one,mul_one] at hh
  change ‖(A *ᵥ Pi.single j (1:ℝ)) i‖ ≤ ‖A‖ at hh
  rw [Matrix.mulVec_single_one,Real.norm_eq_abs] at hh
  exact hh

end
end XYSort.NormalSolve
end

-- Solutions.GramBorder
section
namespace XYSort.GramBatch
open Matrix Schur
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def border (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (i : κ) :=
  let f := Sum.map (id : ι → ι) (fun _ : Fin 1 => i)
  M.submatrix f f

omit [Fintype κ] [DecidableEq κ] in
theorem det_border {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J : Matrix κ κ ℝ}
    (pd : (X A C J).PosDef) (i : κ) :
    (border (X A C J) i).det = A.det * Y C J A⁻¹ i i := by
  let c := C.submatrix id (fun _ : Fin 1 => i)
  let j := J.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => i)
  have eq : border (X A C J) i = X A c j := by
    ext x y
    cases x <;> cases y <;> rfl
  let : Invertible A := (pos_A pd).isUnit.invertible
  rw [eq,X,det_fromBlocks₁₁,invOf_eq_nonsing_inv,det_fin_one]
  congr 1

theorem corner {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (pd : M.PosDef) (i : κ) :
    let D := M⁻¹.submatrix Sum.inr Sum.inr
    D.PosDef ∧ ‖D‖ ≤ ‖M⁻¹‖ ∧ ‖D⁻¹‖ ≤ ‖M‖ ∧
      (border M i).det = M.toBlocks₁₁.det * D⁻¹ i i := by
  have eq := split_symm pd
  have aux : ∀ (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (J : Matrix κ κ ℝ),
      (X A C J).PosDef →
      let D := (X A C J)⁻¹.submatrix Sum.inr Sum.inr
      D.PosDef ∧ ‖D‖ ≤ ‖(X A C J)⁻¹‖ ∧ ‖D⁻¹‖ ≤ ‖X A C J‖ ∧
        (border (X A C J) i).det = (X A C J).toBlocks₁₁.det * D⁻¹ i i := by
    intro A C J h
    dsimp only
    let : Invertible (Y C J A⁻¹) := (pos_Y h).isUnit.invertible
    rw [inverse_22 h,Matrix.inv_inv_of_invertible]
    · exact ⟨(pos_Y h).inv,norm_Y_inv h,norm_Y h,det_border h i⟩
  have h := aux M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ (by rw [eq];exact pd)
  rwa [eq] at h

end
end XYSort.GramBatch
end

-- Solutions.GramPrecision
section
namespace XYSort.GramBatch
open Matrix Schur
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem error_scale (h : ℕ) :
    let s := (2:ℝ)^h
    let δ := 1/(2:ℝ)^accuracy h
    δ ≤ 1/(2*(2*s)) ∧ δ + (2*s)^2 * ((2*s)^2*0+δ) ≤ 1/(4*s) := by
  have one : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have eq : (2:ℝ)^accuracy h = 64*((2:ℝ)^h)^3 := by
    rw [accuracy,Nat.mul_comm 3,pow_add,pow_mul]
    ring
  dsimp only
  rw [eq]
  have h2 : 1 ≤ ((2:ℝ)^h)^2 := one_le_pow₀ one
  generalize (2:ℝ)^h = s at *
  constructor <;> field_simp <;> nlinarith

theorem restrict_error {M N : Matrix ι ι ℝ} {e : κ → ι} {δ : ℝ}
    (inj : Function.Injective e) (sym : Nᵀ=N) (err : ‖N-M‖ ≤ δ) :
    (N.submatrix e e)ᵀ=N.submatrix e e ∧ ‖N.submatrix e e-M.submatrix e e‖ ≤ δ :=
  ⟨by rw [transpose_submatrix,sym],(norm_submatrix_le (N-M) inj inj).trans err⟩

omit [Fintype ι] [DecidableEq ι] in
theorem second_input {D W : Matrix κ κ ℝ} {h : ℕ}
    (pd : D.PosDef) (hn : ‖D‖ ≤ 2^h) (hi : ‖D⁻¹‖ ≤ 2^h)
    (sym : Wᵀ=W) (err : ‖W-D‖ ≤ 1/2^accuracy h) :
    W.PosDef ∧ ‖W‖ ≤ 2^(h+1) ∧ ‖W⁻¹‖ ≤ 2^(h+1) := by
  rw [pow_succ']
  exact perturb_bounds (one_le_pow₀ (by norm_num)) le_rfl pd hn hi sym
    (err.trans (error_scale h).1)

omit [Fintype ι] [DecidableEq ι] in
theorem second_accuracy {D W R : Matrix κ κ ℝ} {h : ℕ}
    (pd : D.PosDef) (hn : ‖D‖ ≤ 2^h) (hi : ‖D⁻¹‖ ≤ 2^h)
    (sym : Wᵀ=W) (err : ‖W-D‖ ≤ 1/2^accuracy h)
    (approx : ‖R-W⁻¹‖ ≤ 1/2^accuracy h) :
    ‖R-D⁻¹‖ ≤ 1/(4*2^h) := by
  obtain ⟨pw,_,wi⟩ := second_input pd hn hi sym err
  rw [pow_succ'] at wi
  have hi' : ‖D⁻¹‖ ≤ 2*2^h := hi.trans (by linarith [norm_nonneg D⁻¹])
  exact (second_error (e₁:=0) (γ:=1/2^accuracy h) pd pw hi' wi (by simpa using err) approx).trans
    (error_scale h).2

theorem round_exact {h : ℕ} {a b : ℤ} {x y : ℝ} (small : |(a:ℝ)| ≤ 2^h)
    (eq : (b:ℝ) = (a:ℝ)*x) (err : |y-x| ≤ 1/(4*2^h)) : round ((a:ℝ)*y) = b := by
  have bound : |(a:ℝ)*y-(b:ℝ)| ≤ 1/4 := by
    rw [eq,← mul_sub,abs_mul]
    exact (mul_le_mul small err (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  rw [round_eq_iff,Set.mem_Ico]
  constructor <;> linarith [(abs_le.mp bound).1,(abs_le.mp bound).2]

end
end XYSort.GramBatch
end

-- Solutions.SchurIntegral
section
namespace XYSort.RAM.FP
open Matrix Projection Schur
noncomputable section
variable {ι κ ρ : Type}
theorem decode_mul [Fintype κ] (a b : ℕ) (A : Matrix ι κ ℤ) (B : Matrix κ ρ ℤ) :
    decode (a+b) (A*B) = decode a A * decode b B := by
  ext i j
  simp only [decode,map_apply,mul_apply,Int.cast_sum,Int.cast_mul,pow_add,Finset.sum_div,
    div_mul_div_comm]

theorem decode_neg (b : ℕ) (A : Matrix ι κ ℤ) :
    decode b (-A) = -decode b A := by
  ext i j
  simp [decode,neg_div]

theorem decode_transpose (b : ℕ) (A : Matrix ι κ ℤ) :
    decode b Aᵀ = (decode b A)ᵀ := rfl

theorem decode_accumulate (b k : ℕ) (A M : Matrix ι κ ℤ) :
    decode b (accumulate k A M) =
    roundMatrix b (decode b A + decode (b+(k+1)) M) := by
  ext i j
  simp only [decode,accumulate,map_apply,Matrix.add_apply,Int.cast_add,roundMatrix,roundDyadic,
    add_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)^b ≠ 0),round_intCast_add]
  rw [add_div,add_div]
  exact congrArg (_ + ·) (round_dyadic b k (M i j)).symm

theorem decode_shift (b k : ℕ) (M : Matrix ι κ ℤ) :
    decode b (M.map (roundShift k)) = roundMatrix b (decode (b+(k+1)) M) := by
  ext i j
  exact (round_dyadic b k (M i j)).symm

theorem decode_idempotent (b : ℕ) (M : Matrix ι κ ℤ) :
    roundMatrix b (decode b M) = decode b M := by
  ext i j
  simp only [decode,map_apply,roundMatrix,roundDyadic,
    div_mul_cancel₀ _ (by positivity : (2:ℝ)^b ≠ 0),round_intCast]

variable [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem decode_complement {b : ℕ} (hb : 0<b)
    (C : Matrix ι κ ℤ) (J : Matrix κ κ ℤ) (U : Matrix ι ι ℤ) :
    decode b (complementZ b C J U) =
      roundMatrix b (Y (decode b C) (decode b J) (decode b U)) := by
  rw [complementZ,decode_accumulate,show b+(2*b-1+1) = b+(b+b) by omega,decode_neg,
    decode_mul,decode_mul,decode_transpose,Y,Matrix.mul_assoc,sub_eq_add_neg]

variable [DecidableEq ι] [DecidableEq κ]
theorem combine_blocks (C : Matrix ι κ ℝ) (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) :
    combine C U V = fromBlocks (U + U*C*V*(U*C)ᵀ) (-(U*C*V)) (-(V*(U*C)ᵀ)) V := by
  simp [combine,L,middle,fromBlocks_transpose,fromBlocks_multiply]

theorem decode_combine {b : ℕ} (hb : 0<b)
    (C : Matrix ι κ ℤ) (U : Matrix ι ι ℤ) (V : Matrix κ κ ℤ) :
    decode b (combineZ b C U V) =
      roundMatrix b (combine (decode b C) (decode b U) (decode b V)) := by
  rw [combine_blocks,combineZ]
  have e : b+(2*b-1+1) = b+(b+b) := by omega
  have f : b+(2*b-1+1) = (b+b)+b := by omega
  have g : b+(4*b-1+1) = (b+b+b)+(b+b) := by omega
  ext (i|i) (j|j)
  · change decode b (accumulate _ _ _) i j = roundMatrix _ (_ + _) i j
    rw [decode_accumulate,g,decode_mul,decode_mul,decode_mul,decode_transpose,decode_mul]
  · change decode b (Matrix.map _ (roundShift _)) i j = roundMatrix _ (-_) i j
    rw [decode_shift,f,decode_neg,decode_mul,decode_mul]
  · change decode b (Matrix.map _ (roundShift _)) i j = roundMatrix _ (-_) i j
    rw [decode_shift,e,decode_neg,decode_mul,decode_transpose,decode_mul]
  · exact congrArg (fun M => M i j) (decode_idempotent b V).symm

end
end XYSort.RAM.FP
end

-- Solutions.SchurNumerators
section
namespace XYSort.RAM.FP
open Matrix Projection Schur
noncomputable section
theorem decode_scalar (b : ℕ) {n : ℕ} (A : SquareZ n) :
    decode b (scalarZ b A) = scalar b (decode b A) := rfl

theorem decode_recurse {b : ℕ} (hb : 0<b) (r n : ℕ) (M : SquareZ n) :
    decode b (recurseZ b r n M) = recurse b r n (decode b M) := by
  induction r generalizing n with
  | zero => rw [recurseZ,recurse,decode_scalar]
  | succ r ih =>
    rw [recurseZ,recurse]
    by_cases hn : n≤1
    · rw [if_pos hn,if_pos hn,decode_scalar]
    simp only [if_neg hn,Schur.step]
    let e := splitIndex n
    let W := reindex e e M
    let A := W.toBlocks₁₁
    let C := W.toBlocks₁₂
    let J := W.toBlocks₂₂
    let U := recurseZ b r (n/2) A
    let V := recurseZ b r (n-n/2) (complementZ b C J U)
    change reindex e.symm e.symm (decode b (combineZ b C U V)) = _
    rw [decode_combine hb]
    unfold V U
    rw [ih (n-n/2),decode_complement hb,ih (n/2)]
    rfl

end
end XYSort.RAM.FP
end

-- Solutions.GramCorner
section
namespace XYSort.GramBatch
open Matrix Schur RAM.FP
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {a l d h : ℕ}
def trail (ha : a+l=d) (i : Fin l) : Fin d := ⟨a+i.val,by omega⟩

theorem trail_inj (ha : a+l=d) : Function.Injective (trail ha) := by
  intro i j e
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

def front {R : Type} (M : Matrix (Fin d) (Fin d) R) (i : ℕ) (hi : i≤d) :=
  M.submatrix (Fin.castLE hi) (Fin.castLE hi)

theorem trail_corner {M : Square d} (pd : M.PosDef) (ha : a+l=d) (hl : 0<l) :
    let D := M⁻¹.submatrix (trail ha) (trail ha)
    D.PosDef ∧ ‖D‖ ≤ ‖M⁻¹‖ ∧ ‖D⁻¹‖ ≤ ‖M‖ ∧
      (front M (a+1) (by omega)).det = (front M a (by omega)).det * D⁻¹ ⟨0,hl⟩ ⟨0,hl⟩ := by
  subst d
  let e := @finSumFinEquiv a l
  let W := reindex e.symm e.symm M
  let z : Fin l := ⟨0,hl⟩
  have ht : W⁻¹.submatrix Sum.inr Sum.inr =
      M⁻¹.submatrix (trail (show a+l=a+l from rfl)) (trail rfl) := by
    unfold W;rw [reindex_inv]
    rfl
  have hb : border W z =
      reindex finSumFinEquiv.symm finSumFinEquiv.symm (front M (a+1) (by omega)) := by
    have h : ∀ i : Fin a ⊕ Fin 1, e (Sum.map (id : Fin a → Fin a) (fun _ : Fin 1 => z) i) =
        Fin.castLE (show a+1≤a+l by omega) (finSumFinEquiv i) := by
      intro i
      cases i with
      | inl j => rfl
      | inr j => have : j=0 := Subsingleton.elim _ _;subst j;rfl
    ext i j
    exact congrArg₂ (fun u v => M u v) (h i) (h j)
  have hp : W.PosDef := reindex_pos _ _ pd
  have c := corner hp z
  dsimp only at c
  rw [ht,hb,det_reindex_self] at c
  have n₁ : ‖W‖ = ‖M‖ := reindex_norm _ _
  have n₂ : ‖W⁻¹‖ = ‖M⁻¹‖ := by unfold W;rw [reindex_inv,reindex_norm]
  rw [n₁,n₂] at c
  exact c

theorem shift_round {b : ℕ} (hb : 0<b) (a v : ℤ) :
    roundShift (b-1) (a*v) = round ((a:ℝ)*((v:ℝ)/2^b)) := by
  have hh := round_dyadic 0 (b-1) (a*v)
  rw [zero_add,Nat.sub_add_cancel hb] at hh
  simp only [Projection.roundDyadic,pow_zero,mul_one,div_one,Int.cast_mul,Int.cast_inj] at hh
  rw [← mul_div_assoc]
  exact hh.symm

end
end XYSort.GramBatch
end

-- Solutions.GramExact
section
namespace XYSort.GramBatch
open Matrix Schur RAM.FP
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {a l d h k b : ℕ}
theorem bits_pos (k h : ℕ) : 0 < bits k h := by unfold bits requiredBits;omega

theorem bits_eq {j : ℕ} (hd : d ≤ k) (hj : j ≤ h+1) :
    bits k h = dyadicBits d (accuracy h) j (bits k h) := by
  have dep : depth d ≤ depth k := Nat.clog_mono_right 2 hd
  unfold dyadicBits
  symm
  apply max_eq_left
  unfold bits requiredBits
  gcongr

structure Certified (M : Square d) (h : ℕ) : Prop where
  pd : M.PosDef
  norm : ‖M‖ ≤ 2^h
  inv : ‖M⁻¹‖ ≤ 2^h

structure Estimate (M : Square d) (N : SquareZ d) (h b : ℕ) : Prop where
  sym : (decode b N)ᵀ = decode b N
  err : ‖decode b N-M⁻¹‖ ≤ 1/2^accuracy h

variable {M : Square d} {N : SquareZ d}
theorem Estimate.next (cert : Certified M h) (est : Estimate M N h b)
    (ha : a+l=d) (hl : 0<l) :
    Certified (decode b (N.submatrix (trail ha) (trail ha))) (h+1) := by
  obtain ⟨pd,hn,hi,_⟩ := trail_corner cert.pd ha hl
  obtain ⟨sym,err⟩ := restrict_error (trail_inj ha) est.sym est.err
  obtain ⟨pw,nw,iw⟩ := second_input pd (hn.trans cert.inv) (hi.trans cert.norm) sym err
  exact ⟨pw,nw,iw⟩

theorem exact_step (cert : Certified M h) (est : Estimate M N h b)
    (ha : a+l=d) (hl : 0<l) (hb : 0<b) (R : SquareZ l)
    (aux : Estimate (decode b (N.submatrix (trail ha) (trail ha))) R h b)
    {u v : ℤ} (hu : (u:ℝ) = (front M a (by omega)).det)
    (hv : (v:ℝ) = (front M (a+1) (by omega)).det) (small : |(u:ℝ)| ≤ 2^h) :
    roundShift (b-1) (u * R ⟨0,hl⟩ ⟨0,hl⟩) = v := by
  obtain ⟨pd,hn,hi,eq⟩ := trail_corner cert.pd ha hl
  obtain ⟨sym,err⟩ := restrict_error (trail_inj ha) est.sym est.err
  have he := second_accuracy pd (hn.trans cert.inv) (hi.trans cert.norm) sym err aux.err
  rw [shift_round hb]
  exact round_exact small (by rw [hu,hv];exact eq)
    ((NormalSolve.abs_entry_le _ ⟨0,hl⟩ ⟨0,hl⟩).trans he)

theorem adj_entry (U : SquareZ d) (pd : (U.map (Int.cast : ℤ → ℝ)).PosDef) (i j : Fin d) :
    (U.adjugate i j : ℝ) = (U.det:ℝ) * (U.map (Int.cast : ℤ → ℝ))⁻¹ i j := by
  let A := U.map (Int.cast : ℤ → ℝ)
  have hd : IsUnit A.det := (isUnit_iff_isUnit_det A).mp pd.isUnit
  have he : A.adjugate = A.det • A⁻¹ := by
    rw [A.nonsing_inv_apply hd, smul_smul, hd.mul_val_inv, one_smul]
  have e : (U.adjugate i j : ℝ) = A.adjugate i j :=
    congrArg (fun X : Square d => X i j) ((Int.castRingHom ℝ).map_adjugate U)
  rw [e,he,Matrix.smul_apply,smul_eq_mul,Int.cast_det]

theorem exact_adj {U : SquareZ d} (pd : (U.map (Int.cast : ℤ → ℝ)).PosDef)
    (est : Estimate (U.map (Int.cast : ℤ → ℝ)) N h b)
    (hb : 0<b) (small : |(U.det:ℝ)| ≤ 2^h) (i j : Fin d) :
    roundShift (b-1) (U.det * N i j) = U.adjugate i j := by
  have hδ : 1/(2:ℝ)^accuracy h ≤ 1/(4*2^h) := by
    rw [show (4:ℝ)*2^h=2*(2*2^h) by ring]; exact (error_scale h).1
  rw [shift_round hb]
  exact round_exact small (adj_entry U pd i j) ((NormalSolve.abs_entry_le _ i j).trans
    (est.err.trans hδ))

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
private theorem cast_small {u b : ℕ} {x : ℤ} (le : x.natAbs ≤ b^u) :
    |(x:ℝ)| ≤ (b:ℝ)^u := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast le

theorem certify (hn : 2 ≤ n) (hq : q ≤ n^50) (hd : d≤q)
    (U : SquareZ d) (hu : ∀ i j, (U i j).natAbs ≤ n^50)
    (pd : (U.map (Int.cast : ℤ → ℝ)).PosDef) :
    Certified (U.map (Int.cast : ℤ → ℝ)) (height n q) ∧
      |(U.det:ℝ)| ≤ 2^height n q := by
  have card : Fintype.card (Fin d) ≤ q := by simpa
  obtain ⟨det,adj⟩ := Blocks.pivot_height hn card hq U hu
  let A := U.map (Int.cast : ℤ → ℝ)
  have det1 : (1:ℝ) ≤ (U.det:ℝ) := by
    have hp : 0 < (U.det:ℝ) := by rw [Int.cast_det];exact pd.det_pos
    have hi : (0:ℤ) < U.det := by exact_mod_cast hp
    exact_mod_cast (show (1:ℤ) ≤ U.det by omega)
  have pow : (n:ℝ) ≤ 2^ell n := by
    exact_mod_cast (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide : 1<2) (2*n))
  have size : (q:ℝ) ≤ 2^(50*ell n) := by
    rw [Nat.mul_comm,pow_mul]
    exact (show (q:ℝ) ≤ n^50 by exact_mod_cast hq).trans
      (pow_le_pow_left₀ (by positivity) pow _)
  refine ⟨⟨pd,?_,?_⟩,?_⟩
  · refine (Projection.opNorm_le_of_entries A card card (show 0 ≤ (n:ℝ)^50 by positivity)
      (fun i j => cast_small (hu i j))).trans ?_
    have le : (n:ℝ)^50 ≤ 2^(50*ell n) := by
      rw [Nat.mul_comm,pow_mul];exact pow_le_pow_left₀ (by positivity) pow _
    refine (mul_le_mul size le (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold height
    rw [Nat.mul_add,Nat.add_mul];omega
  · have entry (i j : Fin d) : |A⁻¹ i j| ≤ 2^(100*q*ell n) := by
      have h : |(U.adjugate i j:ℝ)| ≤ 2^(100*q*ell n) := by
        simpa using cast_small (adj i j)
      rw [adj_entry U pd,abs_mul,abs_of_pos (by linarith : 0 < (U.det:ℝ))] at h
      exact (le_mul_of_one_le_left (abs_nonneg _) det1).trans h
    refine (Projection.opNorm_le_of_entries A⁻¹ card card (by positivity) entry).trans ?_
    refine (mul_le_mul_of_nonneg_right size (by positivity)).trans ?_
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold height
    rw [Nat.mul_add,Nat.add_mul];omega
  · have le : |(U.det:ℝ)| ≤ 2^(100*q*ell n) := by simpa using cast_small det
    apply le.trans
    unfold height
    gcongr <;> norm_num

theorem positive {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    (ind : LinearIndependent ℝ (RAM.Gram.euclid g e)) :
    ((gramZ g e).map (Int.cast : ℤ → ℝ)).PosDef := by
  have eq : (gramZ g e).map (Int.cast : ℤ → ℝ) =
      gram ℝ (RAM.Gram.euclid g e) := by
    ext i j
    rw [gram_apply,RAM.Gram.euclid,RAM.Gram.euclid,PivotBasis.euclid_inner]
    simp [gramZ,Blocks.ratRows]
  rw [eq]
  exact posDef_gram_of_linearIndependent ind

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

-- Solutions.SchurWindow
section
namespace XYSort.RAM.FP
open Matrix Schur
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {a b d g n r p : ℕ} {Λ s : ℝ} {M : SquareZ n}
theorem window_root (a h input : ℕ) (hn : 0<n)
    (pd : (decode (dyadicBits n a h input) M).PosDef)
    (norm : ‖decode (dyadicBits n a h input) M‖ ≤ (2:ℝ)^h)
    (inv : ‖(decode (dyadicBits n a h input) M)⁻¹‖ ≤ (2:ℝ)^h) :
    Window (dyadicBits n a h input) (depth n) M := by
  have low : h+depth n+1 ≤ dyadicBits n a h input := by
    unfold dyadicBits requiredBits; omega
  refine ⟨by omega,hn,Nat.le_pow_clog (by decide) _,pd,a,n,depth n,scale h (depth n),2^h,
    dyadic_safe n a h input,le_rfl,le_rfl,one_le_pow₀ (by norm_num),?_,?_,norm,inv⟩
  · rw [←pow_add,scale]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · exact pow_le_pow_right₀ (by norm_num) low

end
end XYSort.RAM.FP
end

-- Solutions.SchurDispatch
section
namespace XYSort.RAM.FP
open MS
variable {n t u v : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {s z w : Data} {c d : Cmd}
theorem timed_of {τ : ℕ → Fin (radix P n)} (det : ClockDeterministic c)
    (h : Exec P X Y τ c s t z) (bound : t≤u) : Timed P X Y c s z u :=
  ⟨t,bound,h.deterministic_replay det⟩

theorem Timed.seq (a : Timed P X Y c s z t) (b : Timed P X Y d z w u) :
    Timed P X Y (.seq c d) s w (t+u) := by
  obtain ⟨t,ht,et⟩ := a
  obtain ⟨u,hu,eu⟩ := b
  exact ⟨_,Nat.add_le_add ht hu,fun τ => .seq (et τ) (eu _)⟩

theorem Timed.weaken (a : Timed P X Y c s z t) (le : t≤u) : Timed P X Y c s z u := by
  obtain ⟨r,h,e⟩ := a
  exact ⟨r,h.trans le,e⟩

theorem Timed.yes {x y : ℕ} (a : Timed P X Y c s z t) (h : s.reg x≤s.reg y) :
    Timed P X Y (.ifLE x y c d) s z (1+t) := by
  obtain ⟨r,hr,er⟩ := a
  exact ⟨_,Nat.add_le_add_left hr _,fun _ => .ifTrue h (er _)⟩

theorem Timed.no {x y : ℕ} (a : Timed P X Y d s z t) (h : ¬ s.reg x≤s.reg y) :
    Timed P X Y (.ifLE x y c d) s z (1+t+1) := by
  obtain ⟨r,hr,er⟩ := a
  exact ⟨_,Nat.add_le_add_right (Nat.add_le_add_left hr _) _,fun _ => .ifFalse h (er _)⟩

def Advance {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (c : Cmd) (s z : Data) (b : ℕ) :=
  ∀ w t, Timed P X Y c z w t → Timed P X Y c s w (b+t)

theorem Timed.advance {x y : ℕ} (a : Timed P X Y c s z t) (h : s.reg x≤s.reg y) :
    Advance P X Y (.whileLE x y c) s z (1+t+1) := by
  intro w u b
  obtain ⟨r,hr,er⟩ := a
  obtain ⟨m,hm,em⟩ := b
  exact ⟨1+r+1+m,by omega,fun _ => .whileTrue h (er _) (em _)⟩

namespace Branches
end Branches
end XYSort.RAM.FP
end

-- Solutions.SignedPrepare
section
namespace XYSort.RAM.FP.Update
open MS
variable {n x y q p k : ℕ} {a b e : Grid}
def index (i : Fin x) (j : Fin y) := i.val*y+j.val

theorem index_parts (i : Fin x) (j : Fin y) : index i j / y = i.val ∧ index i j % y = j.val := by
  have hy : 0<y := Nat.zero_lt_of_lt j.isLt
  rw [index,add_comm,Nat.add_mul_div_right _ _ hy,Nat.div_eq_of_lt j.isLt,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
  exact ⟨rfl,rfl⟩

theorem index_lt (i : Fin x) (j : Fin y) : index i j < x*y := by
  have h := Nat.mul_le_mul_right y i.isLt
  rw [Nat.succ_mul] at h
  unfold index
  omega

theorem index_inj {i i' : Fin x} {j j' : Fin y} (h : index i j=index i' j') :
    (i,j)=(i',j') := by
  have eq := index_parts i j
  rw [h] at eq
  have eq' := index_parts i' j'
  exact Prod.ext (Fin.ext (eq.1.symm.trans eq'.1)) (Fin.ext (eq.2.symm.trans eq'.2))

theorem index_exists (hy : 0<y) (t : ℕ) (ht : t<x*y) :
    ∃ (i : Fin x) (j : Fin y), index i j=t := by
  refine ⟨⟨t/y,(Nat.div_lt_iff_lt_mul hy).mpr ht⟩,⟨t%y,Nat.mod_lt _ hy⟩,?_⟩
  exact (Nat.div_add_mod' t y)

theorem prepare_correct {u : Update} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (i : Fin x) (j : Fin y)
    (base : Base n s) (h : u.Room x y q p k a b e (radix P n))
    (args : Args s x y p k a b e) (cur : s.reg 48=index i j) :
    ∃ z, Exec P X Y tape prepare s 16 z ∧ Stable s z 47 ∧ z.mem=s.mem ∧
      z.reg 35=p ∧ z.reg 36=k ∧ z.reg 39=a.atCell i j ∧
      z.reg 45=b.atCell i j ∧ z.reg 46=e.atCell i j := by
  let w := calculate P X Y tape s indexOps
  have ew : Exec P X Y tape (straight indexOps) s 4 w := straight_exec P X Y _ _ _
  have sw : Stable s w 47 := by
    intro t ht
    simp only [w,indexOps,calculate,Prim.eval,Data.write,
      if_neg (show t ≠ 36 by omega),if_neg (show t ≠ 35 by omega),
      if_neg (show t ≠ 32 by omega),if_neg (show t ≠ 33 by omega)]
  have ha : a.atCell i j+q<radix P n := h.ha i j
  have hb : b.atCell i j+q<radix P n := h.hb i j
  have he : e.atCell i j+q<radix P n := h.he i j
  have count := h.count
  have hl := h.valid.le
  have xi : x ≤ x*y := Nat.le_mul_of_pos_right x h.hy
  have yj : y ≤ x*y := Nat.le_mul_of_pos_left y h.hx
  have regs : w.reg 32=i.val ∧ w.reg 33=j.val ∧ w.reg 35=p ∧ w.reg 36=k := by
    simp (config := {decide := true}) only [w,indexOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,cur,args.ry,args.rp,args.rk,base.2.2,add_zero,
      (index_parts i j).1,(index_parts i j).2,Nat.mod_eq_of_lt (show i.val<radix P n by omega),
      Nat.mod_eq_of_lt (show j.val<radix P n by omega),Nat.mod_eq_of_lt (show p<radix P n by omega),
      Nat.mod_eq_of_lt h.hk,and_self]
  let τ₁ := dropTape tape 4
  have argw := args.keep (z:=w) (fun l hl => sw l (by omega))
  obtain ⟨w₁,ew₁,sw₁,m₁,w₁a⟩ := Grid.fetch_correct (d:=39) P X Y τ₁ w (by decide)
    (by decide) argw.ra regs.1 regs.2.1 (by omega)
  have st₁ : Stable w w₁ 47 := fun _ _ => sw₁ _ (by omega) (by omega)
  let τ₂ := dropTape τ₁ 4
  have arg₁ := argw.keep (z:=w₁) (fun l hl => st₁ l (by omega))
  obtain ⟨w₂,ew₂,sw₂,m₂,w₂b⟩ := Grid.fetch_correct (d:=45) P X Y τ₂ w₁ (by decide)
    (by decide) arg₁.rb ((sw₁ _ (by decide) (by decide)).trans regs.1)
    ((sw₁ _ (by decide) (by decide)).trans regs.2.1) (by omega)
  have st₂ : Stable w₁ w₂ 47 := fun _ _ => sw₂ _ (by omega) (by omega)
  let τ₃ := dropTape τ₂ 4
  have arg₂ := arg₁.keep (z:=w₂) (fun l hl => st₂ l (by omega))
  obtain ⟨z,ez,sz,m₃,ze⟩ := Grid.fetch_correct (d:=46) P X Y τ₃ w₂ (by decide)
    (by decide) arg₂.re ((sw₂ _ (by decide) (by decide)).trans ((sw₁ _ (by decide) (by decide)).trans regs.1))
    ((sw₂ _ (by decide) (by decide)).trans ((sw₁ _ (by decide) (by decide)).trans regs.2.1)) (by omega)
  exact ⟨z,.seq ew (.seq ew₁ (.seq ew₂ ez)),fun t ht => (sz t (by omega) (by omega)).trans
    ((st₂ t ht).trans ((st₁ t ht).trans (sw t ht))),m₃.trans (m₂.trans m₁),
    (sz _ (by decide) (by decide)).trans ((sw₂ _ (by decide) (by decide)).trans
      ((sw₁ _ (by decide) (by decide)).trans regs.2.2.1)),
    (sz _ (by decide) (by decide)).trans ((sw₂ _ (by decide) (by decide)).trans
      ((sw₁ _ (by decide) (by decide)).trans regs.2.2.2)),
    (sz _ (by decide) (by decide)).trans ((sw₂ _ (by decide) (by decide)).trans w₁a),
    (sz _ (by decide) (by decide)).trans w₂b,ze⟩

end XYSort.RAM.FP.Update
end

-- Solutions.SignedRectMap
section
namespace XYSort.RAM.FP.Update
open MS
variable {n x y q p k l : ℕ} {a b e : Grid} {s z : Data} {u : Update}
variable {A B C : Matrix (Fin x) (Fin y) ℤ}
theorem run_det (u : Update) : ClockDeterministic u.run := by cases u <;> rfl

def Computes (u : Update) (p k : ℕ) (A B C : Matrix (Fin x) (Fin y) ℤ) :=
  ∀ i j, C i j=u.value k (A i j) (B i j) ∧ (u=.shift → Fits p (C i j))

structure Loop (s z : Data) (q : ℕ) (e : Grid) (C : Matrix (Fin x) (Fin y) ℤ) (l : ℕ) : Prop where
  stable : Stable s z 49
  frame : e.Frame s z x y q
  code : ∀ i j, index i j<l → Code z q (e.atCell i j) (C i j)

theorem Loop.read (h : Loop s z q e C l) (sep : a.Separate e x y q)
    (arr : a.Holds s q A) (i : Fin x) (j : Fin y) : Code z q (a.atCell i j) (A i j) := by
  intro t ht
  have ht' : z.mem (a.atCell i j+t)=s.mem (a.atCell i j+t) := by
    apply h.frame
    intro i' j'
    have out := sep i j i' j'
    unfold Apart Grid.atCell at out
    unfold Grid.atCell
    omega
  rw [ht']
  exact arr i j t ht

theorem Loop.next {w : Data} {i : Fin x} {j : Fin y} {N : ℕ}
    (h : Loop s z q e C l) (eq : index i j=l) (free : e.Free x y q)
    (st : Stable z w 47) (fw : Frame z w (e.atCell i j) q)
    (cw : Code w q (e.atCell i j) (C i j)) :
    Loop s (w.write N 48 (0+l+1)) q e C (l+1) := by
  constructor
  · intro t ht
    exact (show (w.write N 48 (0+l+1)).reg t=w.reg t from if_neg (by omega)).trans
      ((st _ (by omega)).trans (h.stable _ ht))
  · intro t ht
    exact (fw t (ht i j)).trans (h.frame _ ht)
  · intro i' j' lt
    by_cases heq : index i' j'=index i j
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (index_inj heq)
      exact cw
    · have ne : (i',j') ≠ (i,j) := by
        intro eq'
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq'
        exact heq rfl
      exact code_move (h.code _ _ (by omega)) fw (free _ _ _ _ ne)

private theorem sub_one {r v : ℕ} (hv : 0<v) (hr : v<r) : (v+r-1)%r=v-1 := by
  rw [show v+r-1=v-1+r by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem run_correct (base : Base n s) (args : Args s x y p k a b e)
    (h : u.Room x y q p k a b e (radix P n))
    (arrA : a.Holds s q A) (arrB : b.Holds s q B) (spec : u.Computes p k A B C) :
    ∃ t ≤ cost x y q, ∃ z, Exec P X Y tape u.run s t z ∧ Stable s z 49 ∧
      e.Frame s z x y q ∧ e.Holds z q C := by
  have hxy := Nat.mul_pos h.hx h.hy
  let w := calculate P X Y tape s init
  have ew : Exec P X Y tape (straight init) s 3 w := straight_exec P X Y _ _ _
  have sw : Stable s w 49 := by
    intro i hi
    simp only [w,init,calculate,Prim.eval,Data.write,
      if_neg (show i≠48 by omega),if_neg (show i≠49 by omega)]
  have regs : w.reg 48=0 ∧ w.reg 49=0+x*y-1 := by
    simp (config := {decide := true}) only [w,init,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,args.rx,args.ry,base.2.1,zero_add,Nat.zero_mod,
      Nat.mod_eq_of_lt h.count,sub_one hxy h.count,and_self]
  let I (l : ℕ) (v : Data) := Loop s v q e C l
  have h₀ : I 0 w := ⟨sw,fun _ _ => rfl,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  have body (l : ℕ) (hl : l<x*y) (v : Data) (τ : ℕ → Fin (radix P n))
      (cur : v.reg 48=0+l) (stop : v.reg 49=0+x*y-1) (one : v.reg 1=1) (inv : I l v) :
      ∃ t z, Exec P X Y τ (.seq prepare u.op) v t z ∧ 0≤t ∧ t ≤ 16+(15*q+16) ∧
        z.reg 48=0+l ∧ z.reg 49=0+x*y-1 ∧ z.reg 1=1 ∧
        I (l+1) (z.write (radix P n) 48 (0+l+1)) := by
    obtain ⟨i,j,ij⟩ := index_exists h.hy l hl
    have bv := FM.base_keep base inv.stable
    obtain ⟨d,ed,sd,md,dp,dk,da,db,de⟩ :=
      prepare_correct P X Y τ v i j bv h (args.keep inv.stable) (by omega)
    have move (g : Grid) (M : Matrix (Fin x) (Fin y) ℤ) (sep : g.Separate e x y q)
        (arr : g.Holds s q M) : Code d q (g.atCell i j) (M i j) := by
      intro t ht
      rw [md]
      exact inv.read sep arr i j t ht
    obtain ⟨eq,fit⟩ := spec i j
    rw [eq] at fit
    obtain ⟨t,ht,z,ez,sz,fz,vz⟩ := correct u P X Y (dropTape τ 16) d
      h.valid h.big (h.ha i j) (h.hb i j) (h.he i j) (FM.base_keep bv sd)
      dp dk da db de (h.sepA i j i j) (h.sepB i j i j)
      (move a A h.sepA arrA) (move b B h.sepB arrB) fit
    have st : Stable v z 47 := fun i hi => (sz _ hi).trans (sd _ hi)
    have frame : Frame v z (e.atCell i j) q := fun t ht => (fz t ht).trans (congrFun md _)
    rw [←eq] at vz
    exact ⟨_,z,.seq ed ez,Nat.zero_le _,Nat.add_le_add_left ht _,
      (st _ (by decide)).trans cur,(st _ (by decide)).trans stop,(st _ (by decide)).trans one,
      inv.next ij h.free st frame vz⟩
  obtain ⟨t,z,ez,_,ht,_,_,_,inv⟩ := exec_range_bounds (base:=0) (m:=x*y)
    (cur:=48) (last:=49) (one:=1) P X Y (dropTape tape 3) w (.seq prepare u.op)
    I (fun _ => 0) (fun _ => 16+(15*q+16)) (by decide) (by decide)
    (by simpa only [zero_add] using hxy) (by simpa only [zero_add] using h.count)
    regs.1 regs.2 ((sw _ (by decide)).trans base.2.1) h₀ body
  rw [rangeCost_const] at ht
  exact ⟨_,Nat.add_le_add_left ht _,z,.seq ew ez,inv.stable,inv.frame,
    fun i j => inv.code i j (index_lt _ _)⟩

end XYSort.RAM.FP.Update
end

-- Solutions.SchurUpdates
section
namespace XYSort.RAM.FP
open Matrix Schur
noncomputable section
variable {b r n q x y : ℕ} {M : SquareZ n}
theorem copy_update (q : ℕ) (A : Matrix (Fin x) (Fin y) ℤ) :
    Update.add.Computes q 0 A 0 A := by
  intro i j
  simp [Update.value]

namespace Block
end Block
end
end XYSort.RAM.FP
end

-- Solutions.FastMatStart
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem matStart_det (S : Scheme) (K : ℕ) : ClockDeterministic (matStart S K) := rfl

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatTables
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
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

end XYSort.Fast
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
theorem mul_det (S : Scheme) (K : ℕ) : ClockDeterministic (mul S K) := by
  have k : ClockDeterministic (kernel S K) :=
    Bool.and_eq_true_iff.mpr ⟨rfl,FP.product_det (FM.Multi.product_det _ _)⟩
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨k,rfl⟩⟩⟩

end XYSort.RAM.FP.GridMul
end

-- Solutions.SchurViews
section
namespace XYSort.RAM.FP.Grid
open MS Schur Matrix
variable {n x y p l : ℕ} {g : Grid} {s : Data} {A : Matrix (Fin x) (Fin y) ℤ} {M : SquareZ n}
def transpose (g : Grid) : Grid := ⟨g.a,g.c,g.r⟩

theorem Holds.transpose (h : g.Holds s p A) : g.transpose.Holds s p Aᵀ := by
  intro i j
  rw [Grid.transpose,transpose_apply]
  dsimp
  rw [add_right_comm]
  exact h j i

theorem at_row (a D p : ℕ) (i : Fin x) (j : Fin y) :
    (row a D p).atCell i j=a+(i.val*D+j.val)*p := by
  simp only [row,atCell,add_mul,mul_assoc,add_assoc]

theorem row_free {D : ℕ} (a p x : ℕ) (h : y≤D) : (row a D p).Free x y p := by
  intro i j i' j' ne
  change Apart ((row a D p).atCell i j) p ((row a D p).atCell i' j') p
  rw [at_row,at_row]
  have diff : i.val*D+j.val≠i'.val*D+j'.val := by
    intro eq
    have dij : Update.index i (j.castLE h) = Update.index i' (j'.castLE h) := eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Update.index_inj dij)
    have val := congrArg Fin.val h₂
    exact ne (Prod.ext h₁ (Fin.ext val))
  rcases lt_or_gt_of_ne diff with hlt|hlt
  · left
    have := Nat.mul_le_mul_right p hlt
    rw [Nat.succ_mul] at this
    omega
  · right
    have := Nat.mul_le_mul_right p hlt
    rw [Nat.succ_mul] at this
    omega

end XYSort.RAM.FP.Grid
end

-- Solutions.SignedGridDepth
section
namespace XYSort.RAM.FP.GridMul
open XYSort.Fast MS
theorem measure_det (S : Scheme) : ClockDeterministic (measure S) := rfl

variable {n order p : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem measureLoop_correct (S : Scheme) (ho : 0<order) (hp : 0<p)
    (fit : S.R^depth S.n order*p<radix P n)
    (left i : ℕ) (eq : i+left=depth S.n order) (pi : 0< i)
    (tape : ℕ → Fin (radix P n)) (s : Data) (base : Base n s)
    (r2 : s.reg 2=S.n^i) (r3 : s.reg 3=S.n) (r4 : s.reg 4=S.R) (r5 : s.reg 5=order-1)
    (rd : s.reg 100=i) (rl : s.reg 101=S.R^i*p) :
    ∃ v, Exec P X Y tape measureLoop s (5*left+2) v ∧ v.mem=s.mem ∧ Stable s v 101 ∧
      v.reg 100=depth S.n order ∧ v.reg 101=S.R^depth S.n order*p := by
  have hn := S.hn
  have nr : S.n≤S.R := (Nat.le_mul_of_pos_left _ (by omega)).trans S.width
  induction left generalizing i tape s with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    have := (depth_bounds hn ho).2.1
    exact ⟨s,.whileFalse (by omega),rfl,fun _ _ => rfl,rd,rl⟩
  | succ left ih =>
    have before : i<Nat.clog S.n order := by unfold depth at eq; omega
    have cmp : S.n^i < order := (Nat.lt_clog_iff_pow_lt hn).mp before
    have area := (Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by omega : 0<S.R)
      (by omega : i+1≤depth S.n order))).trans_lt fit
    have bound := (Nat.pow_le_pow_left nr (i+1)).trans_lt
      ((Nat.le_mul_of_pos_right _ hp).trans_lt area)
    have count := (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hn (i+1))).trans bound
    let u := calculate P X Y (dropTape tape 1) s measureStep
    have eu : Exec P X Y (dropTape tape 1) (straight measureStep) s 3 u :=
      straight_exec P X Y _ _ _
    have su : Stable s u 101 := by
      intro j hj
      simp only [u,measureStep,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
        show j≠100 by omega,show j≠101 by omega]
    have step : u.reg 2=S.n^(i+1) ∧ u.reg 100=i+1 ∧ u.reg 101=S.R^(i+1)*p := by
      have rEq : S.R^i*p*S.R = S.R^(i+1)*p := by ring
      have nEq : S.n^i*S.n = S.n^(i+1) := (pow_succ _ _).symm
      simp (config := {decide:=true}) only [u,measureStep,calculate,Prim.eval,Data.write,Op.eval,
        if_true,if_false,rd,rl,base.2.1,r2,r3,r4,rEq,nEq,Nat.mod_eq_of_lt area,
        Nat.mod_eq_of_lt count,Nat.mod_eq_of_lt bound,and_self]
    obtain ⟨z,ez,mz,sz,out⟩ := ih (i+1) (by omega) (by omega) (dropTape tape 5)
      u (FM.base_keep base su) step.1 r3 r4 r5 step.2.1 step.2.2
    rw [show 5*(left+1)+2=1+3+1+(5*left+2) by omega]
    exact ⟨z,.whileTrue (by omega) eu ez,mz,fun k hk => (sz k hk).trans (su k hk),out⟩

theorem measure_correct (tape : ℕ → Fin (radix P n)) (s : Data) (S : Scheme)
    (base : Base n s) (ho : 0<order) (hp : 0<p)
    (fit : S.R^depth S.n order*p<radix P n) (ro : s.reg 122=order) (rp : s.reg 124=p) :
    ∃ v, Exec P X Y tape (measure S) s (measureCost (depth S.n order)) v ∧
      v.mem=s.mem ∧ Stable s v 101 ∧ v.reg 100=depth S.n order ∧
      v.reg 101=S.R^depth S.n order*p := by
  have hn := S.hn
  have nr : S.n≤S.R := (Nat.le_mul_of_pos_left _ (by omega)).trans S.width
  obtain ⟨hd,le,_⟩ := depth_bounds hn ho
  have area := (Nat.mul_le_mul_right p (Nat.le_self_pow hd.ne' S.R)).trans_lt fit
  have bound := (Nat.le_mul_of_pos_right S.R hp).trans_lt area
  have len := le.trans_lt ((Nat.pow_le_pow_left nr _).trans_lt
    ((Nat.le_mul_of_pos_right _ hp).trans_lt fit))
  have dec : (order+radix P n-1)%radix P n=order-1 := by
    rw [show order+radix P n-1=order-1+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  let u := calculate P X Y tape s (measureInit S)
  have su : Stable s u 101 := by
    intro j hj
    simp only [u,measureInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
      show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,show j≠100 by omega,show j≠101 by omega]
  have start : u.reg 2=S.n^1 ∧ u.reg 3=S.n ∧ u.reg 4=S.R ∧ u.reg 5=order-1 ∧
      u.reg 100=1 ∧ u.reg 101=S.R^1*p := by
    simp (config := {decide:=true}) only [u,measureInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,ro,rp,base.2.1,pow_one,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt area,
      Nat.mod_eq_of_lt (nr.trans_lt bound),Nat.mod_eq_of_lt (by omega : 1<radix P n),dec,and_self]
  obtain ⟨a,b,c,e,f,g⟩ := start
  obtain ⟨v,ev,mv,sv,out⟩ := measureLoop_correct P X Y S ho hp fit (depth S.n order-1) 1 (by omega) (by decide)
    (dropTape tape 7) u (FM.base_keep base su) a b c e f g
  exact ⟨v,.seq (straight_exec P X Y (measureInit S) tape s) ev,mv,
    fun k hk => (sv k hk).trans (su k hk),out⟩

end XYSort.RAM.FP.GridMul
end

-- Solutions.SchurArena
section
namespace XYSort.RAM.FP.Stack
open MS XYSort.Fast
namespace Arena
variable {C : Arena} {n R a r l j k : ℕ} {s v z : Data}
theorem Fits.qpos (f : C.Fits R) : 0<C.q := by have := f.2.2.1;omega

theorem Fits.step (f : C.Fits R) :
    3+C.D*C.D*C.q+12*C.q+3*C.B+2*((2*C.K)*(2*C.K)) ≤ C.step := f.2.2.2.2.2.1

theorem Room.ok (h : C.Room R a r l) :
    Enough C.S C.K (C.d l) C.m R ∧ C.scratch+C.work l≤C.limit :=
  h.fixed.2.2.2.2.2.2 _ h.pos h.dim

theorem Room.cap (h : C.Room R a r l) : C.limit<R := h.fixed.2.2.2.2.1

theorem Room.space (h : C.Room R a r l) : C.scratch≤C.limit :=
  le_trans (Nat.le_add_right _ _) h.ok.2

theorem Room.ten (h : C.Room R a r l) : a+10*C.step≤C.scratch := by
  have hi := h.hi
  unfold slot at hi
  rw [Nat.add_mul] at hi
  omega

theorem slot_succ (C : Arena) (a j : ℕ) : C.slot a (j+1)=C.slot a j+C.step := by
  rw [slot,slot,Nat.succ_mul,add_assoc]

theorem slot_lt (C : Arena) (a : ℕ) (h : j<k) : C.slot a j+C.step≤C.slot a k := by
  rw [←slot_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem grid_bounds (f : C.Fits R) {x y : ℕ} (a j : ℕ) (hx : x≤C.D) (hy : y≤C.D)
    (i : Fin x) (k : Fin y) :
    C.slot a j+3 ≤ (C.grid a j).atCell i k ∧
    (C.grid a j).atCell i k+C.q ≤ C.slot a j+C.step := by
  rw [grid,Grid.at_row]
  have hi := Nat.mul_le_mul_right C.D (i.isLt.trans_le hx)
  rw [Nat.succ_mul] at hi
  have hd := Nat.mul_le_mul_right C.q
    (show i.val*C.D+k.val+1≤C.D*C.D by omega)
  rw [Nat.succ_mul] at hd
  have := f.step
  omega

theorem Ready.keep (h : C.Ready n s) (st : Stable s z 122)
    (mem : ∀ i, i<C.zero+C.q → z.mem i=s.mem i) : C.Ready n z :=
  ⟨FM.base_keep h.base st,(st _ (by decide)).trans h.two,(st _ (by decide)).trans h.precision,
    (st _ (by decide)).trans h.exp,(st _ (by decide)).trans h.bits,
    (st _ (by decide)).trans h.delta,(st _ (by decide)).trans h.power,
    (st _ (by decide)).trans h.zero,(st _ (by decide)).trans h.scratch,
    (st _ (by decide)).trans h.width,fun i hi => (mem _ (by omega)).trans (h.empty i hi)⟩

end Arena
end XYSort.RAM.FP.Stack
end

-- Solutions.SchurTraversal
section
namespace XYSort.RAM.FP.Stack
open MS
variable {n r l t a i : ℕ} {s z v : Data} {C : Arena}
  {P : Program} {X Y : Fin n → ℝ} {B : Link} {M : SquareZ l}
structure Local (C : Arena) (s z : Data) (cut : ℕ) : Prop where
  stable : Stable s z 119
  keep : C.Keep s z cut

theorem Enter.move (h : Enter C n s a l t) (f : Local C s z i) (lo : C.zero+C.q ≤ i) :
    Enter C n z a l t := by
  have st := f.stable
  exact ⟨h.ready.keep (fun j hj => st _ (by omega)) (fun _ _ => f.keep.2 _ (by omega)),
    (st _ (by decide)).trans h.cur.1,(st _ (by decide)).trans h.cur.2.1,
    (st _ (by decide)).trans h.cur.2.2⟩

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurRegisters
section
namespace XYSort.RAM.FP.Stack
open MS
def Inputs (s : Data) (R : ℕ) : List ℕ → List ℕ → Prop
  | [],[] => True
  | i::is,x::xs => Reads s R i x ∧ Inputs s R is xs
  | _,_ => False

def Written (s : Data) (d : ℕ) : List ℕ → Prop
  | [] => True
  | x::xs => s.reg d=x ∧ Written s (d+1) xs

variable {n R d i x : ℕ} {s z : Data} {src vals : List ℕ}
theorem Reads.move (h : Reads s R i x) (st : Stable s z 96) : Reads z R i x :=
  ⟨h.1,(st _ (by have := h.1;omega)).trans h.2.1,h.2.2⟩

theorem Inputs.move (h : Inputs s R src vals) (st : Stable s z 96) : Inputs z R src vals := by
  induction src generalizing vals with
  | nil => cases vals <;> exact h
  | cons i is ih =>
    cases vals with
    | nil => exact h
    | cons x xs =>
      rw [Inputs] at h ⊢
      exact ⟨h.1.move st,ih h.2⟩

theorem feed_correct (P : Program) (X Y : Fin n → ℝ)
    (hd : 50≤d) (hi : d+src.length≤97) (base : Base n s)
    (h : Inputs s (radix P n) src vals) :
    ∃ z, Timed P X Y (feed d src) s z src.length ∧ z.mem=s.mem ∧
      (∀ j, j<d ∨ 97≤j → z.reg j=s.reg j) ∧ Written z d vals := by
  induction src generalizing vals d s with
  | nil =>
    cases vals with
    | nil => exact ⟨s,⟨0,le_rfl,fun _ => .skip⟩,rfl,fun _ _ => rfl,by simp [Written]⟩
    | cons => exact (show False from h).elim
  | cons i is ih =>
    cases vals with
    | nil => exact (show False from h).elim
    | cons x xs =>
      rw [Inputs] at h
      rw [List.length_cons] at hi
      let w := s.write (radix P n) d (s.reg i+s.reg 9)
      have ew : Timed P X Y (.bin d .add i 9) s w 1 := ⟨1,le_rfl,fun _ => .prim _⟩
      have sw : Stable s w 96 := fun j hj => if_neg (by omega)
      have val : w.reg d=x := by simp [w,Data.write,base.2.2,h.1.2.1,Nat.mod_eq_of_lt h.1.2.2]
      obtain ⟨z,ez,mz,sz,vz⟩ := ih (d:=d+1) (by omega) (by omega)
        (FM.base_keep base sw) (h.2.move sw)
      refine ⟨z,?_,mz,?_,?_⟩
      · rw [feed,List.length_cons,Nat.add_comm is.length]
        exact ew.seq ez
      · intro j hj
        exact (sz j (by omega)).trans (if_neg (by omega))
      · rw [Written]
        exact ⟨(sz _ (by omega)).trans val,vz⟩

theorem Pins.read.transpose {u : Pins} {g : Grid} (h : u.read s R g) :
    u.transpose.read s R g.transpose := ⟨h.1,h.2.2,h.2.1⟩

theorem Pins.read.move {u : Pins} {g : Grid} (h : u.read s R g) (st : Stable s z 96) :
    u.read z R g := ⟨h.1.move st,h.2.1.move st,h.2.2.move st⟩

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurCalls
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n x y z l p k r a : ℕ} {g h o : Grid} {s v : Data}
structure Changed (C : Arena) (s v : Data) (g : Grid) (x y : ℕ) : Prop where
  stable : Stable s v 96
  frame : ∀ j, j<C.scratch ∨ C.limit≤j →
    (∀ (i : Fin x) (k : Fin y), j<g.atCell i k ∨ g.atCell i k+C.q≤j) → v.mem j=s.mem j

theorem Changed.keep (f : Changed C s v o x y) {a : ℕ} (lo : a≤C.scratch)
    (low : ∀ (i : Fin x) (j : Fin y), a≤o.atCell i j)
    (high : ∀ (i : Fin x) (j : Fin y), o.atCell i j+C.q≤C.limit) : Local C s v a := by
  refine ⟨fun i hi => f.stable _ (by omega),fun i hi => f.stable _ (by omega),?_⟩
  intro j hj
  apply f.frame _ (by omega)
  intro i k
  have := low i k
  have := high i k
  omega

theorem Changed.holds {w t : ℕ} {M : Matrix (Fin w) (Fin t) ℤ}
    (f : Changed C s v o x y) (arr : g.Holds s C.q M)
    (low : ∀ (i : Fin w) (j : Fin t), g.atCell i j+C.q≤C.scratch)
    (sep : ∀ (i : Fin w) (j : Fin t) (i' : Fin x) (j' : Fin y),
      Apart (g.atCell i j) C.q (o.atCell i' j') C.q) : g.Holds v C.q M := by
  intro i j u hu
  have bd := low i j
  refine (f.frame (g.atCell i j+u) (by omega) ?_).trans (arr i j u hu)
  intro i' j'
  have na := sep i j i' j'
  unfold Apart at na
  omega

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem MapPins.correct (m : MapPins) {u : Update} {A B O : Matrix (Fin x) (Fin y) ℤ}
    (base : Base n s) (rp : Reads s (radix P n) m.p p) (rk : Reads s (radix P n) m.k k)
    (rx : Reads s (radix P n) m.x x) (ry : Reads s (radix P n) m.y y)
    (ra : m.A.read s (radix P n) g) (rb : m.B.read s (radix P n) h) (ro : m.O.read s (radix P n) o)
    (room : u.Room x y C.q p k g h o (radix P n))
    (arrA : g.Holds s C.q A) (arrB : h.Holds s C.q B) (spec : u.Computes p k A B O) :
    ∃ z, Timed P X Y (m.run u) s z (15+Update.cost x y C.q) ∧
      Changed C s z o x y ∧ o.Holds z C.q O := by
  have zero : Reads s (radix P n) 9 0 := ⟨.inl rfl,base.2.2,by have := room.big;omega⟩
  have pairs : Inputs s (radix P n)
      [m.p,m.k,9,9,m.x,m.y,m.A.a,m.A.r,m.A.c,m.B.a,m.B.r,m.B.c,m.O.a,m.O.r,m.O.c]
      [p,k,0,0,x,y,g.a,g.r,g.c,h.a,h.r,h.c,o.a,o.r,o.c] := by
    simp only [Inputs]
    exact ⟨rp,rk,zero,zero,rx,ry,ra.1,ra.2.1,ra.2.2,rb.1,rb.2.1,rb.2.2,ro.1,ro.2.1,ro.2.2,trivial⟩
  obtain ⟨v,ev,mv,sv,wv⟩ := feed_correct P X Y (d:=50) (by decide) (by simp) base pairs
  simp only [Written] at wv
  obtain ⟨vp,vk,_,_,vx,vy,ga,gr,gc,ha,hr,hc,oa,oir,oc,_⟩ := wv
  have args : Update.Args v x y p k g h o :=
    ⟨vp,vk,vx,vy,⟨ga,gr,gc⟩,⟨ha,hr,hc⟩,oa,oir,oc⟩
  have st : Stable s v 96 := fun i hi => sv _ (by omega)
  obtain ⟨t,ht,z,ez,sz,fz,out⟩ := Update.run_correct P X Y tape v (FM.base_keep base st) args room
    (A:=A) (B:=B) (by intro i j u hu;rw [mv];exact arrA i j u hu)
    (by intro i j u hu;rw [mv];exact arrB i j u hu) spec
  exact ⟨z,ev.seq (timed_of (Update.run_det _) ez ht),
    ⟨fun j hj => (sz j (by omega)).trans (st j hj),fun j _ hj => (fz _ hj).trans (congrFun mv _)⟩,out⟩

include tape in
theorem MulPins.correct (m : MulPins) {A : Matrix (Fin x) (Fin y) ℤ}
    {B : Matrix (Fin y) (Fin z) ℤ} (base : Base n s) (common : Common C s (radix P n) l)
    (rx : Reads s (radix P n) m.x x) (ry : Reads s (radix P n) m.y y)
    (rz : Reads s (radix P n) m.z z)
    (ra : m.A.read s (radix P n) g) (rb : m.B.read s (radix P n) h) (ro : m.O.read s (radix P n) o)
    (room : GridMul.Room C.S C.K (C.d l) C.m x y z g h o C.scratch (radix P n))
    (cap : C.scratch+C.work l≤C.limit)
    (arrA : g.Holds s C.q A) (arrB : h.Holds s C.q B) :
    ∃ v, Timed P X Y (m.run C.S C.K) s v (17+GridMul.cost C.S C.K (C.d l) C.m) ∧
      Changed C s v o x z ∧ o.Holds v C.q (A*B) := by
  have pairs : Inputs s (radix P n)
      [100,125,m.x,m.y,m.z,124,101,130,m.A.a,m.A.r,m.A.c,m.B.a,m.B.r,m.B.c,m.O.a,m.O.r,m.O.c]
      [C.d l,C.m,x,y,z,C.q,C.S.R^(C.d l)*C.q,C.scratch,g.a,g.r,g.c,h.a,h.r,h.c,o.a,o.r,o.c] := by
    simp only [Inputs]
    exact ⟨common.d,common.m,rx,ry,rz,common.q,common.size,common.scratch,ra.1,ra.2.1,
      ra.2.2,rb.1,rb.2.1,rb.2.2,ro.1,ro.2.1,ro.2.2,trivial⟩
  obtain ⟨v,ev,mv,sv,wv⟩ := feed_correct P X Y (d:=80) (by decide) (by simp) base pairs
  simp only [Written] at wv
  obtain ⟨vd,vm,vx,vy,vz,vp,vl,vu,ga,gr,gc,ha,hr,hc,oa,oir,oc,_⟩ := wv
  have args : GridMul.Args v C.S C.K (C.d l) C.m x y z g h o C.scratch :=
    ⟨vd,vm,vx,vy,vz,vp,vl,vu,⟨ga,gr,gc⟩,⟨ha,hr,hc⟩,oa,oir,oc⟩
  have st : Stable s v 96 := fun i hi => sv _ (by omega)
  obtain ⟨t,ht,w,ew,sw,fw,out⟩ := GridMul.mul_correct P X Y tape v (FM.base_keep base st) args room
    (A:=A) (B:=B) (by intro i j u hu;rw [mv];exact arrA i j u hu)
    (by intro i j u hu;rw [mv];exact arrB i j u hu)
  refine ⟨w,ev.seq (timed_of (GridMul.mul_det _ _) ew ht),
    ⟨fun j hj => (sw j (by omega)).trans (st j hj),?_⟩,out⟩
  intro j hj hs
  unfold Arena.work at cap
  exact (fw _ (by omega) hs).trans (congrFun mv _)

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurBank
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n x y z a l r j t R : ℕ} {s v : Data}
theorem Bank.row (b : Bank C R n a l s) (j : ℕ) (hj : j≤8) :
    (rowPins (110+j)).read s R (C.grid a j) :=
  ⟨b.ptr _ hj,b.col,b.total⟩

theorem Bank.zeros (b : Bank C R n a l s) (x y : ℕ) :
    C.zeros.Holds s C.q (0 : Matrix (Fin x) (Fin y) ℤ) := by
  intro i j
  simpa [Arena.zeros] using b.empty

theorem Bank.move (b : Bank C R n a l s) (st : Stable s v 96) (h : Code v C.q C.zero 0) :
    Bank C R n a l v :=
  ⟨FM.base_keep b.base st,⟨b.common.d.move st,b.common.m.move st,b.common.q.move st,
    b.common.size.move st,b.common.scratch.move st⟩,b.lo.move st,b.hi.move st,b.total.move st,
    b.blank.move st,b.short.move st,b.sh2.move st,b.narrow.move st,b.sh4.move st,b.col.move st,
    fun i hi => (b.ptr i hi).move st,b.zero.move st,h,b.cross.move st,b.trailing.move st,
    b.tr.move st,b.bl.move st,b.br.move st⟩

theorem Bank.next {g : Grid} (b : Bank C R n a l s) (f : Changed C s v g x y)
    (loc : Local C s v (a+t)) (lo : C.zero+C.q≤a) : Bank C R n a l v :=
  b.move f.stable (fun i hi => (loc.keep.2 _ (by omega)).trans (b.empty i hi))

theorem Arena.Room.sizes (h : C.Room R a r l) :
    C.q<R ∧ C.B<R ∧ C.width<R ∧ C.D<R ∧ C.m<R ∧ C.step<R ∧ l<R ∧ 8<R := by
  have step := h.fixed.step
  have := h.fixed.qpos
  have := h.ten
  have := h.space
  have := h.cap
  have := h.fixed.2.2.1
  have := h.dim
  have hm : C.m≤C.q := (Nat.lt_two_pow_self (n:=C.m)).le.trans
    (Nat.pow_le_pow_left h.fixed.1 C.m)
  have hw := Nat.mul_le_mul_right C.q (Nat.le_mul_of_pos_right C.D h.fixed.2.2.2.1)
  have hd := Nat.le_mul_of_pos_right C.D h.fixed.qpos
  unfold Arena.width
  omega

theorem Arena.Room.gridCap (h : C.Room R a r l) (j : ℕ) (hj : j≤8) :
    C.slot a j+C.step≤C.scratch := by
  have le := Nat.mul_le_mul_right C.step hj
  have := h.ten
  unfold Arena.slot
  omega

theorem Arena.Room.gridPtr (h : C.Room R a r l) (j : ℕ) (hj : j≤8) :
    C.slot a j+3<R := by
  have := h.gridCap j hj
  have := h.fixed.step
  have := h.space
  have := h.cap
  omega

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurOffsets
section
namespace XYSort.RAM.FP.Stack
open MS
structure Offsets (C : Arena) (R l : ℕ) (s : Data) : Prop where
  lo : Reads s R 102 (l/2)
  hi : Reads s R 103 (l-l/2)
  short : Reads s R 107 (C.q-2*C.b)
  sh2 : Reads s R 106 (2*C.b-1)
  narrow : Reads s R 109 (C.q-4*C.b)
  sh4 : Reads s R 108 (4*C.b-1)

variable {C : Arena} {n a l r t R : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def Unaltered (s z : Data) (i j : ℕ) :=
  ∀ k, k < 2 ∨ k=9 ∨ 97≤k ∧ (k < i ∨ j<k) → z.reg k=s.reg k

private theorem subtract {x y R : ℕ} (h : y≤x) (cap : x<R) :
    (x+R-y)%R=x-y := by
  rw [show x+R-y=x-y+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

include tape in
theorem offset_prepare (room : C.Room (radix P n) a r l) (entry : Enter C n s a l t) (hb : 0<C.b) :
    ∃ z, Timed P X Y (straight offsetOps) s z 8 ∧ Unaltered s z 102 109 ∧ z.mem=s.mem ∧
      Offsets C (radix P n) l z := by
  let z := calculate P X Y tape s offsetOps
  have ez : Exec P X Y tape (straight offsetOps) s 8 z := straight_exec P X Y _ _ _
  obtain ⟨q,_,_,_,_,_,len,_⟩ := room.sizes
  have wide := room.fixed.2.2.1
  have len' : s.reg 122=l := entry.cur.2.2
  have f := entry.ready
  have h1 : 2*C.b<radix P n := by omega
  have h2 : 4*C.b<radix P n := by omega
  have vals : z.reg 102=l/2 ∧ z.reg 103=l-l/2 ∧ z.reg 106=2*C.b-1 ∧
      z.reg 107=C.q-2*C.b ∧ z.reg 108=4*C.b-1 ∧ z.reg 109=C.q-4*C.b := by
    simp (config := {decide := true}) only [z,offsetOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,len',f.two,f.bits,f.precision,f.base.2.1,
      Nat.mod_eq_of_lt (show l/2<radix P n by omega),subtract (by omega : l/2≤l) len,
      show C.b+C.b=2*C.b by omega,show 2*C.b+2*C.b=4*C.b by omega,
      Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,subtract (by omega : 1≤2*C.b) h1,
      subtract (by omega : 1≤4*C.b) h2,subtract (by omega : 2*C.b≤C.q) q,
      subtract (by omega : 4*C.b≤C.q) q,and_self]
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := vals
  refine ⟨z,timed_of (by rfl) ez le_rfl,?_,rfl,
    ⟨⟨by decide,v1,by omega⟩,⟨by decide,v2,by omega⟩,⟨by decide,v4,by omega⟩,
      ⟨by decide,v3,by omega⟩,⟨by decide,v6,by omega⟩,⟨by decide,v5,by omega⟩⟩⟩
  intro i hi
  simp only [z,offsetOps,calculate,Prim.eval,Data.write,if_neg (show i≠2 by omega),
    if_neg (show i≠3 by omega),if_neg (show i≠102 by omega),if_neg (show i≠103 by omega),
    if_neg (show i≠106 by omega),if_neg (show i≠107 by omega),if_neg (show i≠108 by omega),
    if_neg (show i≠109 by omega)]

set_option maxHeartbeats 700000 in
include tape in
theorem pointer_prepare (room : C.Room (radix P n) a r l) (entry : Enter C n s a l t) :
    ∃ z, Timed P X Y (straight pointerOps) s z 10 ∧ Unaltered s z 110 118 ∧ z.mem=s.mem ∧
      ∀ j, j≤8 → Reads z (radix P n) (110+j) (C.slot a j+3) := by
  let z := calculate P X Y tape s pointerOps
  have ez : Exec P X Y tape (straight pointerOps) s 10 z := straight_exec P X Y _ _ _
  have ha : s.reg 121=a := entry.cur.2.1
  have fit := room.gridPtr
  have big : 3<radix P n := by have := fit 0 (by decide);omega
  have first : a+3=C.slot a 0+3 := by simp [Arena.slot]
  have nxt (i : ℕ) : C.slot a i+3+C.step=C.slot a (i+1)+3 := by rw [Arena.slot_succ];omega
  refine ⟨z,timed_of (by rfl) ez le_rfl,?_,rfl,?_⟩
  · intro i hi
    simp only [z,pointerOps,calculate,Prim.eval,Data.write,if_neg (show i≠2 by omega),
      if_neg (show i≠110 by omega),if_neg (show i≠111 by omega),if_neg (show i≠112 by omega),
      if_neg (show i≠113 by omega),if_neg (show i≠114 by omega),if_neg (show i≠115 by omega),
      if_neg (show i≠116 by omega),if_neg (show i≠117 by omega),if_neg (show i≠118 by omega)]
  intro j hj
  refine ⟨by omega,?_,fit _ hj⟩
  interval_cases j <;>
    simp (config := {decide := true}) only [z,pointerOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ha,entry.ready.delta,Nat.mod_eq_of_lt big,first,nxt,
      Nat.mod_eq_of_lt (fit 0 (by decide)),Nat.mod_eq_of_lt (fit 1 (by decide)),
      Nat.mod_eq_of_lt (fit 2 (by decide)),Nat.mod_eq_of_lt (fit 3 (by decide)),
      Nat.mod_eq_of_lt (fit 4 (by decide)),Nat.mod_eq_of_lt (fit 5 (by decide)),
      Nat.mod_eq_of_lt (fit 6 (by decide)),Nat.mod_eq_of_lt (fit 7 (by decide)),
      Nat.mod_eq_of_lt (fit 8 (by decide))]

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurSetup
section
namespace XYSort.RAM.FP.Stack
open MS XYSort.Fast
variable {C : Arena} {n a l r t R : ℕ} {s z : Data}
theorem Enter.regs (h : Enter C n s a l t) (st : Stable s z 119) (mem : z.mem=s.mem) :
    Enter C n z a l t :=
  ⟨h.ready.keep (fun _ _ => st _ (by omega)) (fun _ _ => congrFun mem _),
    (st _ (by decide)).trans h.cur.1,(st _ (by decide)).trans h.cur.2.1,
    (st _ (by decide)).trans h.cur.2.2⟩

theorem Arena.Room.tiles (room : C.Room R a r l) (j : ℕ) (hj : j≤8) :
    C.slot a j+3+l/2*C.width+l/2*C.q<R := by
  have step := room.fixed.step
  have := room.dim
  have := room.gridCap j hj
  have := room.cap
  have := room.space
  have top : l/2*C.D+l/2≤C.D*C.D := by
    have u := Nat.mul_le_mul_right C.D (show l/2+1≤C.D by have := room.pos;omega)
    rw [Nat.succ_mul] at u
    omega
  have v := Nat.mul_le_mul_right C.q top
  rw [add_mul,mul_assoc] at v
  unfold Arena.width
  omega

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem tile_prepare (room : C.Room (radix P n) a r l) (entry : Enter C n s a l t)
    (offs : Offsets C (radix P n) l s)
    (ptr : ∀ j, j≤8 → Reads s (radix P n) (110+j) (C.slot a j+3))
    (d : Reads s (radix P n) 100 (C.d l))
    (area : Reads s (radix P n) 101 (C.S.R^(C.d l)*C.q)) :
    ∃ z, Timed P X Y (straight tileOps) s z 7 ∧ Stable s z 119 ∧ z.mem=s.mem ∧
      Bank C (radix P n) n a l z := by
  let z := calculate P X Y tape s tileOps
  have ez : Exec P X Y tape (straight tileOps) s 7 z := straight_exec P X Y _ _ _
  have stable (j : ℕ) (hj : j<2 ∨ j=9 ∨ 100≤j ∧ (j<104 ∨ 105<j)) : z.reg j=s.reg j := by
    simp only [z,tileOps,calculate,Prim.eval,Data.write,if_neg (show j≠2 by omega),
      if_neg (show j≠3 by omega),if_neg (show j≠97 by omega),if_neg (show j≠98 by omega),
      if_neg (show j≠99 by omega),if_neg (show j≠104 by omega),if_neg (show j≠105 by omega)]
  have st : Stable s z 119 := fun _ _ => stable _ (by omega)
  have f := entry.ready
  have ready := (entry.regs st (show z.mem=s.mem by rfl)).ready
  have low := room.tiles 0 (by decide)
  have high := room.tiles 1 (by decide)
  have p0 : s.reg 110=C.slot a 0+3 := (ptr _ (by decide : 0≤8)).2.1
  have p1 : s.reg 111=C.slot a 1+3 := (ptr _ (by decide : 1≤8)).2.1
  have tr : C.slot a 1+3+l/2*C.q<radix P n := by omega
  have bl : C.slot a 1+3+l/2*C.width<radix P n := by omega
  have cr : C.slot a 0+3+l/2*C.q<radix P n := by omega
  have rev : C.slot a 0+3+l/2*C.q+l/2*C.width<radix P n := by omega
  have vals : z.reg 97=C.slot a 0+3+l/2*C.q ∧
      z.reg 98=C.slot a 0+3+l/2*C.width+l/2*C.q ∧
      z.reg 99=C.slot a 1+3+l/2*C.q ∧ z.reg 104=C.slot a 1+3+l/2*C.width ∧
      z.reg 105=C.slot a 1+3+l/2*C.width+l/2*C.q := by
    simp (config := {decide := true}) only [z,tileOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,f.precision,f.width,offs.lo.2.1,p0,p1,Nat.mod_eq_of_lt cr,
      Nat.mod_eq_of_lt tr,Nat.mod_eq_of_lt bl,Nat.mod_eq_of_lt high,Nat.mod_eq_of_lt rev,
      Nat.mod_eq_of_lt (show l/2*C.q<radix P n by omega),
      Nat.mod_eq_of_lt (show l/2*C.width<radix P n by omega),true_and,and_true]
    omega
  obtain ⟨q,_,wd,_,m,_,_,big⟩ := room.sizes
  have hz := room.lo
  have := room.ten
  have := room.space
  have := room.cap
  have zero : Reads z (radix P n) 9 0 := ⟨by decide,ready.base.2.2,by omega⟩
  have col : Reads z (radix P n) 131 C.width := ⟨by decide,ready.width,wd⟩
  have prec : Reads z (radix P n) 124 C.q := ⟨by decide,ready.precision,q⟩
  have rd {j v : ℕ} (h : Reads s (radix P n) j v) (hj : 100≤j ∧ (j<104 ∨ 105<j)) :
      Reads z (radix P n) j v := ⟨h.1,(stable _ (by omega)).trans h.2.1,h.2.2⟩
  obtain ⟨v1,v2,v3,v4,v5⟩ := vals
  refine ⟨z,timed_of (by rfl) ez le_rfl,st,rfl,⟨ready.base,
    ⟨rd d (by decide),⟨by decide,ready.exp,m⟩,prec,rd area (by decide),
      ⟨by decide,ready.scratch,by omega⟩⟩,rd offs.lo (by decide),rd offs.hi (by decide),prec,zero,
    rd offs.short (by decide),rd offs.sh2 (by decide),rd offs.narrow (by decide),rd offs.sh4 (by decide),
    col,fun i hi => rd (ptr _ hi) (by omega),⟨⟨by decide,ready.zero,by change C.zero<radix P n;omega⟩,zero,zero⟩,ready.empty,
    ⟨⟨by decide,v1,cr⟩,col,prec⟩,⟨⟨by decide,v2,low⟩,col,prec⟩,⟨⟨by decide,v3,tr⟩,col,prec⟩,
    ⟨⟨by decide,v4,bl⟩,col,prec⟩,⟨⟨by decide,v5,high⟩,col,prec⟩⟩⟩

include tape in
theorem prepare_correct (room : C.Room (radix P n) a r l) (entry : Enter C n s a l t) (hb : 0<C.b) :
    ∃ z, Timed P X Y (prepare C.S) s z (GridMul.measureCost (C.d l)+25) ∧
      Stable s z 119 ∧ z.mem=s.mem ∧ Bank C (radix P n) n a l z := by
  have cap := room.cap
  have fit := room.ok.2
  unfold Arena.work GridMul.size at fit
  have area : C.S.R^(C.d l)*C.q<radix P n := by unfold Arena.q;omega
  have hd := room.ok.1.hd
  have hR : 2≤C.S.R := by
    have := C.S.hn
    exact (this.trans (Nat.le_mul_of_pos_left _ (by omega))).trans C.S.width
  have dp := (Nat.lt_two_pow_self (n:=C.d l)).trans_le
    ((Nat.pow_le_pow_left hR _).trans (Nat.le_mul_of_pos_right _ room.fixed.qpos))
  obtain ⟨u,eu,mu,su,ud,ua⟩ := GridMul.measure_correct P X Y tape s C.S entry.ready.base
    room.pos room.fixed.qpos (show C.S.R^Fast.depth C.S.n l*C.q<radix P n from area)
    entry.cur.2.2 entry.ready.precision
  have eu' := entry.regs (z:=u) (fun _ _ => su _ (by omega)) mu
  obtain ⟨v,ev,sv,mv,off⟩ := offset_prepare P X Y tape u room eu' hb
  have ev' := eu'.regs (z:=v) (fun _ _ => sv _ (by omega)) mv
  obtain ⟨w,ew,sw,mw,ptr⟩ := pointer_prepare P X Y tape v room ev'
  have ew' := ev'.regs (z:=w) (fun _ _ => sw _ (by omega)) mw
  have rd {j m : ℕ} (h : Reads v (radix P n) j m) (hj : 102≤j ∧ j≤109) :
      Reads w (radix P n) j m := ⟨h.1,(sw _ (by omega)).trans h.2.1,h.2.2⟩
  have wo : Offsets C (radix P n) l w :=
    ⟨rd off.lo (by decide),rd off.hi (by decide),rd off.short (by decide),
      rd off.sh2 (by decide),rd off.narrow (by decide),rd off.sh4 (by decide)⟩
  obtain ⟨z,ez,sz,mz,bank⟩ := tile_prepare P X Y tape w room ew' wo ptr
    ⟨by decide,(sw _ (by decide)).trans ((sv _ (by decide)).trans ud),dp.trans area⟩
    ⟨by decide,(sw _ (by decide)).trans ((sv _ (by decide)).trans ua),area⟩
  exact ⟨z,(timed_of (GridMul.measure_det _) eu le_rfl).seq (ev.seq (ew.seq ez)),
    fun i hi => (sz i hi).trans ((sw i (by omega)).trans ((sv i (by omega)).trans
      (su i (by omega)))),mz.trans (mw.trans (mv.trans mu)),bank⟩

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurSlots
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n x y z a l r i j k R t w : ℕ} {g h o : Grid} {s v : Data}
structure InSlot (C : Arena) (a j : ℕ) (g : Grid) (x y : ℕ) : Prop where
  index : j≤8
  low : ∀ (i : Fin x) (k : Fin y), C.slot a j+3≤g.atCell i k
  high : ∀ (i : Fin x) (k : Fin y), g.atCell i k+C.q≤C.slot a j+C.step
  free : g.Free x y C.q

def Disjoint (C : Arena) (g : Grid) (x y : ℕ) (h : Grid) (z w : ℕ) :=
  ∀ (i : Fin x) (j : Fin y) (i' : Fin z) (j' : Fin w),
    Apart (g.atCell i j) C.q (h.atCell i' j') C.q

theorem InSlot.disjoint (f : InSlot C a i g x y) (f' : InSlot C a j h z w) (ne : i≠j) :
    Disjoint C g x y h z w := by
  intro m u t v
  have le := f.high m u
  have le' := f'.high t v
  have lo := f.low m u
  have lo' := f'.low t v
  rcases lt_or_gt_of_ne ne with lt|lt
  · have := C.slot_lt a lt
    left;omega
  · have := C.slot_lt a lt
    right;omega

theorem InSlot.transpose (f : InSlot C a i g x y) : InSlot C a i g.transpose y x := by
  have eq (b : Fin y) (k : Fin x) : g.transpose.atCell b k=g.atCell k b := by
    simp only [Grid.transpose,Grid.atCell,add_right_comm]
  refine ⟨f.index,fun b k => (f.low k b).trans_eq (eq b k).symm,?_,?_⟩
  · intro b k
    rw [eq]
    exact f.high k b
  · intro u b u' b' ne
    change Apart (g.transpose.atCell u b) C.q (g.transpose.atCell u' b') C.q
    rw [eq,eq]
    apply f.free
    intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ne rfl

theorem InSlot.below (f : InSlot C a j g x y) (room : C.Room R a r l)
    (i : Fin x) (k : Fin y) : g.atCell i k+C.q≤C.scratch :=
  (f.high i k).trans (room.gridCap _ f.index)

theorem InSlot.low_base (f : InSlot C a j g x y) (i : Fin x) (k : Fin y) :
    a+3≤g.atCell i k := by
  have := f.low i k
  unfold Arena.slot at this
  omega

theorem InSlot.zeros (f : InSlot C a j g x y) (room : C.Room R a r l) :
    C.zeros.Separate g x y C.q := by
  intro i k i' k'
  have := f.low_base i' k'
  have := room.lo
  left
  simpa only [Arena.zeros,Grid.atCell,mul_zero,add_zero] using
    (show C.zero+C.q≤g.atCell i' k' by omega)

theorem InSlot.fits (f : InSlot C a j g x y) (room : C.Room R a r l) :
    g.Room x y C.q R :=
  fun i k => (f.below room i k).trans_lt (room.space.trans_lt room.cap)

theorem InSlot.limit {p : Pins} (f : InSlot C a j g x y) (room : C.Room R a r l)
    (rd : p.read s R g) : GridMul.Below g x y C.q C.scratch R :=
  ⟨rd.2.1.2.2,rd.2.2.2.2,f.below room⟩

theorem InSlot.locality (f : InSlot C a j g x y) (room : C.Room R a r l)
    (ch : Changed C s v g x y) : Local C s v (a+3) := by
  have := room.ten
  have := room.fixed.step
  exact ch.keep (by omega) f.low_base (fun i k => (f.below room i k).trans room.space)

theorem InSlot.preserve {M : Matrix (Fin x) (Fin y) ℤ}
    (f : InSlot C a i g x y) (f' : InSlot C a j h z w)
    (room : C.Room R a r l) (ne : i≠j) (ch : Changed C s v h z w)
    (arr : g.Holds s C.q M) : g.Holds v C.q M :=
  ch.holds arr (f.below room) (f.disjoint f' ne)

theorem Arena.Room.row (room : C.Room R a r l) (j : ℕ) (hj : j≤8) (hx : x≤l) (hy : y≤l) :
    InSlot C a j (C.grid a j) x y := by
  have f := Arena.grid_bounds room.fixed a j (hx.trans room.dim) (hy.trans room.dim)
  exact ⟨hj,fun i k => (f i k).1,fun i k => (f i k).2,
    Grid.row_free _ _ _ (hy.trans room.dim)⟩

theorem InSlot.restrict (f : InSlot C a j g x y) {x' y' : ℕ}
    (u : Fin x' → Fin x) (v : Fin y' → Fin y)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (eq : ∀ i k, h.atCell i k = g.atCell (u i) (v k)) : InSlot C a j h x' y' := by
  refine ⟨f.index,fun i k => (f.low _ _).trans_eq (eq i k).symm,?_,?_⟩
  · intro i k
    rw [eq]
    exact f.high _ _
  · intro i k i' k' ne
    change Apart (h.atCell i k) C.q (h.atCell i' k') C.q
    rw [eq,eq]
    apply f.free
    intro he
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
    exact ne (Prod.ext (hu e₁) (hv e₂))

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurActions
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n x y z a l r i j k R t w p m : ℕ} {g h o : Grid} {s v : Data}
structure Axis (l x : ℕ) : Prop where
  pos : 0<x
  dim : x≤l

theorem Arena.Room.zeros (room : C.Room R a r l) (x y : ℕ) : C.zeros.Room x y C.q R := by
  intro i j
  have := room.ten
  have := room.space
  have := room.cap
  have := room.lo
  simp only [Arena.zeros,mul_zero,add_zero]
  omega

theorem Arena.Room.map_args {u : Update} (room : C.Room R a r l)
    (xok : Axis l x) (yok : Axis l y) (prec : u.valid C.q p m) (hk : m<R)
    (ga : g.Room x y C.q R) (ha : h.Room x y C.q R) (out : InSlot C a k o x y)
    (sg : g.Separate o x y C.q) (sh : h.Separate o x y C.q) :
    u.Room x y C.q p m g h o R := by
  have lim := room.ten
  have := room.fixed.step
  have := room.space
  have := room.cap
  have := Nat.mul_le_mul (xok.dim.trans room.dim) (yok.dim.trans room.dim)
  have := Nat.le_mul_of_pos_right (C.D*C.D) room.fixed.qpos
  exact ⟨xok.pos,yok.pos,prec,by omega,hk,by omega,ga,ha,out.fits room,out.free,sg,sh⟩

theorem Update_bound (C : Arena) (hx : Axis l x) (hy : Axis l y) :
    15+Update.cost x y C.q≤mapTime C l := by
  unfold Update.cost mapTime
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hx.dim hy.dim)) _) _) _

theorem Arena.Room.mul_args {A B O : Pins} (room : C.Room R a r l)
    (xok : Axis l x) (yok : Axis l y) (zok : Axis l z)
    (ga : InSlot C a i g x y) (ha : InSlot C a j h y z) (out : InSlot C a k o x z)
    (ra : A.read s R g) (rb : B.read s R h) (ro : O.read s R o) :
    GridMul.Room C.S C.K (C.d l) C.m x y z g h o C.scratch R := by
  have dim := (Fast.depth_bounds C.S.hn room.pos).2.1
  exact ⟨room.ok.1,xok.pos,yok.pos,zok.pos,xok.dim.trans dim,yok.dim.trans dim,zok.dim.trans dim,
    ga.limit room ra,ha.limit room rb,out.limit room ro,out.free,room.ok.2.trans_lt room.cap⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem product (pins : MulPins) {A : Matrix (Fin x) (Fin y) ℤ}
    {B : Matrix (Fin y) (Fin z) ℤ} (room : C.Room (radix P n) a r l)
    (b : Bank C (radix P n) n a l s)
    (xok : Axis l x) (yok : Axis l y) (zok : Axis l z)
    (ga : InSlot C a i g x y) (ha : InSlot C a j h y z) (out : InSlot C a k o x z)
    (rx : Reads s (radix P n) pins.x x) (ry : Reads s (radix P n) pins.y y)
    (rz : Reads s (radix P n) pins.z z)
    (ra : pins.A.read s (radix P n) g) (rb : pins.B.read s (radix P n) h)
    (ro : pins.O.read s (radix P n) o)
    (arrA : g.Holds s C.q A) (arrB : h.Holds s C.q B) :
    ∃ v, Timed P X Y (pins.run C.S C.K) s v (mulTime C l) ∧ Changed C s v o x z ∧
      Local C s v (a+3) ∧ Bank C (radix P n) n a l v ∧ o.Holds v C.q (A*B) := by
  obtain ⟨v,ev,fv,res⟩ := MulPins.correct P X Y tape s pins b.base b.common rx ry rz ra rb ro
    (room.mul_args xok yok zok ga ha out ra rb ro) room.ok.2 arrA arrB
  have loc := out.locality room fv
  exact ⟨v,ev,fv,loc,b.next fv loc room.lo,res⟩

include tape in
theorem update (pins : MapPins) {u : Update} {A B O : Matrix (Fin x) (Fin y) ℤ}
    (room : C.Room (radix P n) a r l) (b : Bank C (radix P n) n a l s)
    (xok : Axis l x) (yok : Axis l y)
    (ga : g.Room x y C.q (radix P n)) (ha : h.Room x y C.q (radix P n))
    (out : InSlot C a k o x y) (sg : g.Separate o x y C.q) (sh : h.Separate o x y C.q)
    (prec : u.valid C.q p m)
    (rp : Reads s (radix P n) pins.p p) (rk : Reads s (radix P n) pins.k m)
    (rx : Reads s (radix P n) pins.x x) (ry : Reads s (radix P n) pins.y y)
    (ra : pins.A.read s (radix P n) g) (rb : pins.B.read s (radix P n) h)
    (ro : pins.O.read s (radix P n) o)
    (arrA : g.Holds s C.q A) (arrB : h.Holds s C.q B) (spec : u.Computes p m A B O) :
    ∃ v, Timed P X Y (pins.run u) s v (mapTime C l) ∧ Changed C s v o x y ∧
      Local C s v (a+3) ∧ Bank C (radix P n) n a l v ∧ o.Holds v C.q O := by
  obtain ⟨v,ev,fv,res⟩ := MapPins.correct P X Y tape s pins b.base rp rk rx ry ra rb ro
    (room.map_args xok yok prec rk.2.2 ga ha out sg sh) arrA arrB spec
  have loc := out.locality room fv
  exact ⟨v,ev.weaken (Update_bound C xok yok),fv,loc,b.next fv loc room.lo,res⟩

theorem carry {i : ℕ} {M : Matrix (Fin x) (Fin y) ℤ} (mem : v.mem=s.mem)
    (arr : g.Holds s i M) : g.Holds v i M :=
  fun u j h hh => (congrFun mem _).trans (arr u j h hh)

end XYSort.RAM.FP.Stack
end

-- Solutions.WLSBoard
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {C : Arena} {n a l i j k p r u v : ℕ} {s z : Data} {R : ℕ} {A B O : SquareZ l}
structure Write (C : Arena) (R n a l k : ℕ) (s z : Data) : Prop where
  slot : k≤8
  ch : Changed C s z (C.grid a k) l l
  loc : Local C s z (a+3)
  after : Board C R n a l z

theorem Board.cell (b : Board C R n a l s) (j : ℕ) (hj : j≤8) : InSlot C a j (C.grid a j) l l :=
  b.room.row j hj (le_refl l) (le_refl l)

theorem Board.read (b : Board C R n a l s) : Reads s R 122 l :=
  ⟨by decide,b.entry.cur.2.2,b.room.sizes.2.2.2.2.2.2.1⟩

theorem Write.other (f : Write C R n a l k s z) (hi : i≤8) (ne : i≠k)
    (old : Holds C a i s A) : Holds C a i z A :=
  (f.after.cell _ hi).preserve (f.after.cell _ f.slot) f.after.room ne f.ch old

theorem Board.write (b : Board C R n a l s) (hk : k≤8) (ch : Changed C s z (C.grid a k) l l)
    (loc : Local C s z (a+3)) (bank : Bank C R n a l z) : Write C R n a l k s z :=
  ⟨hk,ch,loc,⟨b.room,b.entry.move loc (by have := b.room.lo;omega),bank,
    (ch.stable _ (by decide)).trans b.pos⟩⟩

def view (g : Grid) (trans : Bool) := if trans then g.transpose else g

def orient (A : SquareZ l) (trans : Bool) := if trans then Aᵀ else A

theorem Board.viewCell (b : Board C R n a l s) (j : ℕ) (hj : j≤8) (trans : Bool) :
    InSlot C a j (view (C.grid a j) trans) l l := by
  cases trans
  · exact b.cell _ hj
  · exact (b.cell _ hj).transpose

theorem Board.viewPin (b : Board C R n a l s) (j : ℕ) (hj : j≤8) (trans : Bool) :
    (pins j trans).read s R (view (C.grid a j) trans) := by
  cases trans
  · exact b.bank.row _ hj
  · exact (b.bank.row _ hj).transpose

theorem view_hold (arr : Holds C a i s A) (trans : Bool) :
    (view (C.grid a i) trans).Holds s C.q (orient A trans) := by
  cases trans
  · exact arr
  · exact arr.transpose

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem product (b : Board C (radix P n) n a l s) (i j k : ℕ) (x y : Bool)
    (hi : i≤8) (hj : j≤8) (hk : k≤8) (arrA : Holds C a i s A) (arrB : Holds C a j s B) :
    ∃ z, Timed P X Y ((prodPins i j k x y).run C.S C.K) s z (mulTime C l) ∧
      Write C (radix P n) n a l k s z ∧ Holds C a k z (orient A x * orient B y) := by
  have axis : Axis l l := ⟨b.room.pos,le_rfl⟩
  obtain ⟨z,ez,fz,lz,bz,out⟩ := Stack.product P X Y tape s (prodPins i j k x y) b.room b.bank
    axis axis axis (b.viewCell i hi x) (b.viewCell j hj y) (b.cell _ hk) b.read b.read b.read
    (b.viewPin i hi x) (b.viewPin j hj y) (b.bank.row _ hk) (view_hold arrA x) (view_hold arrB y)
  exact ⟨z,ez,b.write hk fz lz bz,out⟩

include tape in
theorem binary (b : Board C (radix P n) n a l s) (i j k : ℕ) (x y sub : Bool)
    (hi : i≤8) (hj : j≤8) (hk : k≤8) (ne : i≠k) (ne' : j≠k)
    (arrA : Holds C a i s A) (arrB : Holds C a j s B) :
    let u := if sub then Update.sub else Update.add
    let M := if sub then orient A x - orient B y else orient A x + orient B y
    ∃ z, Timed P X Y ((sumPins i j k x y).run u) s z (mapTime C l) ∧
      Write C (radix P n) n a l k s z ∧ Holds C a k z M := by
  let u := if sub then Update.sub else Update.add
  let M := if sub then orient A x - orient B y else orient A x + orient B y
  have axis : Axis l l := ⟨b.room.pos,le_rfl⟩
  have valid : u.valid C.q C.q 0 := by cases sub <;> exact ⟨b.room.fixed.qpos,rfl⟩
  have spec : u.Computes C.q 0 (orient A x) (orient B y) M := by
    intro i j
    cases sub <;> simp [M,u,Update.value]
  have I := b.viewCell i hi x
  have J := b.viewCell j hj y
  have K := b.cell k hk
  obtain ⟨z,ez,fz,lz,bz,out⟩ := Stack.update P X Y tape s (sumPins i j k x y) b.room b.bank
    axis axis (I.fits b.room) (J.fits b.room) K (I.disjoint K ne) (J.disjoint K ne') valid
    b.bank.total b.bank.blank b.read b.read (b.viewPin i hi x) (b.viewPin j hj y)
    (b.bank.row _ hk) (view_hold arrA x) (view_hold arrB y) spec
  exact ⟨z,ez,b.write hk fz lz bz,out⟩

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSResize
section
namespace XYSort.RAM.FP.WLS
open Stack MS
noncomputable section
variable {n a l q R : ℕ} {C : Arena} {M : SquareZ q} {s z : Data}
theorem smaller (room : C.Room R a (Schur.depth l+2) l) (hq : 0<q) (le : q≤l) :
    C.Room R a (Schur.depth q+2) q := by
  refine ⟨room.fixed,hq,le.trans room.dim,room.lo,?_⟩
  have dep : Schur.depth q≤Schur.depth l := Nat.clog_mono_right 2 le
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) room.hi

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem resize_correct {src : ℕ} (source : s.reg src=q)
    (b : Board C (radix P n) n a l s) (hb : 0<C.b)
    (room : C.Room (radix P n) a (Schur.depth q+2) q) :
    ∃ z, Timed P X Y (resize C.S src) s z (1+setupTime C q) ∧ Stable s z 122 ∧
      z.mem=s.mem ∧ Board C (radix P n) n a q z := by
  let v := s.write (radix P n) 122 (s.reg src+s.reg 9)
  have ev : Timed P X Y (.bin 122 .add src 9) s v 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have st : Stable s v 122 := fun _ _ => if_neg (by omega)
  have vq : v.reg 122=q := by
    simp [v,Data.write,source,b.bank.base.2.2,Nat.mod_eq_of_lt room.sizes.2.2.2.2.2.2.1]
  have ent : Enter C n v a q 0 :=
    ⟨b.entry.ready.keep st (fun _ _ => rfl),b.entry.cur.1,b.entry.cur.2.1,vq⟩
  obtain ⟨z,ez,sz,mz,bz⟩ := prepare_correct P X Y tape v room ent hb
  have stable : Stable s z 122 := fun _ h => (sz _ (by omega)).trans (st _ h)
  exact ⟨z,ev.seq ez,stable,mz,room,ent.regs sz mz,bz,(stable _ (by decide)).trans b.pos⟩

end
end XYSort.RAM.FP.WLS
end

-- Solutions.GramCopy
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch
noncomputable section
variable {C : Arena} {n a k l j x y r t d b i R : ℕ} {s z : Data} {g : Grid} {A : SquareZ l}
theorem whole (room : C.Room R a r l) (hj : j≤8) (hd : d ≤ C.D) :
    InSlot C a j (C.grid a j) d d :=
  ({room with dim := le_refl C.D, pos := room.pos.trans_le room.dim} :
    C.Room R a r C.D).row j hj hd hd

theorem trail_offset (g : Grid) (hi : i+l=d) (u v : Fin l) :
    (g.corner i).atCell u v=g.atCell (trail hi u) (trail hi v) := by
  simp only [Grid.atCell,Grid.corner,Grid.right,Grid.bottom,trail,add_mul];omega

theorem tailGrid (hi : i+l=d) {M : SquareZ d} (arr : g.Holds s C.q M) :
    (g.corner i).Holds s C.q (M.submatrix (trail hi) (trail hi)) := by
  intro u v
  change Code s C.q ((g.corner i).atCell u v) (M (trail hi u) (trail hi v))
  rw [trail_offset _ hi]
  exact arr _ _

theorem WLSWriteCarry {d : ℕ} {Z : SquareZ d} (f : WLS.Write C R n a l j s z)
    (hi : i≤8) (ne : i≠j) (hd : d≤C.D) (arr : Holds C a i s Z) : Holds C a i z Z :=
  (whole f.after.room hi hd).preserve (f.after.cell _ f.slot) f.after.room ne f.ch arr

theorem beforeSlot (room : C.Room R a r l) (keep : C.Keep s z (C.slot a j))
    (hi : i<j) (hi' : i≤8) (hd : d≤C.D) {Z : SquareZ d} (arr : Holds C a i s Z) :
    Holds C a i z Z := by
  intro u v m hm
  have bound := (whole room hi' hd).high u v
  unfold Grid.atCell at bound
  have := C.slot_lt a hi
  exact (keep.2 _ (Or.inl (by omega))).trans (arr u v m hm)

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem copy_run {src dest : ℕ} (b : Board C (radix P n) n a l s)
    (hd : dest≤8) (ne : j≠dest)
    (cell : InSlot C a j g l l) (pin : (rowPins src).read s (radix P n) g)
    (arr : g.Holds s C.q A) :
    ∃ z, Timed P X Y (copy src dest) s z (mapTime C l) ∧
      WLS.Write C (radix P n) n a l dest s z ∧ Holds C a dest z A := by
  have axis : Axis l l := ⟨b.room.pos,le_rfl⟩
  have out := b.cell _ hd
  obtain ⟨z,ez,ch,loc,bz,res⟩ := Stack.update P X Y tape s (copyPins src dest)
    b.room b.bank axis axis (cell.fits b.room) (b.room.zeros _ _) out
    (cell.disjoint out ne) (out.zeros b.room) ⟨b.room.fixed.qpos,rfl⟩ b.bank.total b.bank.blank
    b.read b.read pin b.bank.zero (b.bank.row _ hd) arr (b.bank.zeros _ _) (copy_update _ A)
  exact ⟨z,ez,b.write hd ch loc bz,res⟩

include tape in
theorem copy_slot (b : Board C (radix P n) n a l s) (hi : i≤8) (hj : j≤8)
    (ne : i≠j) (arr : Holds C a i s A) :
    ∃ z, Timed P X Y (copy (110+i) j) s z (mapTime C l) ∧
      WLS.Write C (radix P n) n a l j s z ∧ Holds C a j z A :=
  copy_run P X Y tape s b hj ne (b.cell _ hi) (b.bank.row _ hi) arr

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramInvert
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C : Arena} {n a k l j x y r t d h i R : ℕ} {s z : Data} {g : Grid} {A : SquareZ l}
theorem inverse_spec (pos : 0<l) (hl : l≤C.D) (hj : j≤h+1) (prec : C.b=bits C.D h)
    (cert : Certified (decode C.b A) j) :
    Window C.b (Schur.depth l) A ∧
    Estimate (decode C.b A) (recurseZ C.b (Schur.depth l) l A) h C.b := by
  have eq : C.b = Schur.dyadicBits l (accuracy h) j C.b :=
    prec.trans ((bits_eq hl hj).trans (by rw [prec]))
  have w : Window C.b (Schur.depth l) A := by
    rw [eq] at cert ⊢
    exact window_root _ _ _ pos cert.pd cert.norm cert.inv
  have he : decode C.b (recurseZ C.b (Schur.depth l) l A) =
      Schur.solve (accuracy h) j C.b (decode C.b A) := by
    rw [decode_recurse w.1]
    unfold Schur.solve
    rw [← eq]
  have ok := Schur.solve_bound (accuracy h) j C.b _ cert.pd cert.norm cert.inv
  rw [← he] at ok
  exact ⟨w,ok.1,ok.2⟩

theorem Write_low {v : Data} (f : Write C R n a l 7 s v)
    (keep : C.Keep v z (C.slot a 7)) : C.Keep s z (C.slot a 7) := by
  have rm := f.after.room
  have low := f.after.cell 7 (by decide)
  have pre : C.Keep s v (C.slot a 7) :=
    (f.ch.keep ((Nat.le_add_right _ _).trans (rm.gridCap 7 (by decide)))
      (fun i j => (Nat.le_add_right _ _).trans (low.low i j))
      (fun i j => (low.below rm i j).trans rm.space)).keep
  exact ⟨fun j hj => (keep.1 j hj).trans (pre.1 j hj),
    fun j hj => (keep.2 j hj).trans (pre.2 j hj)⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem launch_run {src : ℕ} (board : Board C (radix P n) n a l s) (ne : i≠7)
    (cell : InSlot C a i g l l) (pin : (rowPins src).read s (radix P n) g)
    (arr : g.Holds s C.q A) (hj : j≤h+1) (prec : C.b=bits C.D h)
    (cert : Certified (decode C.b A) j) :
    ∃ z, Timed P X Y (launch C.S C.K src) s z (launchCost C l) ∧ C.Keep s z (C.slot a 7) ∧
      Board C (radix P n) n a l z ∧ ∃ N : SquareZ l, Holds C a 8 z N ∧
      Estimate (decode C.b A) N h C.b := by
  obtain ⟨w,he⟩ := inverse_spec board.room.pos board.room.dim hj prec cert
  obtain ⟨v,ev,wr,av⟩ := copy_run P X Y tape s board (by decide : 7≤8) ne cell pin arr
  obtain ⟨z,ez,keep,bz,out⟩ := invert_correct P X Y tape v wr.after w av
  exact ⟨z,ev.seq ez,Write_low wr keep,bz,_,out,he⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramPair
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a k l j x y r t d h i R : ℕ} {s z : Data}
def First (C : Arena) (a d : ℕ) (s : Data) (M : Schur.Square d) (h : ℕ) :=
  ∃ N : SquareZ d, Holds C a 1 s N ∧ Estimate M N h C.b

theorem colptr {P : Program} (b : Board C (radix P n) n a l s) (hi : i+l=d) (hd : d≤C.D)
    (ptr : s.reg 150=((C.grid a 1).corner i).a) :
    InSlot C a 1 ((C.grid a 1).corner i) l l ∧
      (rowPins 150).read s (radix P n) ((C.grid a 1).corner i) := by
  have f := (whole b.room (by decide : 1≤8) hd).restrict _ _ (trail_inj hi) (trail_inj hi)
    (trail_offset (C.grid a 1) hi)
  refine ⟨f,⟨by decide,ptr,?_⟩,b.bank.col,b.bank.total⟩
  let u : Fin l := ⟨0,b.room.pos⟩
  have hh := f.fits b.room u u
  exact (Nat.le_add_right _ _).trans_lt ((Nat.le_add_right _ _).trans_lt
    ((Nat.le_add_right _ _).trans_lt hh))

theorem fixedSlot {v : Data} {g : Grid} {m : ℕ} (ch : Changed C s v g l l)
    (cell : InSlot C a i g l l) (room : C.Room R a r m) :
    C.Keep s v (C.slot a i) := by
  exact (ch.keep ((Nat.le_add_right _ _).trans (room.gridCap i cell.index))
    (fun u w => (Nat.le_add_right _ _).trans (cell.low u w))
    (fun u w => (cell.below room u w).trans room.space)).keep

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem outer_run {A : SquareZ d} (b : Board C (radix P n) n a d s)
    (arr : Holds C a 0 s A) (prec : C.b=bits C.D h)
    (cert : Certified (decode C.b A) h) :
    ∃ z, Timed P X Y (outer C.S C.K) s z (launchCost C d+mapTime C d) ∧
      C.Keep s z (C.slot a 1) ∧ Board C (radix P n) n a d z ∧
      First C a d z (decode C.b A) h ∧
      (∀ i≤6, i≠1 → ∀ {j}, j≤C.D → ∀ U : SquareZ j, Holds C a i s U → Holds C a i z U) := by
  obtain ⟨v,ev,kv,bv,N,out,est⟩ := launch_run P X Y tape s b (by decide : 0≠7)
    (b.cell _ (by decide)) (b.bank.row _ (by decide)) arr (Nat.le_succ h) prec cert
  obtain ⟨z,ez,wr,res⟩ := copy_slot P X Y tape v bv (by decide : 8≤8) (by decide : 1≤8)
    (by decide) out
  have kz := fixedSlot wr.ch (bv.cell _ wr.slot) b.room
  refine ⟨z,ev.seq ez,⟨fun j hj => (kz.1 j hj).trans (kv.1 j hj),fun j hj =>
    (kz.2 j hj).trans (kv.2 j ?_)⟩,wr.after,⟨N,res,est⟩,?_⟩
  · have := C.slot_lt a (by decide : 1<7);omega
  · intro i hi ne j hj U ar
    exact WLSWriteCarry wr (by omega) ne hj (beforeSlot b.room kv (by omega) (by omega) hj ar)

include tape in
theorem inner_run {M : Schur.Square d} (b : Board C (radix P n) n a l s)
    (hi : i+l=d) (hd : d≤C.D) (ptr : s.reg 150=((C.grid a 1).corner i).a)
    (first : First C a d s M h) (prec : C.b=bits C.D h) (cert : Certified M h)
    {u v : ℤ} (hu : (u:ℝ) = (front M i (by omega)).det)
    (hv : (v:ℝ) = (front M (i+1) (by have := b.room.pos;omega)).det)
    (small : |(u:ℝ)| ≤ 2^h) :
    ∃ z, Timed P X Y (launch C.S C.K 150) s z (launchCost C l) ∧
      C.Keep s z (C.slot a 7) ∧ Board C (radix P n) n a l z ∧
      ∃ w : ℤ, Code z C.q (C.slot a 8+3) w ∧ roundShift (C.b-1) (u*w)=v := by
  obtain ⟨N,arr,est⟩ := first
  obtain ⟨cell,pin⟩ := colptr b hi hd ptr
  obtain ⟨z,ez,kz,bz,R,res,aux⟩ := launch_run P X Y tape s b (by decide : 1≠7) cell pin
    (tailGrid hi arr) le_rfl prec (est.next cert hi b.room.pos)
  have hb : 0<C.b := prec.symm ▸ bits_pos _ _
  let o : Fin l := ⟨0,b.room.pos⟩
  refine ⟨z,ez,kz,bz,_,?_,exact_step cert est hi b.room.pos hb R aux hu hv small⟩
  simpa [o,Arena.grid,Grid.row] using res o o

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramShift
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R : ℕ} {s z : Data} {M N : SquareZ l}
def shiftArg (C : Arena) (s : Data) := s.reg 133=C.q-C.b ∧ s.reg 134=C.b-1

theorem shiftArg.move (f : shiftArg C s) (k : Stable s z 131) : shiftArg C z :=
  ⟨(k _ (by decide)).trans f.1,(k _ (by decide)).trans f.2⟩

theorem fitResult {x : ℤ} (small : |(x:ℝ)| ≤ 2^h) (prec : C.b=bits C.D h)
    (room : C.Room R a j l) : Fits (C.q-C.b) x := by
  have mag : |x| ≤ (2:ℤ)^h := by exact_mod_cast small
  have qb := room.fixed.2.2.1
  have hh : h+2≤C.b := by rw [prec];unfold bits Schur.requiredBits accuracy;omega
  have strict : (2:ℤ)^h < 2^(C.q-C.b-1) :=
    pow_lt_pow_right₀ (by decide) (by omega)
  have := abs_lt.mp (mag.trans_lt strict)
  exact ⟨this.1.le,this.2⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem drop_run (b : Board C (radix P n) n a l s) (args : shiftArg C s) (hb : 0<C.b)
    (arr : Holds C a 3 s M) (eq : ∀ i j, N i j = roundShift (C.b-1) (M i j))
    (small : ∀ i j, Fits (C.q-C.b) (N i j)) :
    ∃ z, Timed P X Y (dropPins.run .shift) s z (mapTime C l) ∧
      Write C (radix P n) n a l 2 s z ∧ Holds C a 2 z N := by
  have hq := b.room.sizes.1
  have qb := b.room.fixed.2.2.1
  have rp : Reads s (radix P n) 133 (C.q-C.b) := ⟨by decide,args.1,by omega⟩
  have rk : Reads s (radix P n) 134 (C.b-1) := ⟨by decide,args.2,by omega⟩
  have valid : Update.shift.valid C.q (C.q-C.b) (C.b-1) := by simp only [Update.valid];omega
  have spec : Update.shift.Computes (C.q-C.b) (C.b-1) M 0 N := by
    intro i k
    exact ⟨by simp [Update.value,eq],fun _ => small i k⟩
  have axis : Axis l l := ⟨b.room.pos,le_rfl⟩
  have I := b.cell 3 (by decide)
  have O := b.cell 2 (by decide)
  obtain ⟨z,ez,fz,lz,bz,out⟩ := Stack.update P X Y tape s dropPins b.room b.bank
    axis axis (I.fits b.room) (b.room.zeros _ _) O (I.disjoint O (by decide))
    (O.zeros b.room) valid rp rk b.read b.read (b.bank.row 3 (by decide))
    b.bank.zero (b.bank.row 2 (by decide)) arr (b.bank.zeros _ _) spec
  exact ⟨z,ez,b.write (by decide) fz lz bz,out⟩

include tape in
theorem scaleDown_run {A B : SquareZ l} (b : Board C (radix P n) n a l s)
    (args : shiftArg C s) (prec : C.b=bits C.D h)
    (arrA : Holds C a 2 s A) (arrB : Holds C a 8 s B)
    (eq : ∀ i j, N i j = roundShift (C.b-1) ((A*B) i j))
    (small : ∀ i j, |(N i j : ℝ)| ≤ 2^h) :
    ∃ z, Timed P X Y (scaleDown C.S C.K) s z (mulTime C l+mapTime C l) ∧
      C.Keep s z (C.slot a 2) ∧ Board C (radix P n) n a l z ∧ Holds C a 2 z N := by
  obtain ⟨v,ev,fv,out⟩ := WLS.product P X Y tape s b 2 8 3 false false
    (by decide) (by decide) (by decide) arrA arrB
  have kv := fixedSlot fv.ch (b.cell _ fv.slot) b.room
  have hb : 0<C.b := by rw [prec]; exact bits_pos _ _
  obtain ⟨z,ez,fz,res⟩ := drop_run P X Y tape v fv.after (args.move kv.1) hb
    out eq (fun i j => fitResult (small i j) prec b.room)
  have kz := fixedSlot fz.ch (b.cell _ fz.slot) b.room
  have := C.slot_lt a (show 2<3 by decide)
  exact ⟨z,ev.seq ez,⟨fun j hj => (kz.1 j hj).trans (kv.1 j hj),
    fun j hj => (kz.2 j hj).trans (kv.2 j (by omega))⟩,fz.after,res⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramPut
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p : ℕ} {s z : Data} {u v : ℤ}
def scalar (u : ℤ) : SquareZ 1 := Matrix.of fun _ _ => u

theorem scalar_iff : Holds C a i s (scalar u) ↔ Code s C.q (C.slot a i+3) u := by
  constructor
  · intro arr;simpa [scalar,Arena.grid,Grid.row] using arr 0 0
  · intro ar x y
    have : x=0 := Subsingleton.elim _ _
    have : y=0 := Subsingleton.elim _ _
    subst x y
    simpa [scalar,Arena.grid,Grid.row] using ar

theorem board_keep (b : Board C R n a l s) (st : Stable s z 96) (empty : Code z C.q C.zero 0) :
    Board C R n a l z := by
  have e := b.entry
  have m := e.ready
  refine ⟨b.room,⟨?_,(st 120 (by decide)).trans e.cur.1,(st 121 (by decide)).trans e.cur.2.1,
    (st 122 (by decide)).trans e.cur.2.2⟩,b.bank.move st empty,(st _ (by decide)).trans b.pos⟩
  exact ⟨FM.base_keep m.base st,(st _ (by decide)).trans m.two,(st _ (by decide)).trans m.precision,
    (st _ (by decide)).trans m.exp,(st _ (by decide)).trans m.bits,
    (st _ (by decide)).trans m.delta,(st _ (by decide)).trans m.power,
    (st _ (by decide)).trans m.zero,(st _ (by decide)).trans m.scratch,
    (st _ (by decide)).trans m.width,empty⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem put_run (b : Board C (radix P n) n a 1 s) (ptr : s.reg 151=p) (hi : p+C.q≤C.zero)
    (arr : Holds C a 2 s (scalar u)) :
    ∃ z, Timed P X Y put s z (mapTime C 1) ∧ Stable s z 96 ∧ Board C (radix P n) n a 1 z ∧
      (∀ t, (t<C.scratch ∨ C.limit≤t) → (t<p ∨ p+C.q≤t) → z.mem t=s.mem t) ∧
      Code z C.q p u := by
  let o := Grid.row p C.D C.q
  have sq : ∀ x y : Fin 1, o.atCell x y=p := by
    intro x y
    obtain rfl := (Subsingleton.elim x 0)
    obtain rfl := (Subsingleton.elim y 0)
    simp [Grid.atCell,o,Grid.row]
  have kp := b.room.fixed.qpos
  have top := b.room.cap
  have sp := b.room.space
  have lo := b.room.lo
  have ten := b.room.ten
  have step := b.room.fixed.step
  have large : 3<radix P n := by omega
  have cell := b.cell 2 (by decide)
  have rm : Update.add.Room 1 1 C.q C.q 0 (C.grid a 2) C.zeros o (radix P n) := by
    refine ⟨by decide,by decide,⟨kp,rfl⟩,by omega,by omega,large,cell.fits b.room,b.room.zeros _ _,
      ?_,Grid.row_free _ _ _ b.room.dim,?_,?_⟩
    · intro x y
      change o.atCell x y+C.q<_
      rw [sq];omega
    · intro x y x' y'
      rw [sq]
      exact Or.inr (hi.trans (by have := cell.low_base x y;omega))
    · intro x y x' y'
      rw [sq]
      exact Or.inr (by simpa [Arena.zeros,Grid.atCell] using hi)
  have pin : (rowPins 151).read s (radix P n) o :=
    ⟨⟨by decide,ptr,show p<radix P n by omega⟩,b.bank.col,b.bank.total⟩
  obtain ⟨z,ez,fz,out⟩ := MapPins.correct P X Y tape s putPins b.bank.base b.bank.total b.bank.blank
    b.read b.read (b.bank.row 2 (by decide)) b.bank.zero pin rm arr (b.bank.zeros _ _)
    (copy_update _ (scalar u))
  have fm : ∀ t, (t<C.scratch ∨ C.limit≤t) → (t<p ∨ p+C.q≤t) → z.mem t=s.mem t := by
    intro t ht h
    exact fz.frame t ht (fun x y => by rw [sq];exact h)
  have empty : Code z C.q C.zero 0 :=
    fun i hi' => (fm _ (Or.inl (by omega)) (Or.inr (by omega))).trans (b.bank.empty i hi')
  exact ⟨z,ez,fz.stable,board_keep b fz.stable empty,fm,by
    simpa [scalar,o,Grid.row] using out 0 0⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramAccumulate
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d : ℕ} {s z : Data} {u v w : ℤ}
structure Advanced (C : Arena) (s z : Data) (a p : ℕ) : Prop where
  keep : Stable s z 131
  low : ∀ j, (j<C.zero ∨ C.limit≤j) → (j<p ∨ p+C.q≤j) → z.mem j=s.mem j
  carry : ∀ i<2, ∀ {d}, d≤C.D → ∀ U : SquareZ d, Holds C a i s U → Holds C a i z U

theorem Advanced.before {y : Data} (adv : Advanced C y z a p) (room : C.Room R a j l)
    (f : C.Keep s y (C.slot a 7)) : Advanced C s z a p := by
  have lo := room.lo
  unfold Arena.slot at f
  exact ⟨fun t ht => (adv.keep t ht).trans (f.1 t ht),
    fun t ht ok => (adv.low t ht ok).trans (f.2 t (by omega)),fun i hi d hd U arr =>
    adv.carry i hi hd U (beforeSlot room f (by omega) (by omega) hd arr)⟩

theorem scalar_mul (x y : ℤ) (i j : Fin 1) : (scalar x * scalar y) i j = x*y := by
  simp [scalar,Matrix.mul_apply,Fin.sum_univ_one]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem accumulate_run (b : Board C (radix P n) n a l s) (ptr : s.reg 151=p) (hi : p+C.q≤C.zero)
    (prec : C.b=bits C.D h) (args : shiftArg C s) (arr : Holds C a 2 s (scalar u))
    (out : Code s C.q (C.slot a 8+3) w) (eq : roundShift (C.b-1) (u*w)=v)
    (small : |(v:ℝ)| ≤ 2^h) :
    ∃ z, Timed P X Y (accumulate C.S C.K) s z (accCost C) ∧ Advanced C s z a p ∧
      Board C (radix P n) n a 1 z ∧ Holds C a 2 z (scalar v) ∧ Code z C.q p v := by
  have hb : 0<C.b := by rw [prec];exact bits_pos _ _
  obtain ⟨x,ex,sx,mx,bx⟩ := resize_correct P X Y tape s b.bank.base.2.1 b hb
    (smaller b.room (by decide : 0<1) b.room.pos)
  have st : Stable s x 131 := fun i hi => sx i (by omega)
  obtain ⟨y,ey,ky,by',res⟩ := scaleDown_run (N:=scalar v) P X Y tape x bx (args.move st) prec
    (Stack.carry s mx arr) (Stack.carry s mx (scalar_iff.mpr out))
    (fun i j => by rw [scalar_mul];exact eq.symm) (fun _ _ => small)
  have py : y.reg 151=p := (ky.1 _ (by decide)).trans ((st _ (by decide)).trans ptr)
  obtain ⟨z,ez,sz,bz,fz,putv⟩ := put_run P X Y tape y by' py hi res
  have save {k m : ℕ} (hk : k≤8) (hm : m≤C.D) (M : SquareZ m) (arr : Holds C a k y M) :
      Holds C a k z M := by
    intro i j t ht
    have cell := whole bz.room hk hm
    have up := cell.below bz.room i j
    have lo := cell.low_base i j
    have := bz.room.lo
    unfold Grid.atCell at lo up
    exact (fz _ (Or.inl (by omega)) (Or.inr (by omega))).trans (arr i j t ht)
  refine ⟨z,ex.seq (ey.seq ez),⟨fun j hj => (sz j (by omega)).trans ((ky.1 j hj).trans (st j hj)),
    ?_,?_⟩,bz,save (by decide) bz.room.dim _ res,putv⟩
  · intro j hj ok
    have := bz.room.lo
    have := bz.room.ten
    exact (fz j (by omega) ok).trans ((ky.2 j (by unfold Arena.slot;omega)).trans (congrFun mx j))
  · intro i hi m hm U ar
    exact save (by omega) hm U (beforeSlot b.room ky hi (by omega) hm (Stack.carry s mx ar))

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramControl
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d : ℕ} {s z : Data} {u v w : ℤ}
structure Control (s z : Data) : Prop where
  same : ∀ r, r<2 ∨ r=9 ∨ 97≤r ∧ r≤134 → z.reg r=s.reg r
  mem : z.mem=s.mem

theorem Control.read (f : Control s z) {x : ℕ} (g : Reads s R i x) (hi : i≤131) :
    Reads z R i x := ⟨g.1,(f.same _ (by have := g.1;omega)).trans g.2.1,g.2.2⟩

theorem Control.row (f : Control s z) {g : Grid} (r : (rowPins i).read s R g) (hi : i≤131) :
    (rowPins i).read z R g :=
  ⟨f.read r.1 hi,f.read r.2.1 (by simp [rowPins]),f.read r.2.2 (by simp [rowPins])⟩

theorem Control.board (f : Control s z) (b : Board C R n a l s) : Board C R n a l z := by
  have m := b.entry.ready
  have base : Base n z := ⟨(f.same _ (by decide)).trans m.base.1,
    (f.same _ (by decide)).trans m.base.2.1,(f.same _ (by decide)).trans m.base.2.2⟩
  have empty : Code z C.q C.zero 0 := fun i hi => (congrFun f.mem _).trans (m.empty _ hi)
  have ready : C.Ready n z :=
    ⟨base,(f.same _ (by decide)).trans m.two,(f.same _ (by decide)).trans m.precision,
    (f.same _ (by decide)).trans m.exp,(f.same _ (by decide)).trans m.bits,
    (f.same _ (by decide)).trans m.delta,(f.same _ (by decide)).trans m.power,
    (f.same _ (by decide)).trans m.zero,(f.same _ (by decide)).trans m.scratch,
    (f.same _ (by decide)).trans m.width,empty⟩
  have h := b.bank
  refine ⟨b.room,⟨ready,(f.same _ (by decide)).trans b.entry.cur.1,
    (f.same _ (by decide)).trans b.entry.cur.2.1,(f.same _ (by decide)).trans b.entry.cur.2.2⟩,
    ?_,(f.same _ (by decide)).trans b.pos⟩
  exact ⟨base,⟨f.read h.common.d (by decide),f.read h.common.m (by decide),
    f.read h.common.q (by decide),f.read h.common.size (by decide),f.read h.common.scratch (by decide)⟩,
    f.read h.lo (by decide),f.read h.hi (by decide),f.read h.total (by decide),
    f.read h.blank (by decide),f.read h.short (by decide),f.read h.sh2 (by decide),
    f.read h.narrow (by decide),f.read h.sh4 (by decide),f.read h.col (by decide),
    fun i hi => f.read (h.ptr i hi) (by omega),⟨f.read h.zero.1 (by decide),
      f.read h.zero.2.1 (by decide),f.read h.zero.2.2 (by decide)⟩,empty,
    f.row h.cross (by decide),f.row h.trailing (by decide),f.row h.tr (by decide),
    f.row h.bl (by decide),f.row h.br (by decide)⟩

theorem Control.args (f : Control s z) (h : shiftArg C s) : shiftArg C z :=
  ⟨(f.same _ (by decide)).trans h.1,(f.same _ (by decide)).trans h.2⟩

theorem Control.first {M : Schur.Square d} (f : Control s z) (hx : First C a d s M h) :
    First C a d z M h := by
  obtain ⟨N,arr,est⟩ := hx
  exact ⟨N,Stack.carry _ f.mem arr,est⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramSeries
section
namespace XYSort.GramBatch
open Matrix Schur RAM.FP
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n q k d l M h i : ℕ}
def scaled (G : SquareZ k) (b : ℕ) := G.map fun x => x*2^b

theorem decode_scaled (G : SquareZ k) (b : ℕ) :
    decode b (scaled G b) = G.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [decode,scaled,mul_div_cancel_right₀ _ (show (2:ℝ)^b ≠ 0 by positivity)]

def lead (G : SquareZ k) (i : ℕ) : ℤ := if hi : i≤k then (front G i hi).det else 0

theorem lead_delta (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) (hi : i ≤ k) :
    lead (gramZ g e) i = RAM.Gram.delta g e i hi := by
  rw [lead,dif_pos hi];rfl

theorem lead_zero (G : SquareZ k) : lead G 0 = 1 := by simp [lead]

theorem lead_eq (G : SquareZ k) (hd : d≤k) (hi : i≤d) :
    (lead G i:ℝ) = (front ((front G d hd).map (Int.cast : ℤ → ℝ)) i hi).det := by
  rw [lead,dif_pos (hi.trans hd),Int.cast_det]
  rfl

structure System (G : SquareZ k) (h : ℕ) : Prop where
  cert : ∀ i (hi : i≤k), Certified ((front G i hi).map (Int.cast : ℤ → ℝ)) h
  small : ∀ i, i≤k → |(lead G i:ℝ)| ≤ 2^h
  cofactor : ∀ i j, |(G.adjugate i j:ℝ)| ≤ 2^h

theorem system {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    (hn : 2≤n) (hq : q ≤ 2*n) (hk : k≤q) (hg : ∀ i j, (g (e i) j).natAbs ≤ n^4)
    (ind : LinearIndependent ℝ (RAM.Gram.euclid g e)) :
    System (gramZ g e) (height n q) := by
  have size : q ≤ n^50 :=
    hq.trans ((show 2*n ≤ n^2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have small := gram_small hn hq hg
  have pd := positive ind
  have data (i) (hi : i≤k) :=
    certify hn size (hi.trans hk) (front (gramZ g e) i hi)
      (fun a b => small (Fin.castLE hi a) (Fin.castLE hi b))
      (pd.submatrix (Fin.castLE_injective hi))
  refine ⟨fun i hi => (data i hi).1,?_,?_⟩
  · intro i hi;rw [lead,dif_pos hi];exact (data i hi).2
  · intro i j
    have adj := (Blocks.pivot_height hn (by simpa using hk : Fintype.card (Fin k) ≤ q)
      size (gramZ g e) small).2 i j
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    have le : 2^(100*q*ell n) ≤ (2:ℕ)^height n q := by unfold height;gcongr <;> omega
    exact_mod_cast adj.trans le

end
end XYSort.GramBatch
end

-- Solutions.GramTrack
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v : Data} {G : SquareZ k}
structure Setup (C : Arena) (R n a h B : ℕ) (G : SquareZ k) : Prop where
  sys : System G h
  order : k=C.D
  prec : C.b=bits C.D h
  room : C.Room R a (Schur.depth k+2) k
  space : 300*n^5+(k+1)*C.q ≤ C.zero
  inc : 0<B
  fits : k+B<R

theorem Setup.hb (w : Setup C R n a h B G) : 0<C.b := by rw [w.prec];exact bits_pos _ _

theorem Setup.size (w : Setup C R n a h B G) : k≤C.D := w.order.le

def address (C : Arena) (n i : ℕ) := 300*n^5+i*C.q

def SafeRegs (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 135≤j ∧ j<150 ∨ 159≤j → z.reg j=s.reg j

def Outside (C : Arena) (n k j : ℕ) :=
  (j<C.zero ∨ C.limit≤j) ∧ (j<address C n 0 ∨ address C n (k+1)≤j)

structure Track (C : Arena) (R n a h B : ℕ) (G : SquareZ k) (s z : Data) (l d i : ℕ) : Prop where
  board : Board C R n a l z
  args : shiftArg C z
  arr : Holds C a 0 z (scaled G C.b)
  acc : Holds C a 2 z (scalar (lead G i))
  prev : ∀ r ≤ i, Code z C.q (address C n r) (lead G r)
  off : ∀ t, Outside C n k t → z.mem t=s.mem t
  keep : SafeRegs s z
  cur : z.reg 152=i
  last : z.reg 154=d
  top : z.reg 155=k
  jump : z.reg 156=B
  stop : z.reg 157=k-1
  ptr : z.reg 159=300*n^5
  valid : d≤k
  now : i≤d
  short : d≤ i+B
  haveFirst : ∀ hd : d≤k, i<d → First C a d z ((front G d hd).map (Int.cast : ℤ → ℝ)) h

theorem below (w : Setup C R n a h B G) (hi : i≤k) :
    address C n i+C.q≤C.zero := by
  unfold address
  rw [add_assoc,← Nat.succ_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi)) _).trans w.space

theorem monotone (C : Arena) (n : ℕ) (hi : i<j) :
    address C n i+C.q ≤ address C n j := by
  unfold address
  rw [add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _

theorem Track.move (t : Track C R n a h B G s z l d i) (f : Control z v)
    (keep : ∀ j, 152≤j → j≠153 → v.reg j=z.reg j)
    (low : ∀ j, 135≤j → j<150 → v.reg j=z.reg j) : Track C R n a h B G s v l d i := by
  refine ⟨f.board t.board,f.args t.args,Stack.carry _ f.mem t.arr,Stack.carry _ f.mem t.acc,
    fun r hr u hu => (congrFun f.mem _).trans (t.prev r hr u hu),
    fun j hj => (congrFun f.mem _).trans (t.off j hj),?_,
    (keep 152 (by decide) (by decide)).trans t.cur,(keep 154 (by decide) (by decide)).trans t.last,
    (keep 155 (by decide) (by decide)).trans t.top,(keep 156 (by decide) (by decide)).trans t.jump,
    (keep 157 (by decide) (by decide)).trans t.stop,(keep 159 (by decide) (by decide)).trans t.ptr,
    t.valid,t.now,t.short,fun hd lt => f.first (t.haveFirst hd lt)⟩
  intro j hj
  refine Eq.trans ?_ (t.keep j hj)
  rcases hj with hj|hj|hj|hj
  · exact f.same _ (by omega)
  · exact f.same _ (by omega)
  · exact low _ hj.1 hj.2
  · exact keep j (by omega) (by omega)

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramInitBounds
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
theorem cap_powers (hn : 5000≤n) :
    5000*n≤n^2 ∧ 5000*n^2≤n^3 ∧ 5000*n^3≤n^4 ∧ 5000*n^4≤n^5 ∧
    5000*n^5≤n^6 ∧ 5000*n^6≤n^7 ∧ 5000*n^7≤n^8 ∧ 5000*n^8≤n^9 ∧
    5000*n^9≤n^10 ∧ 5000*n^10≤n^11 := by
  have h (i : ℕ) : 5000*n^i≤n^(i+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ hn
  exact ⟨by simpa using h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10⟩

theorem InitSpace.setup {R : ℕ} {G : SquareZ k} (w : InitSpace S K n q k R)
    (sys : System G (height n q)) :
    Setup (arena S K n q k) R n (origin (arena S K n q k)) (height n q) (chunk n) G := by
  obtain ⟨a,b,c,d,f,g,h,i,j,l⟩ := cap_powers w.hn
  have hn := w.hn
  have ht := w.word
  have lim := w.source
  have kk := w.dim
  have small := w.small
  have big := (Nat.mul_le_mul (show k+1≤3*n by omega) small)
  rw [show 3*n*n^3=3*n^4 by ring] at big
  obtain ⟨pos,_,_,bound⟩ := rootCeil_bounds (by omega : 16≤n) (by decide : 8≤10)
  have le : chunk n≤n := (Nat.pow_le_pow_right pos (by decide : 3≤4)).trans bound
  exact ⟨sys,rfl,rfl,w.slot,by change _≤n^6;omega,Nat.pow_pos pos,by omega⟩

end XYSort.RAM.FP.GB
end

-- Solutions.PivotRecovery
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Finset
open scoped Classical
variable {n M q N : ℕ} {D : Data → Prop} {s z : Data} {P : Finset (Fin M)}
    {eval back : Cmd} {cost : ℕ}
theorem Output.same (out : Output s n P) (e : z.mem=s.mem) : Output z n P := by
  constructor
  · intro j;rw [e,out.flag]
  · rw [e,out.count]
  · intro j;rw [e,out.list]

end XYSort.RAM.PJ
end

-- Solutions.GramInitLoops
section
namespace XYSort.RAM.FP.GB
open MS
variable {n K l : ℕ} {s z : Data}
def logLen (m : ℕ) := 5+(5*m+2)

def tenthLen (n : ℕ) := 3+(7*rootCeil n 10+2)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
theorem logLoop_run (base : Base n s) (r2 : s.reg 2=l) (r3 : s.reg 3=K)
    (hl : 0<l) (hk : 2≤K) (hK : 2*K<radix U n)
    (fit : (2*K)^Nat.clog K l<radix U n) :
    ∃ z, Exec U X Y tape logLoop s (logLen (Nat.clog K l)) z ∧ Stable s z 7 ∧
      z.mem=s.mem ∧ z.reg 5=Nat.clog K l ∧ z.reg 6=K^Nat.clog K l ∧ z.reg 7=(2*K)^Nat.clog K l := by
  let I (i : ℕ) (z : Data) := Stable s z 7 ∧ z.mem=s.mem ∧ z.reg 2=l-1 ∧ z.reg 3=K ∧
    z.reg 4=2*K ∧ z.reg 5=i ∧ z.reg 6=K^i ∧ z.reg 7=(2*K)^i
  have top := Nat.le_pow_clog hk l
  have bound := (Nat.pow_le_pow_left (show K≤2*K by omega) (Nat.clog K l)).trans_lt fit
  have sub : (l+radix U n-1)%radix U n=l-1 := by
    rw [show l+radix U n-1=l-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  let a := calculate U X Y tape s logInit
  have init : I 0 a := by
    refine ⟨?_,rfl,?_⟩
    · intro j hj; simp only [a,logInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
        show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,show j≠7 by omega]
    simp (config:={decide:=true}) only [a,logInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r2,r3,base.2.1,sub,show K+K=2*K by omega,Nat.mod_eq_of_lt hK,
      pow_zero,Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1<radix U n),and_true]
  have stop (z) (hz : I (Nat.clog K l) z) : ¬z.reg 6≤z.reg 2 := by
    obtain ⟨_,_,h2,_,_,_,h6,_⟩ := hz;omega
  have step (i : ℕ) (hi : i<Nat.clog K l) (z : Data) (iz : I i z) :
      z.reg 6≤z.reg 2 ∧ ∀ w, ∃ u, Exec U X Y w (straight logBody) z 3 u ∧ I (i+1) u := by
    obtain ⟨kz,mz,h2,h3,h4,h5,h6,h7⟩ := iz
    have small := Nat.pow_lt_of_lt_clog hi
    have v6 := (Nat.pow_le_pow_right (by omega : 0<K) hi).trans_lt bound
    have v7 := (Nat.pow_le_pow_right (by omega : 0<2*K) hi).trans_lt fit
    have v5 : i+1<radix U n := (Nat.lt_two_pow_self (n:=i+1)).trans_le
      ((Nat.pow_le_pow_left hk _).trans v6.le)
    rw [pow_succ] at v6 v7
    refine ⟨by omega,fun w => ⟨_,straight_exec U X Y logBody w z,?_,mz,h2,h3,h4,?_⟩⟩
    · intro j hj; simp only [logBody,calculate,Prim.eval,Data.write,if_false,
        show j≠5 by omega,show j≠6 by omega,show j≠7 by omega];exact kz _ hj
    simp (config:={decide:=true}) only [logBody,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,h3,h4,h5,h6,h7,(kz 1 (by decide)).trans base.2.1,
      Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,pow_succ,and_true]
  obtain ⟨z,ez,kz,mz,_,_,_,a5,a6,a7⟩ := Request.iterate U X Y (dropTape tape 5) a
    6 2 (straight logBody) 3 _ I init stop step
  exact ⟨z,.seq (straight_exec U X Y logInit tape s) ez,kz,mz,a5,a6,a7⟩

theorem tenth_run (base : Base n s) (hn : 16≤n) (fit : n^10<radix U n) :
    ∃ z, Exec U X Y tape tenth s (tenthLen n) z ∧ Stable s z 8 ∧
      z.mem=s.mem ∧ z.reg 5=rootCeil n 10 := by
  obtain ⟨pos,up,down,small⟩ := rootCeil_bounds hn (by decide : 8≤10)
  have sp := (Nat.le_self_pow (by decide : 10≠0) n).trans_lt fit
  have bound := (Nat.le_self_pow (by decide : 4≠0) _).trans small
  let I (i : ℕ) (z : Data) := Stable s z 8 ∧ z.mem=s.mem ∧ z.reg 5=i ∧ z.reg 6=i^10 ∧ z.reg 7=n-1
  have sub : (n+radix U n-1)%radix U n=n-1 := by
    rw [show n+radix U n-1=n-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  let a := calculate U X Y tape s tenthInit
  have init : I 0 a := by
    refine ⟨?_,rfl,Nat.zero_mod _,?_,?_⟩
    · intro j hj; simp only [a,tenthInit,calculate,Prim.eval,Data.write,if_false,
        show j≠5 by omega,show j≠6 by omega,show j≠7 by omega]
    · exact (Nat.zero_mod _).trans (by simp)
    · simp (config:={decide:=true}) only [a,tenthInit,calculate,Prim.eval,Data.write,Op.eval,
        if_true,if_false,base.1,base.2.1,sub]
  have stop (z) (hz : I (rootCeil n 10) z) : ¬z.reg 6≤z.reg 7 := by
    obtain ⟨_,_,_,h6,h7⟩ := hz;omega
  have step (i : ℕ) (hi : i<rootCeil n 10) (z : Data) (iz : I i z) :
      z.reg 6≤z.reg 7 ∧ ∀ w, ∃ u, Exec U X Y w (straight tenthBody) z 5 u ∧ I (i+1) u := by
    obtain ⟨kz,mz,h5,h6,h7⟩ := iz
    have lim := (Nat.pow_le_pow_left (show i≤rootCeil n 10-1 by omega) 10).trans_lt down
    have v (j : ℕ) (hj : j≤10) := (Nat.pow_le_pow_right (Nat.succ_pos i) hj).trans_lt
      ((Nat.pow_le_pow_left (hi.trans_le bound) 10).trans_lt fit)
    have v1 : i+1<radix U n := by omega
    refine ⟨by omega,fun w => ⟨_,straight_exec U X Y tenthBody w z,?_,mz,?_,?_,h7⟩⟩
    · intro j hj; simp only [tenthBody,calculate,Prim.eval,Data.write,if_false,show j≠5 by omega,
        show j≠6 by omega,show j≠8 by omega];exact kz _ hj
    all_goals simp (config:={decide:=true}) only [tenthBody,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,h5,(kz 1 (by decide)).trans base.2.1,Nat.mod_eq_of_lt v1,
      show (i+1)*(i+1)=(i+1)^2 by ring,show (i+1)^2*(i+1)^2=(i+1)^4 by ring,
      show (i+1)^4*(i+1)^4=(i+1)^8 by ring,show (i+1)^8*(i+1)^2=(i+1)^10 by ring,
      Nat.mod_eq_of_lt (v 2 (by decide)),Nat.mod_eq_of_lt (v 4 (by decide)),
      Nat.mod_eq_of_lt (v 8 (by decide)),Nat.mod_eq_of_lt (v 10 (by decide))]
  obtain ⟨z,ez,kz,mz,z5,_,_⟩ := Request.iterate U X Y (dropTape tape 3) a
    6 7 (straight tenthBody) 5 _ I init stop step
  exact ⟨z,.seq (straight_exec U X Y tenthInit tape s) ez,kz,mz,z5⟩

end XYSort.RAM.FP.GB
end

-- Solutions.GramInitParams
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
def LaunchHold (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 20≤j ∧ j≤122 ∨ 159<j → z.reg j=s.reg j

theorem LaunchHold.base (keep : LaunchHold s z) (b : Base n s) : Base n z :=
  ⟨(keep _ (by decide)).trans b.1,(keep _ (by decide)).trans b.2.1,(keep _ (by decide)).trans b.2.2⟩

theorem LaunchHold.seq {y : Data} (a : LaunchHold s y) (b : LaunchHold y z) :
    LaunchHold s z := fun j h => (b j h).trans (a j h)

theorem LaunchHold.weak {l : ℕ} (a : Stable s z l) (h : l<20) :
    LaunchHold s z := fun j hj => a _ (by omega)

theorem InitSpace.logs {R : ℕ} (w : InitSpace S K n q k R) :
    4^ell n<R ∧ 4^Schur.depth k<R ∧ 2*2<R ∧ 2*K<R ∧
    0<2*n ∧ ell n≤4*n ∧ Schur.depth k≤ell n ∧ (arena S K n q k).m≤n^3 := by
  have hn := w.hn
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  have cap := w.word
  have src := w.source
  have dim := w.dim
  have kp := w.kb
  have dep : Schur.depth k≤ell n := Nat.clog_mono_right _ (by omega)
  obtain ⟨lt,le⟩ := Request.ell_space (by omega : 32≤n)
  have l : 4^ell n<R := by
    have h := Nat.pow_le_pow_left lt.le 2
    rw [show (4*n)^2=16*n^2 by ring,←pow_mul,Nat.mul_comm,pow_mul] at h
    norm_num at h;omega
  have m : (arena S K n q k).m≤(arena S K n q k).q :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left w.par _)
  exact ⟨l,(Nat.pow_le_pow_right (by decide : 0<4) dep).trans_lt l,
    by omega,by omega,by omega,le,dep,m.trans w.small⟩

theorem InitSpace.exponent {R : ℕ} (w : InitSpace S K n q k R) :
    (arena S K n q k).m=Nat.clog K (8*bits k (height n q)+16) := by
  have p := Nat.clog_pos w.par (show 1<8*bits k (height n q)+16 by omega)
  exact max_eq_right p

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
theorem headOps_run (w : InitSpace S K n q k (radix U n)) (base : Base n s) (hm : M≤n^2)
    (r5 : s.reg 5=rootCeil n 10) (r34 : s.reg 34=M) (r81 : s.reg 81=q)
    (size : s.mem (28*n^5+M)=k) :
    ∃ z, Exec U X Y tape (straight headOps) s 12 z ∧ LaunchHold s z ∧ z.mem=s.mem ∧
      z.reg 2=2*n ∧ z.reg 3=2 ∧ z.reg 141=k ∧ z.reg 146=q ∧ z.reg 156=chunk n := by
  have hn := w.hn
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  have cap := w.word
  have src := w.source
  have dim := w.dim
  have lo : rootCeil n 10≤n := (Nat.le_self_pow (by decide : 4≠0) _).trans
    (rootCeil_bounds (by omega : 16≤n) (by decide : 8≤10)).2.2.2
  have v0 : (rootCeil n 10)^2<radix U n := (Nat.pow_le_pow_left lo 2).trans_lt (by omega)
  have v1 : (rootCeil n 10)^3<radix U n := (Nat.pow_le_pow_left lo 3).trans_lt (by omega)
  have v2 : n^2<radix U n := by omega
  have v3 : n^4<radix U n := by omega
  have v4 : n^5<radix U n := by omega
  have v5 : 28<radix U n := by omega
  have v6 : 28*n^5<radix U n := by omega
  have v7 : 28*n^5+M<radix U n := by omega
  have v8 : k<radix U n := by omega
  have v9 : q<radix U n := by omega
  have v10 : 2*n<radix U n := by omega
  have v11 : 2<radix U n := by omega
  refine ⟨_,straight_exec U X Y _ tape s,?_,rfl,?_⟩
  · intro j hj; simp only [headOps,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
      show j≠3 by omega,show j≠8 by omega,show j≠10 by omega,show j≠141 by omega,
      show j≠146 by omega,show j≠156 by omega]
  simp (config:={decide:=true}) only [headOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    chunk,r5,r34,r81,base.1,base.2.2,add_zero,show n+n=2*n by ring,show n*n=n^2 by ring,
    show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,show rootCeil n 10*rootCeil n 10=(rootCeil n 10)^2 by ring,
    show (rootCeil n 10)^2*rootCeil n 10=(rootCeil n 10)^3 by ring,
    Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,
    Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,size,
    Nat.mod_eq_of_lt v8,Nat.mod_eq_of_lt v9,Nat.mod_eq_of_lt v10,Nat.mod_eq_of_lt v11,and_true]

theorem depthOps_run (w : InitSpace S K n q k (radix U n)) (base : Base n s)
    (r5 : s.reg 5=ell n) (r141 : s.reg 141=k) (r146 : s.reg 146=q) :
    ∃ z, Exec U X Y tape (straight depthOps) s 6 z ∧ Stable s z 8 ∧ z.mem=s.mem ∧
      z.reg 2=k ∧ z.reg 3=2 ∧ z.reg 8=height n q := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers w.hn
  have hn := w.hn
  have cap := w.word
  have src := w.source
  have dim := w.dim
  have prec := w.prec
  have v : height n q<radix U n := by unfold bits Schur.requiredBits accuracy at prec;omega
  have v1 : k<radix U n := by omega
  have v2 : 2<radix U n := by omega
  have v3 : 100<radix U n := by omega
  have v4 : q+1<radix U n := by omega
  have v5 : 100*(q+1)<radix U n := by omega
  refine ⟨_,straight_exec U X Y _ tape s,?_,rfl,?_⟩
  · intro j hj; simp only [depthOps,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
      show j≠3 by omega,show j≠8 by omega]
  unfold height at v
  simp (config:={decide:=true}) only [depthOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    height,r5,r141,r146,base.2.1,base.2.2,add_zero,Nat.mod_eq_of_lt v,Nat.mod_eq_of_lt v1,
    Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,and_true]

set_option maxHeartbeats 1000000 in
theorem bitsOps_run (w : InitSpace S K n q k (radix U n))
    (r5 : s.reg 5=Schur.depth k) (r8 : s.reg 8=height n q) (unit : s.reg 1=1) :
    ∃ z, Exec U X Y tape (straight (bitsOps K)) s 22 z ∧ LaunchHold s z ∧ z.mem=s.mem ∧
      z.reg 2=8*bits k (height n q)+16 ∧ z.reg 3=K ∧ z.reg 142=bits k (height n q) ∧
      z.reg 141=s.reg 141 ∧ z.reg 146=s.reg 146 ∧ z.reg 156=s.reg 156 := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers w.hn
  have cap := w.word
  have prec := w.prec
  have hn := w.kb
  have v : 8*bits k (height n q)+16<radix U n := by omega
  have v1 : bits k (height n q)<radix U n := by omega
  have v2 : K<radix U n := by omega
  refine ⟨_,straight_exec U X Y _ tape s,?_,rfl,?_,?_,?_,rfl,rfl,rfl⟩
  · intro j hj; simp only [bitsOps,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
      show j≠3 by omega,show j≠10 by omega,show j≠11 by omega,show j≠12 by omega,
      show j≠142 by omega]
  all_goals simp (config:={decide:=true}) only [bitsOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
    if_false,r5,r8,unit,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod,Nat.mul_mod_mod,
    Nat.mod_eq_of_lt v2]
  all_goals first | apply Eq.trans _ (Nat.mod_eq_of_lt v) | apply Eq.trans _ (Nat.mod_eq_of_lt v1)
  all_goals congr 1; unfold bits Schur.requiredBits accuracy;ring

end XYSort.RAM.FP.GB
end

-- Solutions.GramInitRegs
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
structure Configured (C : Arena) (n q k : ℕ) (s : Data) : Prop where
  ready : C.Ready n s
  root : s.reg 132=origin C
  args : shiftArg C s
  wide : s.reg 140=C.q
  count : s.reg 141=k
  bits : s.reg 142=C.b
  pivot : s.reg 143=313*n^5
  gram : s.reg 144=origin C+3
  scratch : s.reg 145=C.scratch
  source : s.reg 146=q
  cur : s.reg 152=0
  last : s.reg 154=0
  top : s.reg 155=k
  jump : s.reg 156=chunk n
  stop : s.reg 157=k-1
  ptr : s.reg 159=300*n^5

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
theorem tailOps_run (w : InitSpace S K n q k (radix U n))
    (base : Base n s)
    (r5 : s.reg 5=(arena S K n q k).m) (r6 : s.reg 6=(arena S K n q k).q)
    (r7 : s.reg 7=(arena S K n q k).B) (r141 : s.reg 141=k)
    (r142 : s.reg 142=(arena S K n q k).b)
    (r146 : s.reg 146=q) (r156 : s.reg 156=chunk n)
    (blank : ∀ i, n^6≤ i → s.mem i=0) :
    ∃ z, Exec U X Y tape (straight tailOps) s 27 z ∧ LaunchHold s z ∧ z.mem=s.mem ∧
      Configured (arena S K n q k) n q k z := by
  let C := arena S K n q k
  have hn := w.hn
  have cap := w.word
  have src := w.source
  have dim := w.dim
  have pos := w.order
  have small : C.q≤n^3 := w.small
  have mm : C.m≤n^3 := w.logs.2.2.2.2.2.2.2
  have bb : C.B≤n^6 := w.bound
  have lo : 8*C.b+16≤C.q := w.slot.fixed.2.2.1
  have hb : 0<C.b := bits_pos k _
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers w.hn
  have wid := Nat.mul_le_mul (dim.trans src) small
  rw [show 2*n*n^3=2*n^4 by ring] at wid
  have v0 : 2<radix U n := by omega
  have v1 : C.q<radix U n := by omega
  have v2 : C.m<radix U n := by omega
  have v3 : C.b<radix U n := by omega
  have v4 : C.B<radix U n := by omega
  have v5 : k*C.q<radix U n := by omega
  have v6 : k<radix U n := by omega
  have v7 : n^2<radix U n := by omega
  have v8 : n^4<radix U n := by omega
  have v9 : n^8<radix U n := by omega
  have v10 : n^5<radix U n := by omega
  have v11 : n^6<radix U n := by omega
  have v12 : n^6+C.q<radix U n := by omega
  have v13 : 3<radix U n := by omega
  have v14 : n^6+C.q+3<radix U n := by omega
  have v15 : 313<radix U n := by omega
  have v16 : 313*n^5<radix U n := by omega
  have v17 : 300<radix U n := by omega
  have v18 : 300*n^5<radix U n := by omega
  have sub (x y : ℕ) (h : y≤x) (l : x<radix U n) :
      (x+radix U n-y)%radix U n=x-y := by
    rw [show x+radix U n-y=x-y+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  change s.reg 5=C.m at r5
  change s.reg 6=C.q at r6
  change s.reg 7=C.B at r7
  change s.reg 142=C.b at r142
  have zero : Code s C.q C.zero 0 := by
    intro i hi
    rw [blank _ (by change n^6≤n^6+i;omega)]
    simp [res]
  refine ⟨_,straight_exec U X Y tailOps tape s,?_,rfl,
    ⟨⟨base,?_,?_,?_,?_,?_,?_,?_,?_,?_,zero⟩,?_,⟨?_,?_⟩,?_,r141,r142,?_,?_,?_,r146,?_,?_,?_,r156,?_,?_⟩⟩
  · intro j hj; simp only [tailOps,calculate,Prim.eval,Data.write,if_false,
      show j≠123 by omega,
      show j≠124 by omega,
      show j≠125 by omega,
      show j≠126 by omega,
      show j≠128 by omega,
      show j≠131 by omega,
      show j≠140 by omega,
      show j≠133 by omega,
      show j≠134 by omega,
      show j≠152 by omega,
      show j≠154 by omega,
      show j≠155 by omega,
      show j≠157 by omega,
      show j≠2 by omega,
      show j≠3 by omega,
      show j≠127 by omega,
      show j≠129 by omega,
      show j≠130 by omega,
      show j≠145 by omega,
      show j≠132 by omega,
      show j≠4 by omega,
      show j≠144 by omega,
      show j≠143 by omega,
      show j≠159 by omega]
  all_goals simp (config:={decide:=true}) only [tailOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r5,r6,r7,r141,r142,base.1,base.2.1,base.2.2,add_zero,Nat.zero_mod,
    show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
    show n^4*n^4=n^8 by ring,show n^5*n=n^6 by ring,show n^5*n^6=n^11 by ring,
    Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,Nat.mod_eq_of_lt v8,Nat.mod_eq_of_lt v9,Nat.mod_eq_of_lt v10,Nat.mod_eq_of_lt v11,Nat.mod_eq_of_lt v12,Nat.mod_eq_of_lt v13,Nat.mod_eq_of_lt v14,Nat.mod_eq_of_lt v15,Nat.mod_eq_of_lt v16,Nat.mod_eq_of_lt v17,Nat.mod_eq_of_lt v18,Nat.mod_eq_of_lt cap,
    sub _ _ (by omega : C.b≤C.q) v1,sub _ _ hb v3,sub _ _ pos v6]
  all_goals rfl

end XYSort.RAM.FP.GB
end

-- Solutions.GramInit
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1300000 in
theorem initial_run (w : InitSpace S K n q k (radix U n))
    (base : Base n s) (hm : M≤n^2)
    (r34 : s.reg 34=M) (r81 : s.reg 81=q)
    (size : s.mem (28*n^5+M)=k) (blank : ∀ i, n^6≤ i → s.mem i=0) :
    ∃ t≤100*n^2, ∃ z, Exec U X Y tape (initial S K) s t z ∧ LaunchHold s z ∧
      z.mem=s.mem ∧ Configured (arena S K n q k) n q k z := by
  let C := arena S K n q k
  have hn := w.hn
  have cap := w.word
  have pos := w.order
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  obtain ⟨l1,l2,f2,fK,large,le,ld,_⟩ := w.logs
  have hard : C.m ≤ n^2 := by
    rw [show C.m=_ from w.exponent]
    exact Nat.clog_le_of_le_pow (w.prec.trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left w.par _)))
  have high : (2*K)^(Nat.clog K (8*bits k (height n q)+16))<radix U n := by
    rw [←w.exponent]
    exact w.bound.trans_lt (by omega)
  have lo : rootCeil n 10≤n := (Nat.le_self_pow (by decide : 4≠0) _).trans
    (rootCeil_bounds (by omega : 16≤n) (by decide : 8≤10)).2.2.2
  obtain ⟨a,ea,ka,ma,a5⟩ := tenth_run U X Y tape base (by omega) (by omega)
  let u := dropTape tape (tenthLen n)
  obtain ⟨b,eb,kb,mb,b2,b3,b141,b146,b156⟩ :=
    headOps_run U X Y u w (FM.base_keep base ka) hm a5 ((ka _ (by decide)).trans r34)
      ((ka _ (by decide)).trans r81) ((congrFun ma _).trans size)
  have fb := kb.base (FM.base_keep base ka)
  obtain ⟨c,ec,kc,mc,c5,_,_⟩ :=
    logLoop_run U X Y (dropTape u 12) fb b2 b3 large (by decide) f2 l1
  let u' := dropTape (dropTape u 12) (logLen (ell n))
  have fc := FM.base_keep fb kc
  obtain ⟨d,ed,kd,md,d2,d3,d8⟩ := depthOps_run U X Y u' w fc c5
    ((kc _ (by decide)).trans b141) ((kc _ (by decide)).trans b146)
  have fd := FM.base_keep fc kd
  obtain ⟨e,ee,ke,me,e5,_,_⟩ :=
    logLoop_run U X Y (dropTape u' 6) fd d2 d3 pos (by decide) f2 l2
  let v := dropTape (dropTape u' 6) (logLen (Schur.depth k))
  have fe := FM.base_keep fd ke
  obtain ⟨f,ef,kf,mf,f2,f3,f142,f141,f146,f156⟩ :=
    bitsOps_run U X Y v w e5 ((ke _ (by decide)).trans d8) fe.2.1
  have ff := kf.base fe
  obtain ⟨g,eg,kg,mg,g5,g6,g7⟩ := logLoop_run U X Y (dropTape v 22) ff f2 f3 (by omega)
    w.par fK high
  rw [←w.exponent] at g5 g6 g7
  rw [←w.exponent] at eg
  let v' := dropTape (dropTape v 22) (logLen C.m)
  have stable : Stable b e 8 := fun j hj => (ke _ (by omega)).trans
    ((kd _ hj).trans (kc _ (by omega)))
  have mem : g.mem=s.mem := mg.trans (mf.trans (me.trans (md.trans
    (mc.trans (mb.trans ma)))))
  obtain ⟨z,ez,kz,mz,done⟩ := tailOps_run U X Y v' w (FM.base_keep ff kg) g5 g6 g7
    ((kg _ (by decide)).trans (f141.trans ((stable _ (by decide)).trans b141)))
    ((kg _ (by decide)).trans f142)
    ((kg _ (by decide)).trans (f146.trans ((stable _ (by decide)).trans b146)))
    ((kg _ (by decide)).trans (f156.trans ((stable _ (by decide)).trans b156)))
    (fun i hi => (congrFun mem i).trans (blank i hi))
  have save := (LaunchHold.weak ka (by decide)).seq (kb.seq
    ((LaunchHold.weak stable (by decide)).seq (kf.seq
      ((LaunchHold.weak kg (by decide)).seq kz))))
  refine ⟨_,?_,z,.seq ea (.seq eb (.seq ec (.seq ed (.seq ee (.seq ef (.seq eg ez)))))),
    save,mz.trans mem,done⟩
  change tenthLen n+(12+(logLen (ell n)+(6+(logLen (Schur.depth k)+(22+(logLen C.m+27))))))≤_
  unfold tenthLen logLen;omega

end XYSort.RAM.FP.GB
end

-- Solutions.GramPoint
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v : Data} {G : SquareZ k}
theorem pointReg (w : Setup C R n a h B G) (t : Track C R n a h B G s z l d i)
    (lt : i<d) :
    let addr := C.slot a 1+3
    addr+i*C.width+i*C.q < R ∧ address C n (i+1) < R := by
  have size := t.valid.trans w.size
  let p : Fin d := ⟨i,lt⟩
  have hi := (whole w.room (show 1≤8 by decide) size).fits w.room p p
  have f := below w (i:=i+1) (lt.trans_le t.valid)
  have := w.room.lo
  have := w.room.ten
  have := w.room.space
  have := w.room.cap
  dsimp only [Arena.grid,Grid.row,p] at hi
  unfold Arena.width
  dsimp only
  omega

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (z : Data)
set_option maxHeartbeats 1200000 in
include tape in
theorem point_run (w : Setup C (radix P n) n a h B G)
    (t : Track C (radix P n) n a h B G s z l d i) (lt : i<d) :
    ∃ y, Timed P X Y (straight pointOps) z y 7 ∧ Track C (radix P n) n a h B G s y l d i ∧
    y.reg 150=((C.grid a 1).corner i).a ∧ y.reg 151=address C n (i+1) ∧ y.reg 153=d-i := by
  let y := calculate P X Y tape z pointOps
  have run : Exec P X Y tape (straight pointOps) z 7 y := straight_exec P X Y _ _ _
  have k (r : ℕ) (ok : r≠150 ∧ r≠151 ∧ r≠153) : y.reg r=z.reg r := by
    simp [y,calculate,pointOps,Prim.eval,Data.write,ok.1,ok.2.1,ok.2.2]
  have f : Control z y := ⟨fun r hr => k r (by omega),rfl⟩
  refine ⟨y,timed_of (by rfl) run le_rfl,t.move f (fun j hj ne => k j (by omega))
    (fun j _ hj => k j (by omega)),?_⟩
  have ptr : z.reg 111=C.slot a 1+3 := (t.board.bank.ptr 1 (by decide)).2.1
  have width := t.board.entry.ready.width
  have q := t.board.entry.ready.precision
  obtain ⟨hi,lo⟩ := pointReg w t lt
  rw [address,Nat.add_mul i 1,one_mul] at lo
  have cap := w.fits
  have valid := t.valid
  have sub : (d+radix P n-i)%radix P n=d-i := by
    rw [show d+radix P n-i=d-i+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  simp only [y,calculate,pointOps,Prim.eval,Op.eval,Data.write]
  simp [ptr,width,q,t.cur,t.ptr,t.last,sub,
    Nat.mod_eq_of_lt (by omega : i*C.width<radix P n),
    Nat.mod_eq_of_lt (by omega : C.slot a 1+3+i*C.width<radix P n),
    Nat.mod_eq_of_lt (by omega : i*C.q<radix P n),
    Nat.mod_eq_of_lt (by omega : i*C.q+C.q<radix P n),Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt lo,
    address,Nat.add_mul i 1,one_mul] <;>
    rfl

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramStep
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
theorem Track.next (w : Setup C R n a h B G) (t : Track C R n a h B G s z l d i)
    (lt : i<d) (adv : Advanced C z v a (address C n (i+1)))
    (bv : Board C R n a 1 v) (arr : Holds C a 2 v (scalar (lead G (i+1))))
    (out : Code v C.q (address C n (i+1)) (lead G (i+1))) :
    Track C R n a h B G s (v.write R 152 (i+1)) 1 d (i+1) := by
  let y := v.write R 152 (i+1)
  have f : Control v y := ⟨fun j hj => if_neg (by omega),rfl⟩
  have reg (j : ℕ) (hj : j<2 ∨ j=9 ∨ j>131) (ne : j≠152) : y.reg j=z.reg j :=
    (show y.reg j=v.reg j from if_neg ne).trans (adv.keep _ hj)
  have valid := t.valid
  have now := t.now
  have size := w.fits
  have jump := t.short
  refine ⟨f.board bv,f.args (t.args.move adv.keep),adv.carry _ (by decide) w.size _ t.arr,
    arr,?_,?_,fun j hj => (reg j (by omega) (by omega)).trans (t.keep j hj),?_,
    (reg _ (by decide) (by decide)).trans t.last,(reg _ (by decide) (by decide)).trans t.top,
    (reg _ (by decide) (by decide)).trans t.jump,(reg _ (by decide) (by decide)).trans t.stop,
    (reg _ (by decide) (by decide)).trans t.ptr,valid,lt,by omega,?_⟩
  · intro r hr
    rcases hr.eq_or_lt with e|e
    · subst r;exact out
    intro u hu
    have bound := below w (i:=r) (by omega)
    have seq := monotone C n e
    exact (adv.low _ (Or.inl (by omega)) (Or.inl (by omega))).trans (t.prev r (by omega) u hu)
  · intro u hu
    have left := monotone C n (show 0 < i+1 by omega)
    have right := monotone C n (show i+1<k+1 by omega)
    exact (adv.low u hu.1 (by have := hu.2;omega)).trans (t.off u hu)
  · simp [Data.write,Nat.mod_eq_of_lt (by omega : i+1<R)]
  · intro hd _
    obtain ⟨N,mem,est⟩ := t.haveFirst hd lt
    exact ⟨N,adv.carry 1 (by decide) (hd.trans w.size) _ mem,est⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (z : Data)
include tape in
theorem one_run (w : Setup C (radix P n) n a h B G)
    (t : Track C (radix P n) n a h B G s z l d i) (lt : i<d)
    (ptr : z.reg 150=((C.grid a 1).corner i).a) (target : z.reg 151=address C n (i+1))
    (dim : z.reg 153=d-i) :
    ∃ y, Timed P X Y (one C.S C.K) z y (oneCost C (d-i)) ∧
      y.reg 152=i ∧ y.reg 1=1 ∧ Track C (radix P n) n a h B G s
        (y.write (radix P n) 152 (i+1)) 1 d (i+1) := by
  have hd := t.valid
  have rm := smaller w.room (show 0<d-i by omega) (by omega)
  obtain ⟨u,eu,su,mu,bu⟩ := resize_correct P X Y tape z dim t.board w.hb rm
  have first : First C a d u ((front G d hd).map (Int.cast : ℤ → ℝ)) h := by
    obtain ⟨N,arr,est⟩ := t.haveFirst hd lt
    exact ⟨N,Stack.carry z mu arr,est⟩
  obtain ⟨v,ev,kv,bv,x,out,eq⟩ := inner_run P X Y tape u bu (i:=i) (by omega) (hd.trans w.size)
    ((su 150 (by decide)).trans ptr) first w.prec (w.sys.cert d hd)
    (lead_eq G hd lt.le) (lead_eq G hd (show i+1 ≤ d from lt)) (w.sys.small i (by omega))
  have keep : C.Keep z v (C.slot a 7) :=
    ⟨fun j hj => (kv.1 j hj).trans (su j (by omega)),fun j hj => (kv.2 j hj).trans (congrFun mu _)⟩
  have arr := beforeSlot w.room keep (show 2<7 by decide) (by decide) (w.room.pos.trans_le w.size) t.acc
  obtain ⟨y,ey,adv,by',acc,code⟩ := accumulate_run P X Y tape v bv
    ((keep.1 _ (by decide)).trans target) (below w (i:=i+1) (by omega)) w.prec (t.args.move keep.1)
    arr out eq (w.sys.small _ (by omega))
  have step := adv.before w.room keep
  exact ⟨y,eu.seq (ev.seq ey),(step.keep _ (by decide)).trans t.cur,by'.bank.base.2.1,
    t.next w lt step by' acc code⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramGroup
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (z : Data)
theorem renew_run (w : Setup C (radix P n) n a h B G) (t : Track C (radix P n) n a h B G s z l i i) :
    ∃ u, Timed P X Y renew z u 3 ∧ Control z u ∧ (∀ j, j≠154 → u.reg j=z.reg j) ∧
      u.reg 154=min k (i+B) := by
  have kk := t.valid
  have cap := w.fits
  let u := z.write (radix P n) 154 (z.reg 152+z.reg 156)
  have eu : Timed P X Y (.bin 154 .add 152 156) z u 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have keep : ∀ j, j≠154 → u.reg j=z.reg j := fun j ne => if_neg ne
  have u154 : u.reg 154=i+B := by
    simp [u,Data.write,t.cur,t.jump,Nat.mod_eq_of_lt (show i+B<radix P n by omega)]
  have u155 := (keep 155 (by decide)).trans t.top
  by_cases small : k≤ i+B
  · let v := u.write (radix P n) 154 (u.reg 155+u.reg 9)
    have ev : Timed P X Y (.bin 154 .add 155 9) u v 1 := ⟨1,le_rfl,fun _ => .prim _⟩
    have same : ∀ j, j≠154 → v.reg j=z.reg j := fun j ne =>
      (show v.reg j=u.reg j from if_neg ne).trans (keep j ne)
    refine ⟨v,eu.seq (ev.yes (by omega)),⟨fun j hj => same j (by omega),rfl⟩,same,?_⟩
    simp [v,Data.write,u155,(keep 9 (by decide)).trans t.board.bank.base.2.2,
      min_eq_left small,Nat.mod_eq_of_lt (by omega : k<radix P n)]
  · have skip : Timed P X Y .skip u u 0 := ⟨0,le_rfl,fun _ => .skip⟩
    exact ⟨u,eu.seq (skip.no (by omega)),⟨fun j hj => keep j (by omega),rfl⟩,keep,
      u154.trans (min_eq_right (by omega)).symm⟩

include tape in
theorem group_run (w : Setup C (radix P n) n a h B G)
    (t : Track C (radix P n) n a h B G s z l i i) (lt : i<k) :
    let d := min k (i+B)
    ∃ y, Timed P X Y (group C.S C.K) z y (groupCost C d) ∧
      Track C (radix P n) n a h B G s y d d i := by
  intro d
  have hd : d≤k := min_le_left _ _
  have jump : d≤ i+B := min_le_right _ _
  have lo : i<d := lt_min lt (by have := w.inc;omega)
  obtain ⟨u,eu,f,keep,last⟩ := renew_run P X Y z w t
  obtain ⟨v,ev,sv,mv,bv⟩ := resize_correct P X Y tape u last (f.board t.board) w.hb
    (smaller w.room (by omega) hd)
  have mem : v.mem=z.mem := mv.trans f.mem
  have ar : Holds C a 0 v (scaled (front G d hd) C.b) :=
    fun x y r hr => (congrFun mem _).trans (t.arr (Fin.castLE hd x) (Fin.castLE hd y) r hr)
  obtain ⟨y,ey,ky,by',first,carry⟩ := outer_run P X Y tape v bv ar w.prec
    (by rw [decode_scaled];exact w.sys.cert d hd)
  rw [decode_scaled] at first
  have reg (j : ℕ) (hj : j<2 ∨ j=9 ∨ 131<j) (ne : j≠154) : y.reg j=z.reg j :=
    (ky.1 _ hj).trans ((sv j (by omega)).trans (keep j ne))
  have space := w.room.lo
  have small : ∀ j, j<C.zero ∨ C.limit≤j → y.mem j=z.mem j :=
    fun j hj => (ky.2 _ (by unfold Arena.slot;omega)).trans (congrFun mem _)
  refine ⟨y,eu.seq (ev.seq ey),by',⟨(reg _ (by decide) (by decide)).trans t.args.1,
      (reg _ (by decide) (by decide)).trans t.args.2⟩,
    carry 0 (by decide) (by decide) w.size _ (Stack.carry z mem t.arr),
    carry 2 (by decide) (by decide) (w.room.pos.trans_le w.size) _ (Stack.carry z mem t.acc),?_,
    fun j hj => (small j hj.1).trans (t.off j hj),
    fun j hj => (reg j (by omega) (by omega)).trans (t.keep j hj),
    (reg _ (by decide) (by decide)).trans t.cur,
    (ky.1 _ (by decide)).trans ((sv _ (by decide)).trans last),
    (reg _ (by decide) (by decide)).trans t.top,(reg _ (by decide) (by decide)).trans t.jump,
    (reg _ (by decide) (by decide)).trans t.stop,(reg _ (by decide) (by decide)).trans t.ptr,
    hd,lo.le,jump,fun _ _ => first⟩
  intro r hr u hu
  have := below w (hr.trans t.valid)
  exact (small _ (Or.inl (by omega))).trans (t.prev r hr u hu)

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramLoop
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Finset
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
theorem groups_eq (lt : i<k) (hb : 0<B) :
    groups k i B=groups k (min k (i+B)) B + 1 := by
  unfold groups
  by_cases le : k ≤ i+B
  · rw [min_eq_left le,Nat.sub_self,zero_add,Nat.div_eq_of_lt (by omega : B-1<B)]
    symm
    simp only [zero_add]
    exact (Nat.div_eq_of_lt_le (k:=1) (by simpa using (show B≤k-i+B-1 by omega))
      (by rw [Nat.succ_mul,one_mul];omega)).symm
  · rw [min_eq_right (by omega),show k-i+B-1=(k-(i+B)+B-1)+B by omega,Nat.add_div_right _ hb]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (z : Data)
include tape in
theorem choose_run (w : Setup C (radix P n) n a h B G)
    (t : Track C (radix P n) n a h B G s z l d i) (lt : i<k) :
    ∃ m e cost y, Timed P X Y (choose C.S C.K) z y cost ∧
      Track C (radix P n) n a h B G s y m e i ∧ i<e ∧
      cost+groups k e B * large C k ≤ 2+groups k d B * large C k := by
  rcases t.now.eq_or_lt with eq|le
  · subst d
    obtain ⟨y,ey,out⟩ := group_run P X Y tape z w t lt
    have gt := lt_min lt (show i < i+B by have := w.inc;omega)
    have bound : groupCost C (min k (i+B)) ≤ large C k :=
      le_sup (f:=groupCost C) (mem_Icc.mpr ⟨by omega,min_le_left _ _⟩)
    refine ⟨_,_,_,y,ey.yes (show z.reg 154≤z.reg 152 by rw [t.last,t.cur]),out,gt,?_⟩
    rw [groups_eq lt w.inc,add_mul,one_mul];omega
  · have skip : Timed P X Y .skip z z 0 := ⟨0,le_rfl,fun _ => .skip⟩
    exact ⟨_,_,_,z,skip.no (show ¬z.reg 154≤z.reg 152 by rw [t.last,t.cur];omega),
      t,le,le_rfl⟩

include tape in
theorem advance_run (w : Setup C (radix P n) n a h B G)
    (t : Track C (radix P n) n a h B G s z l d i) (lt : i<d) :
    ∃ y, Timed P X Y (advance C.S C.K) z y (small C B+8) ∧
      Track C (radix P n) n a h B G s y 1 d (i+1) := by
  obtain ⟨u,eu,tu,ptr,target,dim⟩ := point_run P X Y tape z w t lt
  obtain ⟨v,ev,cur,unit,out⟩ := one_run P X Y tape u w tu lt ptr target dim
  have inc : Timed P X Y (.bin 152 .add 152 1) v (v.write (radix P n) 152 (i+1)) 1 := by
    rw [show i+1=v.reg 152+v.reg 1 by rw [cur,unit]]
    exact ⟨1,le_rfl,fun _ => .prim _⟩
  have bound : oneCost C (d-i) ≤ small C B :=
    le_sup (f:=oneCost C) (mem_Icc.mpr (by have := t.short;omega))
  exact ⟨_,(eu.seq (ev.seq inc)).weaken (by omega),out⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramCycle
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
theorem fuel_step {e cost : ℕ} (lt : i<k)
    (bound : cost + groups k e B * large C k ≤ 2+groups k d B * large C k) :
    1+(cost+(small C B+8))+1 + fuel C k B e (i+1) ≤ fuel C k B d i := by
  unfold fuel
  rw [show k-i=k-(i+1)+1 by omega,add_mul,one_mul]
  omega

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
include tape in
theorem loop_run (w : Setup C (radix P n) n a h B G)
    (t : Track C (radix P n) n a h B G s z l d i) :
    ∃ y, Timed P X Y (cycle C.S C.K) z y (fuel C k B d i) ∧
      ∃ m, Track C (radix P n) n a h B G s y m k k := by
  suffices aux : ∀ r i l d z, i+r=k → Track C (radix P n) n a h B G s z l d i →
      ∃ y, Timed P X Y (cycle C.S C.K) z y (fuel C k B d i) ∧
        ∃ m, Track C (radix P n) n a h B G s y m k k by
    exact aux (k-i) i l d z (by have := t.now.trans t.valid;omega) t
  intro r
  induction r with
  | zero =>
    intro i l d z eq track
    have e : i=k := by omega
    have f : d=k := by have := track.valid;have := track.now;omega
    subst i d
    have stop : ¬z.reg 152≤z.reg 157 := by rw [track.cur,track.stop];have := w.room.pos;omega
    exact ⟨z,⟨2,by unfold fuel;omega,fun _ => .whileFalse stop⟩,l,track⟩
  | succ r ih =>
    intro i l d z eq track
    have lt : i<k := by omega
    obtain ⟨m,e,c,u,eu,tu,pos,bound⟩ := choose_run P X Y tape z w track lt
    obtain ⟨v,ev,tv⟩ := advance_run P X Y tape u w tu pos
    obtain ⟨y,ey,last⟩ := ih (i+1) 1 e v (by omega) tv
    have test : z.reg 152≤z.reg 157 := by rw [track.cur,track.stop];omega
    exact ⟨y,((eu.seq ev).advance test y _ ey).weaken (fuel_step lt bound),last⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramStart
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
structure Start (C : Arena) (n a B : ℕ) (G : SquareZ k) (s : Data) : Prop where
  ready : C.Ready n s
  pos : s.reg 132=a
  args : shiftArg C s
  cur : s.reg 152=0
  last : s.reg 154=0
  top : s.reg 155=k
  jump : s.reg 156=B
  stop : s.reg 157=k-1
  ptr : s.reg 159=300*n^5
  fresh : ∀ t<C.q, s.mem (C.slot a 2+3+t)=0 ∧ s.mem (300*n^5+t)=0
  data : Holds C a 0 s (scaled G C.b)

theorem ones (q p : ℕ) (hq : 0<q) (first : s.mem p=1)
    (rest : ∀ j<q, 0<j → s.mem (p+j)=0) : Code s q p 1 := by
  have h : 1 < 2^q := Nat.one_lt_two_pow (by omega)
  have e : res q 1=1 := (res_cast q 1).trans (Nat.mod_eq_of_lt h)
  intro j hj
  rw [e]
  by_cases h0 : j=0
  · subst j;simp [first]
  · rw [rest j hj (by omega),Nat.div_eq_of_lt (Nat.one_lt_two_pow h0),Nat.zero_mod]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem boot_run (w : Setup C (radix P n) n a h B G) (init : Start C n a B G s) :
    ∃ z, Timed P X Y (boot C.S) s z (3+setupTime C k) ∧ Stable s z 122 ∧
      z.mem=s.mem ∧ Board C (radix P n) n a k z := by
  let u := calculate P X Y tape s bootOps
  have eu : Exec P X Y tape (straight bootOps) s 3 u := straight_exec P X Y _ _ _
  have f : Stable s u 122 := by
    intro j hj
    simp [u,calculate,bootOps,Prim.eval,Data.write,show j≠120 by omega,show j≠121 by omega,
      show j≠122 by omega]
  have cap := w.fits
  have := w.room.ten
  have := w.room.space
  have := w.room.cap
  have ent : Enter C n u a k 0 := by
    refine ⟨init.ready.keep f (fun _ _ => rfl),?_⟩
    simp [u,calculate,bootOps,Cursor,Prim.eval,Data.write,Op.eval,init.top,init.pos,init.ready.base.2.2,
      Nat.mod_eq_of_lt (by omega : k<radix P n),Nat.mod_eq_of_lt (by omega : a<radix P n)]
  obtain ⟨z,ez,sz,mz,bz⟩ := prepare_correct P X Y tape u w.room ent w.hb
  have st : Stable s z 122 := fun j hj => (sz j (by omega)).trans (f j hj)
  exact ⟨z,(timed_of (by rfl) eu le_rfl).seq ez,st,mz,w.room,ent.regs sz mz,bz,
    (st 132 (by decide)).trans init.pos⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.PivotTargetRoom
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix Fast
variable {S : Scheme} {n q k a d u K m N : ℕ}
def targetBase (n : ℕ) := 312*n^5

structure TargetRoom (S : Scheme) (K m n k q a d u N : ℕ) : Prop where
  pos : 0<k
  hk : k≤q
  hn : 200≤n
  left : a+k*q*K^m≤u
  right : d+k*k*K^m≤u
  out : targetBase n+q*k*K^m≤u
  enough : Enough S K (depth S.n q) m N
  cap : u+GridMul.size S K (depth S.n q) m<N

namespace TargetRoom
variable (h : TargetRoom S K m n k q a d u N)
include h
theorem hw : 0<K^m := Nat.pow_pos (by have := h.enough.hk;omega)

theorem fit : u<N := (Nat.le_add_right _ _).trans_lt h.cap

theorem qpos : 0<q := h.pos.trans_le h.hk

theorem wfit : q*K^m<N := by
  have le := Nat.le_mul_of_pos_left q h.pos
  exact (Nat.mul_le_mul_right _ le).trans_lt ((Nat.le_add_left _ _).trans_lt (h.left.trans_lt h.fit))

theorem kfit : k*K^m<N := (Nat.mul_le_mul_right _ h.hk).trans_lt h.wfit

theorem qfit : q<N := (Nat.le_mul_of_pos_right _ h.hw).trans_lt h.wfit

theorem width : K^m<N := (Nat.le_mul_of_pos_left _ h.qpos).trans_lt h.wfit

theorem limit : S.R^(depth S.n q)*K^m<N := by
  have := h.cap
  unfold GridMul.size at this
  omega

theorem mfit : m<N := Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left h.enough.hk _).trans h.width.le)

theorem grids : GridMul.Room S K (depth S.n q) m q k k
    (Grid.row a q (K^m)).transpose (Grid.row d k (K^m)) (Grid.row (targetBase n) k (K^m)) u N := by
  have qb := (depth_bounds S.hn h.qpos).2.1
  refine ⟨h.enough,h.qpos,h.pos,h.pos,qb,h.hk.trans qb,h.hk.trans qb,⟨h.width,h.wfit,?_⟩,
    ⟨h.kfit,h.width,?_⟩,⟨h.kfit,h.width,?_⟩,Grid.row_free _ _ _ le_rfl,h.cap⟩
  · intro i j
    change a+i.val*K^m+j.val*(q*K^m)+K^m≤u
    rw [add_right_comm a]
    exact (cell_end j i _ _).trans h.left
  · exact fun i j => (cell_end i j _ _).trans h.right
  · exact fun i j => (cell_end i j _ _).trans h.out

end TargetRoom
end XYSort.RAM.PJ.GP
end

-- Solutions.PivotTargetArgs
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix Fast
variable {S : Scheme} {n q k a d u K m N : ℕ} {s z : Data}
structure TargetArgs (s : Data) (w m k q a d u : ℕ) : Prop where
  w124 : s.reg 124=w
  m125 : s.reg 125=m
  w140 : s.reg 140=w
  k141 : s.reg 141=k
  a143 : s.reg 143=a
  d112 : s.reg 112=d
  u145 : s.reg 145=u
  q146 : s.reg 146=q

theorem TargetArgs.keep {w l : ℕ} (args : TargetArgs s w m k q a d u)
    (st : Stable s z l) (hl : l≤101) : TargetArgs z w m k q a d u := by
  cases args
  constructor <;> rw [st _ (by omega)] <;> assumption

theorem TargetRoom.depthFit (h : TargetRoom S K m n k q a d u N) : depth S.n q<N := by
  have hn := S.hn
  have nr : S.n≤S.R := (Nat.le_mul_of_pos_left _ (by omega)).trans S.width
  exact Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left (hn.trans nr) _).trans
    ((Nat.le_mul_of_pos_right _ h.hw).trans h.limit.le))

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1700000 in
theorem args_run (h : TargetRoom S K m n k q a d u (radix U n))
    (base : Base n s) (args : TargetArgs s (K^m) m k q a d u)
    (r100 : s.reg 100=depth S.n q) (r101 : s.reg 101=S.R^(depth S.n q)*K^m) :
    ∃ z, Exec U X Y tape targetArgs s 21 z ∧ z.mem=s.mem ∧ Stable s z 96 ∧
      GridMul.Args z S K (depth S.n q) m q k k
        (Grid.row a q (K^m)).transpose (Grid.row d k (K^m)) (Grid.row (targetBase n) k (K^m)) u := by
  let v := calculate U X Y tape s targetViews
  have ev : Exec U X Y tape (straight targetViews) s 13 v := straight_exec U X Y _ _ _
  have sv : Stable s v 96 := by
    intro j hj
    simp only [v,targetViews,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
      show j≠88 by omega,show j≠89 by omega,show j≠90 by omega,show j≠91 by omega,show j≠92 by omega,
      show j≠93 by omega,show j≠94 by omega,show j≠95 by omega,show j≠96 by omega]
  have regs : v.reg 88=a ∧ v.reg 89=K^m ∧ v.reg 90=q*K^m ∧
      v.reg 91=d ∧ v.reg 92=k*K^m ∧ v.reg 93=K^m ∧
      v.reg 94=targetBase n ∧ v.reg 95=k*K^m ∧ v.reg 96=K^m := by
    have lt : 312*n^5<radix U n := (Nat.le_add_right _ _).trans_lt (h.out.trans_lt h.fit)
    have hn : 0<n := lt_of_lt_of_le (by decide) h.hn
    have hp : 0<n^5 := by positivity
    have le4 := Nat.pow_le_pow_right hn (by decide : 4≤5)
    have le2 := Nat.pow_le_pow_right hn (by decide : 2≤5)
    simp (config:={decide:=true}) only [v,targetViews,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,base.2.2,args.w140,args.a143,args.d112,args.k141,args.q146,add_zero,
      targetBase,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
      Nat.mod_eq_of_lt (show n^2<radix U n by omega),Nat.mod_eq_of_lt (show n^4<radix U n by omega),
      Nat.mod_eq_of_lt (show n^5<radix U n by omega),Nat.mod_eq_of_lt (show 312<radix U n by omega),
      Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt ((Nat.le_add_right _ _).trans_lt (h.left.trans_lt h.fit)),
      Nat.mod_eq_of_lt ((Nat.le_add_right _ _).trans_lt (h.right.trans_lt h.fit)),
      Nat.mod_eq_of_lt h.width,Nat.mod_eq_of_lt h.wfit,Nat.mod_eq_of_lt h.kfit,and_self]
  let z := calculate U X Y (dropTape tape 13) v targetParams
  have ez : Exec U X Y (dropTape tape 13) (straight targetParams) v 8 z := straight_exec U X Y _ _ _
  have sz : Stable v z 87 := by
    intro j hj
    simp only [z,targetParams,calculate,Prim.eval,Data.write,if_false,show j≠80 by omega,
      show j≠81 by omega,show j≠82 by omega,show j≠83 by omega,show j≠84 by omega,
      show j≠85 by omega,show j≠86 by omega,show j≠87 by omega]
  have av := args.keep sv (by decide)
  have regs' : z.reg 80=depth S.n q ∧ z.reg 81=m ∧ z.reg 82=q ∧ z.reg 83=k ∧
      z.reg 84=k ∧ z.reg 85=K^m ∧ z.reg 86=S.R^(depth S.n q)*K^m ∧ z.reg 87=u := by
    simp (config:={decide:=true}) only [z,targetParams,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,(sv 9 (by decide)).trans base.2.2,(sv 100 (by decide)).trans r100,
      (sv 101 (by decide)).trans r101,av.m125,av.w140,av.q146,av.k141,av.u145,add_zero,
      Nat.mod_eq_of_lt h.depthFit,Nat.mod_eq_of_lt h.mfit,Nat.mod_eq_of_lt h.qfit,
      Nat.mod_eq_of_lt (h.hk.trans_lt h.qfit),Nat.mod_eq_of_lt h.width,
      Nat.mod_eq_of_lt h.limit,Nat.mod_eq_of_lt h.fit,and_self]
  obtain ⟨r88,r89,r90,r91,r92,r93,r94,r95,r96⟩ := regs
  obtain ⟨r80,r81,r82,r83,r84,r85,r86,r87⟩ := regs'
  exact ⟨z,.seq ev ez,rfl,stable_trans sv sz le_rfl (by decide),r80,r81,r82,r83,r84,r85,r86,r87,
    ⟨r88,r89,r90⟩,⟨r91,r92,r93⟩,⟨r94,r95,r96⟩⟩

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotTarget
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix Fast
variable {S : Scheme} {n q k a d u K m : ℕ}
theorem Rect_copy {x y p : ℕ} {s z : Data} {A : Matrix (Fin x) (Fin y) ℤ}
    (h : Rect s p a (y*p) p A) (eq : z.mem=s.mem) : Rect z p a (y*p) p A := by
  intro i j t ht;rw [eq];exact h i j t ht

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1300000 in
theorem target_run (A : Matrix (Fin k) (Fin q) ℤ) (B : Matrix (Fin k) (Fin k) ℤ)
    (h : TargetRoom S K m n k q a d u (radix U n))
    (base : Base n s) (args : TargetArgs s (K^m) m k q a d u)
    (left : Rect s (K^m) a (q*K^m) (K^m) A)
    (right : Rect s (K^m) d (k*K^m) (K^m) B) :
    ∃ t≤targetTime S K m q, ∃ z, Exec U X Y tape (target S K) s t z ∧ Stable s z 122 ∧
      (∀ j, j<u ∨ u+GridMul.size S K (depth S.n q) m≤j →
        j<targetBase n ∨ targetBase n+q*k*K^m≤j → z.mem j=s.mem j) ∧
      Rect z (K^m) (targetBase n) (k*K^m) (K^m) (Aᵀ*B) := by
  let v := s.write (radix U n) 122 (s.reg 146+s.reg 9)
  have ev : Exec U X Y tape (.bin 122 .add 146 9) s 1 v := .prim _
  have sv : Stable s v 122 := by
    intro j hj
    simp only [v,Data.write,if_neg (show j≠122 by omega)]
  have av : TargetArgs v (K^m) m k q a d u := ⟨args.w124,args.m125,args.w140,args.k141,
    args.a143,args.d112,args.u145,args.q146⟩
  have rv : v.reg 122=q := by
    change (s.reg 146+s.reg 9)%radix U n=_
    rw [args.q146,base.2.2,add_zero,Nat.mod_eq_of_lt h.qfit]
  obtain ⟨y,ey,my,sy,r100,r101⟩ := GridMul.measure_correct U X Y (dropTape tape 1) v S
    (base_keep base sv) h.qpos h.hw h.limit rv av.w124
  let τ := dropTape (dropTape tape 1) (GridMul.measureCost (depth S.n q))
  have ky : Stable s y 122 := stable_trans sv sy le_rfl (by decide)
  obtain ⟨w,ew,mw,sw,aw⟩ := args_run U X Y τ y h (base_keep base ky) (av.keep sy le_rfl) r100 r101
  have kw : Stable s w 122 := stable_trans ky sw le_rfl (by decide)
  have mem : w.mem=s.mem := mw.trans my
  have l : (Grid.row a q (K^m)).Holds w (K^m) A := Rect_copy left mem
  obtain ⟨t,ht,z,ez,sz,fz,out⟩ := GridMul.mul_correct U X Y (dropTape τ 21) w
    (base_keep base kw) aw h.grids l.transpose (Rect_copy right mem)
  refine ⟨_,Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left ht _) _) _,z,
    .seq ev (.seq ey (.seq ew ez)),stable_trans kw sz le_rfl (by decide),?_,out⟩
  intro j hj ho
  refine (fz _ hj (fun i l => ?_)).trans (congrFun mem _)
  change j<targetBase n+i.val*(k*K^m)+l.val*K^m ∨
    targetBase n+i.val*(k*K^m)+l.val*K^m+K^m≤j
  have := cell_end i l (targetBase n) (K^m)
  omega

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
def PlaceFrame (n : ℕ) (s z : Data) :=
  ∀ i, i<n^6 → (i<24*n^5 ∨ 26*n^5≤ i) → (i<100*n^5 ∨ 102*n^5≤ i) →
    i<313*n^5 → z.mem i=s.mem i

structure Placed (C : Arena) (n : ℕ) (s z : Data) (g : Fin M → Fin q → ℤ)
    (J : Finset (Fin M)) : Prop where
  cfg : Configured C n q J.card z
  prepared : Start C n (origin C) (chunk n) (GramBatch.gramZ g (J.orderEmbOfFin rfl)) z
  frame : PlaceFrame n s z
  panel : Rect z C.q (313*n^5) (q*C.q) C.q (PJ.GP.pivot g J)

theorem InitSpace.cap (w : InitSpace S K n q k (radix U n)) (hf : capFactor S K≤U.factor) :
    n^10*n^10+2*n^10+2 < radix U n := by
  have hn := w.hn
  unfold capFactor at hf
  have big := radix_power_lt U n (by omega : 21≤U.factor+1)
  have pow := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 10≤20)
  have mul := Nat.mul_le_mul_right (n^20) hn
  rw [←pow_succ'] at mul
  norm_num at mul
  rw [←pow_add];norm_num
  have := Nat.pow_pos (n:=10) (by omega : 0<n)
  omega

theorem InitSpace.aux (w : InitSpace S K n q k (radix U n)) :
    let C := arena S K n q k
    k*k*C.q≤k*q*C.q ∧ k*q*C.q≤4*n^5 ∧
    origin C+3+k*k*C.q < radix U n ∧ C.b<C.q ∧
    origin C+3+k*k*C.q≤C.slot (origin C) 2+3 := by
  intro C
  have src := w.source
  have dim := w.dim
  have hn := w.hn
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  have small : C.q≤n^3 := w.small
  have cap := w.word
  have lo : 8*C.b+16≤C.q := w.slot.fixed.2.2.1
  have a := Nat.mul_le_mul_right C.q (Nat.mul_le_mul_left k dim)
  have area := Nat.mul_le_mul (Nat.mul_le_mul (dim.trans src) src) small
  rw [show 2*n*(2*n)*n^3=4*n^5 by ring] at area
  have eq : origin C=n^6+C.q := rfl
  have eq' : C.slot (origin C) 2=origin C+2*n^8 := rfl
  exact ⟨a,area,by omega,by omega,by omega⟩

theorem Configured.preserve {C : Arena} (old : Configured C n q k s) (st : Stable s z 83)
    (empty : Code z C.q C.zero 0) : Configured C n q k z := by
  obtain ⟨⟨base,t,prec,ex,bits,delta,pow,zero,scratch,width,_⟩,a,
    ⟨b,c⟩,d,e,f,g,i,j,l,m,o,p,t',u,v⟩ := old
  refine ⟨⟨UF.base_eq base st,?_,?_,?_,?_,?_,?_,?_,?_,?_,empty⟩,
    ?_,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [st _ (by decide)];assumption

set_option maxHeartbeats 2000000 in
theorem place_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (L : Vertex n → Fin q → ℤ) (J : Finset (Fin M))
    (w : InitSpace S K n q J.card (radix U n)) (hf : capFactor S K≤U.factor)
    (hm : M≤n^2) (hc : matchingCount n≤n) (base : Base n s)
    (old : Compiled s tag P Q L) (out : PJ.Output s n J) (r34 : s.reg 34=M) (rq : s.reg 81=q)
    (small : ∀ i∈J, ∀ j, (PJ.Row P Q (Gap.OpMap.output L) i j).natAbs ≤ n^4)
    (ind : LinearIndependent ℝ (Gram.euclid (PJ.Row P Q (Gap.OpMap.output L)) (J.orderEmbOfFin rfl)))
    (blank : ∀ i, n^6≤ i → s.mem i=0)
    (clear : ∀ i, 300*n^5≤ i → i<301*n^5 → s.mem i=0) :
    let C := arena S K n q J.card
    let g := PJ.Row P Q (Gap.OpMap.output L)
    Setup C (radix U n) n (origin C) (height n q) (chunk n) (GramBatch.gramZ g (J.orderEmbOfFin rfl)) ∧
    ∃ t≤placeTime n J.card q C.q, ∃ z, Exec U X Y tape (place S K) s t z ∧
      Placed C n s z g J ∧ Compiled z tag P Q L := by
  intro C g
  have hn := w.hn
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  have len : C.q≤n^3 := w.small
  have width : 0<C.q := w.slot.fixed.qpos
  have start : origin C=n^6+C.q := rfl
  have area : 313*n^5+J.card*q*C.q≤n^6 := w.area
  obtain ⟨_,_,fit,prec,far⟩ := w.aux
  have ok := w.setup (system (by omega) w.source w.dim
    (fun i => small _ (J.orderEmbOfFin_mem rfl i)) ind)
  refine ⟨ok,?_⟩
  obtain ⟨t,ht,y,ey,ky,my,cy⟩ := initial_run U X Y tape w base hm r34 rq out.count blank
  have oy : PJ.Output y n J := out.same my
  have done := old.copy (by omega) hm (z:=y) (fun _ _ => congrFun my _)
    (fun _ _ _ => congrFun my _) (fun _ _ _ => congrFun my _)
  obtain ⟨u,hu,z,ez,kz,_,cz,fz,panel,gram⟩ := PJ.GP.build_run U X Y (dropTape tape t) y
    tag P Q L J (by omega) w.source w.dim w.order hm hc (w.cap hf) cy.ready.base done oy
    ((ky _ (by decide)).trans rq) cy.count cy.wide cy.bits cy.pivot cy.gram width prec
    (by omega) (by change 313*n^5+J.card*q*C.q≤origin C+3;omega) fit small
  have fr (j) (a : j<24*n^5 ∨ 26*n^5≤j) (b : j<100*n^5 ∨ 102*n^5≤j)
      (c : j<313*n^5 ∨ 313*n^5+J.card*q*C.q≤j)
      (d : j<origin C+3 ∨ origin C+3+J.card*J.card*C.q≤j) :
      z.mem j=s.mem j := (fz _ a b c d).trans (congrFun my _)
  have frame : PlaceFrame n s z := fun i hi a b c => fr i a b (.inl c) (by omega)
  have empty : Code z C.q C.zero 0 := by
    intro i hi
    change z.mem (n^6+i)=_
    rw [fr _ (by omega) (by omega) (by omega) (by omega),blank _ (by omega)]
    simp [res]
  have cfg := cy.preserve kz empty
  refine ⟨t+u,Nat.add_le_add ht hu,z,.seq ey ez,⟨cfg,
    ⟨cfg.ready,cfg.root,cfg.args,cfg.cur,cfg.last,cfg.top,cfg.jump,cfg.stop,cfg.ptr,?_,?_⟩,
    frame,panel⟩,cz⟩
  · intro i hi
    have cs : origin C≤C.slot (origin C) 2 := Nat.le_add_right _ _
    change origin C+3+J.card*J.card*C.q≤C.slot (origin C) 2+3 at far
    change i<C.q at hi
    rw [fr _ (by omega) (by omega) (by omega) (by omega),blank _ (by omega),
      frame _ (by omega) (by omega) (by omega) (by omega),clear _ (by omega) (by omega)]
    exact ⟨rfl,rfl⟩
  · have eq : PJ.GP.pivot g J*(PJ.GP.pivot g J)ᵀ=GramBatch.gramZ g (J.orderEmbOfFin rfl) := by
      ext i j; simp [Matrix.mul_apply,PJ.GP.pivot,GramBatch.gramZ]
    have data : Rect z C.q (origin C+3) (J.card*C.q) C.q
        ((PJ.GP.pivot g J*(PJ.GP.pivot g J)ᵀ).map fun x => x*2^C.b) := gram
    rw [eq] at data
    unfold Holds Arena.grid Arena.slot
    rw [zero_mul,add_zero]
    exact data

end XYSort.RAM.FP.GB
end

-- Solutions.GramTargetRoom
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Fast
theorem InitSpace.target (w : InitSpace S K n q k (radix U n))
    (hf : capFactor S K≤U.factor) (nb : S.n≤n) :
    let C := arena S K n q k
    PJ.GP.TargetRoom S K C.m n k q (313*n^5) (C.slot (origin C) 2+3) C.scratch (radix U n) := by
  intro C
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers w.hn
  have hq := w.source
  have up : n^3≤(n+1)^3 := Nat.pow_le_pow_left (by omega) _
  have ub : K*(8*C.b+16)≤(n+1)^3 :=
    (Nat.mul_le_mul w.kb w.prec).trans ((show n*n^2=n^3 by ring).le.trans up)
  have dm : S.n*q≤(n+1)^3 :=
    (Nat.mul_le_mul nb hq).trans (by rw [show n*(2*n)=2*n^2 by ring];omega)
  have pos : 0<8*C.b+16 := by omega
  have qp := w.order.trans_le w.dim
  obtain ⟨xx,xy,_⟩ := w.aux
  change k*k*C.q≤k*q*C.q at xx
  change k*q*C.q≤4*n^5 at xy
  have len : C.q≤n^3 := w.small
  have hn := w.hn
  unfold capFactor at hf
  refine ⟨w.order,w.dim,by omega,?_,?_,?_,
    enough_of_bounds S w.par qp pos dm ub (by omega),?_⟩
  · change 313*n^5+k*q*C.q≤n^11
    omega
  · change n^6+C.q+2*n^8+3+k*k*C.q≤n^11
    omega
  · change 312*n^5+q*k*C.q≤n^11
    rw [mul_comm q k];omega
  · have ws : FM.Multi.workspace S K (depth S.n q) C.m ≤ (n+1)^(3*productFactor S K) :=
      workspace_of_bounds S w.par qp pos dm ub
    have area : S.R^(depth S.n q)*K^C.m ≤ FM.Multi.workspace S K (depth S.n q) C.m := by
      have h := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : K≤2*K) C.m)
        (show S.R^(depth S.n q)≤3*S.R^(depth S.n q) by omega)
      rw [mul_comm] at h
      unfold FM.Multi.workspace
      omega
    apply lt_of_le_of_lt _ w.slot.cap
    change n^11 + GridMul.size S K (depth S.n q) C.m ≤ n^11 + 3*(n+1)^(3*productFactor S K)
    unfold GridMul.size
    omega

theorem InitSpace.dets (w : InitSpace S K n q k (radix U n)) :
    address (arena S K n q k) n (k+1) ≤ 301*n^5 := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers w.hn
  have hn := w.hn
  have dim := w.dim.trans w.source
  have est := Nat.mul_le_mul (by omega : k+1≤3*n) w.small
  rw [show 3*n*n^3=3*n^4 by ring] at est
  unfold address
  omega

end XYSort.RAM.FP.GB
end

-- Solutions.GramInitialize
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1500000 in
include tape in
theorem init_run (w : Setup C (radix P n) n a h B G) (start : Start C n a B G s) :
    ∃ z, Timed P X Y (init C.S) s z (3+setupTime C k+2) ∧
      Track C (radix P n) n a h B G s z k 0 0 := by
  obtain ⟨u,eu,st,mem,bu⟩ := boot_run P X Y tape s w start
  let v := u.store 112 1
  let z := v.store 159 1
  have ev : Timed P X Y (.store 112 1) u v 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have ez : Timed P X Y (.store 159 1) v z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have left : u.reg 112 = C.slot a 2+3 := (bu.bank.ptr 2 (by decide)).2.1
  have right : u.reg 159 = 300*n^5 := (st 159 (by decide)).trans start.ptr
  have save (t : ℕ) :
      z.mem t = if t=300*n^5 then 1 else if t=C.slot a 2+3 then 1 else s.mem t := by
    simp [z,v,Data.store,left,right,mem,bu.bank.base.2.1]
  have top := w.room.lo
  have hp := w.room.fixed.qpos
  have here : 300*n^5+C.q≤C.zero := by simpa [address] using below w (Nat.zero_le k)
  have later : a≤C.slot a 2 := by unfold Arena.slot;omega
  have cap := w.room.gridCap 2 (by decide)
  have step := w.room.fixed.step
  have high := w.room.space
  have empty : Code z C.q C.zero 0 := by
    intro t ht
    rw [save,if_neg (by omega),if_neg (by omega)]
    exact start.ready.empty t ht
  have board : Board C (radix P n) n a k z := board_keep bu (fun _ _ => rfl) empty
  have stable : Stable s z 122 := st
  have x : Code z C.q (C.slot a 2+3) 1 := by
    refine ones _ _ hp (by rw [save];split <;> simp) ?_
    intro t ht h
    rw [save,if_neg (by omega),if_neg (by omega)]
    exact (start.fresh t ht).1
  have y : Code z C.q (address C n 0) 1 := by
    simp only [address,zero_mul,add_zero]
    refine ones _ _ hp (by rw [save,if_pos rfl]) ?_
    intro t ht h
    rw [save,if_neg (by omega),if_neg (by omega)]
    exact (start.fresh t ht).2
  refine ⟨z,eu.seq (ev.seq ez),board,start.args.move (fun j hj => st j (by omega)),?_,
    scalar_iff.mpr (by rw [lead_zero];exact x),?_,?_,fun j hj => st _ (by omega),
    (stable _ (by decide)).trans start.cur,(stable _ (by decide)).trans start.last,
    (stable _ (by decide)).trans start.top,(stable _ (by decide)).trans start.jump,
    (stable _ (by decide)).trans start.stop,(stable _ (by decide)).trans start.ptr,
    Nat.zero_le _,le_rfl,Nat.zero_le _,fun _ lt => False.elim (lt_irrefl _ lt)⟩
  · intro i j t ht
    have cell := bu.cell 0 (by decide)
    have lo := cell.low_base i j
    have hi := cell.high i j
    have := C.slot_lt a (by decide : 0 < 2)
    unfold Grid.atCell at lo hi
    rw [save,if_neg (by omega),if_neg (by omega)]
    exact start.data i j t ht
  · intro i hi;obtain rfl := Nat.eq_zero_of_le_zero hi;rw [lead_zero];exact y
  · intro j hj
    have seq := monotone C n (by omega : 0<k+1)
    obtain ⟨p,q⟩ := hj
    simp only [address,zero_mul,add_zero] at seq q
    rw [save,if_neg (by omega),if_neg (by omega)]

include tape in
theorem determinants_run (w : Setup C (radix P n) n a h B G) (start : Start C n a B G s) :
    ∃ z, Timed P X Y (determinants C.S C.K) s z (detCost C k B) ∧
      ∃ l, Track C (radix P n) n a h B G s z l k k := by
  obtain ⟨v,ev,tv⟩ := init_run P X Y tape s w start
  obtain ⟨z,ez,last⟩ := loop_run P X Y tape w tv
  exact ⟨z,ev.seq ez,last⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramSpine
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
def diagGrid (C : Arena) (a : ℕ) : Grid := ⟨C.slot a 2+3,C.width+C.q,0⟩

theorem diag_addr (C : Arena) (a : ℕ) (i : Fin k) (j : Fin 1) :
    (diagGrid C a).atCell i j=(C.grid a 2).atCell i i := by
  simp [Grid.atCell,diagGrid,Arena.grid,Grid.row,Arena.width,mul_add,add_assoc]

theorem diag_slot (b : Board C R n a k s) :
    InSlot C a 2 (diagGrid C a) k 1 := by
  have f := b.cell 2 (by decide)
  refine ⟨by decide,fun i j => (f.low i i).trans_eq (diag_addr C a i j).symm,
    fun i j => by rw [diag_addr];exact f.high i i,?_⟩
  intro i j x y ne
  change Apart ((diagGrid C a).atCell i j) C.q ((diagGrid C a).atCell x y) C.q
  rw [diag_addr,diag_addr]
  apply f.free
  intro e
  exact ne (Prod.ext (Prod.mk.inj e).1 (Subsingleton.elim _ _))

def rows (k : ℕ) (u : ℤ) : Matrix (Fin k) (Fin 1) ℤ := Matrix.of (fun _ _ => u)

theorem after_diag {w : ℤ} (b : Board C R n a k s)
    (zero : Holds C a 2 s (0 : SquareZ k)) (ch : Changed C s z (diagGrid C a) k 1)
    (writes : (diagGrid C a).Holds z C.q (rows k w)) :
    Holds C a 2 z (diagonal (fun _ => w) : SquareZ k) := by
  intro x y
  change Code z C.q ((C.grid a 2).atCell x y) _
  by_cases e : x=y
  · subst y
    rw [diagonal_apply_eq,← diag_addr _ _ _ 0];exact writes x 0
  rw [diagonal_apply_ne _ e]
  have f := b.cell 2 (by decide)
  intro t ht
  refine (ch.frame _ (Or.inl (by have := f.below b.room x y;omega)) ?_).trans (zero x y t ht)
  intro i j
  rw [diag_addr]
  have h : Apart ((C.grid a 2).atCell x y) C.q ((C.grid a 2).atCell i i) C.q :=
    f.free _ _ _ _ (fun eq => e ((Prod.mk.inj eq).1.trans (Prod.mk.inj eq).2.symm))
  unfold Apart at h
  omega

theorem stride_cap (room : C.Room R a j k) : C.width+C.q<R := by
  have pos := room.pos.trans_le room.dim
  have step := room.fixed.step
  have h := room.ten
  have := room.space
  have := room.cap
  have := Nat.mul_le_mul_right C.q (Nat.le_mul_of_pos_left C.D pos)
  unfold Arena.width;omega

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem diag_run {w : ℤ} (b : Board C (radix P n) n a k s)
    (zero : Holds C a 2 s (0 : SquareZ k)) (arr : Code s C.q p w) (hi : p+C.q≤C.zero)
    (base : s.reg 151=p) (stride : s.reg 152=C.width+C.q) (unit : s.reg 153=1) :
    ∃ z, Timed P X Y putDiag s z (mapTime C k) ∧ C.Keep s z (C.slot a 2) ∧
      Board C (radix P n) n a k z ∧ Changed C s z (diagGrid C a) k 1 ∧ Holds C a 2 z (diagonal (fun _ => w) : SquareZ k) := by
  let src : Grid := ⟨p,0,0⟩
  have cell := diag_slot b
  have cap := b.room.cap
  have space := b.room.space
  have := b.room.ten
  have lo := b.room.lo
  have r : src.Room k 1 C.q (radix P n) := by
    intro i j
    simpa [src] using (show p+C.q<radix P n by omega)
  have sep : src.Separate (diagGrid C a) k 1 C.q := by
    intro i j x y
    have := cell.low_base x y
    left
    simp only [Grid.atCell,src,mul_zero,add_zero] at *;omega
  have read : diagPins.A.read s (radix P n) src :=
    ⟨⟨by decide,base,show p<radix P n by omega⟩,b.bank.blank,b.bank.blank⟩
  have write : diagPins.O.read s (radix P n) (diagGrid C a) :=
    ⟨b.bank.ptr 2 (by decide),⟨by decide,stride,stride_cap b.room⟩,b.bank.blank⟩
  have all : src.Holds s C.q (rows k w) := by intro i j;simpa [src,rows] using arr
  have h1 : Reads s (radix P n) 153 1 := ⟨by decide,unit,by have := b.room.fixed.step;omega⟩
  obtain ⟨z,ez,ch,loc,bz,out⟩ := Stack.update P X Y tape s diagPins b.room b.bank
    ⟨b.room.pos,le_rfl⟩ ⟨by decide,b.room.pos⟩ r (b.room.zeros _ _) cell sep (cell.zeros b.room)
    ⟨b.room.fixed.qpos,rfl⟩ b.bank.total b.bank.blank b.read h1 read b.bank.zero write
    all (b.bank.zeros _ _) (copy_update _ _)
  exact ⟨z,ez,(ch.keep ((Nat.le_add_right _ _).trans (b.room.gridCap 2 (by decide)))
    (fun i j => (Nat.le_add_right _ _).trans (cell.low i j))
    (fun i j => (cell.below b.room i j).trans b.room.space)).keep,⟨b.room,b.entry.move loc (by omega),bz,
    (ch.stable _ (by decide)).trans b.pos⟩,ch,after_diag b zero ch out⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramFinal
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
structure Remain (C : Arena) (a : ℕ) (s z : Data) : Prop where
  regs : ∀ j, j<2 ∨ j=9 ∨ 131<j ∧ j<150 ∨ 159≤j → z.reg j=s.reg j
  mem : ∀ j, j<C.slot a 2 ∨ C.limit≤j → z.mem j=s.mem j

theorem Remain.trans (f : Remain C a s v) (g : Remain C a v z) : Remain C a s z :=
  ⟨fun _ hj => (g.regs _ hj).trans (f.regs _ hj),fun _ hj => (g.mem _ hj).trans (f.mem _ hj)⟩

theorem Remain.ofKeep (f : C.Keep s z (C.slot a j)) (hj : 2≤j) : Remain C a s z :=
  ⟨fun i hi => f.1 i (by omega),fun i hi =>
    f.2 i (by unfold Arena.slot at *;have := Nat.mul_le_mul_right C.step hj;omega)⟩

theorem Remain.low (f : Remain C a s z) (room : C.Room R a j k) (t : ℕ)
    (ht : t<C.zero ∨ C.limit≤t) : z.mem t=s.mem t :=
  f.mem t (by unfold Arena.slot;have := room.lo;omega)

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem finalOps_run (b : Board C (radix P n) n a k s)
    (high : address C n k+C.q≤C.zero) (top : s.reg 155=k) (ptr : s.reg 159=300*n^5) :
    ∃ z, Timed P X Y (straight finalOps) s z 4 ∧ Remain C a s z ∧ z.mem=s.mem ∧
      Board C (radix P n) n a k z ∧ z.reg 151=address C n k ∧
      z.reg 152=C.width+C.q ∧ z.reg 153=1 := by
  let z := calculate P X Y tape s finalOps
  have ez : Exec P X Y tape (straight finalOps) s 4 z := straight_exec P X Y _ _ _
  have reg (i : ℕ) (ok : i<151 ∨ 153 < i) : z.reg i=s.reg i := by
    simp [z,finalOps,calculate,Prim.eval,Data.write,show i≠151 by omega,show i≠152 by omega,
      show i≠153 by omega]
  have f : Control s z := ⟨fun i hi => reg i (by omega),rfl⟩
  refine ⟨z,timed_of (by rfl) ez le_rfl,⟨fun i hi => reg i (by omega),fun _ _ => rfl⟩,
    rfl,f.board b,?_⟩
  have cap := b.room.cap
  have := b.room.space
  have := b.room.ten
  have := b.room.lo
  have := b.room.fixed.step
  unfold address at high
  simp [z,finalOps,calculate,Prim.eval,Data.write,Op.eval,top,ptr,b.entry.ready.precision,
    b.entry.ready.width,Nat.mod_eq_of_lt (stride_cap b.room),address,
    Nat.mod_eq_of_lt (by omega : k*C.q<radix P n),
    Nat.mod_eq_of_lt (by omega : 300*n^5+k*C.q<radix P n),
    Nat.mod_eq_of_lt (by omega : 1<radix P n)]

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramMultiply
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
theorem front_id (G : SquareZ k) : front G k le_rfl=G := rfl

theorem det_full (G : SquareZ k) : lead G k=G.det := by rw [lead,dif_pos le_rfl,front_id]

def diagonalZ (G : SquareZ k) : SquareZ k := diagonal fun _ => G.det

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (z : Data)
include tape in
theorem rebuild_run (w : Setup C (radix P n) n a h B G)
    (t : Track C (radix P n) n a h B G s z l k k) :
    ∃ y, Timed P X Y (rebuild C.S C.K) z y (rebuildCost C k) ∧
      Remain C a z y ∧ Board C (radix P n) n a k y ∧ Holds C a 2 y (diagonalZ G) ∧
      ∃ N : SquareZ k, Holds C a 8 y N ∧ Estimate (G.map (Int.cast : ℤ → ℝ)) N h C.b := by
  obtain ⟨u,eu,su,mu,bu⟩ := resize_correct P X Y tape z t.top t.board w.hb w.room
  have arr : Holds C a 0 u (scaled G C.b) := Stack.carry z mu t.arr
  have cert : Certified (decode C.b (scaled G C.b)) h := by
    rw [decode_scaled];exact w.sys.cert k le_rfl
  obtain ⟨v,ev,kv,bv,N,res,est⟩ := launch_run P X Y tape u bu (by decide : 0≠7)
    (bu.cell _ (by decide)) (bu.bank.row _ (by decide)) arr (Nat.le_succ _) w.prec cert
  rw [decode_scaled] at est
  have src := beforeSlot w.room kv (by decide : 0<7) (by decide) w.size arr
  obtain ⟨x,ex,wr,zero⟩ := WLS.binary P X Y tape v bv 0 0 2 false false true
    (by decide) (by decide) (by decide) (by decide) (by decide) src src
  have clear : Holds C a 2 x (0 : SquareZ k) := by
    change Holds C a 2 x (scaled G C.b-scaled G C.b) at zero
    rwa [sub_self] at zero
  have rx : Remain C a z x :=
    Remain.trans (v:=u) ⟨fun _ hj => su _ (by omega),fun j _ => congrFun mu j⟩
      ((Remain.ofKeep kv (by decide)).trans (Remain.ofKeep (fixedSlot wr.ch (bv.cell _ wr.slot)
        w.room) (by decide)))
  have high := below w (le_refl k)
  obtain ⟨r,er,rr,mr,br,base,stride,unit⟩ := finalOps_run P X Y tape x wr.after high
    ((wr.ch.stable _ (by decide)).trans ((kv.1 _ (by decide)).trans ((su _ (by decide)).trans t.top)))
    ((rx.regs _ (by decide)).trans t.ptr)
  have read : Code r C.q (address C n k) G.det := by
    rw [← det_full G]
    exact fun i hi => ((rx.trans rr).low w.room _ (Or.inl (by omega))).trans (t.prev k le_rfl i hi)
  obtain ⟨y,ey,ky,by',ch,out⟩ := diag_run P X Y tape r br (Stack.carry x mr clear) read high
    base stride unit
  have first := wr.other (by decide : 8≤8) (by decide) res
  have last : Holds C a 8 y N :=
    (br.cell 8 (by decide)).preserve (diag_slot br) w.room (by decide) ch (Stack.carry x mr first)
  exact ⟨y,eu.seq (ev.seq (ex.seq (er.seq ey))),(rx.trans rr).trans (Remain.ofKeep ky le_rfl),
    by',out,N,last,est⟩

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramResult
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
structure Result (C : Arena) (R n a : ℕ) (G : SquareZ k) (s z : Data) : Prop where
  board : Board C R n a k z
  keep : SafeRegs s z
  frame : ∀ j, Outside C n k j → z.mem j=s.mem j
  code : ∀ i, i≤k → Code z C.q (address C n i) (lead G i)
  adj : Holds C a 2 z G.adjugate

theorem cofactor_product {N : SquareZ k} (w : Setup C R n a h B G)
    (est : Estimate (G.map (Int.cast : ℤ → ℝ)) N h C.b) (i j : Fin k) :
    G.adjugate i j = roundShift (C.b-1) ((diagonalZ G * N) i j) := by
  have small := w.sys.small k le_rfl
  rw [det_full] at small
  rw [diagonalZ,diagonal_mul]
  exact (exact_adj (w.sys.cert k le_rfl).pd est w.hb small i j).symm

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem compute_run (w : Setup C (radix P n) n a h B G) (start : Start C n a B G s) :
    ∃ z, Timed P X Y (compute C.S C.K) s z (duration C k B) ∧ Result C (radix P n) n a G s z := by
  obtain ⟨u,eu,l,t⟩ := determinants_run P X Y tape s w start
  obtain ⟨v,ev,rem,bv,diag,N,arr,est⟩ := rebuild_run P X Y tape u w t
  have args : shiftArg C v := ⟨(rem.regs _ (by decide)).trans t.args.1,
    (rem.regs _ (by decide)).trans t.args.2⟩
  obtain ⟨z,ez,kz,bz,out⟩ := scaleDown_run P X Y tape v bv args w.prec diag arr
    (cofactor_product w est) w.sys.cofactor
  have last := rem.trans (Remain.ofKeep kz le_rfl)
  refine ⟨z,eu.seq (ev.seq ez),bz,fun i hi => (last.regs i (by omega)).trans (t.keep i hi),
    fun j hj => (last.low w.room j hj.1).trans (t.off j hj),?_,out⟩
  intro i hi j hj
  have := below w hi
  exact (last.low w.room _ (Or.inl (by omega))).trans (t.prev i hi j hj)

end
end XYSort.RAM.FP.GB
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
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
theorem restoreRows_run (hn : 5000≤n) (cap : n^11<radix U n) (hm : M≤n^2) (base : Base n s)
    (word : s.mem (20*n^5+3)=M) :
    ∃ z, Exec U X Y tape (straight restoreRows) s 8 z ∧ Stable s z 34 ∧ z.mem=s.mem ∧ z.reg 34=M := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  have v0 : n^2<radix U n := by omega
  have v1 : n^4<radix U n := by omega
  have v2 : n^5<radix U n := by omega
  have v3 : 20<radix U n := by omega
  have v4 : 20*n^5<radix U n := by omega
  have v5 : 3<radix U n := by omega
  have v6 : 20*n^5+3<radix U n := by omega
  have v7 : M<radix U n := by omega
  refine ⟨_,straight_exec U X Y restoreRows tape s,?_,rfl,?_⟩
  · intro j hj; simp only [restoreRows,calculate,Prim.eval,Data.write,if_false,
      show j≠2 by omega,show j≠3 by omega,show j≠34 by omega]
  · simp (config:={decide:=true}) only [restoreRows,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,base.1,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
      show n^4*n=n^5 by ring,Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,
      Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,
      word,Nat.mod_eq_of_lt v7]

theorem run_args {y v : Data} {C : Arena} (cfg : Configured C n q k y)
    {G : SquareZ k} (h : Result C (radix U n) n (origin C) G y v) :
    PJ.GP.TargetArgs v C.q C.m k q (313*n^5) (C.slot (origin C) 2+3) C.scratch := by
  have r := h.board.entry.ready
  exact ⟨r.precision,r.exp,(h.keep _ (by decide)).trans cfg.wide,
    (h.keep _ (by decide)).trans cfg.count,(h.keep _ (by decide)).trans cfg.pivot,
    (h.board.bank.ptr 2 (by decide)).2.1,(h.keep _ (by decide)).trans cfg.scratch,
    (h.keep _ (by decide)).trans cfg.source⟩

set_option maxHeartbeats 2000000 in
theorem direct_run (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (L : Vertex n → Fin q → ℤ) (J : Finset (Fin M))
    (w : InitSpace S K n q J.card (radix U n)) (hf : capFactor S K≤U.factor)
    (nb : S.n≤n) (hm : M≤n^2) (hc : matchingCount n≤n) (base : Base n s)
    (old : Compiled s tag P Q L) (out : PJ.Output s n J) (r34 : s.reg 34=M) (rq : s.reg 81=q)
    (small : ∀ i∈J, ∀ j, (PJ.Row P Q (Gap.OpMap.output L) i j).natAbs ≤ n^4)
    (ind : LinearIndependent ℝ (Gram.euclid (PJ.Row P Q (Gap.OpMap.output L)) (J.orderEmbOfFin rfl)))
    (blank : ∀ i, n^6≤ i → s.mem i=0)
    (clear : ∀ i, 300*n^5≤ i → i<301*n^5 → s.mem i=0) (word : s.mem (20*n^5+3)=M) :
    let C := arena S K n q J.card
    let g := PJ.Row P Q (Gap.OpMap.output L)
    ∃ t≤directTime C n J.card q, ∃ z, Exec U X Y tape (direct S K) s t z ∧
      Request.AfterGram n C.q s z g J ∧ z.reg 125=C.m ∧ DirectFrame n s z ∧
      Compiled z tag P Q L ∧ Target z n C.q g J := by
  intro C g
  have hn := w.hn
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  have area : 313*n^5+J.card*q*C.q≤n^6 := w.area
  have dets : address C n (J.card+1) ≤ 301*n^5 := w.dets
  have ⟨ok,t,ht,y,ey,py,cy⟩ := place_run U X Y tape s tag P Q L J w hf hm hc base old out
    r34 rq small ind blank clear
  obtain ⟨v,⟨u,hu,ev⟩,hv⟩ := compute_run U X Y tape y ok py.prepared
  have args := run_args U py.cfg hv
  have panel : Rect v C.q (313*n^5) (q*C.q) C.q (PJ.GP.pivot g J) := by
    intro i j r hr
    have cell := (PJ.GP.cell_end i j _ _).trans area
    rw [hv.frame _ ⟨.inl (by change _<n^6;omega),.inr (by change address C n (J.card+1)≤_;omega)⟩]
    exact py.panel i j r hr
  let τ := dropTape (dropTape tape t) u
  have vb := hv.board.entry.ready.base
  obtain ⟨l,hl,b,eb,sb,fb,tgt⟩ := PJ.GP.target_run U X Y τ v (PJ.GP.pivot g J)
    (GramBatch.gramZ g (J.orderEmbOfFin rfl)).adjugate (w.target hf nb) vb args panel hv.adj
  have low (j) (h : j<312*n^5) : b.mem j=v.mem j :=
    fb j (.inl (by change j<n^11;omega)) (.inl h)
  have same (j) (h : j<300*n^5 ∨ 301*n^5≤j ∧ j<312*n^5) : b.mem j=y.mem j :=
    (low j (by omega)).trans (hv.frame _ ⟨.inl (by change _<n^6;omega),
      by change j<300*n^5+0*C.q ∨ address C n (J.card+1)≤j;omega⟩)
  obtain ⟨z,ez,kz,mz,rows⟩ := restoreRows_run U X Y (dropTape τ l) hn w.word hm
    (UF.base_eq vb sb) ((same _ (by omega)).trans ((py.frame _ (by omega) (by omega)
      (by omega) (by omega)).trans word))
  have frame : DirectFrame n s z := fun j h i r =>
    (congrFun mz _).trans ((same j r).trans (py.frame j (by omega) h i (by omega)))
  have st := PJ.stable_trans sb kz (le_refl 122) (by decide)
  refine ⟨t+(u+(l+8)),Nat.add_le_add ht (Nat.add_le_add hu (Nat.add_le_add_right hl _)),
    z,.seq ey (.seq (ev _) (.seq eb ez)),⟨UF.base_eq vb st,rows,(st _ (by decide)).trans args.w140,
      (st _ (by decide)).trans args.k141,fun j hj => frame j (by omega) (by omega) (by omega),?_⟩,
    (st _ (by decide)).trans args.m125,frame,?_,PJ.GP.Rect_copy tgt mz⟩
  · intro i hi r hr
    have le := Nat.mul_le_mul_right C.q (Nat.succ_le_succ hi)
    rw [Nat.succ_mul] at le
    change i*C.q+C.q≤(J.card+1)*C.q at le
    unfold address at dets
    change r<C.q at hr
    rw [mz,low _ (by omega),← GramBatch.lead_delta g _ hi]
    exact hv.code i hi r hr
  · have old' (j) (hj : j<102*n^5) : z.mem j=y.mem j :=
      (congrFun mz j).trans (same j (by omega))
    apply cy.copy (by omega) hm
    · intro i hi; exact old' _ (by omega)
    · intro i hi bi; unfold sizePtr at bi;exact old' _ (by omega)
    · intro i hi bi; unfold sizePtr at bi;exact old' _ (by omega)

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
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
theorem rankOps_run (hn : 5000≤n) (cap : n^11<radix U n) (hm : M≤n^2)
    (base : Base n s) (r34 : s.reg 34=M) (rq : s.reg 81=q)
    (out : PJ.Output s n J) :
    ∃ z, Exec U X Y tape (straight rankOps) s 10 z ∧ z.mem=s.mem ∧ Base n z ∧
      z.reg 34=M ∧ z.reg 81=q ∧ z.reg 141=J.card ∧ z.reg 2=300*n^5 ∧
      z.reg 140=n^2 ∧ z.reg 125=0 := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  have kM : J.card≤M := by simpa using Finset.card_le_univ J
  have v0 : n^2<radix U n := by omega
  have v1 : n^4<radix U n := by omega
  have v2 : n^5<radix U n := by omega
  have v3 : 28<radix U n := by omega
  have v4 : 28*n^5<radix U n := by omega
  have v5 : 300<radix U n := by omega
  have v6 : 28*n^5+M<radix U n := by omega
  have v7 : J.card<radix U n := by omega
  have v8 : 300*n^5<radix U n := by omega
  refine ⟨_,straight_exec U X Y rankOps tape s,rfl,base,r34,rq,?_⟩
  simp (config:={decide:=true}) only [rankOps,calculate,Prim.eval,Data.write,
    Op.eval,if_false,if_true,base.1,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
    show n^4*n=n^5 by ring,Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,
    Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,
    r34,show s.mem (28*n^5+M)=J.card from out.count,Nat.mod_eq_of_lt v7,Nat.mod_eq_of_lt v8,Nat.zero_mod,and_self]



end
end XYSort.RAM.FP.GB
end

section
open XYSort XYSort.RAM XYSort.RAM.FP XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Finset Signed Gap.OpMap Matrix WLS
variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {L : Vertex n → Fin q → ℤ} {J : Finset (Fin M)}
noncomputable section
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 2200000 in
theorem solution (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (L : Vertex n → Fin q → ℤ) (J : Finset (Fin M))
    (hn : 5000≤n) (cap : n^11<radix U n)
    (room : 0<J.card → InitSpace S K n q J.card (radix U n)) (hf : capFactor S K≤U.factor)
    (nb : S.n≤n) (hm : M≤n^2) (hc : matchingCount n≤n) (base : Base n s)
    (old : Compiled s tag P Q L) (out : PJ.Output s n J) (r34 : s.reg 34=M) (rq : s.reg 81=q)
    (small : ∀ i∈J, ∀ j, (PJ.Row P Q (Gap.OpMap.output L) i j).natAbs ≤ n^4)
    (ind : LinearIndependent ℝ (Gram.euclid (PJ.Row P Q (Gap.OpMap.output L)) (J.orderEmbOfFin rfl)))
    (blank : ∀ i, n^6≤ i → s.mem i=0)
    (clear : ∀ i, 300*n^5≤ i → i<301*n^5 → s.mem i=0) (word : s.mem (20*n^5+3)=M) :
    let W := fullWidth S K n q J.card
    let g := PJ.Row P Q (Gap.OpMap.output L)
    ∃ t≤splitTime S K n q J.card, ∃ z, Exec U X Y tape (splitRank S K) s t z ∧
      Request.AfterGram n W s z g J ∧ z.reg 125=fullDepth S K n q J.card ∧ DirectFrame n s z ∧
      Compiled z tag P Q L ∧ Target z n W g J := by
  intro W g
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  obtain ⟨a,ea,ma,ab,a34,a81,a141,a2,a140,a125⟩ := rankOps_run U X Y tape hn cap hm base r34 rq out
  have ca := old.copy (z:=a) (by omega) hm (fun _ _ => congrFun ma _)
    (fun _ _ _ => congrFun ma _) (fun _ _ _ => congrFun ma _)
  by_cases hk : J.card=0
  · let z := a.store 2 1
    have save (j) : z.mem j=if j=300*n^5 then 1 else s.mem j := by
      simp [z,Data.store,a2,ab.2.1,ma]
    have keep (j) (h : j<300*n^5) : z.mem j=s.mem j := by rw [save,if_neg (by omega)]
    have wid : W=n^2 := if_pos hk
    have fit : 0<W := by omega
    have cnt : a.reg 141≤a.reg 9 := by rw [a141,hk,ab.2.2]
    refine ⟨10+(1+1),by simp [splitTime,hk],z,.seq ea (.ifTrue cnt (.prim _)),
      ⟨ab,a34,a140.trans wid.symm,a141,fun j hj => keep _ (by omega),?_⟩,a125.trans (if_pos hk).symm,
      ?_,?_,?_⟩
    · intro i hi
      have eq : i=0 := by omega
      subst i
      rw [Gram.delta_zero,zero_mul,add_zero]
      apply ones W _ fit (by simp [save])
      intro j hj jp
      rw [save,if_neg (by omega)]
      exact clear _ (by omega) (by omega)
    · intro j _ _ hj
      rw [save,if_neg (by omega)]
    · apply old.copy (by omega) hm
      · intro i hi; exact keep _ (by omega)
      · intro i hi bi; unfold sizePtr at bi;exact keep _ (by omega)
      · intro i hi bi; unfold sizePtr at bi;exact keep _ (by omega)
    · intro i j
      have h := j.isLt
      omega
  · have cnt : ¬a.reg 141≤a.reg 9 := by rw [a141,ab.2.2];omega
    obtain ⟨t,ht,z,ez,after,d,f,c,u⟩ :=
      direct_run U X Y (dropTape (dropTape tape 10) 1) a tag P Q L J (room (by omega))
        hf nb hm hc ab ca (out.same ma) a34 a81 small ind
        (fun i hi => (congrFun ma i).trans (blank i hi))
        (fun i h j => (congrFun ma i).trans (clear i h j)) ((congrFun ma _).trans word)
    have wid : W=(arena S K n q J.card).q := if_neg hk
    rw [wid]
    refine ⟨10+(1+t+1),by unfold splitTime;rw [if_neg hk];omega,z,.seq ea (.ifFalse cnt ez),
      ⟨after.base,after.rows,after.width,after.count,?_,after.code⟩,d.trans (if_neg hk).symm,?_,c,u⟩
    · exact fun i h => (after.preserve i h).trans (congrFun ma i)
    · exact fun i h j l => (f i h j l).trans (congrFun ma i)
end
end
