-- Prove2me | solution 1 for XYSort.RAM.FP.WLS.Block.one_trial
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T09:56:50.994408+00:00
-- url     : https://prove2.me/submissions/4a89e675-1fb7-4860-b97e-65ced8eda9e8

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_3d.hex_06.Thm_XYSort_RAM_FP_WLS_invert_correct
import Theorems.hex_2c.hex_fe.Thm_XYSort_RAM_FP_GridMul_mul_correct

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

end XYSort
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

-- Solutions.MergeInterface
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Frame (s z : Data) (u l : ℕ) : Prop :=
  ∀ i, i < u ∨ u+l ≤ i → z.mem i = s.mem i

end XYSort.RAM.MS
end

-- Solutions.ProjectionError
section
namespace XYSort.ProjectionError
open Ring
variable {R : Type*} [NormedRing R]
private theorem times {A B : R} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A*B‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private theorem sandwich {D X : R} {s x : ℝ} (hd : ‖D‖ ≤ s) (hx : ‖X‖ ≤ x) :
    ‖D*X*D‖ ≤ s^2*x := by
  exact (times (times hd hx) hd).trans_eq (by ring)

/-- If the outer factors change by at most ε, bound the change of the sandwich. -/
private theorem outer {P Q X : R} {ε x : ℝ}
    (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 2) (he : ‖Q-P‖ ≤ ε) (hx : ‖X‖ ≤ x) :
    ‖Q*X*Q - P*X*P‖ ≤ 3*x*ε := by
  rw [show Q*X*Q - P*X*P = (Q-P)*X*Q + P*X*(Q-P) by noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add (times (times he hx) hq)
    (times (times hp hx) he)).trans_eq (by ring))

variable [HasSummableGeomSeries R]
/-- The inverse estimate follows already from the geometric-series criterion
and the resolvent identity. In particular, the perturbed inverse exists. -/
theorem inverse_error {A B : R} {s ε : ℝ} (hA : IsUnit A) (hi : ‖inverse A‖ ≤ s^2)
    (h : ‖B-A‖ ≤ 4*s^2*ε) (small : 8*s^4*ε ≤ 1) :
    IsUnit B ∧ ‖inverse B‖ ≤ 2*s^2 ∧ ‖inverse B-inverse A‖ ≤ 8*s^6*ε := by
  let t := (A-B)*inverse A
  have ht : ‖t‖ ≤ 4*s^4*ε := by
    have h' : ‖A-B‖ ≤ 4*s^2*ε := (norm_sub_rev A B).le.trans h
    exact (times h' hi).trans_eq (by ring)
  have ht' : ‖t‖ ≤ 1/2 := by linarith
  have hB : IsUnit B := by
    have eq : (1-t)*A = B := by
      rw [show t = (A-B)*inverse A from rfl,sub_mul,one_mul,mul_assoc,
        inverse_mul_cancel _ hA,mul_one,sub_sub_cancel]
    exact eq ▸ (isUnit_one_sub_of_norm_lt_one (show ‖t‖ < 1 by linarith)).mul hA
  have eq : inverse B - inverse A = inverse B * t := by
    dsimp only [t]
    rw [← mul_assoc,mul_sub,inverse_mul_cancel _ hB,sub_mul,mul_assoc,
      mul_inverse_cancel _ hA,mul_one,one_mul]
  have bound : ‖inverse B‖ ≤ 2*s^2 := by
    have ht'' := norm_le_norm_sub_add (inverse B) (inverse A)
    rw [eq] at ht''
    linarith only [ht'',times (le_refl ‖inverse B‖) ht',hi]
  refine ⟨hB,bound,?_⟩
  rw [eq]
  exact (times bound ht).trans_eq (by ring)

def A (P D : R) := 1 - P + P * D^2 * P

def form (P D B : R) := D * P * B * P * D

noncomputable def step (P D : R) := form P D (inverse (A P D))

/-- Equation for the loss in updating a projection, p. 20. -/
theorem step_error {P Q D : R} {s ε : ℝ}
    (hs : 1 ≤ s) (hd : ‖D‖ ≤ s) (hp : ‖P‖ ≤ 1)
    (ha : IsUnit (A P D)) (hi : ‖inverse (A P D)‖ ≤ s^2)
    (he : ‖Q-P‖ ≤ ε) (small : 8*s^4*ε ≤ 1) :
    IsUnit (A Q D) ∧ ‖inverse (A Q D)‖ ≤ 2*s^2 ∧
      ‖step Q D - step P D‖ ≤ 16*s^8*ε := by
  have he0 : 0 ≤ ε := (norm_nonneg _).trans he
  have h2 : 1 ≤ s^2 := one_le_pow₀ hs
  have he1 : ε ≤ 1 := by
    have h4 : 1 ≤ s^4 := one_le_pow₀ hs
    nlinarith only [small, mul_le_mul_of_nonneg_right h4 he0, he0]
  have hq : ‖Q‖ ≤ 2 := by linarith only [norm_le_norm_sub_add Q P,hp,he,he1]
  have hD2 : ‖D^2‖ ≤ s^2 := by simpa only [pow_two] using times hd hd
  have diff : ‖A Q D - A P D‖ ≤ 4*s^2*ε := by
    rw [show A Q D - A P D = (Q*D^2*Q - P*D^2*P) - (Q-P) by unfold A; abel]
    refine (norm_sub_le_of_le (outer hp hq he hD2) he).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h2 he0]
  obtain ⟨unit,upper,ie⟩ := inverse_error ha hi diff small
  refine ⟨unit,upper,?_⟩
  let X := inverse (A Q D)
  let Y := inverse (A P D)
  have mid : ‖Q*X*Q - P*Y*P‖ ≤ 16*s^6*ε := by
    rw [show Q*X*Q - P*Y*P = Q*X*Q - P*X*P + P*(X-Y)*P by noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add (outer hp hq he upper) (sandwich hp ie)).trans ?_)
    have hh : s^2 ≤ s^6 := pow_le_pow_right₀ hs (by decide)
    linarith only [mul_le_mul_of_nonneg_right hh he0, mul_nonneg (show 0 ≤ s^6 by positivity) he0]
  change ‖form Q D X - form P D Y‖ ≤ _
  rw [show form Q D X - form P D Y = D*(Q*X*Q - P*Y*P)*D by unfold form; noncomm_ring]
  exact (sandwich hd mid).trans_eq (by ring)

end XYSort.ProjectionError
namespace XYSort.ProjectionError
variable {R : Type*} [NormedRing R]
theorem form_error {Q D U V : R} {s δ : ℝ}
    (hd : ‖D‖ ≤ s) (hq : ‖Q‖ ≤ 2) (h : ‖U - V‖ ≤ δ) :
    ‖form Q D U - form Q D V‖ ≤ 4*s^2*δ := by
  rw [show form Q D U - form Q D V = D*(Q*(U-V)*Q)*D by unfold form; noncomm_ring]
  exact (sandwich hd (sandwich hq h)).trans_eq (by ring)

end XYSort.ProjectionError
end

-- Solutions.ProjectionFormula
section
namespace XYSort.Projection
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def update (P D : Matrix ι ι ℝ) := D * P * (aux P D)⁻¹ * P * D

variable {P D : Matrix ι ι ℝ}
theorem aux_symm (hP : Pᵀ = P) (hD : Dᵀ = D) :
    (aux P D)ᵀ = aux P D := by
  simp only [aux,transpose_add,transpose_sub,transpose_one,transpose_mul,transpose_pow,hP,hD,
    Matrix.mul_assoc]

theorem update_symm (hP : Pᵀ = P) (hD : Dᵀ = D) :
    (update P D)ᵀ = update P D := by
  simp only [update,transpose_mul,transpose_nonsing_inv,aux_symm hP hD,hP,hD,Matrix.mul_assoc]

/-- On the original subspace A acts by the compressed square D². -/
theorem aux_mul (D : Matrix ι ι ℝ) (hPP : P*P = P) : aux P D * P = P * D^2 * P := by
  rw [aux,add_mul,sub_mul,Matrix.one_mul,hPP,sub_self,zero_add,Matrix.mul_assoc,hPP]

/-- Q fixes the rescaled column space. -/
theorem update_mul (hPP : P*P = P) (hA : IsUnit (aux P D)) :
    update P D * (D*P) = D*P := by
  have e : P * (D * (D * P)) = aux P D * P := by
    rw [aux_mul D hPP,pow_two]
    simp only [Matrix.mul_assoc]
  simp only [update,Matrix.mul_assoc]
  rw [e,nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hA),hPP]

theorem update_fixes (hPP : P*P = P) (hA : IsUnit (aux P D))
    {x : ι → ℝ} (hx : P *ᵥ x = x) :
    update P D *ᵥ D *ᵥ x = D *ᵥ x := by
  have he : (D*P) *ᵥ x = D *ᵥ x := by rw [← mulVec_mulVec,hx]
  rw [← he,mulVec_mulVec,update_mul hPP hA]

theorem update_idem (hPP : P*P = P) (hA : IsUnit (aux P D)) :
    update P D * update P D = update P D := by
  conv_lhs => arg 2; unfold update
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,update_mul hPP hA]
  rfl

/-- Equality of the image with DE, where E is the original image. -/
theorem update_range (hPP : P*P = P) (hA : IsUnit (aux P D)) :
    Set.range (update P D).mulVec = D.mulVec '' Set.range P.mulVec := by
  ext x
  constructor
  · rintro ⟨b,rfl⟩
    let y := (aux P D)⁻¹ *ᵥ P *ᵥ D *ᵥ b
    refine ⟨P *ᵥ y, ⟨y,rfl⟩,?_⟩
    simp only [y,update,mulVec_mulVec,Matrix.mul_assoc]
  · rintro ⟨z,⟨x,rfl⟩,rfl⟩
    exact ⟨D *ᵥ P *ᵥ x,update_fixes hPP hA (by rw [mulVec_mulVec,hPP])⟩

end XYSort.Projection
end

-- Solutions.ProjectionNorm
section
namespace XYSort.Projection
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P D : Matrix ι ι ℝ} {d : ι → ℝ} {s : ℝ}
local notation "L₂" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
theorem norm_projection_le (hP : Pᵀ = P) (hPP : P * P = P) : ‖P‖ ≤ 1 := by
  have eq := l2_opNorm_conjTranspose_mul_self P
  rw [conjTranspose_eq_transpose_of_trivial, hP, hPP] at eq
  nlinarith [sq_nonneg (‖P‖ - 1)]

theorem norm_diagonal_le (hs : 1 ≤ s) (lower : ∀ i, 1 / s ≤ d i)
    (upper : ∀ i, d i ≤ s) : ‖diagonal d‖ ≤ s := by
  have sp : 0 < s := zero_lt_one.trans_le hs
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg sp.le]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg ((one_div_pos.mpr sp).le.trans (lower i))]
  exact upper i

private theorem apply_norm_le (h : ‖D‖ ≤ s) (x : EuclideanSpace ℝ ι) :
    ‖L₂ D x‖ ≤ s * ‖x‖ := by
  refine ((L₂ D).le_opNorm x).trans ?_
  rw [l2_opNorm_toEuclideanCLM]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg x)

theorem diagonal_lower (hs : 1 ≤ s) (lower : ∀ i, 1 / s ≤ d i)
    (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ s * ‖L₂ (diagonal d) x‖ := by
  have sp : 0 < s := zero_lt_one.trans_le hs
  have dp (i) : 0 < d i := (one_div_pos.mpr sp).trans_le (lower i)
  let E := diagonal (fun i => 1 / d i)
  have hE : ‖E‖ ≤ s := by
    dsimp only [E]
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg sp.le]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (dp i))]
    exact (one_div_le sp (dp i)).mp (lower i)
  have hED : E * diagonal d = 1 := by
    simp [E,diagonal_mul_diagonal,(dp _).ne']
  have h := apply_norm_le hE (L₂ (diagonal d) x)
  rwa [← mul_apply_eq_comp, ← map_mul, hED, map_one,
       one_apply_eq_self] at h

private theorem move_factor (hP : Pᵀ = P) (x y : EuclideanSpace ℝ ι) :
    ⟪x, L₂ P y⟫ = ⟪L₂ P x, y⟫ := by
  have h := ContinuousLinearMap.adjoint_inner_right (L₂ P) x y
  rwa [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hP] at h

theorem aux_inner (hP : Pᵀ = P) (hPP : P * P = P) (hD : Dᵀ = D)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, L₂ (aux P D) x⟫ =
      ‖x‖ ^ 2 - ‖L₂ P x‖ ^ 2 +
        ‖L₂ D (L₂ P x)‖ ^ 2 := by
  have h : ⟪x, L₂ P x⟫ = ‖L₂ P x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← move_factor hP, ← mul_apply_eq_comp,
      ← map_mul, hPP]
  simp only [aux, sq, map_add, map_sub, map_one, map_mul, _root_.add_apply,
    _root_.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    inner_add_right, inner_sub_right]
  rw [h,move_factor hP,move_factor hD,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, sq, sq, sq]

private theorem scalar_lower {a b c : ℝ} (hs : 1 ≤ s)
    (hb : 0 ≤ b) (ha : b ≤ a) (hc : b ≤ s * c) :
    a ^ 2 ≤ s ^ 2 * (a ^ 2 - b ^ 2 + c ^ 2) := by
  have h₁ := (sq_le_sq₀ hb (hb.trans ha)).mpr ha
  have h₂ := (sq_le_sq₀ hb (hb.trans hc)).mpr hc
  have h₃ := (sq_le_sq₀ zero_le_one (zero_le_one.trans hs)).mpr hs
  rw [mul_pow] at h₂
  rw [one_pow] at h₃
  nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₁)]

theorem aux_lower (hP : Pᵀ = P) (hPP : P * P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ s ^ 2 * ‖L₂ (aux P (diagonal d)) x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  have hPx := apply_norm_le (norm_projection_le hP hPP) x
  rw [one_mul] at hPx
  calc
    ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq _).symm
    _ ≤ s ^ 2 * ⟪x, L₂ (aux P (diagonal d)) x⟫ := by
      rw [aux_inner hP hPP (show (diagonal d)ᵀ = diagonal d by simp)]
      exact scalar_lower hs (norm_nonneg _) hPx (diagonal_lower hs lower _)
    _ ≤ s ^ 2 * (‖x‖ * ‖L₂ (aux P (diagonal d)) x‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sq_nonneg s)
    _ = ‖x‖ * (s ^ 2 * ‖L₂ (aux P (diagonal d)) x‖) := mul_left_comm _ _ _

private theorem inverse_bound (h : ∀ x, ‖x‖ ≤ s ^ 2 * ‖L₂ D x‖) :
    IsUnit D ∧ ‖D⁻¹‖ ≤ s ^ 2 := by
  have hu : IsUnit D := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    have hxy := h (WithLp.toLp 2 (x - y))
    rw [toEuclideanCLM_toLp, mulVec_sub, he, sub_self, WithLp.toLp_zero, norm_zero,
      mul_zero] at hxy
    exact sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp (norm_le_zero_iff.mp hxy))
  refine ⟨hu, ?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg s)
  intro x
  have hx := h (L₂ D⁻¹ x)
  rwa [← mul_apply_eq_comp, ← map_mul, mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hu),
    map_one, one_apply_eq_self] at hx

/-- The auxiliary matrix is invertible, with inverse norm at most the square
of the reciprocal lower bound on diagonal entries. -/
theorem aux_bounds (hP : Pᵀ = P) (hPP : P * P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) :
    IsUnit (aux P (diagonal d)) ∧ ‖(aux P (diagonal d))⁻¹‖ ≤ s ^ 2 :=
  inverse_bound (aux_lower hP hPP hs lower)

end XYSort.Projection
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

variable [DecidableEq ι]
/-- Appendix A.3. Rounding a symmetric matrix of order at most 2m with
the specified number of fractional bits uses at most one fourth of the
error budget for a bits of accuracy. -/
theorem round_projection (a m : ℕ) (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (hk : Fintype.card ι ≤ 2*m) :
    (roundMatrix (a + Nat.clog 2 (2*m) + 2) A).IsSymm ∧
    ‖roundMatrix (a + Nat.clog 2 (2*m) + 2) A - A‖ ≤ 1 / (2:ℝ)^a / 4 := by
  refine ⟨roundMatrix_symm _ hA,(roundMatrix_error _ _ hk hk).trans ?_⟩
  have bound : ((2*m : ℕ) : ℝ) ≤ 2 ^ Nat.clog 2 (2*m) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2*m)
  refine (div_le_div_of_nonneg_right bound (by positivity)).trans ?_
  rw [pow_add,pow_add]
  exact le_of_eq (by field_simp; ring)

end XYSort.Projection
end

-- Solutions.ProjectionPrecision
section
namespace XYSort.Projection
noncomputable def tol (a : ℕ) : ℝ := 1 / (2:ℝ)^a

theorem tol_pos (a : ℕ) : 0 < tol a := by unfold tol; positivity

theorem tol_anti : Antitone tol := by
  intro a b h
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem split_budget (a₀ b h : ℕ) (hb : 0 < b) (hh : h ≤ 2*b) :
    bits a₀ (2*b) - bits a₀ b = 32*(2*b) ∧ bits a₀ b + 8*h + 6 ≤ bits a₀ (2*b) := by
  unfold bits
  omega

/-- Entrywise rounding of a matrix of order at most 2m. -/
theorem entry_budget (m a : ℕ) :
    2*(m:ℝ) * tol (entryBits m a) ≤ tol a / 4 := by
  have h : 2*(m:ℝ) ≤ (2:ℝ)^Nat.clog 2 (2*m) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2*m)
  apply (mul_le_mul_of_nonneg_right h (tol_pos _).le).trans
  unfold tol entryBits
  rw [pow_add,pow_add]
  exact le_of_eq (by field_simp; ring)

/-- Re-rounding a saved projection for the first half includes both the
original approximation error and the new rounding error. -/
theorem first_budget {a₀ b m : ℕ} (hb : 0 < b) :
    2*(m:ℝ)*tol (entryBits m (bits a₀ b)) + tol (bits a₀ (2*b)) ≤ tol (bits a₀ b) := by
  have small := tol_anti (show bits a₀ b + 1 ≤ bits a₀ (2*b) by unfold bits; omega)
  have eq : tol (bits a₀ b + 1) = tol (bits a₀ b) / 2 := by
    unfold tol
    rw [pow_succ,div_mul_eq_div_div]
  linarith only [entry_budget m (bits a₀ b),small,eq,tol_pos (bits a₀ b)]

theorem admissible {a h : ℕ} {ε : ℝ} (he : ε ≤ tol (a + 8*h + 6)) :
    ε ≤ 1/(8*((2:ℝ)^h)^4) := by
  have small := he.trans (tol_anti (show 3+h*4 ≤ a+8*h+6 by omega))
  rwa [tol,pow_add,pow_mul,show (2:ℝ)^3 = 8 by norm_num] at small

theorem old_error {a h : ℕ} {ε : ℝ} (he : ε ≤ tol (a + 8*h + 6)) :
    16*((2:ℝ)^h)^8 * ε ≤ tol a / 4 := by
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  unfold tol
  rw [pow_add,pow_add,Nat.mul_comm 8 h,pow_mul]
  exact le_of_eq (by field_simp; ring)

theorem inverse_error (a h : ℕ) :
    4*((2:ℝ)^h)^2 * tol (inverseBits a h) = tol a / 4 := by
  unfold tol inverseBits
  rw [pow_add,pow_add,Nat.mul_comm 2 h,pow_mul]
  field_simp
  ring

/-- The three contributions in A.3 fit even with a quarter of the target
tolerance unused. -/
theorem midpoint_budget {m a h : ℕ} {ε : ℝ} (he : ε ≤ tol (a + 8*h + 6)) :
    16*((2:ℝ)^h)^8 * ε + 4*((2:ℝ)^h)^2 * tol (inverseBits a h) +
      2*(m:ℝ)*tol (entryBits m a) ≤ tol a := by
  linarith only [old_error he,inverse_error a h,entry_budget m a,tol_pos a]

end XYSort.Projection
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

-- Solutions.ProjectionSchedule
section
namespace XYSort.Projection
variable {m : ℕ} {P S : Type}
def Bounded (h : ℕ) (D : Vec m) : Prop :=
  ∀ i, 1 / (2:ℝ)^h ≤ D i ∧ D i ≤ (2:ℝ)^h

def Positive (w : Vec m) : Prop := ∀ i, 0 < w i

theorem Bounded.positive {h : ℕ} {D : Vec m} (hD : Bounded h D) : Positive D :=
  fun i => lt_of_lt_of_le (by positivity) (hD i).1

theorem Positive.mul {w v : Vec m} (hw : Positive w) (hv : Positive v) :
    Positive (w*v) := fun i => mul_pos (hw i) (hv i)

theorem Bounded.mul {a b : ℕ} {D E : Vec m} (hd : Bounded a D) (he : Bounded b E) :
    Bounded (a+b) (D*E) := by
  intro i
  rw [Pi.mul_apply,pow_add,← one_div_mul_one_div]
  exact ⟨mul_le_mul (hd i).1 (he i).1 (by positivity) (hd.positive i).le,
    mul_le_mul (hd i).2 (he i).2 (he.positive i).le (by positivity)⟩

/-- Numerical obligations of A.3. In an application P can be the type of
symmetric matrices, exact the orthogonal projection for weights w, and err
the operator norm of a difference. No uniqueness of rounded decisions is
required across approximations of the same exact projection. -/
structure Model (K : Engine m P S) (a₀ : ℕ) where
  exactAt : Vec m → P
  err : P → P → ℝ
  triangle : ∀ p q r, err p r ≤ err p q + err q r
  truncate_error : ∀ p a, err (K.truncate a p) p ≤ 2*(m:ℝ)*tol a
  advance_error : ∀ w p h D a, Positive w → Bounded h D → 0 < a →
    err p (exactAt w) ≤ 1/(8*((2:ℝ)^h)^4) →
    err (K.advance (inverseBits a h) (entryBits m a) p D) (exactAt (w*D)) ≤
      16*((2:ℝ)^h)^8 * err p (exactAt w) +
      4*((2:ℝ)^h)^2 * tol (inverseBits a h) + 2*(m:ℝ)*tol (entryBits m a)
  step_bound : ∀ s p w, Positive w → err p (exactAt w) ≤ tol a₀ →
    Bounded 1 (K.step s p).2

variable {K : Engine m P S} {a₀ : ℕ}
theorem Model.advance_ok (M : Model K a₀) {w : Vec m} {p : P} {h a : ℕ} {D : Vec m}
    (hw : Positive w) (hd : Bounded h D) (ha : 0 < a)
    (close : M.err p (M.exactAt w) ≤ tol (a+8*h+6)) :
    M.err (K.advance (inverseBits a h) (entryBits m a) p D) (M.exactAt (w*D)) ≤ tol a :=
  (M.advance_error w p h D a hw hd ha (admissible close)).trans (midpoint_budget close)

/-- One legal iteration with its actual multiplier and input approximation. -/
def Legal (M : Model K a₀) (u v : S × Vec m) : Prop :=
  Positive u.2 ∧ ∃ p : P, M.err p (M.exactAt u.2) ≤ tol a₀ ∧
    Bounded 1 (K.step u.1 p).2 ∧ v = ((K.step u.1 p).1,u.2*(K.step u.1 p).2)

def Trace (M : Model K a₀) (n : ℕ) (u v : S × Vec m) : Prop :=
  ∃ f : ℕ → S × Vec m, f 0 = u ∧ f n = v ∧ ∀ i < n, Legal M (f i) (f (i+1))

theorem Trace.join {M : Model K a₀} {a b : ℕ} {u v z : S × Vec m}
    (h : Trace M a u v) (g : Trace M b v z) : Trace M (a+b) u z := by
  obtain ⟨f,h0,ha,hf⟩ := h
  obtain ⟨r,g0,gb,hr⟩ := g
  let F := fun t => if t < a then f t else r (t-a)
  have left (i : ℕ) (hi : i ≤ a) : F i = f i := by
    rcases hi.eq_or_lt with rfl|h
    · simp [F,g0,ha]
    · exact if_pos h
  have right (i : ℕ) (hi : a ≤ i) : F i = r (i-a) := if_neg hi.not_gt
  refine ⟨F,(left 0 (Nat.zero_le _)).trans h0,?_,?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left,gb]
  intro i hi
  by_cases h : i < a
  · rw [left _ h.le,left _ h]
    exact hf i h
  · rw [right _ (by omega),right _ (by omega),show i+1-a = i-a+1 by omega]
    exact hr _ (by omega)

theorem execute_ok (M : Model K a₀) (depth : ℕ) (s : S) (p : P) (w : Vec m)
    (hw : Positive w) (close : M.err p (M.exactAt w) ≤ tol (bits a₀ (2^depth))) :
    let result := execute K a₀ depth s p
    Bounded (2^depth) result.2 ∧ Trace M (2^depth) (s,w) (result.1,w*result.2) := by
  induction depth generalizing s p w with
  | zero =>
    have h := close.trans (tol_anti (Nat.le_add_right _ _))
    have hd := M.step_bound s p w hw h
    rw [pow_zero,execute]
    refine ⟨hd,fun i => if i=0 then (s,w) else ((K.step s p).1,w*(K.step s p).2),
      rfl,rfl,?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨hw,p,h,hd,rfl⟩
  | succ d ih =>
    let b := 2^d
    let a := bits a₀ b
    have hb : 0 < b := Nat.two_pow_pos _
    have ha : 0 < a := by unfold a bits; omega
    rw [pow_succ'] at close
    let p₁ := K.truncate (entryBits m a) p
    have c₁ : M.err p₁ (M.exactAt w) ≤ tol a :=
      (M.triangle _ p _).trans ((add_le_add (M.truncate_error _ _) close).trans
        (first_budget hb))
    let first := execute K a₀ d s p₁
    obtain ⟨D₁,T₁⟩ := ih s p₁ w hw c₁
    let mid := K.advance (inverseBits a b) (entryBits m a) p first.2
    have c₂ : M.err mid (M.exactAt (w*first.2)) ≤ tol a :=
      M.advance_ok hw D₁ ha (close.trans (tol_anti (split_budget a₀ b b hb (by omega)).2))
    let last := execute K a₀ d first.1 mid
    obtain ⟨D₂,T₂⟩ := ih first.1 mid (w*first.2) (hw.mul D₁.positive) c₂
    rw [pow_succ',two_mul]
    change Bounded (b+b) (first.2*last.2) ∧
      Trace M (b+b) (s,w) (last.1,w*(first.2*last.2))
    rw [← mul_assoc]
    exact ⟨D₁.mul D₂,T₁.join T₂⟩

end XYSort.Projection
end

-- Solutions.ProjectionAdvance
section
namespace XYSort.Projection
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q : (Matrix ι ι ℝ)} {d : ι → ℝ} {s : ℝ}
theorem stable_update (hP : Pᵀ = P) (hPP : P*P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) (upper : ∀ i, d i ≤ s)
    (he : ‖Q - P‖ ≤ 1/(8*s^4)) :
    IsUnit (aux Q (diagonal d)) ∧ ‖(aux Q (diagonal d))⁻¹‖ ≤ 2*s^2 ∧
    ‖(XYSort.Projection.update Q (diagonal d) : (Matrix ι ι ℝ)) - (XYSort.Projection.update P (diagonal d) : (Matrix ι ι ℝ))‖ ≤ 16*s^8*‖Q-P‖ := by
  obtain ⟨unit,inv⟩ := aux_bounds hP hPP hs lower
  have hd := norm_diagonal_le hs lower upper
  have hp := norm_projection_le hP hPP
  have small : 8*s^4 * ‖Q-P‖ ≤ 1 := by
    have hs' : 0 < s := by linarith
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8*s^4)).mp he
  simp only [nonsing_inv_eq_ringInverse] at inv
  simp only [update,nonsing_inv_eq_ringInverse]
  exact ProjectionError.step_error hs hd hp unit inv le_rfl small

theorem advance_error {m i b : ℕ} (hk : Fintype.card ι ≤ 2*m)
    (inv : ℕ → (Matrix ι ι ℝ) → (Matrix ι ι ℝ))
    (acc : let X := aux Q (diagonal d); IsUnit X → ‖inv i X - X⁻¹‖ ≤ tol i)
    (hP : Pᵀ = P) (hPP : P*P = P) (hs : 1 ≤ s)
    (lower : ∀ j, 1 / s ≤ d j) (upper : ∀ j, d j ≤ s)
    (he : ‖Q - P‖ ≤ 1/(8*s^4)) :
    ‖advanceMatrix inv i b Q (diagonal d) - XYSort.Projection.update P (diagonal d)‖ ≤
      16*s^8 * ‖Q-P‖ + 4*s^2*tol i + 2*(m:ℝ)*tol b := by
  obtain ⟨unit,_,old⟩ := stable_update hP hPP hs lower upper he
  have hd := norm_diagonal_le hs lower upper
  have hp := norm_projection_le hP hPP
  have hq : ‖Q‖ ≤ 2 := by
    have he1 : ‖Q-P‖ ≤ 1 := he.trans (div_le_self zero_le_one (by
      linarith only [show 1 ≤ s^4 from one_le_pow₀ hs]))
    linarith only [norm_le_norm_sub_add Q P, hp, he1]
  let D := diagonal d
  let X := D * Q * inv i (aux Q D) * Q * D
  have approx : ‖X - XYSort.Projection.update Q D‖ ≤ 4*s^2*tol i :=
    ProjectionError.form_error hd hq (acc unit)
  have rnd : ‖roundMatrix b X - X‖ ≤ 2*(m:ℝ)*tol b := by
    simpa [tol,div_eq_mul_inv] using roundMatrix_error b X hk hk
  change ‖roundMatrix b X - XYSort.Projection.update P D‖ ≤ _
  have tr (Z Y W : (Matrix ι ι ℝ)) : ‖Z - W‖ ≤ ‖Z - Y‖ + ‖Y - W‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (Z-Y) (Y-W)
  linarith only [tr (roundMatrix b X) X (XYSort.Projection.update P D), tr X (XYSort.Projection.update Q D) (XYSort.Projection.update P D),
    rnd, approx, show ‖XYSort.Projection.update Q D - XYSort.Projection.update P D‖ ≤ 16*s^8*‖Q-P‖ from old]

end
end XYSort.Projection
end

-- Solutions.AuxPositive
section
namespace XYSort.Projection
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P W D : Matrix ι ι ℝ} {d : ι → ℝ} {s : ℝ}
local notation "L₂" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
private theorem quadratic_aux (hW : Wᵀ = W) (hD : Dᵀ = D) (x : EuclideanSpace ℝ ι) :
    ⟪x, L₂ (aux W D) x⟫ = ‖x‖^2 - ⟪x, L₂ W x⟫ + ‖L₂ D (L₂ W x)‖^2 := by
  have move {A : Matrix ι ι ℝ} (ha : Aᵀ = A) (u v : EuclideanSpace ℝ ι) :
      ⟪u, L₂ A v⟫ = ⟪L₂ A u, v⟫ := by
    have h := ContinuousLinearMap.adjoint_inner_right (L₂ A) u v
    rwa [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ha] at h
  simp only [aux, map_add, map_sub, map_one, map_mul, pow_two, _root_.add_apply,
    _root_.sub_apply, one_apply_eq_self, mul_apply_eq_comp, inner_add_right, inner_sub_right]
  rw [move hW x (L₂ D (L₂ D (L₂ W x))),move hD,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,pow_two,pow_two]

private theorem scalar_aux {a b c : ℝ} (hs : 1 ≤ s) (ha : 0 < a)
    (hb : b ≤ (1 + 1/(8*s^4))*a) (hc : b ≤ s*c) :
    0 < a^2 - a*b + c^2 := by
  rcases lt_or_ge b a with h|h
  · nlinarith only [mul_lt_mul_of_pos_left h ha,sq_nonneg c]
  have sp : 0 < s := by linarith only [hs]
  have hs2 : 1 ≤ s^2 := one_le_pow₀ hs
  have h' := (sq_le_sq₀ ha.le (ha.le.trans (h.trans hc))).mpr (h.trans hc)
  rw [mul_pow] at h'
  have hδ : 1/(8*s^4) ≤ 1/(2*s^2) :=
    one_div_le_one_div_of_le (by positivity) (by
      have hh : s^2 ≤ s^4 := pow_le_pow_right₀ hs (by decide)
      linarith only [hh,hs2])
  have hb' := hb.trans (mul_le_mul_of_nonneg_right (add_le_add_right hδ 1) ha.le)
  have hba := hb'
  field_simp at hba
  apply pos_of_mul_pos_right _ (sq_nonneg s)
  linarith only [mul_le_mul_of_nonneg_left hba ha.le,h',sq_pos_of_pos ha]

/-- Even when W is no longer idempotent, symmetry and a sufficiently
small excess norm ensure that the auxiliary matrix is positive definite. -/
theorem aux_positive_of_norm (hs : 1 ≤ s) (lower : ∀ i, 1/s ≤ d i)
    (hW : Wᵀ = W) (hw : ‖W‖ ≤ 1 + 1/(8*s^4)) :
    (aux W (diagonal d)).PosDef := by
  have hd : (diagonal d)ᵀ = diagonal d := by simp
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (aux_symm hW hd)) ?_
  intro v hv
  let x := WithLp.toLp 2 v
  have hx : x ≠ 0 := mt (WithLp.toLp_eq_zero 2).mp hv
  have h := (L₂ W).le_opNorm x
  rw [l2_opNorm_toEuclideanCLM] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hq : 0 < ⟪x,L₂ (aux W (diagonal d)) x⟫ := by
    rw [quadratic_aux hW hd]
    linarith only [real_inner_le_norm x (L₂ W x),
      scalar_aux hs (norm_pos_iff.mpr hx) h' (diagonal_lower hs lower (L₂ W x))]
  rw [inner_toEuclideanCLM] at hq
  simpa only [star_trivial] using hq

/-- The three hypotheses needed to apply the Schur-complement routine
to an update of the approximate projection. -/
theorem aux_positive (hP : Pᵀ = P) (hPP : P*P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) (upper : ∀ i, d i ≤ s)
    (hW : Wᵀ = W) (he : ‖W - P‖ ≤ 1/(8*s^4)) :
    (aux W (diagonal d)).PosDef ∧ ‖aux W (diagonal d)‖ ≤ 8*s^2 ∧
      ‖(aux W (diagonal d))⁻¹‖ ≤ 2*s^2 := by
  have hw : ‖W‖ ≤ 1 + 1/(8*s^4) := by
    linarith only [norm_le_norm_sub_add W P,norm_projection_le hP hPP,he]
  refine ⟨aux_positive_of_norm hs lower hW hw, ?_, (stable_update hP hPP hs lower upper he).2.1⟩
  have hw2 : ‖W‖ ≤ 2 := by
    have ha : 1/(8*s^4) ≤ 1 := div_le_self zero_le_one (by
      linarith only [show 1 ≤ s^4 from one_le_pow₀ hs])
    linarith only [hw,ha]
  have ho : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := norm_projection_le transpose_one (Matrix.one_mul _)
  have hd := norm_diagonal_le hs lower upper
  have times {A B : Matrix ι ι ℝ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
      ‖A*B‖ ≤ a*b :=
    (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  rw [aux,pow_two]
  exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le_of_le ho hw2)
    (times (times hw2 (times hd hd)) hw2)).trans (by
      linarith only [show 1 ≤ s^2 from one_le_pow₀ hs]))

end XYSort.Projection
end

-- Solutions.NormalSolve
section
namespace XYSort.NormalSolve
open Matrix Finset
noncomputable section
section Generic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  (M : Matrix I J ℝ)
def solve (b : I → ℝ) : J → ℝ := (Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ b)

def projector : Matrix I I ℝ := M * (Mᵀ * M)⁻¹ * Mᵀ

omit [DecidableEq J] in
theorem gram_pos (hi : Function.Injective M.mulVec) : (Mᵀ * M).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self M hi

theorem gram_unit (hi : Function.Injective M.mulVec) : IsUnit (Mᵀ * M).det :=
  (isUnit_iff_isUnit_det _).mp (gram_pos M hi).isUnit

theorem solve_eq (hi : Function.Injective M.mulVec) (b : I → ℝ) :
    (Mᵀ * M) *ᵥ solve M b = Mᵀ *ᵥ b := by
  rw [solve,mulVec_mulVec,mul_nonsing_inv _ (gram_unit M hi),one_mulVec]

theorem projector_apply (b : I → ℝ) : projector M *ᵥ b = M *ᵥ solve M b := by
  rw [projector,solve,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]

theorem projector_symm : (projector M)ᵀ = projector M := by
  rw [projector,transpose_mul,transpose_mul,transpose_nonsing_inv,transpose_mul,
    transpose_transpose,Matrix.mul_assoc]

theorem projector_mul (hi : Function.Injective M.mulVec) : projector M * M = M := by
  rw [projector,Matrix.mul_assoc,Matrix.mul_assoc,nonsing_inv_mul _ (gram_unit M hi),Matrix.mul_one]

theorem projector_idem (hi : Function.Injective M.mulVec) :
    projector M * projector M = projector M := by
  conv_lhs => arg 2; unfold projector
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,projector_mul M hi]
  rfl

theorem projector_range (hi : Function.Injective M.mulVec) :
    Set.range (projector M).mulVec = Set.range M.mulVec := by
  ext x
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨solve M b,(projector_apply M b).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨M *ᵥ z,by rw [mulVec_mulVec,projector_mul M hi]⟩

end Generic
variable {m q : ℕ} (F : Fin m → Fin q → ℝ) (w : Fin m → ℝ)
def solution := solve (matrix F w) (target m q)

def residual (i : Fin m) := 1 - w i * ∑ j, F i j * solution F w j

def projection := projector (matrix F w)

@[simp] theorem matrix_inl (i : Fin m) (j : Fin q) :
    matrix F w (.inl i) j = w i * F i j := rfl

@[simp] theorem matrix_inr (i j : Fin q) :
    matrix F w (.inr i) j = if i = j then 1 else 0 := Matrix.one_apply

theorem matrix_top (z : Fin q → ℝ) (i : Fin m) :
    (matrix F w *ᵥ z) (.inl i) = w i * ∑ j, F i j * z j := by
  simp [mulVec,dotProduct,mul_sum,mul_assoc]

theorem matrix_bottom (z : Fin q → ℝ) (j : Fin q) :
    (matrix F w *ᵥ z) (.inr j) = z j :=
  congrFun (one_mulVec z) j

theorem matrix_injective : Function.Injective (matrix F w).mulVec := by
  intro z v h
  funext j
  simpa only [matrix_bottom] using congrFun h (.inr j)

theorem normal_component (z : Fin q → ℝ) (j : Fin q) :
    (((matrix F w)ᵀ * matrix F w) *ᵥ z) j =
    z j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * z k)) := by
  rw [← mulVec_mulVec]
  conv_lhs => rw [mulVec,dotProduct,Fintype.sum_sum_type]
  simp only [transpose_apply,matrix_top,matrix_bottom]
  simp only [matrix_inl,matrix_inr,ite_mul,
    one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem rhs_component (j : Fin q) :
    ((matrix F w)ᵀ *ᵥ target m q) j = ∑ i, F i j * w i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,target,mul_comm]

theorem normal_iff (z : Fin q → ℝ) :
    ((matrix F w)ᵀ * matrix F w) *ᵥ z = (matrix F w)ᵀ *ᵥ target m q ↔
    ∀ j, z j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * z k)) = ∑ i, F i j * w i := by
  simp only [funext_iff,normal_component,rhs_component]

/-- Exactly the componentwise equations in XYSort.approximate_trial. -/
theorem equations :
    ∀ j, solution F w j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * solution F w k)) =
      ∑ i, F i j * w i :=
  (normal_iff F w _).mp (solve_eq _ (matrix_injective F w) _)

/-- The projected vector has top block 1-r and bottom block z. -/
theorem projection_target :
    projection F w *ᵥ target m q =
      Sum.elim (fun i => 1 - residual F w i) (solution F w) := by
  rw [projection,projector_apply]
  funext i
  cases i with
  | inl i =>
    rw [matrix_top,Sum.elim_inl,residual,sub_sub_cancel]
    rfl
  | inr j => exact matrix_bottom F w _ j

theorem projection_spec :
    (projection F w)ᵀ = projection F w ∧
    projection F w * projection F w = projection F w ∧
    projection F w * matrix F w = matrix F w ∧
    Set.range (projection F w).mulVec = Set.range (matrix F w).mulVec ∧
    projection F w *ᵥ target m q = Sum.elim (fun i => 1 - residual F w i) (solution F w) := by
  have hi := matrix_injective F w
  exact ⟨projector_symm _,projector_idem _ hi,projector_mul _ hi,projector_range _ hi,
    projection_target F w⟩

end
end XYSort.NormalSolve
end

-- Solutions.ProjectionNormal
section
namespace XYSort.Projection
open Matrix NormalSolve
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P Q D : Matrix ι ι ℝ}
/-- Invertibility of A only needs injectivity of D on the image of P. -/
theorem aux_unit_of_kernel (hP : Pᵀ = P) (hPP : P*P = P) (hD : Dᵀ = D)
    (hinj : ∀ x ∈ Set.range P.mulVec, D *ᵥ x = 0 → x = 0) :
    IsUnit (aux P D) := by
  apply mulVec_injective_iff_isUnit.mp
  intro a b he
  let x := a - b
  have hz : aux P D *ᵥ x = 0 := by rw [show x = a-b from rfl,mulVec_sub,he,sub_self]
  have hprod : P * aux P D = P * D^2 * P := by
    rw [aux,mul_add,mul_sub,Matrix.mul_one,hPP,sub_self,zero_add,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,hPP]
  have hzero : (P * D^2 * P) *ᵥ x = 0 := by
    rw [← hprod,← mulVec_mulVec,hz,mulVec_zero]
  have hfix : P *ᵥ x = x := by
    rw [aux,add_mulVec,hzero,add_zero,sub_mulVec,one_mulVec] at hz
    exact (sub_eq_zero.mp hz).symm
  have gram : (D*P)ᵀ * (D*P) = P * D^2 * P := by
    simp only [transpose_mul,hD,hP,pow_two,Matrix.mul_assoc]
  have heq : (D*P) *ᵥ x = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,gram,hzero,zero_dotProduct]
  rw [← mulVec_mulVec,hfix] at heq
  exact sub_eq_zero.mp (hinj x ⟨x,hfix⟩ heq)

/-- Symmetric idempotents are determined by their ranges. -/
theorem unique_projector (hP : Pᵀ = P) (hQ : Qᵀ = Q) (hPP : P*P = P) (hQQ : Q*Q = Q)
    (he : Set.range P.mulVec = Set.range Q.mulVec) : P = Q := by
  have mul {R S : Matrix ι ι ℝ} (hr : R*R = R)
      (h : Set.range S.mulVec = Set.range R.mulVec) : R*S = S := by
    apply ext_of_mulVec_single
    intro i
    have hs : S *ᵥ Pi.single i 1 ∈ Set.range R.mulVec :=
      h ▸ Set.mem_range_self (f := S.mulVec) _
    obtain ⟨x,hx⟩ := hs
    rw [← mulVec_mulVec,← hx,mulVec_mulVec,hr]
  have hqp := congrArg Matrix.transpose (mul hPP he.symm)
  rw [transpose_mul,hQ,hP,mul hQQ he] at hqp
  exact hqp

theorem update_projector (M : Matrix ι κ ℝ) (hD : Dᵀ = D)
    (hi : Function.Injective M.mulVec) (hi' : Function.Injective (D*M).mulVec) :
    update (projector M) D = projector (D*M) := by
  have hP := projector_symm M
  have hPP := projector_idem M hi
  have hA : IsUnit (aux (projector M) D) := by
    apply aux_unit_of_kernel hP hPP hD
    rw [projector_range M hi]
    rintro _ ⟨x,rfl⟩ hx
    rw [mulVec_mulVec] at hx
    have hz : x = 0 := hi' (hx.trans (mulVec_zero _).symm)
    rw [hz,mulVec_zero]
  apply unique_projector (update_symm hP hD) (projector_symm _)
    (update_idem hPP hA) (projector_idem _ hi')
  rw [update_range hPP hA,projector_range _ hi,projector_range _ hi',← Set.range_comp]
  congr 1
  funext x
  exact mulVec_mulVec _ _ _

variable {m q : ℕ} (F : Fin m → Fin q → ℝ) (w d : Fin m → ℝ)
theorem scale_matrix : rowScaling q d * matrix F w = matrix F (fun i => w i * d i) := by
  ext i j
  rw [rowScaling,diagonal_mul]
  cases i with
  | inl i => simp only [Sum.elim_inl,matrix_inl]; ring
  | inr i => simp

/-- Updating the projection of the old weighted matrix produces precisely
the orthogonal projection for the new weights. -/
theorem update_projection :
    update (projection F w) (rowScaling q d) = projection F (fun i => w i * d i) := by
  have hinj : Function.Injective (rowScaling q d * matrix F w).mulVec := by
    rw [scale_matrix]
    exact matrix_injective F _
  have hD : (rowScaling q d)ᵀ = rowScaling q d := diagonal_transpose _
  rw [projection,update_projector _ hD (matrix_injective F w) hinj,
    scale_matrix]
  rfl

end XYSort.Projection
end

-- Solutions.Energy
section
theorem XYSort.energy {m q : ℕ} (F : Fin m → Fin q → ℝ)
    (w : Fin m → ℝ) (z : Fin q → ℝ) (r : Fin m → ℝ)
    (hr : ∀ i, r i = 1 - w i * ∑ j, F i j * z j)
    (hn : ∀ j, z j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * z k)) = ∑ i, F i j * w i) :
    (∀ j, (∑ i, F i j * w i * r i) = z j) ∧
    (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ≤ m ∧
    (∑ i, r i) = (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ∧
    ∀ (u : Fin q → ℝ) (x b : Fin m → ℝ) (η R : ℝ),
      (∀ i, x i = ∑ j, F i j * u j) → (∀ i, 1 ≤ x i) →
      (∀ i, 0 ≤ w i) → (∀ i, b i ≤ r i) → 0 ≤ η →
      (∀ j, |u j| ≤ R) → (m : ℝ) * q ≤ R ^ 2 →
      (∑ i, w i * (1 + η * b i) * x i) ≤ (∑ i, w i * x i) + η * R ^ 2 := by
  have normal (j : Fin q) : (∑ i, F i j * w i * r i) = z j := by
    calc
      _ = ∑ i, (F i j * w i - F i j * w i ^ 2 * (∑ k, F i k * z k)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hr i]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← hn]; exact add_sub_cancel_right _ _
  have dot (u : Fin q → ℝ) :
      (∑ i, w i * r i * (∑ j, F i j * u j)) = ∑ j, z j * u j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← normal j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ident : (∑ i, r i) = (∑ i, r i ^ 2) + (∑ j, z j ^ 2) := by
    calc
      _ = ∑ i, (r i ^ 2 + w i * r i * (∑ j, F i j * z j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hr i]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, dot z]; simp_rw [sq]
  have nz : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have nr : 0 ≤ ∑ i, r i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have bound : (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ≤ m := by
    have h : (∑ i, 2 * r i) ≤ ∑ i, (1 + r i ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (1 - r i)]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    linarith
  refine ⟨normal, bound, ident, ?_⟩
  intro u x b η R hx hpos hw hb hη hu hsize
  have ub : (∑ j, u j ^ 2) ≤ (q : ℝ) * R ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin q, R ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs (u j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu j) _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have db : (∑ j, z j * u j) ^ 2 ≤ (R ^ 2) ^ 2 := by
    calc
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z u
      _ ≤ (m : ℝ) * ((q : ℝ) * R ^ 2) := mul_le_mul (by linarith) ub
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [← mul_assoc, sq (R ^ 2)]; exact mul_le_mul_of_nonneg_right hsize (sq_nonneg _)
  have db' : (∑ j, z j * u j) ≤ R ^ 2 := by nlinarith [sq_nonneg R]
  calc
    _ ≤ ∑ i, (w i * x i + η * (w i * r i * x i)) := by
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left (hb i)
        (mul_nonneg (mul_nonneg hη (hw i)) (show 0 ≤ x i by linarith [hpos i]))
      linarith
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hη
      simp_rw [hx, dot u]
      exact db'

end

-- Solutions.Dyadic
section
namespace XYSort
theorem roundResidual_error (m a : ℕ) (r approx : ℝ)
    (ha : |approx - r| ≤ (m : ℝ) / 2^a) :
    0 ≤ r - roundResidual m a approx ∧
    r - roundResidual m a approx ≤ (2*(m:ℝ)+1) / 2^a := by
  have hp : (0:ℝ) < 2^a := by positivity
  have hlo := (le_div_iff₀ hp).mp (abs_le.mp ha).2
  have hhi := (le_div_iff₀ hp).mp (show r - approx ≤ (m:ℝ)/2^a by
    linarith [(abs_le.mp ha).1])
  unfold roundResidual
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp]
    linarith [Int.floor_le ((2:ℝ)^a * approx - m)]
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    linarith [Int.lt_floor_add_one ((2:ℝ)^a * approx - m)]

theorem multiplier_range {m a : ℕ} (hm : 0 < m) (r approx η H : ℝ)
    (hH : 1 ≤ H) (hη : 0 < η) (hstep : 64*η^2*m ≤ 1)
    (hr : r^2 ≤ (m:ℝ)) (ha : |approx - r| ≤ (m : ℝ)/2^a)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a) :
    1/2 ≤ 1 + η * roundResidual m a approx ∧
    1 + η * roundResidual m a approx ≤ 2 := by
  have hpos : 0 < H := by linarith
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hb : η ≤ 1/8 := by
    nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr h1), sq_nonneg (η - 1/8)]
  have he : (2*(m:ℝ)+1)/2^a ≤ 1/(1000*H) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; simpa
  have h2 := (roundResidual_error m a r approx ha).2.trans he
  have h3 : 1/(1000*H) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hlo := (roundResidual_error m a r approx ha).1
  have hh := mul_le_mul_of_nonneg_left hr (sq_nonneg η)
  have hd := mul_le_mul_of_nonneg_left (h2.trans h3) hη.le
  constructor <;> nlinarith [sq_nonneg (η*r + 1/8), sq_nonneg (η*r - 1/8)]

end XYSort
end

-- Solutions.ProjectionRead
section
namespace XYSort.NormalSolve
open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q a B : ℕ}
theorem target_norm (m q : ℕ) :
    ‖(EuclideanSpace.equiv _ ℝ).symm (target m q)‖ = Real.sqrt m := by
  rw [EuclideanSpace.norm_eq]
  simp [target,Fintype.sum_sum_type]

theorem target_entry_error (P Q : AugMatrix m q) (i : Fin m ⊕ Fin q) :
    |(P *ᵥ target m q) i - (Q *ᵥ target m q) i| ≤ ‖P-Q‖ * Real.sqrt m := by
  let v := (EuclideanSpace.equiv _ ℝ).symm (target m q)
  have err := Matrix.l2_opNorm_mulVec (P-Q) v
  have point := (PiLp.norm_apply_le _ i).trans err
  rw [show ‖v‖ = Real.sqrt m from target_norm _ _] at point
  rw [← Real.norm_eq_abs,← Pi.sub_apply,← Matrix.sub_mulVec]
  exact point

private theorem entry_error_bits (P Q : AugMatrix m q)
    (h : ‖P-Q‖ ≤ 1 / 2^a) (i : Fin m ⊕ Fin q) :
    |(P *ᵥ target m q) i - (Q *ᵥ target m q) i| ≤ (m:ℝ) / 2^a := by
  have hs : Real.sqrt m ≤ (m:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast (show m ≤ m^2 by
      cases m with
      | zero => simp
      | succ k => exact Nat.le_self_pow (by decide) _)
  apply (target_entry_error P Q i).trans
  apply (mul_le_mul h hs (Real.sqrt_nonneg _) (by positivity)).trans
  rw [div_mul_eq_mul_div,one_mul]

variable (F : Fin m → Fin q → ℝ) (w : Fin m → ℝ)
theorem readResidual_exact : readResidual (projection F w) = residual F w := by
  funext i
  rw [readResidual,projection_target,Sum.elim_inl,sub_sub_cancel]

theorem readResidual_error {P : AugMatrix m q} (h : ‖P - projection F w‖ ≤ 1 / 2^a)
    (i : Fin m) : |readResidual P i - residual F w i| ≤ (m:ℝ) / 2^a := by
  rw [← readResidual_exact,readResidual,readResidual,sub_sub_sub_cancel_left,abs_sub_comm]
  exact entry_error_bits P _ h (.inl i)

theorem read_multiplier_range (hm : 0 < m) {H η : ℝ}
    (hH : 1 ≤ H) (hη : 0 < η) (hstep : 64 * η^2 * m ≤ 1)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    {P : AugMatrix m q} (h : ‖P - projection F w‖ ≤ 1 / 2^a) (i : Fin m) :
    1/2 ≤ 1 + η * roundResidual m a (readResidual P i) ∧
    1 + η * roundResidual m a (readResidual P i) ≤ 2 := by
  have henergy := (energy F w (solution F w) (residual F w)
    (fun _ => rfl) (equations F w)).2.1
  have hr : residual F w i ^ 2 ≤ (m:ℝ) := by
    apply (single_le_sum (s := univ) (f := fun j => residual F w j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    exact (le_add_of_nonneg_right (sum_nonneg (fun j _ => sq_nonneg (solution F w j)))).trans henergy
  exact multiplier_range hm _ _ η H hH hη hstep hr (readResidual_error F w h i) hbits

theorem read_bounded (hm : 0 < m) {H η : ℝ}
    (hH : 1 ≤ H) (hη : 0 < η) (hstep : 64 * η^2 * m ≤ 1)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    {P : AugMatrix m q} (h : ‖P - projection F w‖ ≤ Projection.tol a) :
    Projection.Bounded 1 (fun i => 1 + η * roundResidual m a (readResidual P i)) := by
  intro i
  simpa only [pow_one] using read_multiplier_range F w hm hH hη hstep hbits h i

end
end XYSort.NormalSolve
end

-- Solutions.ApproxEngine
section
namespace XYSort.NormalSolve
open Projection Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q : ℕ}
def Inverts (inv : Inverter m q) : Prop :=
  ∀ (i : ℕ) (X : AugMatrix m q), X.PosDef → ‖X‖ ≤ (2:ℝ)^i →
    ‖X⁻¹‖ ≤ (2:ℝ)^i → ‖inv i X - X⁻¹‖ ≤ tol i

theorem balance_symm (Q : AugMatrix m q) : (balance Q)ᵀ = balance Q := by
  rw [balance,transpose_smul,transpose_add,transpose_transpose,add_comm]

theorem balance_close (Q : AugMatrix m q) {P : AugMatrix m q} (sym : Pᵀ = P) :
    ‖balance Q - P‖ ≤ ‖Q - P‖ := by
  have eq : balance Q - P = (1/2:ℝ) • ((Q-P)+(Q-P)ᵀ) := by
    ext i j
    simp [balance,transpose_sub,sym]
    ring
  have tr : ‖(Q-P)ᵀ‖ = ‖Q-P‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [tr,norm_add_le (Q-P) (Q-P)ᵀ]

variable (F : Fin m → Fin q → ℝ) {a : ℕ} {H η : ℝ}
    {inv : Inverter m q}
def engineModel (hm : 0 < m) (hq : q ≤ m) (hH : 1 ≤ H) (hη : 0 < η)
    (hstep : 64 * η^2 * m ≤ 1)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    (acc : Inverts inv) : Model (engine a H η inv) a where
  exactAt := projection F
  err := fun U V => ‖U - V‖
  triangle := fun U V W => by
    simpa only [sub_add_sub_cancel] using norm_add_le (U-V) (V-W)
  truncate_error := by
    intro p b
    have size : Fintype.card (Fin m ⊕ Fin q) ≤ 2*m := by simp; omega
    simpa [engine,tol,div_eq_mul_inv] using roundMatrix_error b p size size
  advance_error := by
    intro w p h D b _ hd _ close
    have hs : 1 ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
    have size : Fintype.card (Fin m ⊕ Fin q) ≤ 2*m := by simp; omega
    let d : Fin m ⊕ Fin q → ℝ := Sum.elim D (fun _ => 1)
    have lo : ∀ j, 1 / (2:ℝ)^h ≤ d j := by
      rintro (i|j)
      · exact (hd i).1
      · exact div_le_self zero_le_one hs
    have up : ∀ j, d j ≤ (2:ℝ)^h := by
      rintro (i|j)
      · exact (hd i).2
      · exact hs
    obtain ⟨sym,idem,_⟩ := projection_spec F w
    have better := balance_close p sym
    have close' := better.trans close
    obtain ⟨pd,hn,hi⟩ := aux_positive sym idem hs lo up (balance_symm p) close'
    have room : 8*((2:ℝ)^h)^2 ≤ (2:ℝ)^(inverseBits b h) := by
      rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by unfold inverseBits; omega)
    have ok := acc (inverseBits b h) _ pd (hn.trans room)
      (hi.trans ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 8) (sq_nonneg _)).trans room))
    have e := Projection.advance_error (i:=inverseBits b h) (b:=entryBits m b)
      size inv (fun _ => ok) sym idem hs lo up close'
    rw [show diagonal d = rowScaling q D by rfl, update_projection] at e
    exact e.trans (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left better (by positivity)) _) _)
  step_bound := by
    intro s p w _ close
    have idle : Bounded 1 (1 : Vec m) := by intro i; simp; norm_num
    change Bounded 1 (decideStep a H η s p).2
    cases s with
    | some y => exact idle
    | none =>
      simp only [decideStep]
      split
      · exact idle
      · exact read_bounded F w hm hH hη hstep hbits close

end
end XYSort.NormalSolve
end

-- Solutions.TrialParameters
section
namespace XYSort.TrialParams
open Finset
noncomputable section
variable {n m q B : ℕ} {H : ℝ}
theorem eta_pos (m : ℕ) : 0 < eta m := by unfold eta; positivity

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

theorem eta_step (hm : 0 < m) : 64 * (eta m)^2 * m ≤ 1 := by
  rw [eta,div_pow,one_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simpa using (power_bounds hm).1

end
end XYSort.TrialParams
end

-- Solutions.InitialProjection
section
namespace XYSort.NormalSolve
open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
section Rows
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
theorem op_transpose (M : Matrix I J ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]

omit [Fintype I] [Fintype J] [DecidableEq I] in
def embedRows (f : I → J) : Matrix J I ℝ :=
  Matrix.of (fun j i => if j = f i then 1 else 0)

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem extract_row (f : I → J) (M : Matrix J K ℝ) (i : I) (k : K) :
    ((embedRows f)ᵀ * M) i k = M (f i) k := by
  simp [embedRows,mul_apply,ite_mul]

theorem embedRows_norm {f : I → J} (hf : Function.Injective f) : ‖embedRows f‖ ≤ 1 := by
  have eq : (embedRows f)ᵀ * embedRows f = 1 := by
    ext i j
    rw [extract_row,Matrix.one_apply]
    simp [embedRows,hf.eq_iff]
  have h := l2_opNorm_conjTranspose_mul_self (embedRows f)
  rw [conjTranspose_eq_transpose_of_trivial,eq] at h
  have one : ‖(1 : Matrix I I ℝ)‖ ≤ 1 :=
    Projection.norm_projection_le transpose_one (Matrix.one_mul _)
  nlinarith [sq_nonneg (‖embedRows f‖ - 1)]

omit [DecidableEq I] in
theorem contract_left {A : Matrix I J ℝ} (h : ‖A‖ ≤ 1) (M : Matrix J K ℝ) :
    ‖A * M‖ ≤ ‖M‖ :=
  (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg M)).trans_eq (one_mul _))

omit [DecidableEq I] in
theorem contract_right (M : Matrix I J ℝ) {A : Matrix J K ℝ} (h : ‖A‖ ≤ 1) :
    ‖M * A‖ ≤ ‖M‖ :=
  (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg M)).trans_eq (mul_one _))

end Rows
variable {m q : ℕ} (F G : Fin m → Fin q → ℝ) (w v : Fin m → ℝ)
/-- The bottom q rows select a left inverse of M of norm at most one. -/
def bottom (m q : ℕ) : Matrix (Fin q) (Fin m ⊕ Fin q) ℝ :=
  (embedRows Sum.inr)ᵀ

theorem bottom_norm (m q : ℕ) : ‖bottom m q‖ ≤ 1 := by
  rw [bottom,op_transpose]
  exact embedRows_norm Sum.inr_injective

theorem bottom_mul : bottom m q * matrix F w = 1 := by
  ext i j
  rw [bottom,extract_row,matrix_inr,one_apply]

theorem projection_norm : ‖projection F w‖ ≤ 1 :=
  Projection.norm_projection_le (projector_symm _) (projector_idem _ (matrix_injective F w))

theorem complementary_norm : ‖1 - projection F w‖ ≤ 1 := by
  obtain ⟨hs,hi,_⟩ := projection_spec F w
  apply Projection.norm_projection_le
  · rw [transpose_sub,transpose_one,hs]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]

theorem inverse_gram_norm :
    ‖((matrix F w)ᵀ * matrix F w)⁻¹‖ ≤ 1 := by
  have eq : bottom m q * projection F w * (bottom m q)ᵀ = ((matrix F w)ᵀ * matrix F w)⁻¹ := by
    rw [projection,projector,← Matrix.mul_assoc,← Matrix.mul_assoc,bottom_mul,Matrix.one_mul,
      Matrix.mul_assoc,← transpose_mul,bottom_mul,transpose_one,Matrix.mul_one]
  rw [← eq]
  exact (contract_right _ ((op_transpose _).trans_le (bottom_norm m q))).trans
    ((contract_left (bottom_norm m q) _).trans (projection_norm F w))

/-- The component of the first projection orthogonal to the second image
is bounded by the perturbation of the underlying rectangular matrices. -/
theorem cross_norm :
    ‖(1 - projection G v) * projection F w‖ ≤ ‖matrix F w - matrix G v‖ := by
  have fixed : matrix F w * (bottom m q * projection F w) = projection F w := by
    unfold projection projector
    rw [← Matrix.mul_assoc (bottom m q),← Matrix.mul_assoc (bottom m q),bottom_mul,
      Matrix.one_mul,← Matrix.mul_assoc]
  have zero : (1 - projection G v) * matrix G v = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,projection,projector_mul _ (matrix_injective G v),sub_self]
  have eq : (1 - projection G v) * (matrix F w - matrix G v) * (bottom m q * projection F w) =
      (1 - projection G v) * projection F w := by
    rw [Matrix.mul_sub,zero,sub_zero,Matrix.mul_assoc,fixed]
  rw [← eq]
  exact (contract_right _ ((contract_left (bottom_norm _ _) _).trans (projection_norm F w))).trans
    (contract_left (complementary_norm G v) _)

theorem projection_lipschitz :
    ‖projection F w - projection G v‖ ≤ 2 * ‖matrix F w - matrix G v‖ := by
  have eq : projection F w - projection G v =
      (1 - projection G v) * projection F w - ((1 - projection F w) * projection G v)ᵀ := by
    rw [transpose_mul,transpose_sub,transpose_one,(projection_spec F w).1,
      (projection_spec G v).1,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      sub_sub_sub_cancel_right]
  rw [eq,two_mul]
  apply (norm_sub_le _ _).trans
  rw [op_transpose]
  exact add_le_add (cross_norm F G w v) ((cross_norm G F v w).trans_eq (norm_sub_rev _ _))

/-- Inserting the identity rows does not amplify perturbations of F. -/
theorem matrix_one :
    matrix F 1 = embedRows Sum.inl * Matrix.of F + (bottom m q)ᵀ := by
  ext x j
  cases x with
  | inl i => simp [Matrix.mul_apply,bottom,embedRows,ite_mul]
  | inr i => simp [Matrix.mul_apply,bottom,embedRows,eq_comm]

theorem matrix_perturb :
    ‖matrix F 1 - matrix G 1‖ ≤ ‖Matrix.of F - Matrix.of G‖ := by
  rw [matrix_one,matrix_one,add_sub_add_right_eq_sub,← Matrix.mul_sub]
  exact contract_left (embedRows_norm Sum.inl_injective) _

theorem matrix_one_norm : ‖matrix F 1‖ ≤ ‖Matrix.of F‖ + 1 := by
  rw [matrix_one]
  apply (norm_add_le _ _).trans
  rw [op_transpose]
  exact add_le_add (contract_left (embedRows_norm Sum.inl_injective) _) (bottom_norm m q)

end
end XYSort.NormalSolve
end

-- Solutions.InitialAccuracy
section
namespace XYSort.NormalSolve
open Matrix Finset Projection
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q B : ℕ} (F : Fin m → Fin q → ℝ) (a : ℕ)
/-- Rounding F uses at most one eighth of the projection-error budget. -/
theorem roundedInput_error (hq : q ≤ m) :
    ‖projection (roundedInput F a) 1 - projection F 1‖ ≤ tol a / 8 := by
  have h := roundMatrix_error (inputBits m a) (Matrix.of F)
    (show Fintype.card (Fin m) ≤ m by simp)
    (show Fintype.card (Fin q) ≤ m by simpa)
  have bound : (m:ℝ) ≤ 2^Nat.clog 2 m := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
  apply (projection_lipschitz _ _ _ _).trans
  apply (mul_le_mul_of_nonneg_left ((matrix_perturb _ _).trans h) (by norm_num : (0:ℝ) ≤ 2)).trans
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right bound (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold tol inputBits
  rw [pow_add,pow_add]
  exact le_of_eq (by field_simp; ring)

theorem initialMatrix_norm (hq : q ≤ m) {R : ℝ} (hR : 2 ≤ R)
    (hm : (m:ℝ) ≤ R) (hf : ∀ i j, |F i j| ≤ R) : ‖initialMatrix F a‖ ≤ R^3 := by
  have cap (i : Fin m) (j : Fin q) : |roundedInput F a i j| ≤ R + 1 := by
    have hr : |roundedInput F a i j - F i j| ≤ 1 :=
      (roundDyadic_error _ _).trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
    have tri := abs_add_le (roundedInput F a i j - F i j) (F i j)
    rw [sub_add_cancel] at tri
    linarith only [tri,hr,hf i j]
  have h := opNorm_le_of_entries (Matrix.of (roundedInput F a))
    (show Fintype.card (Fin m) ≤ m by simp) (show Fintype.card (Fin q) ≤ m by simpa)
    (show 0 ≤ R+1 by linarith) cap
  calc
    _ ≤ _ := matrix_one_norm (roundedInput F a)
    _ ≤ R * (R+1) + 1 := add_le_add (h.trans (mul_le_mul_of_nonneg_right hm (by linarith))) le_rfl
    _ ≤ _ := by
      have hr : 0 ≤ R := by linarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr hR)
        (show 0 ≤ R^2+R+1 by positivity)]

/-- Norm bounds and positive definiteness needed by the inverse routine. -/
theorem initialGram_bounds (hq : q ≤ m) {R : ℝ} (hR : 2 ≤ R)
    (hm : (m:ℝ) ≤ R) (hf : ∀ i j, |F i j| ≤ R) :
    (initialGram F a).PosDef ∧ ‖initialGram F a‖ ≤ R^6 ∧ ‖(initialGram F a)⁻¹‖ ≤ 1 := by
  refine ⟨gram_pos _ (matrix_injective _ _),?_,inverse_gram_norm _ _⟩
  have h := initialMatrix_norm F a hq hR hm hf
  rw [initialGram,← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose_mul_self]
  exact (mul_self_le_mul_self (norm_nonneg _) h).trans_eq (by ring)

theorem approximate_gram_inverse (hq : q ≤ m) (hR : 2 ≤ (2:ℝ)^B)
    (hm : (m:ℝ) ≤ 2^B) (hf : ∀ i j, |F i j| ≤ (2:ℝ)^B)
    (U : Matrix (Fin q) (Fin q) ℝ) (hu : ‖U - (initialGram F a)⁻¹‖ ≤ tol (a+6*B+4)) :
    ‖initialMatrix F a * U * (initialMatrix F a)ᵀ - projection (roundedInput F a) 1‖ ≤
      tol a / 16 := by
  let M := initialMatrix F a
  have h : ‖M‖ ≤ ((2:ℝ)^B)^3 := initialMatrix_norm F a hq hR hm hf
  change ‖M * U * Mᵀ - M * (initialGram F a)⁻¹ * Mᵀ‖ ≤ _
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  apply (l2_opNorm_mul _ _).trans
  rw [op_transpose]
  apply (mul_le_mul ((l2_opNorm_mul _ _).trans
    (mul_le_mul h hu (norm_nonneg _) (by positivity))) h (norm_nonneg _) (by
      have := tol_pos (a+6*B+4)
      positivity)).trans
  unfold tol
  rw [pow_add,pow_add,Nat.mul_comm 6 B,pow_mul]
  exact le_of_eq (by field_simp; ring)

/-- The first projection has a bits of accuracy after all three stages
of input rounding, approximate inversion, and final symmetric rounding. -/
theorem initial_accuracy (hq : q ≤ m) (hR : 2 ≤ (2:ℝ)^B)
    (hm : (m:ℝ) ≤ 2^B) (hf : ∀ i j, |F i j| ≤ (2:ℝ)^B)
    (U : Matrix (Fin q) (Fin q) ℝ) (hs : Uᵀ = U)
    (hu : ‖U - (initialGram F a)⁻¹‖ ≤ tol (a+6*B+4)) :
    (initialProjection F a U)ᵀ = initialProjection F a U ∧
    ‖initialProjection F a U - projection F 1‖ ≤ tol a := by
  let E := Fin m ⊕ Fin q
  let M := initialMatrix F a
  let X := M * U * Mᵀ
  let Q := projection (roundedInput F a) 1
  have sym : Xᵀ = X := by
    rw [show X = M * U * Mᵀ from rfl,transpose_mul,transpose_mul,transpose_transpose,
      hs,Matrix.mul_assoc]
  have card : Fintype.card E ≤ 2*m := by
    simp only [E,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨hsym,rnd⟩ := round_projection a m X sym card
  refine ⟨hsym,?_⟩
  have tr (L N O : Matrix E E ℝ) : ‖L - O‖ ≤ ‖L - N‖ + ‖N - O‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (L-N) (N-O)
  have h₁ : ‖initialProjection F a U - X‖ ≤ tol a / 4 := rnd
  have h₂ : ‖X - Q‖ ≤ tol a / 16 := approximate_gram_inverse F a hq hR hm hf U hu
  have h₃ : ‖Q - projection F 1‖ ≤ tol a / 8 := roundedInput_error F a hq
  apply (tr _ X _).trans
  apply (add_le_add h₁ ((tr _ Q _).trans (add_le_add h₂ h₃))).trans
  linarith only [tol_pos a]

end
end XYSort.NormalSolve
end

-- Solutions.ProjectionTrial
section
namespace XYSort.NormalSolve
open Projection TrialParams Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q n B : ℕ} {H : ℝ}
def GramAccurate (ginv : GramInverse q) : Prop :=
  ∀ (i : ℕ) (X : Matrix (Fin q) (Fin q) ℝ), X.PosDef → ‖X‖ ≤ (2:ℝ)^i → ‖X⁻¹‖ ≤ (2:ℝ)^i →
    (ginv i X)ᵀ = ginv i X ∧ ‖ginv i X - X⁻¹‖ ≤ tol i

variable (F : Fin m → Fin q → ℝ)
    {ginv : GramInverse q} {inv : Inverter m q}
theorem first_error (ga : GramAccurate ginv) (hq : q ≤ m) (hR : 2 ≤ (2:ℝ)^B)
    (hn : (m:ℝ) ≤ 2^B) (hf : ∀ i j, |F i j| ≤ (2:ℝ)^B) (a : ℕ) :
    ‖first ginv F B a - projection F 1‖ ≤ tol a := by
  obtain ⟨pd,norm,inorm⟩ := initialGram_bounds F a hq hR hn hf
  have size : ((2:ℝ)^B)^6 ≤ (2:ℝ)^(a+6*B+4) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨sym,acc⟩ := ga (a+6*B+4) _ pd (norm.trans size) (inorm.trans (one_le_pow₀ (by norm_num)))
  exact (initial_accuracy F a hq hR hn hf _ sym acc).2

end
end XYSort.NormalSolve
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

-- Solutions.SchurGeneral
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} {d : ℕ} (e : ι ≃ Fin d) (a h input : ℕ) (M : Matrix ι ι ℝ)
variable [Fintype ι] [DecidableEq ι]
theorem inverseApprox_bound (pd : M.PosDef)
    (norm : ‖M‖ ≤ (2:ℝ)^h) (inv : ‖M⁻¹‖ ≤ (2:ℝ)^h) :
    let Q := inverseApprox e a h input M
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ 1/(2:ℝ)^a := by
  have hi : ‖(reindex e e M)⁻¹‖ ≤ (2:ℝ)^h := by rw [reindex_inv,reindex_norm]; exact inv
  obtain ⟨sym,bound⟩ := solve_bound a h input _ (reindex_pos e M pd)
    ((reindex_norm e M).trans_le norm) hi
  exact ⟨reindex_back_symm e _ sym,(reindex_error e M _).trans_le bound⟩

end
end XYSort.Schur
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

-- Solutions.SchurWindow
section
namespace XYSort.RAM.FP
open Matrix Schur
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {a b d g n r p : ℕ} {Λ s : ℝ} {M : SquareZ n}
def Small (b : ℕ) {ι κ : Type} (M : Matrix ι κ ℤ) := ∀ i j, Fits (2*b+3) (M i j)

theorem Fits.widen {p q : ℕ} {x : ℤ} (f : Fits p x) (le : p≤q) : Fits q x := by
  have h := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show p-1≤q-1 by omega)
  exact ⟨(neg_le_neg h).trans f.1,f.2.trans_le h⟩

theorem entry_bound (M : Square n) (i j : Fin n) : |M i j| ≤ ‖M‖ := by
  let e := fun _ : Unit => i
  let f := fun _ : Unit => j
  have h := norm_submatrix_le M (Function.injective_of_subsingleton e)
    (Function.injective_of_subsingleton f)
  have eq : M.submatrix e f = diagonal (fun _ : Unit => M i j) := by
    ext u v
    cases u; cases v
    exact (diagonal_apply_eq _ _).symm
  rwa [eq,l2_opNorm_diagonal,pi_norm_const,Real.norm_eq_abs] at h

theorem small_of_norm (h : ‖decode b M‖ ≤ (2:ℝ)^b+1) : Small b M := by
  intro i j
  have le := (entry_bound (decode b M) i j).trans h
  rw [decode,map_apply,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^b),
    div_le_iff₀ (by positivity : (0:ℝ)<2^b)] at le
  have up : |(M i j:ℝ)| < 2^(2*b+3-1) := by
    apply le.trans_lt
    rw [show 2*b+3-1=b+b+2 by omega,pow_add _ _ 2,pow_add]
    have h₂ := one_le_pow₀ (n:=b) (by norm_num : (1:ℝ)≤2)
    nlinarith
  have hv : |M i j| < (2:ℤ)^(2*b+3-1) := by exact_mod_cast up
  exact ⟨(abs_lt.mp hv).1.le,(abs_lt.mp hv).2⟩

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

theorem Advance.trans (a : Advance P X Y c s z t) (b : Advance P X Y c z w u) :
    Advance P X Y c s w (t+u) := by
  intro y v h
  rw [add_assoc]
  exact a _ _ (b _ _ h)

theorem Advance.weaken (a : Advance P X Y c s z t) (le : t≤u) :
    Advance P X Y c s z u :=
  fun _ _ h => (a _ _ h).weaken (Nat.add_le_add_right le _)

theorem Timed.advance {x y : ℕ} (a : Timed P X Y c s z t) (h : s.reg x≤s.reg y) :
    Advance P X Y (.whileLE x y c) s z (1+t+1) := by
  intro w u b
  obtain ⟨r,hr,er⟩ := a
  obtain ⟨m,hm,em⟩ := b
  exact ⟨1+r+1+m,by omega,fun _ => .whileTrue h (er _) (em _)⟩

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

structure At (s : Data) (tag : ℕ) : Prop where
  r1 : s.reg 1=1
  r9 : s.reg 9=0
  r120 : s.reg 120=tag
  r123 : s.reg 123=2

variable (B : Branches)
theorem leaf_step (h : At s 0) (hn : s.reg 122=1) (a : Timed P X Y B.leaf s z t) :
    Advance P X Y B.loop s z (t+6) := by
  obtain ⟨h₁,h₉,tag,two⟩ := h
  unfold loop
  exact (((a.yes (x:=122) (y:=1) (by omega)).yes (x:=120) (y:=9)
    (by omega)).advance (x:=120) (y:=123) (by omega)).weaken (by omega)

theorem push_step (h : At s 0) (hn : 1<s.reg 122) (a : Timed P X Y B.push s z t) :
    Advance P X Y B.loop s z (t+6) := by
  obtain ⟨h₁,h₉,tag,two⟩ := h
  unfold loop
  exact (((a.no (x:=122) (y:=1) (by omega)).yes (x:=120) (y:=9)
    (by omega)).advance (x:=120) (y:=123) (by omega)).weaken (by omega)

theorem right_step (h : At s 1) (a : Timed P X Y B.right s z t) :
    Advance P X Y B.loop s z (t+6) := by
  obtain ⟨h₁,h₉,tag,two⟩ := h
  unfold loop
  exact (((a.yes (x:=120) (y:=1) (by omega)).no (x:=120) (y:=9)
    (by omega)).advance (x:=120) (y:=123) (by omega)).weaken (by omega)

theorem join_step (h : At s 2) (a : Timed P X Y B.join s z t) :
    Advance P X Y B.loop s z (t+6) := by
  obtain ⟨h₁,h₉,tag,two⟩ := h
  unfold loop
  exact (((a.no (x:=120) (y:=1) (by omega)).no (x:=120) (y:=9)
    (by omega)).advance (x:=120) (y:=123) (by omega)).weaken (by omega)

theorem halt (h : At s 3) : Timed P X Y B.loop s s 2 := by
  obtain ⟨_,_,tag,two⟩ := h
  exact ⟨2,le_rfl,fun _ => .whileFalse (by omega)⟩

end Branches
end XYSort.RAM.FP
end

-- Solutions.SchurStack
section
namespace XYSort.RAM.FP.Stack
open MS
def Saved (s : Data) (a : ℕ) (l : Link) :=
  s.mem a=l.tag ∧ s.mem (a+1)=l.base ∧ s.mem (a+2)=l.order

def Link.fits (l : Link) (N : ℕ) := l.tag<N ∧ l.base<N ∧ l.order<N

theorem pop_safe : ClockSafe pop := by rfl

theorem pop_det : ClockDeterministic pop := by rfl

variable {a n l d : ℕ} {B : Link}
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem pop_correct (base : Base n s) (addr : s.reg 121=a) (fit : a+2<radix P n)
    (saved : Saved s a B) (hb : B.fits (radix P n)) :
    ∃ z, Timed P X Y pop s z 5 ∧ Stable s z 122 ∧ z.mem=s.mem ∧ Cursor z B := by
  let z := calculate P X Y tape s returnOps
  have ez : Exec P X Y tape pop s 5 z := straight_exec P X Y _ _ _
  refine ⟨z,timed_of pop_det ez le_rfl,?_,rfl,?_⟩
  · intro i hi
    simp only [z,returnOps,calculate,Prim.eval,Data.write,if_neg (show i ≠ 2 by omega),
      if_neg (show i ≠ 3 by omega),if_neg (show i ≠ 120 by omega),
      if_neg (show i ≠ 121 by omega),if_neg (show i ≠ 122 by omega)]
  · simp (config := {decide := true}) only [Cursor,z,returnOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,base.2.1,addr,Nat.mod_eq_of_lt (show a+1<radix P n by omega),
      show a+1+1=a+2 by omega,Nat.mod_eq_of_lt fit,saved.1,saved.2.1,saved.2.2,
      Nat.mod_eq_of_lt hb.1,Nat.mod_eq_of_lt hb.2.1,Nat.mod_eq_of_lt hb.2.2,and_self]

include tape in
theorem save_correct {tag pos : ℕ} (base : Base n s) (addr : s.reg 121=a)
    (ord : s.reg 122=l) (dest : s.reg 2=pos) (fit : pos+2<radix P n)
    (ht : tag<radix P n) :
    ∃ z, Timed P X Y (straight (saveOps tag)) s z 6 ∧ Stable s z 4 ∧ z.reg 2=pos ∧
      Frame s z pos 3 ∧ Saved z pos ⟨tag,a,l⟩ := by
  let z := calculate P X Y tape s (saveOps tag)
  have ez : Exec P X Y tape (straight (saveOps tag)) s 6 z := straight_exec P X Y _ _ _
  have mem (i : ℕ) : z.mem i=if i=pos+2 then l else if i=pos+1 then a else
      if i=pos then tag else s.mem i := by
    simp (config := {decide := true}) only [z,saveOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_false,if_true,base.2.1,addr,ord,dest,Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt (show pos+1<radix P n by omega),
      show pos+1+1=pos+2 by omega,Nat.mod_eq_of_lt fit]
  refine ⟨z,timed_of (by rfl) ez le_rfl,?_,dest,?_,?_⟩
  · intro i hi
    simp only [z,saveOps,calculate,Prim.eval,Data.write,Data.store,
      if_neg (show i≠3 by omega),if_neg (show i≠4 by omega)]
  · intro i hi
    rw [mem,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  · simp [Saved,mem]

def order (right : Bool) (l : ℕ) := if right then l-l/2 else l/2

theorem descend_safe (right : Bool) : ClockSafe (descend right) := by cases right <;> rfl

theorem descend_det (right : Bool) : ClockDeterministic (descend right) := by cases right <;> rfl

private theorem subtract_xySchurStack {x y R : ℕ} (h : y≤x) (cap : x<R) :
    (x+R-y)%R=x-y := by
  rw [show x+R-y=x-y+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

include tape in
theorem descend_correct (right : Bool) (base : Base n s) (addr : s.reg 121=a)
    (ord : s.reg 122=l) (two : s.reg 123=2) (step : s.reg 127=d)
    (fit : a+offset right*d+2<radix P n) (big : 4<radix P n) (hl : l<radix P n) :
    let pos := a+offset right*d
    ∃ z, Timed P X Y (descend right) s z 13 ∧ Stable s z 122 ∧ Frame s z pos 3 ∧
      Saved z pos ⟨tag right,a,l⟩ ∧ Cursor z ⟨0,pos,order right l⟩ := by
  let pos := a+offset right*d
  have off : offset right<radix P n := by unfold offset;split <;> omega
  have tg : tag right<radix P n := by unfold tag;split <;> omega
  have hf : l/2<radix P n := by omega
  let w := calculate P X Y tape s (descendStart right)
  have ew : Exec P X Y tape (straight (descendStart right)) s 4 w := straight_exec P X Y _ _ _
  have sw : Stable s w 5 := by
    intro i hi
    simp only [w,descendStart,calculate,Prim.eval,Data.write,
      if_neg (show i≠2 by omega),if_neg (show i≠5 by omega)]
  have vals : w.reg 2=pos ∧ w.reg 5=l/2 := by
    simp (config := {decide := true}) only [w,pos,descendStart,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,addr,step,ord,two,Nat.mod_eq_of_lt off,Nat.mod_eq_of_lt hf,
      Nat.mod_eq_of_lt (show offset right*d<radix P n by omega),
      Nat.mod_eq_of_lt (show a+offset right*d<radix P n by omega),and_self]
  obtain ⟨v,ev,sv,v2,fv,link⟩ := save_correct P X Y tape w (FM.base_keep base sw)
    ((sw _ (by decide)).trans addr) ((sw _ (by decide)).trans ord) vals.1 fit tg
  let z := calculate P X Y tape v (descendEnd right)
  have ez : Exec P X Y tape (straight (descendEnd right)) v 3 z := straight_exec P X Y _ _ _
  refine ⟨z,(timed_of (by rfl) ew le_rfl).seq (ev.seq (timed_of ?_ ez le_rfl)),?_,?_,?_,?_⟩
  · cases right <;> rfl
  · intro i hi
    cases right <;>
      simp only [z,descendEnd,calculate,Prim.eval,Data.write,Bool.false_eq_true,if_false,if_true,
        if_neg (show i≠120 by omega),if_neg (show i≠121 by omega),if_neg (show i≠122 by omega),
        sv _ (by omega : i < 2 ∨ i=9 ∨ 4 < i),sw _ (by omega : i < 2 ∨ i=9 ∨ 5 < i)]
  · cases right <;> exact fv
  · cases right <;> exact link
  · have zero := (sv 9 (by decide)).trans ((sw _ (by decide)).trans base.2.2)
    have five := (sv 5 (by decide)).trans vals.2
    have num := (sv 122 (by decide)).trans ((sw _ (by decide)).trans ord)
    have hp : pos<radix P n := by unfold pos;omega
    change Cursor z ⟨0,pos,order right l⟩
    cases right <;>
      simp (config := {decide := true}) only [Cursor,z,descendEnd,calculate,Prim.eval,Data.write,
        Op.eval,order,if_true,if_false,v2,zero,five,num,add_zero,Nat.zero_mod,
        Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hf,subtract_xySchurStack (by omega : l/2≤l) hl,and_self]

end XYSort.RAM.FP.Stack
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

-- Solutions.SignedRectIndex
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM
variable {S : Scheme} {x y z p d a b r c N : ℕ} {s w : Data}
abbrev Loc (x y p : ℕ) := (Fin x × Fin y) × Fin p

def flat (x y p : ℕ) : Loc x y p ≃ Fin (x*y*p) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

def rectAddr (a r c : ℕ) (t : Loc x y p) := a+t.1.1.val*r+t.1.2.val*c+t.2.val

theorem RectFree.inj (h : RectFree x y p a r c) :
    Function.Injective (rectAddr (x:=x) (y:=y) (p:=p) a r c) := by
  intro t u eq
  unfold rectAddr at eq
  have e : t.1=u.1 := by
    by_contra ne
    have sep := h t.1.1 t.1.2 u.1.1 u.1.2 ne
    unfold Apart at sep
    omega
  rw [e] at eq
  exact Prod.ext e (Fin.ext (Nat.add_left_cancel eq))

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

end XYSort.Fast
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

theorem Keep.trans {b : ℕ} (h : C.Keep s v a) (g : C.Keep v z b) (le : a≤b) :
    C.Keep s z a :=
  ⟨fun i hi => (g.1 i hi).trans (h.1 i hi),fun i hi =>
    (g.2 i (by omega)).trans (h.2 i hi)⟩

theorem Keep.holds {x y : ℕ} {M : Matrix (Fin x) (Fin y) ℤ} {b : ℕ}
    (h : C.Keep s z a) (f : C.Fits R) (hx : x≤C.D) (hy : y≤C.D)
    (le : C.slot b j+C.step≤a) (old : (C.grid b j).Holds s C.q M) :
    (C.grid b j).Holds z C.q M := by
  intro i u t ht
  have bound := (grid_bounds f b j hx hy i u).2
  exact (h.2 ((C.grid b j).atCell i u+t) (by omega)).trans (old _ _ _ ht)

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

theorem Local.trans {i j : ℕ} {w : Data} (h : Local C s v i) (k : Local C v w j) (le : i≤j) :
    Local C s w i := ⟨fun _ hj => (k.stable _ hj).trans (h.stable _ hj),h.keep.trans k.keep le⟩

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

theorem prepare_safe (S : Scheme) : ClockSafe (prepare S) := by rfl

theorem prepare_det (S : Scheme) : ClockDeterministic (prepare S) := by rfl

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

-- Solutions.WLSGrid
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection
noncomputable section
variable {ι κ : Type} {m q a b u i : ℕ}
def promote (k : ℕ) (M : Matrix ι κ ℤ) := M.map (fun x => x*2^k)

def narrow (a b : ℕ) (M : Matrix ι κ ℤ) := M.map (roundShift (a-b-1))

def unitZ (ι : Type) [DecidableEq ι] (b : ℕ) := promote b (1 : Matrix ι ι ℤ)

theorem promote_eq (h : a≤b) (M : Matrix ι κ ℤ) :
    decode b (promote (b-a) M) = decode a M := by
  ext i j
  simp only [decode,promote,map_apply,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have e : (2:ℝ)^b=2^a*2^(b-a) := by rw [←pow_add,Nat.add_sub_of_le h]
  rw [e]
  field_simp

theorem narrow_eq (h : b<a) (M : Matrix ι κ ℤ) :
    decode b (narrow a b M) = roundMatrix b (decode a M) := by
  rw [narrow,decode_shift,show b+(a-b-1+1)=a by omega]

theorem unit_eq (ι : Type) [DecidableEq ι] (b : ℕ) : decode b (unitZ ι b)=1 := by
  ext i j
  by_cases eq : i=j <;> simp [decode,unitZ,promote,Matrix.one_apply,eq]

theorem plus_eq (b : ℕ) (A B : Matrix ι κ ℤ) :
    decode b (A+B)=decode b A+decode b B := by
  ext i j
  simp [decode,add_div]

theorem minus_eq (b : ℕ) (A B : Matrix ι κ ℤ) :
    decode b (A-B)=decode b A-decode b B := by
  rw [sub_eq_add_neg,plus_eq,decode_neg,sub_eq_add_neg]

def augment (F : Matrix (Fin m) (Fin q) ℤ) (u : ℕ) : Matrix (Fin m ⊕ Fin q) (Fin q) ℤ :=
  Matrix.of (Sum.elim F (unitZ (Fin q) u))

theorem augment_eq (F : Fin m → Fin q → ℝ) (a : ℕ) :
    decode (inputBits m a) (augment (inputZ F a) (inputBits m a)) = initialMatrix F a := by
  ext (i|i) j
  · rw [initialMatrix,matrix_inl]
    simp only [Pi.one_apply,one_mul]
    rfl
  · rw [initialMatrix,matrix_inr]
    have h := unit_eq (Fin q) (inputBits m a)
    exact congrArg (fun M => M i j) h

theorem grams_ok (m q : ℕ) : GramAccurate (grams m q) :=
  fun i U pd norm inv => Schur.solve_bound i i _ U pd norm inv

def gramZ (a b : ℕ) (M : Matrix ι (Fin q) ℤ) [Fintype ι] :=
  promote (b-(a+a)) (Mᵀ*M)

def initialized (B a : ℕ) (F : Matrix (Fin m) (Fin q) ℤ) : AugZ m q :=
  let u := inputBits m a
  let i := a+6*B+4
  let b := gbits m q i
  let X := augment F u
  let G := gramZ u b X
  let V := recurseZ b (Schur.depth q) q G
  narrow (u+b+u) (entryBits m a) (X*V*Xᵀ)

theorem gram_width (m q B a : ℕ) :
    let u := inputBits m a
    let b := gbits m q (a+6*B+4)
    u+u≤b ∧ entryBits m a < u+b+u ∧ 0<b := by
  unfold gbits Schur.dyadicBits entryBits inputBits
  dsimp
  omega

theorem initialize_eq (B a : ℕ) (F : Fin m → Fin q → ℝ) :
    decode (entryBits m a) (initialized B a (inputZ F a)) = first (grams m q) F B a := by
  obtain ⟨hu,he,hp⟩ := gram_width m q B a
  simp only [initialized]
  rw [narrow_eq he,decode_mul,decode_mul,decode_recurse hp,gramZ,promote_eq hu,decode_mul,
    decode_transpose,augment_eq]
  rfl

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSAdvance
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection
noncomputable section
variable {m q a b u i v j : ℕ}
theorem inverter_ok (m q a : ℕ) : Inverts (inverter m q a) :=
  fun i U pd norm inv => (Schur.inverseApprox_bound finSumFinEquiv i i _ U pd norm inv).2

def inverseZ (b : ℕ) (M : AugZ m q) : AugZ m q :=
  let e := @finSumFinEquiv m q
  reindex e.symm e.symm (recurseZ b (Schur.depth (m+q)) (m+q) (reindex e e M))

theorem inverseZ_eq (M : AugZ m q) (a i : ℕ) :
    let b := ibits m q a i
    decode b (inverseZ b M) = inverter m q a i (decode b M) := by
  have hb : 0 < ibits m q a i := by unfold ibits Schur.dyadicBits extra;omega
  let e := @finSumFinEquiv m q
  let b := ibits m q a i
  change reindex e.symm e.symm
    (decode b (recurseZ b (Schur.depth (m+q)) (m+q) (reindex e e M))) = _
  rw [decode_recurse hb]
  rfl

def vec (v : ℕ) (d : Fin m → ℤ) : Vec m := fun i => (d i:ℝ)/2^v

def scaling (q v : ℕ) (d : Fin m → ℤ) : AugZ m q :=
  diagonal (Sum.elim d (fun _ => 2^v))

theorem scaling_eq (q v : ℕ) (d : Fin m → ℤ) :
    decode v (scaling q v d) = rowScaling q (vec v d) := by
  ext i j
  by_cases h : i=j
  · subst j
    cases i <;> simp [decode,scaling,rowScaling,vec]
  · simp [decode,scaling,rowScaling,diagonal_apply_ne _ h]

def balanced (Q : AugZ m q) := Q+Qᵀ

theorem balanced_eq (u : ℕ) (Q : AugZ m q) :
    decode (u+1) (balanced Q) = balance (decode u Q) := by
  ext i j
  simp only [decode,balanced,balance,map_apply,Matrix.add_apply,transpose_apply,
    Matrix.smul_apply,smul_eq_mul,Int.cast_add,pow_succ]
  ring

def weighted (Q : AugZ m q) (v : ℕ) (d : Fin m → ℤ) :=
  balanced Q * scaling q v d

def auxiliary (b u v : ℕ) (Q : AugZ m q) (d : Fin m → ℤ) :=
  let t := u+1+v
  let F := weighted Q v d
  unitZ _ b - promote (b-(u+1)) (balanced Q) + promote (b-(t+t)) (F*Fᵀ)

theorem weighted_eq (u v : ℕ) (Q : AugZ m q) (d : Fin m → ℤ) :
    decode (u+1+v) (weighted Q v d) = balance (decode u Q)*rowScaling q (vec v d) := by
  rw [weighted,decode_mul,balanced_eq,scaling_eq]

theorem auxiliary_eq (h : 2*(u+1+v)≤b) (Q : AugZ m q) (d : Fin m → ℤ) :
    decode b (auxiliary b u v Q d) = aux (balance (decode u Q)) (rowScaling q (vec v d)) := by
  simp only [auxiliary]
  rw [plus_eq,minus_eq,unit_eq,promote_eq (by omega : u+1≤b),balanced_eq,
    promote_eq (by omega : u+1+v+(u+1+v)≤b),decode_mul,decode_transpose,weighted_eq,
    transpose_mul,balance_symm,aux,show (rowScaling q (vec v d))ᵀ=rowScaling q (vec v d)
      by simp [rowScaling],pow_two]
  simp only [Matrix.mul_assoc]

def advanceZ (a i u v j : ℕ) (Q : AugZ m q) (d : Fin m → ℤ) : AugZ m q :=
  let b := ibits m q a i
  let t := u+1+v
  let U := inverseZ b (auxiliary b u v Q d)
  let F := weighted Q v d
  narrow (t+b+t) j (Fᵀ * U * F)

theorem advanceZ_eq (Q : AugZ m q) (d : Fin m → ℤ) (a i u v j : ℕ)
    (h : 2*(u+1+v) ≤ ibits m q a i) (out : j < ibits m q a i) :
    decode j (advanceZ a i u v j Q d) =
      advanceMatrix (inverter m q a) i j (balance (decode u Q)) (rowScaling q (vec v d)) := by
  simp only [advanceZ]
  rw [narrow_eq (by omega),decode_mul,decode_mul,decode_transpose,weighted_eq,inverseZ_eq,
    auxiliary_eq h,transpose_mul,balance_symm,show (rowScaling q (vec v d))ᵀ=rowScaling q (vec v d)
      by simp [rowScaling],advanceMatrix]
  simp only [Matrix.mul_assoc]

theorem ibits_width (m q a i u v j : ℕ) (hu : u≤entryBits m (32*i))
    (hv : v≤factorBits m a*i) (hj : j≤entryBits m i) :
    2*(u+1+v) ≤ ibits m q a i ∧ j < ibits m q a i := by
  unfold ibits Schur.dyadicBits extra
  omega

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSDecision
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection TrialParams Finset
noncomputable section
variable {m q a u H B : ℕ} {Q : AugZ m q}
def rowSum (Q : AugZ m q) (i : Fin m ⊕ Fin q) := ∑ j : Fin m, Q i (.inl j)

theorem rowSum_eq (u : ℕ) (Q : AugZ m q) (i : Fin m ⊕ Fin q) :
    (decode u Q *ᵥ target m q) i = (rowSum Q i:ℝ)/2^u := by
  simp [Matrix.mulVec,dotProduct,target,Fintype.sum_sum_type,decode,rowSum,Finset.sum_div]

def residue (a u : ℕ) (Q : AugZ m q) (i : Fin m) :=
  ((2:ℤ)^u-rowSum Q (.inl i))/2^(u-a) - (m:ℤ)

theorem residual_eq (h : a≤u) (Q : AugZ m q) (i : Fin m) :
    roundResidual m a (readResidual (decode u Q) i) = (residue a u Q i:ℝ)/2^a := by
  rw [readResidual,rowSum_eq,roundResidual,Int.floor_sub_natCast]
  have e : (2:ℝ)^a*(1-(rowSum Q (.inl i):ℝ)/2^u) =
      (↑((2:ℤ)^u-rowSum Q (.inl i)):ℝ) / ↑((2:ℕ)^(u-a)) := by
    push_cast
    rw [show (2:ℝ)^u=2^a*2^(u-a) by rw [←pow_add,Nat.add_sub_of_le h]]
    field_simp
  rw [e,Int.floor_div_natCast,Int.floor_intCast]
  simp [residue]

def exceeds (a : ℕ) (v : ℤ) : Prop := (2:ℤ)^a<3*v

instance (a : ℕ) (v : ℤ) : Decidable (exceeds a v) := by unfold exceeds;infer_instance

def count (a u : ℕ) (Q : AugZ m q) :=
  (univ.filter fun i => exceeds a (residue a u Q i)).card

def good (a u H : ℕ) (Q : AugZ m q) := count a u Q*(2*H)≤m

instance (a u H : ℕ) (Q : AugZ m q) : Decidable (good a u H Q) := by unfold good;infer_instance

theorem good_iff (h : a≤u) (hh : 0<H) (Q : AugZ m q) :
    good a u H Q ↔ Stop (H:ℝ) a (decode u Q) := by
  have pos : 0<(2:ℝ)*(H:ℝ) := by positivity
  have e (i : Fin m) :
      1/(3:ℝ) < roundResidual m a (readResidual (decode u Q) i) ↔ exceeds a (residue a u Q i) := by
    rw [residual_eq h,div_lt_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm,exceeds]
    exact_mod_cast Iff.rfl
  rw [Stop,le_div_iff₀ pos]
  simp only [e,good,count]
  exact_mod_cast Iff.rfl

def stepZ (a u H : ℕ) (s : Bool) (Q : AugZ m q) : Bool × (Fin m → ℤ) :=
  if s=true ∨ good a u H Q then (true,fun _ => 2^factorBits m a)
  else (false,fun i => 2^factorBits m a + residue a u Q i)

def forget (v : Option (AugMatrix m q) × Vec m) := (v.1.isSome,v.2)

theorem decision_eq (h : a≤u) (hh : 0<H) (Q : AugZ m q) (s : Option (AugMatrix m q)) :
    let t := stepZ a u H s.isSome Q
    (t.1,vec (factorBits m a) t.2) =
      forget (decideStep a (H:ℝ) (eta m) s (decode u Q)) := by
  have e : vec (factorBits m a) (fun _ : Fin m => 2^factorBits m a) = 1 := by
    funext i
    simp [vec]
  cases s with
  | some p => simp [stepZ,decideStep,forget,e]
  | none =>
    by_cases ok : good a u H Q
    · have stop := (good_iff h hh Q).mp ok
      simp [stepZ,decideStep,forget,e,ok,stop]
    · have stop := mt (good_iff h hh Q).mpr ok
      simp [stepZ,decideStep,forget,ok,stop]
      funext i
      rw [residual_eq h]
      simp [vec,factorBits,eta,pow_add]
      field_simp

def answerZ (B u : ℕ) (Q : AugZ m q) (j : Fin q) :=
  roundShift (u-10*B-1) (rowSum Q (.inr j))

theorem answer_eq (h : 10*B<u) (Q : AugZ m q) :
    answerZ B u Q = roundedAnswer B (decode u Q) := by
  funext j
  rw [answerZ,roundedAnswer,readSolution,rowSum_eq,←round_eq,round_eq_div]
  have e : (2:ℝ)*(((2:ℝ)^B)^10*((rowSum Q (.inr j):ℝ)/2^u)) =
      (rowSum Q (.inr j):ℝ)/↑((2:ℕ)^(u-10*B-1)) := by
    push_cast
    rw [←pow_mul,show (2:ℝ)^u=2^(B*10+1)*2^(u-10*B-1) by rw [←pow_add];congr;omega,
      pow_succ]
    field_simp
  rw [e,Int.floor_div_natCast,Int.floor_intCast]
  simp [roundShift]

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSExecute
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection TrialParams
noncomputable section
variable {m q a H r : ℕ}
def weight (m a r : ℕ) := factorBits m a * 2^r

def executeZ (a H : ℕ) : ℕ → Bool → AugZ m q → Bool × (Fin m → ℤ)
  | 0,s,Q => stepZ a (grid m a 0) H s Q
  | r+1,s,Q =>
    let first := executeZ a H r s (narrow (grid m a (r+1)) (grid m a r) Q)
    let mid := advanceZ a (middle a r) (grid m a (r+1)) (weight m a r) (grid m a r) Q first.2
    let last := executeZ a H r first.1 mid
    (last.1,first.2*last.2)

theorem grid_lt (m a r : ℕ) : grid m a r<grid m a (r+1) := by
  have : 0<2^r := by positivity
  unfold grid bits entryBits
  rw [pow_succ]
  omega

theorem mid_width (m q a r : ℕ) :
    2*(grid m a (r+1)+1+weight m a r) ≤ ibits m q a (middle a r) ∧
    grid m a r < ibits m q a (middle a r) := by
  apply ibits_width
  · unfold grid entryBits middle inverseBits bits
    rw [pow_succ];omega
  · apply Nat.mul_le_mul_left
    unfold middle inverseBits;omega
  · unfold grid entryBits middle inverseBits;omega

theorem vec_mul (a r : ℕ) (d e : Fin m → ℤ) :
    vec (weight m a (r+1)) (d*e) = vec (weight m a r) d * vec (weight m a r) e := by
  funext j
  have eq : weight m a (r+1)=weight m a r+weight m a r := by
    unfold weight;rw [pow_succ,←mul_assoc];omega
  simp only [vec,eq,pow_add,Pi.mul_apply,Int.cast_mul,div_mul_div_comm]

def realEngine (m q a H : ℕ) := engine a (H:ℝ) (eta m) (inverter m q a)

def observe (a r : ℕ) (R : Bool × (Fin m → ℤ)) :=
  (R.1,vec (weight m a r) R.2)

theorem executeZ_eq (hh : 0<H) (a r : ℕ) (s : Option (AugMatrix m q)) (Q : AugZ m q) :
    observe a r (executeZ a H r s.isSome Q) =
      forget (execute (realEngine m q a H) a r s (decode (grid m a r) Q)) := by
  induction r generalizing s Q with
  | zero =>
    rw [executeZ,execute]
    have h := decision_eq (by unfold grid bits entryBits;omega : a≤grid m a 0) hh Q s
    simpa only [observe,weight,pow_zero,mul_one,forget,realEngine,engine] using h
  | succ r ih =>
    let K := realEngine m q a H
    let P := decode (grid m a (r+1)) Q
    let X := narrow (grid m a (r+1)) (grid m a r) Q
    let F := executeZ a H r s.isSome X
    let f := execute K a r s (K.truncate (grid m a r) P)
    have left : observe a r F = forget f := by
      have hx := ih s X
      unfold X at hx
      rw [narrow_eq (grid_lt _ _ _)] at hx
      exact hx
    have ls : F.1=f.1.isSome := congrArg Prod.fst left
    have ld : vec (weight m a r) F.2=f.2 := congrArg Prod.snd left
    let Y := advanceZ a (middle a r) (grid m a (r+1)) (weight m a r) (grid m a r) Q F.2
    let G := executeZ a H r F.1 Y
    let g := execute K a r f.1 (K.advance (middle a r) (grid m a r) P f.2)
    have right : observe a r G = forget g := by
      have hy := ih f.1 Y
      rw [←ls] at hy
      unfold Y at hy
      obtain ⟨lo,hi⟩ := mid_width m q a r
      rw [advanceZ_eq _ _ _ _ _ _ _ lo hi,ld] at hy
      exact hy
    have rs : G.1=g.1.isSome := congrArg Prod.fst right
    have rd : vec (weight m a r) G.2=g.2 := congrArg Prod.snd right
    rw [executeZ,execute]
    change (G.1,vec (weight m a (r+1)) (F.2*G.2))=(g.1.isSome,f.2*g.2)
    rw [vec_mul,rs,ld,rd]

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSTrial
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection TrialParams
noncomputable section
variable {m q n B H a T : ℕ}
theorem length_eq (m B H : ℕ) : trialLength m B (H:ℝ)=length m B H := by
  rw [trialLength,eta,div_div_eq_mul_div,div_one]
  unfold length
  exact_mod_cast Nat.ceil_natCast (R:=ℝ) (512*B*H*2^TrialParams.exponent m)

theorem final_width (m q a T B : ℕ) :
    let r := Nat.clog 2 T
    let i := finalBits a T B
    2*(grid m a r+1+weight m a r) ≤ ibits m q a i ∧ entryBits m (a+10*B) < ibits m q a i := by
  dsimp only
  apply ibits_width
  · unfold grid entryBits bits finalBits inverseBits padded
    omega
  · apply Nat.mul_le_mul_left
    unfold finalBits inverseBits padded
    omega
  · unfold entryBits finalBits inverseBits
    omega

def cap (B v : ℕ) (d : Fin m → ℤ) := ∀ i, d i ≤ 2^(6*B+v)

instance (B v : ℕ) (d : Fin m → ℤ) : Decidable (cap B v d) := by unfold cap; infer_instance

theorem cap_iff (B v : ℕ) (d : Fin m → ℤ) :
    cap B v d ↔ ∀ i, vec v d i ≤ ((2:ℝ)^B)^6 := by
  unfold cap
  apply forall_congr'
  intro i
  rw [vec,div_le_iff₀ (by positivity),←pow_mul,←pow_add,Nat.mul_comm B]
  exact_mod_cast Iff.rfl

def attemptZ (a T B H : ℕ) (Q : AugZ m q) : Option (Fin q → ℤ) :=
  let r := Nat.clog 2 T
  let R := executeZ a H r false Q
  let e := entryBits m (a+10*B)
  if R.1=true ∧ cap B (weight m a r) R.2 then
    some (answerZ B e (advanceZ a (finalBits a T B) (grid m a r) (weight m a r) e Q R.2))
  else none

theorem attemptZ_eq (hh : 0<H) (a T B : ℕ) (Q : AugZ m q) :
    attemptZ a T B H Q = XYSort.NormalSolve.attempt (inverter m q a) a T B (H:ℝ)
      (decode (grid m a (Nat.clog 2 T)) Q) := by
  let r := Nat.clog 2 T
  let R := executeZ a H r false Q
  let f := runSteps (inverter m q a) a T (H:ℝ) (decode (grid m a r) Q)
  have obs : observe a r R=forget f := executeZ_eq hh a r none Q
  have stop : R.1=f.1.isSome := congrArg Prod.fst obs
  have mult : vec (weight m a r) R.2=f.2 := congrArg Prod.snd obs
  let e := entryBits m (a+10*B)
  have val : 10*B<e := by unfold e entryBits;omega
  change (if R.1=true ∧ cap B (weight m a r) R.2 then
      some (answerZ B e (advanceZ a (finalBits a T B) (grid m a r) (weight m a r) e Q R.2))
    else none) = (if f.1.isSome ∧ ∀ i, f.2 i ≤ ((2:ℝ)^B)^6 then
      some (roundedAnswer B (last (inverter m q a) a T B (H:ℝ) (decode (grid m a r) Q))) else none)
  obtain ⟨lo,hi⟩ := final_width m q a T B
  simp only [cap_iff,stop,mult,answer_eq val]
  rw [advanceZ_eq Q R.2 a (finalBits a T B) (grid m a r) (weight m a r) e lo hi,mult]
  rfl

def trialZ (n B H : ℕ) (eligible : Bool) (A : Matrix (Fin m) (Fin q) ℤ) : Option (Fin q → ℤ) :=
  if eligible then attemptZ (30*ell n) (length m B H) B H (initialized B (startBits m n B H) A)
  else none

theorem trialZ_eq (F : Fin m → Fin q → ℝ) (hh : 0<H) (n B : ℕ) {eligible : Bool}
    (ok : eligible=true ↔ ∀ i j, |F i j|≤(2:ℝ)^B) :
    trialZ n B H eligible (inputZ F (startBits m n B H)) = actual F n B H := by
  unfold trialZ actual trial
  simp only [length_eq,ok]
  split
  · rw [attemptZ_eq hh]
    exact congrArg (XYSort.NormalSolve.attempt (inverter m q (30*ell n)) _ _ _ _)
      (initialize_eq B (startBits m n B H) F)
  · rfl

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSBoard
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {C : Arena} {n a l i j k p r u v : ℕ} {s z : Data} {R : ℕ} {A B O : SquareZ l}
def flat {m q : ℕ} (M : AugZ m q) : SquareZ (m+q) :=
  reindex finSumFinEquiv finSumFinEquiv M

theorem flat_mul {m q : ℕ} (A B : AugZ m q) : flat (A*B)=flat A*flat B :=
  submatrix_mul A B _ finSumFinEquiv.symm _ finSumFinEquiv.symm.bijective

theorem flat_inv {m q : ℕ} (b : ℕ) (A : AugZ m q) :
    flat (inverseZ b A)=recurseZ b (Schur.depth (m+q)) (m+q) (flat A) := by
  simp only [inverseZ,flat]
  rw [←reindex_symm]
  exact Equiv.apply_symm_apply _ _

theorem unit_diag (l b : ℕ) :
    unitZ (Fin l) b = diagonal (fun _ => (2:ℤ)^b) := by
  ext i j
  by_cases h : i=j <;> simp [unitZ,promote,h]

theorem flat_one {m q : ℕ} (b : ℕ) :
    flat (unitZ (Fin m ⊕ Fin q) b)=unitZ (Fin (m+q)) b := by
  ext i j
  simp [flat,unitZ,promote,Matrix.one_apply]

theorem promoted_eq (k : ℕ) (A : SquareZ l) : promote k A=A*unitZ (Fin l) k := by
  ext i j
  rw [unit_diag,mul_diagonal]
  rfl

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

-- Solutions.WLSForm
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
def form (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq ((sumPins 0 0 5 false true).run .add)
    (.seq ((prodPins 5 1 6 false false).run S K)
    (.seq ((prodPins 5 3 0 false false).run S K)
    (.seq ((sumPins 2 0 1 false false).run .sub)
    (.seq ((prodPins 6 6 3 false true).run S K)
    (.seq ((prodPins 3 4 0 false false).run S K)
           ((sumPins 1 0 7 false false).run .add))))))

variable {C : Arena} {n a l m q u v : ℕ} {s z : Data} {Q : AugZ m q} {d : Fin m → ℤ}
structure FormInput (C : Arena) (a : ℕ) (s : Data) (u v : ℕ)
    (Q : AugZ m q) (d : Fin m → ℤ) : Prop where
  projector : Holds C a 0 s (flat Q)
  weights : Holds C a 1 s (flat (scaling q v d))
  identity : Holds C a 2 s (unitZ (Fin (m+q)) C.b)
  scaleQ : Holds C a 3 s (unitZ (Fin (m+q)) (C.b-(u+1)))
  scaleF : Holds C a 4 s (unitZ (Fin (m+q)) (C.b-(u+1+v+(u+1+v))))

theorem flat_aux (b u v : ℕ) (Q : AugZ m q) (d : Fin m → ℤ) :
    let T := flat (weighted Q v d)
    flat (auxiliary b u v Q d) = unitZ (Fin (m+q)) b -
      (flat Q+(flat Q)ᵀ)*unitZ _ (b-(u+1)) + T*Tᵀ*unitZ _ (b-(u+1+v+(u+1+v))) := by
  dsimp only [auxiliary]
  change flat (unitZ _ b) - promote (b-(u+1)) (flat (balanced Q)) +
    promote (b-(u+1+v+(u+1+v))) (flat (weighted Q v d * (weighted Q v d)ᵀ)) = _
  rw [flat_one,promoted_eq,promoted_eq,flat_mul]
  rfl

set_option maxHeartbeats 1200000 in
theorem form_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (b : Board C (radix P n) n a (m+q) s) (h : FormInput C a s u v Q d) :
    ∃ z, Timed P X Y (form C.S C.K) s z (formTime C (m+q)) ∧
      Local C s z (a+3) ∧ Board C (radix P n) n a (m+q) z ∧
      Holds C a 6 z (flat (weighted Q v d)) ∧ Holds C a 7 z (flat (auxiliary C.b u v Q d)) := by
  obtain ⟨s₁,e₁,f₁,a₁⟩ := binary P X Y tape s b 0 0 5 false true false
    (by decide) (by decide) (by decide) (by decide) (by decide) h.projector h.projector
  have d₁ := f₁.other (by decide : 1≤8) (by decide) h.weights
  have i₁ := f₁.other (by decide : 2≤8) (by decide) h.identity
  have q₁ := f₁.other (by decide : 3≤8) (by decide) h.scaleQ
  have t₁ := f₁.other (by decide : 4≤8) (by decide) h.scaleF
  change Holds C a 5 s₁ (flat (balanced Q)) at a₁
  obtain ⟨s₂,e₂,f₂,w₂⟩ := product P X Y tape s₁ f₁.after 5 1 6 false false
    (by decide) (by decide) (by decide) a₁ d₁
  have i₂ := f₂.other (by decide : 2≤8) (by decide) i₁
  have q₂ := f₂.other (by decide : 3≤8) (by decide) q₁
  have t₂ := f₂.other (by decide : 4≤8) (by decide) t₁
  have a₂ := f₂.other (by decide : 5≤8) (by decide) a₁
  change Holds C a 6 s₂ (flat (balanced Q)*flat (scaling q v d)) at w₂
  rw [←flat_mul] at w₂
  change Holds C a 6 s₂ (flat (weighted Q v d)) at w₂
  obtain ⟨s₃,e₃,f₃,p₃⟩ := product P X Y tape s₂ f₂.after 5 3 0 false false
    (by decide) (by decide) (by decide) a₂ q₂
  have i₃ := f₃.other (by decide : 2≤8) (by decide) i₂
  have t₃ := f₃.other (by decide : 4≤8) (by decide) t₂
  have w₃ := f₃.other (by decide : 6≤8) (by decide) w₂
  obtain ⟨s₄,e₄,f₄,b₄⟩ := binary P X Y tape s₃ f₃.after 2 0 1 false false true
    (by decide) (by decide) (by decide) (by decide) (by decide) i₃ p₃
  have t₄ := f₄.other (by decide : 4≤8) (by decide) t₃
  have w₄ := f₄.other (by decide : 6≤8) (by decide) w₃
  obtain ⟨s₅,e₅,f₅,g₅⟩ := product P X Y tape s₄ f₄.after 6 6 3 false true
    (by decide) (by decide) (by decide) w₄ w₄
  have t₅ := f₅.other (by decide : 4≤8) (by decide) t₄
  have b₅ := f₅.other (by decide : 1≤8) (by decide) b₄
  have w₅ := f₅.other (by decide : 6≤8) (by decide) w₄
  obtain ⟨s₆,e₆,f₆,p₆⟩ := product P X Y tape s₅ f₅.after 3 4 0 false false
    (by decide) (by decide) (by decide) g₅ t₅
  have b₆ := f₆.other (by decide : 1≤8) (by decide) b₅
  have w₆ := f₆.other (by decide : 6≤8) (by decide) w₅
  obtain ⟨z,e₇,f₇,out⟩ := binary P X Y tape s₆ f₆.after 1 0 7 false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) b₆ p₆
  have stay := (((((f₁.loc.trans f₂.loc le_rfl).trans f₃.loc le_rfl).trans f₄.loc le_rfl).trans
    f₅.loc le_rfl).trans f₆.loc le_rfl).trans f₇.loc le_rfl
  have run := e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇)))))
  refine ⟨z,run.weaken (by unfold formTime;omega),stay,f₇.after,
    f₇.other (by decide : 6≤8) (by decide) w₆,?_⟩
  rw [flat_aux]
  exact out

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSKernel
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {C : Arena} {n a l m q u v i k e b j : ℕ} {s z : Data} {M : SquareZ l}
  {Q : AugZ m q} {d : Fin m → ℤ}
def shiftPins : MapPins := ⟨133,134,122,122,rowPins 111,zeroPins,rowPins 112⟩

def post (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq ((prodPins 6 8 0 true false).run S K)
    (.seq ((prodPins 0 6 1 false false).run S K) (shiftPins.run .shift))

def update (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (form S K) (.seq (invert S K) (post S K))

def Shift (C : Arena) (s : Data) (u j : ℕ) :=
  s.reg 133=C.q-(u-j) ∧ s.reg 134=u-j-1

theorem Shift.keep (h : Shift C s u j) (st : Stable s z 131) : Shift C z u j :=
  ⟨(st _ (by decide)).trans h.1,(st _ (by decide)).trans h.2⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem final_shift (bank : Board C (radix P n) n a l s)
    (args : Shift C s u j) (drop : j<u) (wide : 2*j+3+(u-j)≤C.q)
    (arr : Holds C a 1 s M) (small : Small j (narrow u j M)) :
    ∃ z, Timed P X Y (shiftPins.run .shift) s z (mapTime C l) ∧
      Write C (radix P n) n a l 2 s z ∧ Holds C a 2 z (narrow u j M) := by
  have hq := bank.room.sizes.1
  have rp : Reads s (radix P n) 133 (C.q-(u-j)) := ⟨by decide,args.1,by omega⟩
  have rk : Reads s (radix P n) 134 (u-j-1) := ⟨by decide,args.2,by omega⟩
  have valid : Update.shift.valid C.q (C.q-(u-j)) (u-j-1) := by
    simp only [Update.valid]
    omega
  have spec : Update.shift.Computes (C.q-(u-j)) (u-j-1) M 0 (narrow u j M) := by
    intro i k
    exact ⟨(zero_add _).symm,fun _ => (small i k).widen (by omega)⟩
  have axis : Axis l l := ⟨bank.room.pos,le_rfl⟩
  have I := bank.cell 1 (by decide)
  have O := bank.cell 2 (by decide)
  obtain ⟨z,ez,fz,lz,bz,out⟩ := Stack.update P X Y tape s shiftPins bank.room bank.bank
    axis axis (I.fits bank.room) (bank.room.zeros _ _) O (I.disjoint O (by decide))
    (O.zeros bank.room) valid rp rk bank.read bank.read (bank.bank.row 1 (by decide))
    bank.bank.zero (bank.bank.row 2 (by decide)) arr (bank.bank.zeros _ _) spec
  exact ⟨z,ez,bank.write (by decide) fz lz bz,out⟩

include tape in
theorem post_correct {F V : SquareZ l} (bank : Board C (radix P n) n a l s)
    (args : Shift C s u j) (drop : j<u) (wide : 2*j+3+(u-j)≤C.q)
    (arrF : Holds C a 6 s F) (arrV : Holds C a 8 s V)
    (small : Small j (narrow u j (Fᵀ*V*F))) :
    ∃ z, Timed P X Y (post C.S C.K) s z (postTime C l) ∧
      Local C s z (a+3) ∧ Holds C a 2 z (narrow u j (Fᵀ*V*F)) := by
  obtain ⟨s₁,e₁,f₁,p⟩ := product P X Y tape s bank 6 8 0 true false (by decide) (by decide)
    (by decide) arrF arrV
  have ff := f₁.other (by decide : 6≤8) (by decide) arrF
  obtain ⟨s₂,e₂,f₂,out⟩ := product P X Y tape s₁ f₁.after 0 6 1 false false (by decide)
    (by decide) (by decide) p ff
  have arg := (args.keep f₁.loc.keep.1).keep f₂.loc.keep.1
  obtain ⟨z,e₃,f₃,zq⟩ := final_shift P X Y tape s₂ f₂.after arg drop wide out small
  exact ⟨z,(e₁.seq (e₂.seq e₃)).weaken (by unfold postTime;omega),
    (f₁.loc.trans f₂.loc le_rfl).trans f₃.loc le_rfl,zq⟩

def inverseArg (C : Arena) (u v : ℕ) (Q : AugZ m q) (d : Fin m → ℤ) :=
  flat (auxiliary C.b u v Q d)

def total (b u v : ℕ) := u+1+v+b+(u+1+v)

theorem advance_flat (hb : C.b=ibits m q e i) (Q : AugZ m q) (d : Fin m → ℤ) (u v j : ℕ) :
    let F := flat (weighted Q v d)
    let V := recurseZ C.b (Schur.depth (m+q)) (m+q) (inverseArg C u v Q d)
    flat (advanceZ e i u v j Q d) = narrow (total C.b u v) j (Fᵀ*V*F) := by
  simp only [advanceZ,←hb]
  change narrow (total C.b u v) j (flat (_ * _ * _)) = _
  rw [flat_mul,flat_mul,flat_inv]
  rfl

include tape in
theorem update_correct (bank : Board C (radix P n) n a (m+q) s)
    (args : Shift C s (total C.b u v) j) (h : FormInput C a s u v Q d)
    (bits : C.b=ibits m q e i) (low : 2*(u+1+v)≤C.b) (out : j<C.b)
    (w : Window C.b (Schur.depth (m+q)) (inverseArg C u v Q d))
    (small : Small j (flat (advanceZ e i u v j Q d))) :
    ∃ z, Timed P X Y (update C.S C.K) s z (updateTime C (m+q)) ∧
      C.Keep s z (a+3) ∧ Holds C a 2 z (flat (advanceZ e i u v j Q d)) := by
  obtain ⟨s₁,e₁,l₁,b₁,f₁,aux⟩ := form_correct P X Y tape s bank h
  obtain ⟨s₂,e₂,l₂,b₂,inv⟩ := invert_correct P X Y tape s₁ b₁ w aux
  have room := bank.room
  have step := room.fixed.step
  have save := l₂.holds room.fixed room.dim room.dim (b:=a) (j:=6)
    (C.slot_lt a (by decide : 6<7)) f₁
  have arg := (args.keep l₁.keep.1).keep l₂.1
  have wide := room.fixed.2.2.1
  rw [advance_flat bits] at small ⊢
  obtain ⟨z,e₃,l₃,res⟩ := post_correct P X Y tape s₂ b₂ arg
    (by unfold total;omega) (by unfold total;omega) save inv small
  exact ⟨z,e₁.seq (e₂.seq e₃),(l₁.keep.trans l₂ (by unfold Arena.slot;omega)).trans
    l₃.keep le_rfl,res⟩

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSVerified
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix Projection NormalSolve
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C : Arena} {n a m q u v e h j : ℕ} {Q : AugZ m q} {d : Fin m → ℤ}
theorem projection_small {F : Fin m → Fin q → ℝ} {w : Vec m} {M : AugZ m q}
    (tol' : ‖decode j M-projection F w‖≤1) : Small j (flat M) := by
  apply small_of_norm
  have norm : ‖decode j M‖≤1+1 :=
    (norm_le_norm_sub_add _ (projection F w)).trans (add_le_add tol' (projection_norm _ _))
  have le : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
  let f := @finSumFinEquiv m q
  change ‖reindex f f (decode j M)‖≤_
  rw [Schur.reindex_norm]
  linarith only [norm,le]

theorem analytic (F : Fin m → Fin q → ℝ) (w : Vec m) (hm : 0<m) (hq : q≤m)
    (bits : C.b=ibits m q e (inverseBits j h))
    (low : 2*(u+1+v)≤C.b) (out : entryBits m j<C.b)
    (hd : Bounded h (vec v d))
    (close : ‖decode u Q-projection F w‖≤tol (j+8*h+6)) :
    Window C.b (Schur.depth (m+q)) (inverseArg C u v Q d) ∧
    Small (entryBits m j) (flat (advanceZ e (inverseBits j h) u v (entryBits m j) Q d)) ∧
    ‖decode (entryBits m j) (advanceZ e (inverseBits j h) u v (entryBits m j) Q d) -
      projection F (w*vec v d)‖≤tol j := by
  have hs : 1 ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
  let x : Fin m ⊕ Fin q → ℝ := Sum.elim (vec v d) (fun _ => 1)
  have lo : ∀ i, 1/(2:ℝ)^h ≤ x i := by
    rintro (i|i)
    · exact (hd i).1
    · exact div_le_self zero_le_one hs
  have hi : ∀ i, x i ≤ (2:ℝ)^h := by
    rintro (i|i)
    · exact (hd i).2
    · exact hs
  obtain ⟨sym,idem,_⟩ := projection_spec F w
  have better := (balance_close (decode u Q) sym).trans close
  have tighter := admissible better
  obtain ⟨pd,hn,hinv⟩ := aux_positive sym idem hs lo hi (balance_symm _) tighter
  have room : 8*((2:ℝ)^h)^2 ≤ (2:ℝ)^(inverseBits j h) := by
    rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold inverseBits; omega)
  have inv := hinv.trans
    ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤8) (sq_nonneg _)).trans room)
  have norm := hn.trans room
  let f := @finSumFinEquiv m q
  have real : decode C.b (inverseArg C u v Q d) =
      reindex f f (aux (balance (decode u Q)) (diagonal x)) := by
    change reindex f f (decode C.b (auxiliary C.b u v Q d))=_
    rw [auxiliary_eq low]
    rfl
  constructor
  · rw [bits] at real ⊢
    unfold ibits at real
    apply window_root _ _ _ (by omega)
    · rw [real]
      exact Schur.reindex_pos f _ pd
    · rw [real,Schur.reindex_norm]
      exact norm
    · rw [real,Schur.reindex_inv,Schur.reindex_norm]
      exact inv
  · have acc := inverter_ok m q e (inverseBits j h) _ pd norm inv
    have card : Fintype.card (Fin m ⊕ Fin q)≤2*m := by simp;omega
    have err := Projection.advance_error (i:=inverseBits j h) (b:=entryBits m j)
      card (inverter m q e) (fun _ => acc) sym idem hs lo hi tighter
    rw [show diagonal x=rowScaling q (vec v d) by rfl,update_projection] at err
    have done := err.trans (midpoint_budget better)
    rw [bits] at low out
    rw [← advanceZ_eq _ _ _ _ _ _ _ low out] at done
    exact ⟨projection_small (done.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))),done⟩

theorem verified_update (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (bank : Board C (radix P n) n a (m+q) s)
    (args : Shift C s (total C.b u v) (entryBits m j)) (input : FormInput C a s u v Q d)
    (F : Fin m → Fin q → ℝ) (w : Vec m) (hm : 0<m) (hq : q≤m)
    (bits : C.b=ibits m q e (inverseBits j h))
    (low : 2*(u+1+v)≤C.b) (out : entryBits m j<C.b)
    (hd : Bounded h (vec v d))
    (close : ‖decode u Q-projection F w‖≤tol (j+8*h+6)) :
    let Z := advanceZ e (inverseBits j h) u v (entryBits m j) Q d
    ∃ z, Timed P X Y (update C.S C.K) s z (updateTime C (m+q)) ∧
      C.Keep s z (a+3) ∧ Holds C a 2 z (flat Z) ∧
      ‖decode (entryBits m j) Z-projection F (w*vec v d)‖≤tol j := by
  obtain ⟨window,small,err⟩ := analytic F w hm hq bits low out hd close
  obtain ⟨z,ez,fz,val⟩ := update_correct P X Y tape s bank args input bits low out window small
  exact ⟨z,ez,fz,val,err⟩

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSClock
section
namespace XYSort.RAM.FP.WLS
open Stack
theorem Clean.seq {c d : Cmd} (f : Clean c) (g : Clean d) : Clean (.seq c d) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨f.1,g.1⟩,Bool.and_eq_true_iff.mpr ⟨f.2,g.2⟩⟩

theorem mul_clean (S : Fast.Scheme) (K : ℕ) : Clean (GridMul.mul S K) :=
  ⟨GridMul.mul_safe _ _,GridMul.mul_det _ _⟩

theorem form_clean (S : Fast.Scheme) (K : ℕ) : Clean (form S K) := by
  unfold form MulPins.run
  exact Clean.seq ⟨rfl,rfl⟩ (Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K))
    (Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K)) (Clean.seq ⟨rfl,rfl⟩
      (Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K))
        (Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K)) ⟨rfl,rfl⟩)))))

theorem invert_clean (S : Fast.Scheme) (K : ℕ) : Clean (invert S K) :=
  Clean.seq ⟨rfl,rfl⟩ (Clean.seq ⟨inverse_safe S K,inverse_det S K⟩ ⟨rfl,rfl⟩)

theorem post_clean (S : Fast.Scheme) (K : ℕ) : Clean (post S K) := by
  unfold post MulPins.run
  exact Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K))
    (Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K)) ⟨rfl,rfl⟩)

theorem update_clean (S : Fast.Scheme) (K : ℕ) : Clean (update S K) :=
  (form_clean _ _).seq ((invert_clean _ _).seq (post_clean _ _))

end XYSort.RAM.FP.WLS
end

-- Solutions.WLSResize
section
namespace XYSort.RAM.FP.WLS
open Stack MS
noncomputable section
def gramInv (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (resize S 135) (.seq (invert S K) (resize S 136))

theorem gramInv_clean (S : Fast.Scheme) (K : ℕ) : Clean (gramInv S K) :=
  Clean.seq ⟨rfl,rfl⟩ ((invert_clean _ _).seq ⟨rfl,rfl⟩)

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

include tape in
theorem gramInv_correct (b : Board C (radix P n) n a l s)
    (small : s.reg 135=q) (full : s.reg 136=l) (le : q≤l)
    (w : Window C.b (Schur.depth q) M) (arr : Holds C a 7 s M) :
    ∃ z, Timed P X Y (gramInv C.S C.K) s z (gramInvTime C l q) ∧
      C.Keep s z (C.slot a 7) ∧ Board C (radix P n) n a l z ∧
      Holds C a 8 z (recurseZ C.b (Schur.depth q) q M) := by
  obtain ⟨u,eu,su,mu,bu⟩ := resize_correct P X Y tape s small b w.1 (smaller b.room w.2.1 le)
  obtain ⟨v,ev,fv,bv,out⟩ := invert_correct P X Y tape u bu w (Stack.carry s mu arr)
  have num : v.reg 136=l := (fv.1 _ (by decide)).trans ((su _ (by decide)).trans full)
  obtain ⟨z,ez,sz,mz,bz⟩ := resize_correct P X Y tape v num bv w.1 b.room
  have keep : C.Keep s z (C.slot a 7) :=
    ⟨fun j hj => (sz _ (by omega)).trans ((fv.1 j hj).trans (su _ (by omega))),
      fun j hj => (congrFun mz _).trans ((fv.2 _ hj).trans (congrFun mu _))⟩
  exact ⟨z,eu.seq (ev.seq ez),keep,bz,Stack.carry v mz out⟩

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSGramKernel
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
def gramA : MulPins := ⟨135,122,135,(rowPins 110).transpose,rowPins 110,rowPins 112⟩

def gramB : MulPins := ⟨135,135,135,rowPins 112,rowPins 111,rowPins 117⟩

def gramC : MulPins := ⟨122,135,135,rowPins 110,rowPins 118,rowPins 113⟩

def gramD : MulPins := ⟨122,135,122,rowPins 113,(rowPins 110).transpose,rowPins 111⟩

def project (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (gramA.run S K) (.seq (gramB.run S K)
    (.seq (gramInv S K) (.seq (gramC.run S K)
      (.seq (gramD.run S K) (shiftPins.run .shift)))))

theorem project_clean (S : Fast.Scheme) (K : ℕ) : Clean (project S K) := by
  unfold project MulPins.run
  exact Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K))
    (Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K)) (Clean.seq (gramInv_clean S K)
      (Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K))
        (Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K)) ⟨rfl,rfl⟩))))

variable {C : Arena} {n a l m q u j : ℕ} {s : Data}
def flatX (M : Matrix (Fin m ⊕ Fin q) (Fin q) ℤ) : Matrix (Fin (m+q)) (Fin q) ℤ :=
  M.submatrix finSumFinEquiv.symm id

theorem flat_gram (M : Matrix (Fin m ⊕ Fin q) (Fin q) ℤ) :
    Mᵀ*M=(flatX M)ᵀ*flatX M :=
  submatrix_mul Mᵀ M id finSumFinEquiv.symm id finSumFinEquiv.symm.bijective

theorem flat_project (M : Matrix (Fin m ⊕ Fin q) (Fin q) ℤ) (V : SquareZ q) :
    flat (M*V*Mᵀ)=flatX M*V*(flatX M)ᵀ := by
  rw [flat,reindex_apply,submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

def gsolver (C : Arena) (u : ℕ) (A : Matrix (Fin l) (Fin q) ℤ) :=
  recurseZ C.b (Schur.depth q) q (gramZ u C.b A)

set_option maxHeartbeats 1000000 in
theorem project_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (A : Matrix (Fin l) (Fin q) ℤ)
    (b : Board C (radix P n) n a l s) (rq : s.reg 135=q) (rl : s.reg 136=l)
    (le : q≤l) (args : Shift C s (u+C.b+u) j)
    (low : u+u≤C.b) (out : j<u+C.b+u)
    (arr : (C.grid a 0).Holds s C.q A)
    (scale : Holds C a 1 s (unitZ (Fin q) (C.b-(u+u))))
    (w : Window C.b (Schur.depth q) (gramZ u C.b A))
    (small : Small j (narrow (u+C.b+u) j (A*gsolver C u A*Aᵀ))) :
    ∃ z, Timed P X Y (project C.S C.K) s z (projectTime C l q) ∧
      C.Keep s z (a+3) ∧ Holds C a 2 z (narrow (u+C.b+u) j (A*gsolver C u A*Aᵀ)) := by
  have room := b.room
  have large : Axis l l := ⟨room.pos,le_rfl⟩
  have little : Axis l q := ⟨w.2.1,le⟩
  have qreg : Reads s (radix P n) 135 q := ⟨by decide,rq,le.trans_lt b.read.2.2⟩
  have I := room.row 0 (by decide) le_rfl le
  have S := room.row 1 (by decide) le le
  have G := room.row 2 (by decide) le le
  have M := room.row 7 (by decide) le le
  have U := room.row 8 (by decide) le le
  have B := room.row 3 (by decide) le_rfl le
  have O := b.cell 1 (by decide)
  obtain ⟨s₁,e₁,f₁,l₁,b₁,g⟩ := Stack.product P X Y tape s gramA room b.bank
    little large little I.transpose I G qreg b.read qreg
    (b.bank.row 0 (by decide)).transpose (b.bank.row 0 (by decide)) (b.bank.row 2 (by decide))
    arr.transpose arr
  have scale₁ := S.preserve G room (by decide) f₁ scale
  have arr₁ := I.preserve G room (by decide) f₁ arr
  have q₁ := qreg.move f₁.stable
  obtain ⟨s₂,e₂,f₂,l₂,b₂,aux⟩ := Stack.product P X Y tape s₁ gramB room b₁
    little little little G S M q₁ q₁ q₁ (b₁.row 2 (by decide)) (b₁.row 1 (by decide))
    (b₁.row 7 (by decide)) g scale₁
  rw [←promoted_eq] at aux
  have arr₂ := I.preserve M room (by decide) f₂ arr₁
  have board₂ : Board C (radix P n) n a l s₂ :=
    ⟨room,b.entry.move (l₁.trans l₂ le_rfl) (by have := room.lo;omega),b₂,
      (f₂.stable _ (by decide)).trans ((f₁.stable _ (by decide)).trans b.pos)⟩
  have q₂ := q₁.move f₂.stable
  have lreg : s₂.reg 136=l :=
    (f₂.stable _ (by decide)).trans ((f₁.stable _ (by decide)).trans rl)
  obtain ⟨s₃,e₃,l₃,b₃,v⟩ := gramInv_correct P X Y tape s₂ board₂ q₂.2.1 lreg le w aux
  have arr₃ := l₃.holds room.fixed room.dim (le.trans room.dim) (b:=a) (j:=0)
    (C.slot_lt a (by decide : 0<7)) arr₂
  have q₃ : Reads s₃ (radix P n) 135 q :=
    ⟨by decide,(l₃.1 _ (by decide)).trans q₂.2.1,qreg.2.2⟩
  obtain ⟨s₄,e₄,f₄,l₄,b₄,z₄⟩ := Stack.product P X Y tape s₃ gramC room b₃.bank
    large little little I U B b₃.read q₃ q₃ (b₃.bank.row 0 (by decide))
    (b₃.bank.row 8 (by decide)) (b₃.bank.row 3 (by decide)) arr₃ v
  have arr₄ := I.preserve B room (by decide) f₄ arr₃
  have len := b₃.read.move f₄.stable
  obtain ⟨s₅,e₅,f₅,l₅,b₅,z₅⟩ := Stack.product P X Y tape s₄ gramD room b₄
    large little large B I.transpose O len (q₃.move f₄.stable) len (b₄.row 3 (by decide))
    (b₄.row 0 (by decide)).transpose (b₄.row 1 (by decide)) z₄ arr₄.transpose
  have keep := l₄.trans l₅ le_rfl
  have board₅ : Board C (radix P n) n a l s₅ :=
    ⟨room,b₃.entry.move keep (by have := room.lo;omega),b₅,
      (keep.stable _ (by decide)).trans b₃.pos⟩
  have step := room.fixed.step
  have both := ((l₁.keep.trans l₂.keep le_rfl).trans l₃
    (by unfold Arena.slot;omega)).trans keep.keep le_rfl
  have cap := room.fixed.2.2.1
  obtain ⟨z,e₆,f₆,res⟩ := final_shift P X Y tape s₅ board₅ (args.keep both.1) out (by omega)
    z₅ small
  have run := e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆))))
  exact ⟨z,run.weaken (by unfold projectTime;omega),both.trans f₆.loc.keep le_rfl,res⟩

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSGramVerified
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix Projection NormalSolve
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C : Arena} {n a m q B i : ℕ}
def startX (F : Fin m → Fin q → ℝ) (i : ℕ) :=
  flatX (augment (inputZ F i) (inputBits m i))

theorem start_gram (F : Fin m → Fin q → ℝ) (i : ℕ) :
    gramZ (inputBits m i) C.b (startX F i) =
      gramZ (inputBits m i) C.b (augment (inputZ F i) (inputBits m i)) := by
  rw [startX,gramZ,gramZ,flat_gram]

theorem start_eq (F : Fin m → Fin q → ℝ) (bit : C.b=gbits m q (i+6*B+4)) :
    let u := inputBits m i
    let A := startX F i
    flat (initialized B i (inputZ F i)) =
      narrow (u+C.b+u) (entryBits m i) (A*gsolver C u A*Aᵀ) := by
  simp only [initialized,gsolver,start_gram,← bit]
  let u := inputBits m i
  let x := augment (inputZ F i) u
  let v := recurseZ C.b (Schur.depth q) q (gramZ u C.b x)
  change narrow (u+C.b+u) (entryBits m i) (flat (x*v*xᵀ))=_
  rw [flat_project]
  rfl

theorem initial_window (F : Fin m → Fin q → ℝ) (bit : C.b=gbits m q (i+6*B+4))
    (pos : 0<q) (hq : q≤m) (hR : 2≤(2:ℝ)^B) (hn : (m:ℝ)≤2^B)
    (hf : ∀ x y, |F x y|≤(2:ℝ)^B) :
    Window C.b (Schur.depth q) (gramZ (inputBits m i) C.b (startX F i)) := by
  obtain ⟨pd,norm,inv⟩ := initialGram_bounds F i hq hR hn hf
  have size : ((2:ℝ)^B)^6 ≤ (2:ℝ)^(i+6*B+4) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hu := (gram_width m q B i).1
  have eq : decode C.b (gramZ (inputBits m i) C.b (startX F i))=initialGram F i := by
    rw [start_gram,bit,gramZ,promote_eq hu,decode_mul,decode_transpose,augment_eq]
    rfl
  rw [bit] at eq ⊢
  unfold gbits at eq ⊢
  apply window_root _ _ _ pos
  · rw [eq]; exact pd
  · rw [eq]; exact norm.trans size
  · rw [eq]; exact inv.trans (one_le_pow₀ (by norm_num))

theorem verified_initial (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (F : Fin m → Fin q → ℝ) (bit : C.b=gbits m q (i+6*B+4))
    (pos : 0<q) (hq : q≤m) (hR : 2≤(2:ℝ)^B) (hn : (m:ℝ)≤2^B)
    (hf : ∀ x y, |F x y|≤(2:ℝ)^B)
    (bank : Board C (radix P n) n a (m+q) s) (rq : s.reg 135=q) (rl : s.reg 136=m+q)
    (args : Shift C s (inputBits m i+C.b+inputBits m i) (entryBits m i))
    (arr : (C.grid a 0).Holds s C.q (startX F i))
    (scale : Holds C a 1 s (unitZ (Fin q) (C.b-(inputBits m i+inputBits m i)))) :
    let Z := initialized B i (inputZ F i)
    ∃ z, Timed P X Y (project C.S C.K) s z (projectTime C (m+q) q) ∧
      C.Keep s z (a+3) ∧ Holds C a 2 z (flat Z) ∧
      ‖decode (entryBits m i) Z-projection F 1‖≤tol i := by
  have err := first_error F (grams_ok m q) hq hR hn hf i
  rw [← initialize_eq] at err
  have small := projection_small (err.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num))))
  have eq := start_eq F bit
  rw [eq] at small
  have width := gram_width m q B i
  dsimp only at width
  rw [←bit] at width
  have w := initial_window F bit pos hq hR hn hf
  obtain ⟨z,t,k,out⟩ := project_correct P X Y tape s _ bank rq rl (by omega)
    args width.1 width.2.1 arr scale w small
  rw [←eq] at out
  exact ⟨z,t,k,out,err⟩

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSLeafCore
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix Projection NormalSolve TrialParams
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C : Arena} {n a m q u b H : ℕ} {Q : AugZ m q}
def gain (a u : ℕ) (Q : AugZ m q) (i : Fin m) := 2^factorBits m a + residue a u Q i

def repeatCols (d : Fin m → ℤ) : SquareZ m := Matrix.of fun i _ => d i

def constant (m : ℕ) (v : ℤ) := repeatCols (fun _ : Fin m => v)

def upper (Q : AugZ m q) : SquareZ m := Q.submatrix Sum.inl Sum.inl

theorem floor_shift (k : ℕ) (x : ℤ) :
    roundShift k (x-2^k)=x/2^(k+1) := by
  have he : (x-2^k)/2^k = x/2^k-1 := by
    rw [sub_eq_add_neg,show -(2:ℤ)^k=(-1)*2^k by ring,
      Int.add_mul_ediv_right _ _ (by positivity)]
    omega
  rw [roundShift,he,sub_add_cancel,pow_succ,Int.ediv_ediv_of_nonneg (by positivity)]

theorem gain_matrix (h : a<u) (Q : AugZ m q) :
    narrow (factorBits m a+(u-a)) (factorBits m a)
      (constant m (bias m a u) - upper Q * constant m 1) = repeatCols (gain a u Q) := by
  ext i j
  simp only [narrow,Nat.add_sub_cancel_left,map_apply,Matrix.sub_apply,constant,repeatCols,
    of_apply,mul_apply,upper,submatrix_apply,mul_one,bias]
  rw [show ∑ k, Q (.inl i) (.inl k) = rowSum Q (.inl i) by rfl,
    show (2:ℤ)^u+(2^factorBits m a-(m:ℤ))*2^(u-a)-2^(u-a-1)-rowSum Q (.inl i)=
      (2^u-rowSum Q (.inl i)+(2^factorBits m a-(m:ℤ))*2^(u-a))-2^(u-a-1) by ring,
    floor_shift,show u-a-1+1=u-a by omega,Int.add_mul_ediv_right _ _ (by positivity),
    gain,residue]
  ring

theorem test_gain (a u : ℕ) (Q : AugZ m q) (i : Fin m) :
    cutoff m a-gain a u Q i<0 ↔ exceeds a (residue a u Q i) := by
  unfold cutoff gain exceeds
  omega

def GainRange (a u : ℕ) (Q : AugZ m q) : Prop :=
  ∀ i, 0 ≤ gain a u Q i ∧ gain a u Q i ≤ 2*(2:ℤ)^factorBits m a

theorem gain_range (F : Fin m → Fin q → ℝ) (w : Vec m) (hm : 0<m)
    (hu : a≤u) (hH : 1≤(H:ℝ)) (hη : 0<eta m) (hs : 64*eta m^2*m≤1)
    (hbits : (2*(m:ℝ)+1)*(1000*H)≤2^a)
    (close : ‖decode u Q-projection F w‖≤tol a) : GainRange a u Q := by
  intro i
  have h := read_multiplier_range F w hm hH hη hs hbits close i
  rw [residual_eq hu] at h
  have eq : (gain a u Q i:ℝ)/2^factorBits m a =
      1+eta m*((residue a u Q i:ℝ)/2^a) := by
    simp only [gain,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,factorBits,pow_add,eta]
    field_simp
  rw [←eq] at h
  have pos : 0<(2:ℝ)^factorBits m a := by positivity
  have lo := (le_div_iff₀ pos).mp (le_trans (by norm_num : (0:ℝ)≤1/2) h.1)
  rw [zero_mul] at lo
  exact ⟨by exact_mod_cast lo,by exact_mod_cast (div_le_iff₀ pos).mp h.2⟩

theorem gain_fit (h : GainRange a u Q) (i : Fin m) :
    Fits (2*factorBits m a+3) (gain a u Q i) ∧
      Fits (2*factorBits m a+3) (cutoff m a-gain a u Q i) := by
  have ha : a≤factorBits m a := by unfold factorBits;omega
  have h1 := pow_le_pow_right₀ (show (1:ℤ)≤2 by decide) ha
  have h2 := pow_le_pow_right₀ (show (1:ℤ)≤2 by decide)
    (show factorBits m a+2≤2*factorBits m a+3-1 by omega)
  have h3 := h i
  have hp : 0<(2:ℤ)^factorBits m a := by positivity
  have hp₀ : 0<(2:ℤ)^a := by positivity
  rw [pow_add,show (2:ℤ)^2=4 by decide] at h2
  unfold Fits cutoff
  omega

def leafCore (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq ((prodPins 0 1 4 false false).run S K)
    (.seq ((sumPins 3 4 1 false false).run .sub)
      (.seq (shiftPins.run .shift) ((sumPins 5 2 4 false false).run .sub)))

theorem leafCore_clean (S : Fast.Scheme) (K : ℕ) : Clean (leafCore S K) := by
  unfold leafCore MulPins.run
  exact Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K)) ⟨rfl,rfl⟩

structure LeafInput (C : Arena) (b a u : ℕ) (s : Data) (Q : AugZ m q) : Prop where
  projector : Holds C b 0 s (upper Q)
  ones : Holds C b 1 s (constant m 1)
  bias : Holds C b 3 s (constant m (bias m a u))
  test : Holds C b 5 s (constant m (cutoff m a))
  idle : Holds C b 6 s (constant m (2^factorBits m a))

theorem leafCore_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (board : Board C (radix P n) n b m s) (h : LeafInput C b a u s Q)
    (args : Shift C s (factorBits m a+(u-a)) (factorBits m a))
    (hu : a<u) (wide : 2*factorBits m a+3+(u-a)≤C.q) (ok : GainRange a u Q) :
    ∃ z, Timed P X Y (leafCore C.S C.K) s z (leafCoreTime C m) ∧
      Local C s z (b+3) ∧ Board C (radix P n) n b m z ∧
      Holds C b 2 z (repeatCols (gain a u Q)) ∧
      Holds C b 4 z (constant m (cutoff m a) - repeatCols (gain a u Q)) ∧
      Holds C b 6 z (constant m (2^factorBits m a)) := by
  obtain ⟨s₁,e₁,f₁,y⟩ := product P X Y tape s board 0 1 4 false false
    (by decide) (by decide) (by decide) h.projector h.ones
  have bias₁ := f₁.other (by decide : 3≤8) (by decide) h.bias
  obtain ⟨s₂,e₂,f₂,p⟩ := binary P X Y tape s₁ f₁.after 3 4 1 false false true
    (by decide) (by decide) (by decide) (by decide) (by decide) bias₁ y
  have t₂ := f₂.other (by decide : 5≤8) (by decide) (f₁.other (by decide) (by decide) h.test)
  have i₂ := f₂.other (by decide : 6≤8) (by decide) (f₁.other (by decide) (by decide) h.idle)
  have args₂ := (args.keep f₁.loc.keep.1).keep f₂.loc.keep.1
  change Holds C b 1 s₂ (constant m (bias m a u) - upper Q * constant m 1) at p
  have small : Small (factorBits m a) (repeatCols (gain a u Q)) := fun i _ => (gain_fit ok i).1
  rw [←gain_matrix hu] at small
  obtain ⟨s₃,e₃,f₃,g⟩ := final_shift P X Y tape s₂ f₂.after args₂ (by omega) (by omega) p small
  rw [gain_matrix hu] at g
  have t₃ := f₃.other (by decide : 5≤8) (by decide) t₂
  obtain ⟨z,e₄,f₄,out⟩ := binary P X Y tape s₃ f₃.after 5 2 4 false false true
    (by decide) (by decide) (by decide) (by decide) (by decide) t₃ g
  exact ⟨z,(e₁.seq (e₂.seq (e₃.seq e₄))).weaken (by unfold leafCoreTime;omega),
    ((f₁.loc.trans f₂.loc le_rfl).trans f₃.loc le_rfl).trans f₄.loc le_rfl,f₄.after,
    f₄.other (by decide : 2≤8) (by decide) g,out,
    f₄.other (by decide : 6≤8) (by decide) (f₃.other (by decide) (by decide) i₂)⟩

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSLeafCount
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix Finset
noncomputable section
variable {C : Arena} {n a m q u b p r t : ℕ} {Q : AugZ m q}
def scanBody : List Prim :=
  [.bin 5 .sub 2 1,.bin 5 .mul 5 131,.bin 5 .add 114 5,.bin 5 .add 5 124,
   .bin 5 .sub 5 1,.load 5 5,.bin 3 .add 3 5]

def scan := Cmd.seq (straight [.const 2 1,.const 3 0]) (rangeLoop 2 122 1 (straight scanBody))

def indicator (d : Fin m → ℤ) (k : ℕ) :=
  if hk : k<m then if d ⟨k,hk⟩<0 then 1 else 0 else 0

def tally (d : Fin m → ℤ) (k : ℕ) := ∑ j∈range k, indicator d j

theorem tally_step (d : Fin m → ℤ) (k : ℕ) :
    tally d (k+1)=tally d k+indicator d k := sum_range_succ _ _

theorem tally_le (d : Fin m → ℤ) (k : ℕ) : tally d k≤k := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [tally_step]
    exact Nat.add_le_add ih (by unfold indicator;split_ifs <;> decide)

theorem tally_eq (d : Fin m → ℤ) :
    tally d m = (univ.filter fun i => d i<0).card := by
  rw [tally,←Fin.sum_univ_eq_sum_range]
  simp [indicator,sum_boole]

theorem sign_test {s : Data} {x : ℤ} (v : Code s p t x) (f : Fits p x) (hp : 0<p) :
    s.mem (t+p-1) = if x<0 then 1 else 0 := by
  have sign := v.bit (show p-1<p by omega)
  rw [high_bits f le_rfl,show t+(p-1)=t+p-1 by omega] at sign
  split_ifs at * <;> omega

private theorem sub_one {x N : ℕ} (h : 0<x) (f : x<N) : (x+N-1)%N = x-1 := by
  rw [show x+N-1=x-1+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem scan_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (d : Fin m → ℤ)
    (rm : s.reg 122=m) (rt : s.reg 114=t) (rp : s.reg 124=p) (rr : s.reg 131=r)
    (base : Base n s) (hm : 1+m<radix P n) (hp : 0<p)
    (fit : ∀ i : Fin m, t+i.val*r+p<radix P n)
    (arr : ∀ i : Fin m, Code s p (t+i.val*r) (d i))
    (bound : ∀ i, Fits p (d i)) :
    ∃ z, Timed P X Y scan s z (scanTime m) ∧ Stable s z 5 ∧ z.mem=s.mem ∧
      z.reg 3=(univ.filter fun i => d i<0).card := by
  let v := calculate P X Y tape s [.const 2 1,.const 3 0]
  have ev : Exec P X Y tape (straight [.const 2 1,.const 3 0]) s 2 v := straight_exec _ _ _ _ _ _
  let I (i : ℕ) (y : Data) := Stable s y 5 ∧ y.mem=s.mem ∧ y.reg 3=tally d i
  have init : I 0 v := by
    refine ⟨fun j hj => ?_,rfl,?_⟩
    · simp only [v,calculate,Prim.eval,Data.write,if_neg (show j≠2 by omega),
        if_neg (show j≠3 by omega)]
    · simp [v,calculate,Prim.eval,Data.write,tally]
  have cur : v.reg 2=1 := by
    simp [v,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt (show 1<radix P n by omega)]
  have stop : v.reg 122=1+m-1 := (init.1 _ (by decide)).trans (by omega)
  have body (i : ℕ) (hi : i<m) (y : Data) (τ : ℕ → Fin (radix P n))
      (cur : y.reg 2=1+i) (stop : y.reg 122=1+m-1) (one : y.reg 1=1) (inv : I i y) :
      ∃ z, Exec P X Y τ (straight scanBody) y 7 z ∧
        z.reg 2=1+i ∧ z.reg 122=1+m-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix P n) 2 (1+i+1)) := by
    let z := calculate P X Y τ y scanBody
    have ez : Exec P X Y τ (straight scanBody) y 7 z := straight_exec _ _ _ _ _ _
    have keep (j : ℕ) (hj : j≠3) (hj' : j≠5) : z.reg j=y.reg j := by
      simp only [z,scanBody,calculate,Prim.eval,Data.write,if_neg hj,if_neg hj']
    refine ⟨z,ez,(keep 2 (by decide) (by decide)).trans cur,
      (keep 122 (by decide) (by decide)).trans stop,(keep 1 (by decide) (by decide)).trans one,
      fun j hj => ?_,inv.2.1,?_⟩
    · exact (if_neg (show j≠2 by omega)).trans
        ((keep j (by omega) (by omega)).trans (inv.1 _ hj))
    have b₁ : y.reg 114=t := (inv.1 _ (by decide)).trans rt
    have b₂ : y.reg 124=p := (inv.1 _ (by decide)).trans rp
    have b₃ : y.reg 131=r := (inv.1 _ (by decide)).trans rr
    have lim := fit ⟨i,hi⟩
    change t+i*r+p<radix P n at lim
    have bit : s.mem (t+i*r+p-1)=indicator d i := by
      rw [indicator,dif_pos hi]
      exact sign_test (arr ⟨i,hi⟩) (bound _) hp
    have small : indicator d i<radix P n := by unfold indicator;split_ifs <;>omega
    have sum : tally d i + indicator d i<radix P n := by
      rw [←tally_step]
      exact (tally_le _ _).trans_lt (by omega)
    simp (config := {decide := true}) only [Data.write,z,scanBody,calculate,Prim.eval,Op.eval,
      if_true,if_false,b₁,b₂,b₃,cur,one,inv.2.1,inv.2.2,sub_one (by omega)
        (show 1+i<radix P n by omega),show 1+i-1=i by omega,
      Nat.mod_eq_of_lt (show i*r<radix P n by omega),
      Nat.mod_eq_of_lt (show t+i*r<radix P n by omega),Nat.mod_eq_of_lt lim,
      sub_one (by omega) lim,bit,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt sum,tally_step]
  obtain ⟨z,ez,_,_,_,st,mem,out⟩ := exec_range (cur:=2) (last:=122) (one:=1) (base:=1)
    P X Y (dropTape tape 2) v (straight scanBody) I 7 (by decide) (by decide) (by omega) hm
    cur stop base.2.1 init body
  have run : Exec P X Y tape scan s (scanTime m) z := .seq ev ez
  exact ⟨z,timed_of rfl run le_rfl,st,mem,out.trans (tally_eq _)⟩

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSLeaf
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix Finset
noncomputable section
variable {C : Arena} {n a m q u b H : ℕ} {Q : AugZ m q} {flag : Bool}
def selected (flag : Bool) :=
  straight [.const 2 flag.toNat,.bin 3 .add (if flag then 116 else 112) 9]

def choose :=
  Cmd.seq (.bin 4 .mul 3 137)
    (.ifLE 1 138 (selected true) (.ifLE 4 122 (selected true) (selected false)))

theorem choose_correct (P : Program) (X Y : Fin n → ℝ) (s : Data)
    (base : Base n s) (rq : s.reg 122=m) (rh : s.reg 137=2*H)
    (rf : s.reg 138=flag.toNat) (rc : s.reg 3=count a u Q)
    (fit : m*(2*H)<radix P n) (hr : 1<radix P n)
    (rg : s.reg 112<radix P n) (ri : s.reg 116<radix P n) :
    let stop := (stepZ a u H flag Q).1
    ∃ z, Timed P X Y choose s z 7 ∧ Stable s z 4 ∧ z.mem=s.mem ∧
      z.reg 2=stop.toNat ∧ z.reg 3=s.reg (if stop then 116 else 112) := by
  let stop := (stepZ a u H flag Q).1
  let v := s.write (radix P n) 4 (s.reg 3*s.reg 137)
  let z := v.write (radix P n) 2 stop.toNat |>.write (radix P n) 3
    (v.reg (if stop then 116 else 112)+v.reg 9)
  have ev : Timed P X Y (.bin 4 .mul 3 137) s v 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have ez : Timed P X Y (selected stop) v z 2 :=
    ⟨2,le_rfl,fun τ => by
      cases hs : stop <;> simp only [z,selected,hs,Bool.false_eq_true,if_false,if_true] <;>
        exact straight_exec _ _ _ _ _ _⟩
  have le : count a u Q≤m := (card_filter_le _ _).trans (by simp)
  have lim := (Nat.mul_le_mul_right (2*H) le).trans_lt fit
  have val : v.reg 4=count a u Q*(2*H) := by simp [v,Data.write,rc,rh,Nat.mod_eq_of_lt lim]
  have r₁ : v.reg 1=1 := base.2.1
  have yes : flag=true ↔ v.reg 1≤v.reg 138 := by
    change flag=true ↔ v.reg 1≤s.reg 138
    rw [rf,r₁];cases flag <;> decide
  have ok : good a u H Q ↔ v.reg 4≤v.reg 122 := by
    change good a u H Q ↔ v.reg 4≤s.reg 122
    rw [val,rq];rfl
  refine ⟨z,?_,?_,rfl,?_,?_⟩
  · by_cases h : flag=true
    · rw [show stop=true by simp [stop,stepZ,h]] at ez
      exact (ev.seq (ez.yes (yes.mp h))).weaken (by decide)
    · by_cases g : good a u H Q
      · rw [show stop=true by simp [stop,stepZ,g]] at ez
        exact (ev.seq ((ez.yes (ok.mp g)).no (mt yes.mpr h))).weaken (by decide)
      · rw [show stop=false by simp [stop,stepZ,h,g]] at ez
        exact (ev.seq ((ez.no (mt ok.mpr g)).no (mt yes.mpr h))).weaken (by decide)
  · intro j hj
    simp only [z,v,Data.write,if_neg (show j≠2 by omega),if_neg (show j≠3 by omega),
      if_neg (show j≠4 by omega)]
  · change z.reg 2=stop.toNat
    have lt : stop.toNat<radix P n := by cases stop <;> simp <;> omega
    simp [z,Data.write,Nat.mod_eq_of_lt lt]
  · change z.reg 3=s.reg (if stop then 116 else 112)
    cases hs : stop <;> simp [z,v,Data.write,hs,base.2.2,Nat.mod_eq_of_lt rg,Nat.mod_eq_of_lt ri]

def leaf (S : Fast.Scheme) (K : ℕ) := Cmd.seq (leafCore S K) (.seq scan choose)

theorem leaf_clean (S : Fast.Scheme) (K : ℕ) : Clean (leaf S K) :=
  (leafCore_clean _ _).seq ⟨rfl,rfl⟩

def Column (s : Data) (p t r : ℕ) (d : Fin m → ℤ) :=
  ∀ i : Fin m, Code s p (t+i.val*r) (d i)

theorem column_of_repeat {s : Data} {k : ℕ} {d : Fin m → ℤ} (hm : 0<m)
    (arr : Holds C b k s (repeatCols d)) :
    Column s C.q (C.slot b k+3) C.width d := by
  intro i
  simpa [Arena.grid,Grid.row,Arena.width,repeatCols] using arr i ⟨0,hm⟩

theorem leaf_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (board : Board C (radix P n) n b m s) (h : LeafInput C b a u s Q)
    (args : Shift C s (factorBits m a+(u-a)) (factorBits m a))
    (hu : a<u) (wide : 2*factorBits m a+3+(u-a)≤C.q) (ok : GainRange a u Q)
    (rh : s.reg 137=2*H) (rf : s.reg 138=flag.toNat) (hh : 0<H) (fit : m*(2*H)<radix P n) :
    let result := stepZ a u H flag Q
    ∃ z, Timed P X Y (leaf C.S C.K) s z (leafTime C m) ∧
      C.Keep s z (b+3) ∧ Board C (radix P n) n b m z ∧ z.reg 2=result.1.toNat ∧
      z.reg 3=C.slot b (if result.1 then 6 else 2)+3 ∧
      Column z C.q (z.reg 3) C.width result.2 := by
  obtain ⟨v,ev,fv,bv,g,t,d⟩ := leafCore_correct P X Y tape s board h args hu wide ok
  let diff := fun i => cutoff m a-gain a u Q i
  have hm := bv.room.pos
  have size : 1+m<radix P n := by
    have := Nat.mul_le_mul_left m (by omega : 2≤2*H)
    omega
  have bound (i) : Fits C.q (diff i) := (gain_fit ok i).2.widen (by omega)
  have space (i : Fin m) : C.slot b 4+3+i.val*C.width+C.q<radix P n := by
    simpa [Arena.grid,Grid.row,Arena.width] using (bv.cell 4 (by decide)).fits bv.room i ⟨0,hm⟩
  have test : Holds C b 4 v (repeatCols diff) := t
  obtain ⟨w,ew,sw,mw,rw⟩ := scan_correct P X Y tape v diff bv.read.2.1
    (bv.bank.ptr 4 (by decide)).2.1 bv.bank.total.2.1 bv.bank.col.2.1 bv.bank.base size
    bv.room.fixed.qpos space (column_of_repeat hm test) bound
  have cnt : w.reg 3=count a u Q := by simpa only [diff,count,test_gain] using rw
  have st : Stable s w 131 := fun j hj => (sw j (by omega)).trans (fv.keep.1 _ hj)
  have rg : w.reg 112=C.slot b 2+3 := (sw _ (by decide)).trans (bv.bank.ptr 2 (by decide)).2.1
  have ri : w.reg 116=C.slot b 6+3 := (sw _ (by decide)).trans (bv.bank.ptr 6 (by decide)).2.1
  obtain ⟨z,ez,sz,mz,flag',ptr⟩ := choose_correct P X Y w (FM.base_keep bv.bank.base sw)
    ((sw _ (by decide)).trans bv.read.2.1) ((st _ (by decide)).trans rh)
    ((st _ (by decide)).trans rf) cnt fit (by omega)
    (rg.trans_lt (bv.room.gridPtr 2 (by decide))) (ri.trans_lt (bv.room.gridPtr 6 (by decide)))
  have mem := mz.trans mw
  have stable : Stable v z 96 := fun _ hi => (sz _ (by omega)).trans (sw _ (by omega))
  have bz : Board C (radix P n) n b m z := ⟨bv.room,bv.entry.regs (fun _ hi => stable _ (by omega)) mem,
    bv.bank.move stable (by intro j hj;rw [mem];exact bv.bank.empty j hj),
    (stable _ (by decide)).trans bv.pos⟩
  refine ⟨z,ev.seq (ew.seq ez),⟨fun _ hj => (sz _ (by omega)).trans (st _ hj),
    fun j hj => (congrFun mem _).trans (fv.keep.2 j hj)⟩,bz,flag',?_⟩
  by_cases stop : flag=true ∨ good a u H Q
  · simp only [stepZ,if_pos stop,if_true] at ptr ⊢
    rw [ptr,ri]
    exact ⟨rfl,column_of_repeat hm (Stack.carry v mem d)⟩
  · simp only [stepZ,if_neg stop,Bool.false_eq_true,if_false] at ptr ⊢
    rw [ptr,rg]
    exact ⟨rfl,column_of_repeat hm (Stack.carry v mem g)⟩

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSEmit
section
namespace XYSort.RAM.FP.WLS.Emit
open Stack MS
noncomputable section
variable {n x y p : ℕ} {s z : Data} {g : Grid} {c : Cmd} {M : Matrix (Fin x) (Fin y) ℤ}
  {P : Program} {X Y : Fin n → ℝ}
def Bit (P : Program) (X Y : Fin n → ℝ) (c : Cmd) (s : Data) (v : ℤ) :=
  ∃ z, Timed P X Y c s z 32 ∧ Stable s z 19 ∧ z.mem=s.mem ∧ (z.reg 2:ℤ)=v

def Place (s : Data) (i j k : ℕ) := s.reg 20=i ∧ s.reg 21=j ∧ s.reg 22=k

def Specs (P : Program) (X Y : Fin n → ℝ) (c : Cmd) (s : Data) (g : Grid) (p : ℕ)
    (M : Matrix (Fin x) (Fin y) ℤ) :=
  ∀ (v : Data), Stable s v 96 → g.Frame s v x y p → ∀ (i : Fin x) (j : Fin y) (k : Fin p),
    Place v i.val j.val k.val → Bit P X Y c v (M i j/2^k.val%2)

structure Pins where
  x : ℕ
  y : ℕ
  dest : Stack.Pins
  p : ℕ

def Pins.read (u : Pins) (s : Data) (R x y p : ℕ) (g : Grid) :=
  Reads s R u.x x ∧ Reads s R u.y y ∧ u.dest.read s R g ∧ Reads s R u.p p

def Pins.setup (u : Pins) := feed 54 [u.x,u.y,u.dest.a,u.dest.r,u.dest.c,u.p]

def init : List Prim :=
  [.const 43 0,.bin 44 .mul 54 55,.bin 44 .mul 44 59,.bin 44 .sub 44 1]

def pos : List Prim :=
  [.bin 20 .div 43 59,.bin 21 .rem 20 55,.bin 20 .div 20 55,.bin 22 .rem 43 59,
    .bin 23 .mul 20 57,.bin 23 .add 56 23,.bin 24 .mul 21 58,.bin 23 .add 23 24,
    .bin 23 .add 23 22]

def store (c : Cmd) := Cmd.seq (straight pos) (.seq c (.store 23 2))

def run (u : Pins) (c : Cmd) :=
  Cmd.seq u.setup (.seq (straight init) (rangeLoop 43 44 1 (store c)))

theorem clean {u : Pins} (hu : Clean u.setup) (h : Clean c) : Clean (run u c) := by
  have b : Clean (store c) := Clean.seq ⟨rfl,rfl⟩ (h.seq ⟨rfl,rfl⟩)
  refine Clean.seq hu ?_
  refine Clean.seq ⟨rfl,rfl⟩ ?_
  simp only [Clean,ClockSafe,ClockDeterministic,rangeLoop,Cmd.clockSafe,Cmd.clockDeterministic,
    Bool.and_eq_true] at b ⊢
  exact ⟨⟨b.1,rfl⟩,⟨rfl,rfl⟩,b.2,rfl⟩

structure Args (s : Data) (g : Grid) (x y p : ℕ) : Prop where
  rx : s.reg 54=x
  ry : s.reg 55=y
  ra : s.reg 56=g.a
  rr : s.reg 57=g.r
  rc : s.reg 58=g.c
  rp : s.reg 59=p

structure Room (g : Grid) (x y p R : ℕ) : Prop where
  pos : 0<x*y*p
  cap : x*y*p<R
  fits : g.Room x y p R
  free : g.Free x y p

theorem Args.keep (h : Args s g x y p) (st : Stable s z 49) : Args z g x y p := by
  cases h
  constructor <;> rw [st _ (by decide)] <;> assumption

def addr (g : Grid) (t : Loc x y p) := rectAddr g.a g.r g.c t

theorem locate (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (t : Loc x y p) (args : Args s g x y p) (room : Room g x y p (radix P n))
    (cur : s.reg 43=(FP.flat x y p t).val) :
    ∃ z, Exec P X Y tape (straight pos) s 9 z ∧ Stable s z 39 ∧ z.mem=s.mem ∧
      Place z t.1.1.val t.1.2.val t.2.val ∧ z.reg 23=addr g t := by
  let k := (FP.flat x y p t).val
  have big : k<radix P n := (FP.flat x y p t).isLt.trans room.cap
  have div := (Nat.div_le_self k p).trans_lt big
  have rem := (Nat.mod_le k p).trans_lt big
  have row := (Nat.div_le_self (k/p) y).trans_lt div
  have col := (Nat.mod_le (k/p) y).trans_lt div
  have i : k/p/y=t.1.1.val :=
    congrArg (fun u : Loc x y p => u.1.1.val) ((FP.flat x y p).symm_apply_apply t)
  have j : k/p%y=t.1.2.val :=
    congrArg (fun u : Loc x y p => u.1.2.val) ((FP.flat x y p).symm_apply_apply t)
  have l : k%p=t.2.val :=
    congrArg (fun u : Loc x y p => u.2.val) ((FP.flat x y p).symm_apply_apply t)
  change s.reg 43=k at cur
  have lim := room.fits t.1.1 t.1.2
  refine ⟨_,straight_exec P X Y pos tape s,?_,rfl,?_⟩
  · intro u hu
    simp only [pos,calculate,Prim.eval,Data.write,if_false,show u≠20 by omega,
      show u≠21 by omega,show u≠22 by omega,show u≠23 by omega,show u≠24 by omega]
  · simp (config := {decide := true}) only [pos,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,cur,args.ry,args.rp,args.ra,args.rr,args.rc,Nat.mod_eq_of_lt div,
      Nat.mod_eq_of_lt rem,Nat.mod_eq_of_lt row,Nat.mod_eq_of_lt col,Place,addr,rectAddr]
    rw [i,j,l]
    simp only [Nat.mod_eq_of_lt (show t.1.1.val*g.r<radix P n by omega),
      Nat.mod_eq_of_lt (show g.a+t.1.1.val*g.r<radix P n by omega),
      Nat.mod_eq_of_lt (show t.1.2.val*g.c<radix P n by omega),
      Nat.mod_eq_of_lt (show g.a+t.1.1.val*g.r+t.1.2.val*g.c<radix P n by omega),
      Nat.mod_eq_of_lt (show g.a+t.1.1.val*g.r+t.1.2.val*g.c+t.2.val<radix P n by omega),and_self]

theorem code_of (x : ℤ) {a : ℕ} (bits : ∀ i : Fin p, (s.mem (a+i.val):ℤ)=x/2^i.val%2) :
    Code s p a x := by
  let v : Data := ⟨fun _ => 0, fun j => res p x/2^j%2⟩
  have cv : Code v p 0 x := fun _ _ => by rw [zero_add]
  intro j hj
  have dig := cv.bit hj
  rw [zero_add] at dig
  exact Int.ofNat_inj.mp ((bits ⟨j,hj⟩).trans dig.symm)

end
end XYSort.RAM.FP.WLS.Emit
end

-- Solutions.WLSEmitRun
section
namespace XYSort.RAM.FP.WLS.Emit
open Stack MS
noncomputable section
variable {n x y p : ℕ} {s z : Data} {g : Grid} {c : Cmd} {M : Matrix (Fin x) (Fin y) ℤ}
  {P : Program} {X Y : Fin n → ℝ}
def digit (M : Matrix (Fin x) (Fin y) ℤ) (t : Loc x y p) :=
  M t.1.1 t.1.2 / 2^t.2.val % 2

structure Loop (s z : Data) (g : Grid) (p : ℕ) (M : Matrix (Fin x) (Fin y) ℤ) (j : ℕ) : Prop where
  stable : Stable s z 96
  frame : g.Frame s z x y p
  code : ∀ t : Loc x y p, (FP.flat x y p t).val < j → (z.mem (addr g t):ℤ)=digit M t

theorem frame_step {v : Data} {t : Loc x y p} {d : ℕ}
    (a : g.Frame s z x y p) (b : ∀ k, v.mem k=if k=addr g t then d else z.mem k) :
    g.Frame s v x y p := by
  intro j hj
  have ne : j≠addr g t := by
    have := hj t.1.1 t.1.2
    unfold addr rectAddr
    omega
  rw [b,if_neg ne,a j hj]

theorem step {l R d : ℕ} {v : Data}
    (h : Loop s z g p M l) (t : Loc x y p) (idx : (FP.flat x y p t).val=l)
    (free : g.Free x y p) (st : Stable z v 39)
    (b : ∀ k, v.mem k=if k=addr g t then d else z.mem k) (val : (d:ℤ)=digit M t) :
    Loop s (v.write R 43 (0+l+1)) g p M (l+1) := by
  constructor
  · intro i hi
    exact (show (v.write R 43 (0+l+1)).reg i=v.reg i from if_neg (by omega)).trans
      ((st _ (by omega)).trans (h.stable _ hi))
  · exact frame_step h.frame b
  · intro u hu
    change (v.mem (addr g u):ℤ)=_
    rw [b]
    split
    next he =>
      have eq : u=t := RectFree.inj free he
      rw [eq]
      exact val
    next ne =>
      have neq : (FP.flat x y p u).val ≠ l :=
        fun e => ne (congrArg (addr g) ((FP.flat x y p).injective (Fin.ext (e.trans idx.symm))))
      exact h.code _ (by omega)

theorem body (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (v : Data)
    {l : ℕ} (h : Loop s v g p M l) (args : Args v g x y p) (room : Room g x y p (radix P n))
    (spec : Specs P X Y c s g p M) (hl : l<x*y*p) (cur : v.reg 43=0+l)
    (stop : v.reg 44=0+x*y*p-1) (one : v.reg 1=1) :
    ∃ t z, Exec P X Y tape (store c) v t z ∧ 0≤t ∧ t ≤ 9+(32+1) ∧
      z.reg 43=0+l ∧ z.reg 44=0+x*y*p-1 ∧ z.reg 1=1 ∧
      Loop s (z.write (radix P n) 43 (0+l+1)) g p M (l+1) ∧ Stable v (z.write (radix P n) 43 (0+l+1)) 49 := by
  let f := FP.flat x y p
  let t := f.symm ⟨l,hl⟩
  have ft : (f t).val=l := by unfold t; rw [Equiv.apply_symm_apply]
  obtain ⟨w,ew,sw,mw,place,ptr⟩ := locate P X Y tape v t args room (cur.trans (by rw [zero_add];exact ft.symm))
  have st : Stable s w 96 := fun _ hi => (sw _ (by omega)).trans (h.stable _ hi)
  have fr : g.Frame s w x y p := by intro j hj; rw [mw,h.frame _ hj]
  obtain ⟨z,⟨k,hk,ez⟩,sz,mz,d⟩ := spec w st fr t.1.1 t.1.2 t.2 place
  have keep : Stable v z 39 := fun _ hi => (sz _ (by omega)).trans (sw _ hi)
  have mem : ∀ j, (z.store 23 2).mem j =
      if j=addr g t then z.reg 2 else v.mem j := by
    intro j
    simp only [Data.store,mz,mw,sz 23 (by decide),ptr]
  exact ⟨_,_,.seq ew (.seq (ez _) (.prim _)),Nat.zero_le _,by omega,
    (keep _ (by decide)).trans cur,(keep _ (by decide)).trans stop,(keep _ (by decide)).trans one,
    step h t ft room.free keep mem d,fun j hj => (if_neg (show j≠43 by omega)).trans (keep j (by omega))⟩

theorem run_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (u : Pins) (base : Base n s) (args : u.read s (radix P n) x y p g)
    (room : Room g x y p (radix P n)) (hc : Clean c) (spec : Specs P X Y c s g p M) :
    ∃ z, Timed P X Y (run u c) s z (time x y p) ∧ Stable s z 96 ∧ g.Frame s z x y p ∧
      g.Holds z p M := by
  have feeds : Inputs s (radix P n) [u.x,u.y,u.dest.a,u.dest.r,u.dest.c,u.p]
      [x,y,g.a,g.r,g.c,p] :=
    ⟨args.1,args.2.1,args.2.2.1.1,args.2.2.1.2.1,args.2.2.1.2.2,args.2.2.2,trivial⟩
  obtain ⟨w,ew,mw,sw,h⟩ := feed_correct (d:=54) P X Y (by decide) (by simp) base feeds
  have st : Stable s w 96 := fun _ hi => sw _ (by omega)
  have hw : Args w g x y p := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  let v := calculate P X Y tape w init
  have ev : Timed P X Y (straight init) w v 4 :=
    timed_of rfl (straight_exec P X Y init tape w) le_rfl
  have sv : Stable w v 49 := by
    intro j hj
    simp only [v,init,calculate,Prim.eval,Data.write,if_false,show j≠43 by omega,show j≠44 by omega]
  have hxy := room.pos
  have big := room.cap
  have hp : 0<p := Nat.pos_of_mul_pos_left hxy
  have fit := (Nat.le_mul_of_pos_right (x*y) hp).trans_lt big
  have one := (st _ (by decide)).trans base.2.1
  have cur : v.reg 43=0 := by simp [v,init,calculate,Prim.eval,Data.write]
  have stop : v.reg 44=0+x*y*p-1 := by
    simp (config := {decide := true}) only [v,init,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,hw.rx,hw.ry,hw.rp,one,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt big,
      show x*y*p+radix P n-1=x*y*p-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show x*y*p-1<radix P n by omega),zero_add]
  let I (l : ℕ) (z : Data) := Loop s z g p M l ∧ Args z g x y p
  have iv : I 0 v :=
    ⟨⟨fun _ hi => (sv _ (by omega)).trans (st _ hi),fun j _ => congrFun mw _,
      fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,hw.keep sv⟩
  have advance (l : ℕ) (hl : l<x*y*p) (z : Data) (τ : ℕ → Fin (radix P n))
      (cur : z.reg 43=0+l) (stop : z.reg 44=0+x*y*p-1) (one : z.reg 1=1) (inv : I l z) :
      ∃ t d, Exec P X Y τ (store c) z t d ∧ 0≤t ∧ t ≤ 9+(32+1) ∧
        d.reg 43=0+l ∧ d.reg 44=0+x*y*p-1 ∧ d.reg 1=1 ∧
        I (l+1) (d.write (radix P n) 43 (0+l+1)) := by
    obtain ⟨t,d,ed,lo,hi,cur',stop',one',out,keep⟩ := body P X Y τ z inv.1 inv.2 room spec hl cur stop one
    refine ⟨_,_,ed,lo,hi,cur',stop',one',out,?_⟩
    exact inv.2.keep (by assumption)
  obtain ⟨t,z,ez,_,ht,_,_,_,final,_⟩ := exec_range_bounds (base:=0) (m:=x*y*p) (cur:=43)
    (last:=44) (one:=1) P X Y tape v (store c) I (fun _ => 0) (fun _ => 9+(32+1))
    (by decide) (by decide) (by omega) (by omega) cur stop one iv advance
  rw [rangeCost_const] at ht
  have det : ClockDeterministic (rangeLoop 43 44 1 (store c)) := by
    have h : Clean (store c) := Clean.seq ⟨rfl,rfl⟩ (hc.seq ⟨rfl,rfl⟩)
    exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨h.2,rfl⟩⟩
  refine ⟨z,ew.seq (ev.seq (timed_of det ez ht)),final.stable,final.frame,?_⟩
  exact fun i j => code_of _ (fun k => final.code ((i,j),k) (FP.flat _ _ _ _).isLt)

end
end XYSort.RAM.FP.WLS.Emit
end

-- Solutions.WLSEmitValues
section
namespace XYSort.RAM.FP.WLS.Emit
open Stack MS Matrix
noncomputable section
variable {n x y p b j k i e r u v : ℕ} {s z : Data} {g : Grid} {c d : Cmd}
  {P : Program} {X Y : Fin n → ℝ} {l h : ℕ} {a : ℤ}
def Does (P : Program) (X Y : Fin n → ℝ) (s : Data) (c : Cmd) (l : ℕ) (a : ℤ) :=
  ∃ z, Timed P X Y c s z l ∧ Stable s z 19 ∧ z.mem=s.mem ∧ (z.reg 2:ℤ)=a

theorem Does.up (w : Does P X Y s c l a) (bound : l≤h) : Does P X Y s c h a := by
  obtain ⟨z,t,st,m,b⟩ := w
  exact ⟨z,t.weaken bound,st,m,b⟩

theorem yes (he : s.reg i≤s.reg j) (w : Does P X Y s c l a) :
    Does P X Y s (.ifLE i j c d) (1+l) a := by
  obtain ⟨z,t,st,m,b⟩ := w
  exact ⟨z,t.yes he,st,m,b⟩

theorem no (he : ¬s.reg i≤s.reg j) (w : Does P X Y s d l a) :
    Does P X Y s (.ifLE i j c d) (1+l+1) a := by
  obtain ⟨z,t,st,m,b⟩ := w
  exact ⟨z,t.no he,st,m,b⟩

def equal (i j : ℕ) (c d : Cmd) := Cmd.ifLE i j (.ifLE j i c d) d

theorem eq_yes (he : s.reg i=s.reg j) (w : Does P X Y s c l a) :
    Does P X Y s (equal i j c d) (1+(1+l)) a :=
  yes he.le (yes he.ge w)

theorem eq_no (he : s.reg i≠s.reg j) (w : Does P X Y s d l a) :
    Does P X Y s (equal i j c d) (1+(1+l+1)) a := by
  rcases lt_or_gt_of_ne he with lt|gt
  · exact yes lt.le (no (not_le_of_gt lt) w)
  · exact (no (c:=.ifLE j i _ _) (not_le_of_gt gt) w).up (by omega)

def val (x : ℕ) := Cmd.const 2 x

theorem val_ok (hr : x<radix P n) : Does P X Y s (val x) 1 (x:ℤ) := by
  refine ⟨s.write (radix P n) 2 x,⟨1,le_rfl,fun _ => .prim _⟩,fun _ _ => if_neg (by omega),rfl,?_⟩
  simp [Data.write,Nat.mod_eq_of_lt hr]

theorem zero_ok (P : Program) (X Y : Fin n → ℝ) (s : Data) :
    Does P X Y s (val 0) 1 0 := val_ok (by unfold radix;positivity)

def pow (u : ℕ) := equal u 22 (val 1) (val 0)

theorem pow_ok (hr : 1<radix P n) (ru : s.reg u=e) (rk : s.reg 22=k) :
    Does P X Y s (pow u) 4 ((2:ℤ)^e/2^k%2) := by
  by_cases h : e=k
  · rw [h] at ru ⊢
    rw [Int.ediv_self (by positivity),show (1:ℤ)%2=1 by decide]
    exact (eq_yes (ru.trans rk.symm) (val_ok hr)).up (by decide)
  · have bit : (2:ℤ)^e/2^k%2=0 := by
      rcases lt_or_gt_of_ne h with lt|gt
      · rw [Int.ediv_eq_zero_of_lt (by positivity)
          (pow_lt_pow_right₀ (by norm_num) lt),Int.zero_emod]
      · have eq : (2:ℤ)^e=2^k*(2*2^(e-k-1)) := by
          rw [←pow_succ',←pow_add,show k+(e-k-1+1)=e by omega]
        rw [eq,Int.mul_ediv_cancel_left _ (by positivity),Int.mul_emod_right]
    rw [bit]
    exact eq_no (by omega) (zero_ok P X Y s)

def diag (c : Cmd) := equal 20 21 c (val 0)

theorem diag_ok {i j : Fin x} {d : Fin x → ℤ}
    (pos : Place s i.val j.val k)
    (h : i=j → Does P X Y s c l (d i/2^k%2)) :
    Does P X Y s (diag c) (l+4) ((diagonal d) i j/2^k%2) := by
  by_cases he : i=j
  · subst j
    rw [diagonal_apply_eq]
    exact (eq_yes (pos.1.trans pos.2.1.symm) (h rfl)).up (by omega)
  · rw [diagonal_apply_ne _ he,Int.zero_ediv,Int.zero_emod]
    have ne : s.reg 20≠s.reg 21 := by rw [pos.1,pos.2.1];exact fun h => he (Fin.ext h)
    exact (eq_no (c:=c) ne (zero_ok P X Y s)).up (by omega)

theorem unit_spec (hr : 1<radix P n) (ru : Reads s (radix P n) u e) :
    Specs P X Y (diag (pow u)) s g p (unitZ (Fin x) e) := by
  rw [unit_diag]
  intro z st _ i j k pos
  exact (diag_ok pos (fun _ => pow_ok hr (ru.move st).2.1 pos.2.2)).up (by decide)

def word (u : ℕ) := Cmd.seq (.bin 2 .shr u 22) (.bin 2 .rem 2 123)

theorem word_ok (_hr : 1<radix P n) (ru : s.reg u=e) (rk : s.reg 22=k)
    (rt : s.reg 123=2) (he : e<radix P n) :
    Does P X Y s (word u) 2 ((e:ℤ)/2^k%2) := by
  let w := s.write (radix P n) 2 (s.reg u >>> s.reg 22)
  let z := w.write (radix P n) 2 (w.reg 2 % w.reg 123)
  have t₁ : Timed P X Y (.bin 2 .shr u 22) s w 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have t₂ : Timed P X Y (.bin 2 .rem 2 123) w z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  refine ⟨z,t₁.seq t₂,?_,rfl,?_⟩
  · intro j hj
    simp only [z,w,Data.write,if_neg (show j≠2 by omega)]
  · have small := (Nat.div_le_self e (2^k)).trans_lt he
    have tiny := (Nat.mod_le (e/2^k) 2).trans_lt small
    simp [z,w,Data.write,ru,rk,rt,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt tiny]

theorem word_spec (hr : 1<radix P n) (ru : Reads s (radix P n) u e) (rt : s.reg 123=2) :
    Specs P X Y (word u) s g p (constant x (e:ℤ)) := by
  intro z st _ i j k pos
  exact (word_ok hr (ru.move st).2.1 pos.2.2 ((st _ (by decide)).trans rt) ru.2.2).up (by decide)

theorem power_spec (hr : 1<radix P n) (ru : Reads s (radix P n) u e) :
    Specs P X Y (pow u) s g p (constant x ((2:ℤ)^e)) := by
  intro z st _ i j k pos
  exact (pow_ok hr (ru.move st).2.1 pos.2.2).up (by decide)

end
end XYSort.RAM.FP.WLS.Emit
end

-- Solutions.WLSEmitCopy
section
namespace XYSort.RAM.FP.WLS.Emit
open Stack MS Matrix
noncomputable section
variable {n x y p t k i j u : ℕ} {s z : Data} {g h : Grid} {src : Stack.Pins}
  {P : Program} {X Y : Fin n → ℝ} {w : ℤ} {M : Matrix (Fin x) (Fin y) ℤ}
def clip (u : ℕ) := Cmd.seq (.bin 4 .sub u 1)
  (.ifLE 22 4 (.bin 4 .add 22 9) .skip)

theorem clip_ok (P : Program) (X Y : Fin n → ℝ) (s : Data) (base : Base n s)
    (hp : 0<t) (rt : Reads s (radix P n) u t) (rk : s.reg 22=k) :
    ∃ z, Timed P X Y (clip u) s z 3 ∧ Stable s z 4 ∧ z.mem=s.mem ∧ z.reg 4=min k (t-1) := by
  let v := s.write (radix P n) 4 (s.reg u+radix P n-s.reg 1)
  have ev : Timed P X Y (.bin 4 .sub u 1) s v 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have sv : Stable s v 4 := fun _ _ => if_neg (by omega)
  have hv : v.reg 4=t-1 := by
    simp [v,Data.write,rt.2.1,base.2.1,show t+radix P n-1=t-1+radix P n by omega,
      Nat.mod_eq_of_lt (show t-1<radix P n by have := rt.2.2;omega)]
  have kr : v.reg 22=k := rk
  by_cases he : k≤t-1
  · let z := v.write (radix P n) 4 (v.reg 22+v.reg 9)
    have ez : Timed P X Y (.bin 4 .add 22 9) v z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
    refine ⟨z,ev.seq (ez.yes (by omega)),?_,rfl,?_⟩
    · intro j hj;exact (if_neg (show j≠4 by omega)).trans (sv j hj)
    · simp [z,Data.write,kr,show v.reg 9=0 from base.2.2,min_eq_left he,
        Nat.mod_eq_of_lt (show k<radix P n by have := rt.2.2;omega)]
  · have ez : Timed P X Y .skip v v 0 := ⟨0,le_rfl,fun _ => .skip⟩
    exact ⟨v,ev.seq (ez.no (by omega)),sv,rfl,hv.trans (min_eq_right (by omega)).symm⟩

def readOps (src : Stack.Pins) : List Prim :=
  [.bin 2 .mul 20 src.r,.bin 3 .mul 21 src.c,.bin 2 .add src.a 2,
    .bin 2 .add 2 3,.bin 2 .add 2 4,.load 2 2]

def copy (src : Stack.Pins) (u : ℕ) := Cmd.seq (clip u) (straight (readOps src))

theorem read_ok (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (pin : src.read s (radix P n) h)
    (ri : s.reg 20=i) (rj : s.reg 21=j) (rk : s.reg 4=k)
    (lim : h.a+i*h.r+j*h.c+k<radix P n) (bit : s.mem (h.a+i*h.r+j*h.c+k)<radix P n) :
    ∃ z, Timed P X Y (straight (readOps src)) s z 6 ∧ Stable s z 19 ∧ z.mem=s.mem ∧
      z.reg 2=s.mem (h.a+i*h.r+j*h.c+k) := by
  let z := calculate P X Y tape s (readOps src)
  have ez : Timed P X Y (straight (readOps src)) s z 6 := by
    have run : Exec P X Y tape (straight (readOps src)) s 6 z := straight_exec _ _ _ _ _ _
    exact ⟨6,le_rfl,fun τ => by
      have h := straight_exec P X Y (readOps src) τ s
      exact h⟩
  refine ⟨z,ez,?_,rfl,?_⟩
  · intro b hb
    simp only [z,readOps,calculate,Prim.eval,Data.write,if_neg (show b≠2 by omega),
      if_neg (show b≠3 by omega)]
  · have ha := pin.1.1
    have hc := pin.2.2.1
    simp (config := {decide := true}) only [z,readOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,show src.a≠2 by omega,show src.a≠3 by omega,show src.c≠2 by omega,
      pin.1.2.1,pin.2.1.2.1,pin.2.2.2.1,ri,rj,rk,
      Nat.mod_eq_of_lt (show i*h.r<radix P n by omega),
      Nat.mod_eq_of_lt (show j*h.c<radix P n by omega),
      Nat.mod_eq_of_lt (show h.a+i*h.r<radix P n by omega),
      Nat.mod_eq_of_lt (show h.a+i*h.r+j*h.c<radix P n by omega),
      Nat.mod_eq_of_lt lim,Nat.mod_eq_of_lt bit]

theorem copy_ok (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (hp : 0<t) (rt : Reads s (radix P n) u t)
    (pin : src.read s (radix P n) h) (place : Place s i j k)
    (lim : h.a+i*h.r+j*h.c+t<radix P n)
    (arr : Code s t (h.a+i*h.r+j*h.c) w) (fit : t≤k → Fits t w) :
    Does P X Y s (copy src u) 9 (w/2^k%2) := by
  obtain ⟨v,ev,sv,mv,rk⟩ := clip_ok P X Y s base hp rt place.2.2
  have klt : min k (t-1)<t := by omega
  have big := rt.2.2
  have small := arr.nat klt
  have vpin := pin.move (show Stable s v 96 from fun _ hi => sv _ (by omega))
  obtain ⟨z,ez,sz,mz,out⟩ := read_ok P X Y tape v vpin ((sv _ (by decide)).trans place.1)
    ((sv _ (by decide)).trans place.2.1) rk (by omega) (by rw [mv];omega)
  refine ⟨z,ev.seq ez,fun _ hi => (sz _ hi).trans (sv _ (by omega)),mz.trans mv,?_⟩
  rw [out,mv,arr.bit klt]
  by_cases lt : k<t
  · rw [min_eq_left (by omega : k≤t-1)]
  · rw [high_bits (fit (by omega)) (by omega : t-1≤min k (t-1)),
      high_bits (fit (by omega)) (by omega : t-1≤k)]

def Away (h g : Grid) (x y t p : ℕ) :=
  ∀ (i : Fin x) (j : Fin y) (i' : Fin x) (j' : Fin y),
    Apart (h.atCell i j) t (g.atCell i' j') p

theorem copy_spec (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (hp : 0<t) (rt : Reads s (radix P n) u t)
    (pin : src.read s (radix P n) h)
    (lim : h.Room x y t (radix P n)) (away : Away h g x y t p)
    (arr : h.Holds s t M) (fit : t<p → ∀ i j, Fits t (M i j)) :
    Specs P X Y (copy src u) s g p M := by
  intro v st fr i j k pos
  have code : Code v t (h.atCell i j) (M i j) := by
    intro l hl
    have mem : v.mem (h.atCell i j+l)=s.mem (h.atCell i j+l) := by
      apply fr
      intro i' j'
      have := away i j i' j'
      unfold Apart Grid.atCell at this
      unfold Grid.atCell
      omega
    rw [mem]
    exact arr i j l hl
  exact (copy_ok P X Y tape v (FM.base_keep base st) hp (rt.move st) (pin.move st)
    pos (lim i j) code (fun _ => fit (by omega) i j)).up (by decide)

end
end XYSort.RAM.FP.WLS.Emit
end

-- Solutions.WLSEmitShape
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {n m q p b t j r u e : ℕ} {s : Data} {g h : Grid} {Q : AugZ m q}
theorem low_left (i : Fin m) : ((@finSumFinEquiv m q) (.inl i)).val=i.val := by
  simp [finSumFinEquiv_apply_left]

theorem low_right (i : Fin q) : ((@finSumFinEquiv m q) (.inr i)).val=m+i.val := by
  simp [finSumFinEquiv_apply_right]

theorem top_block (arr : g.Holds s p (flat Q)) : g.Holds s p (upper Q) := by
  intro i j
  have a := arr (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j))
  rw [low_left,low_left,flat,reindex_apply,submatrix_apply,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply] at a
  exact a

theorem startX_of {i : ℕ} {F : Fin m → Fin q → ℝ}
    (arr : g.Holds s p (inputZ F i))
    (id : (g.bottom m).Holds s p (unitZ (Fin q) (NormalSolve.inputBits m i))) :
    g.Holds s p (startX F i) := by
  intro a j
  obtain ⟨a,rfl⟩ := (@finSumFinEquiv m q).surjective a
  rw [startX,flatX,submatrix_apply,Equiv.symm_apply_apply]
  cases a with
  | inl a => rw [low_left];exact arr a j
  | inr a => rw [low_right,add_mul,←add_assoc];exact id a j

def spread (m q : ℕ) : AugZ m q :=
  Matrix.of fun i _ => Sum.elim (fun _ => 1) (fun _ => 0) i

theorem spread_mul (Q : AugZ m q) (i j : Fin m ⊕ Fin q) :
    (Q*spread m q) i j=rowSum Q i := by
  simp [mul_apply,spread,rowSum,Fintype.sum_sum_type]

theorem flat_scale (d : Fin m → ℤ) :
    flat (scaling q b d)=diagonal (fun i =>
      Sum.elim d (fun _ : Fin q => (2:ℤ)^b) (finSumFinEquiv.symm i)) := by
  ext i j
  by_cases eq : i=j
  · subst j;simp [flat,scaling]
  · simp [flat,scaling,diagonal_apply_ne _ eq,
      diagonal_apply_ne _ (show finSumFinEquiv.symm i≠finSumFinEquiv.symm j by
        exact fun h => eq (finSumFinEquiv.symm.injective h))]

theorem scale_mul (d f : Fin m → ℤ) :
    flat (scaling q b d)*flat (scaling q b f) = flat (scaling q (b+b) (d*f)) := by
  rw [←flat_mul]
  congr 1
  unfold scaling
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  cases i <;> simp [pow_add]

namespace Emit
variable {src : Stack.Pins} {d : Fin m → ℤ}
def targetBits (j : ℕ) := Cmd.ifLE j 20 (val 0) (pow 9)

theorem targetBits_spec (P : Program) (X Y : Fin n → ℝ) (hr : 1<radix P n)
    (rj : Reads s (radix P n) j m) (base : Base n s) :
    Specs P X Y (targetBits j) s g p (flat (spread m q)) := by
  intro v st _ i a k pos
  have rm := (rj.move st).2.1
  obtain ⟨i,rfl⟩ := (@finSumFinEquiv m q).surjective i
  rw [flat,reindex_apply,submatrix_apply,Equiv.symm_apply_apply]
  have ri := pos.1
  cases i with
  | inr i =>
    rw [low_right] at ri
    simp only [spread,Matrix.of_apply,Sum.elim_inr,Int.zero_ediv,Int.zero_emod]
    exact (yes (show v.reg j≤v.reg 20 by omega) (d:=pow 9) (zero_ok P X Y v)).up (by decide)
  | inl i =>
    rw [low_left] at ri
    have hp := pow_ok (X:=X) (Y:=Y) hr (show v.reg 9=0 from (st _ (by decide)).trans base.2.2) pos.2.2
    rw [pow_zero] at hp
    exact (no (show ¬v.reg j≤v.reg 20 by omega) (c:=val 0) hp).up (by decide)

def scale (src : Stack.Pins) (u j e : ℕ) :=
  diag (.ifLE j 20 (pow e) (copy src u))

def SeparateCol (a r t : ℕ) (g : Grid) (m q p : ℕ) :=
  ∀ (i : Fin m) (i' j' : Fin (m+q)), Apart (a+i.val*r) t (g.atCell i' j') p

theorem scale_spec {a₀ : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (hp : 0<t) (rt : Reads s (radix P n) u t)
    (pin : src.read s (radix P n) ⟨a₀,r,0⟩)
    (rm : Reads s (radix P n) j m) (rb : Reads s (radix P n) e b)
    (lim : ∀ i : Fin m, a₀+i.val*r+t<radix P n)
    (away : SeparateCol a₀ r t g m q p)
    (arr : Column s t a₀ r d) (fit : t<p → ∀ i, Fits t (d i)) :
    Specs P X Y (scale src u j e) s g p (flat (scaling q b d)) := by
  rw [flat_scale]
  intro v st fr i a k pos
  have rr := (rm.move st).2.1
  have hr : 1<radix P n := by have := rt.2.2;omega
  refine (diag_ok (c:=Cmd.ifLE j 20 (pow e) (copy src u)) (l:=11) pos ?_).up (by decide)
  intro eq
  subst a
  obtain ⟨i,rfl⟩ := (@finSumFinEquiv m q).surjective i
  rw [Equiv.symm_apply_apply]
  have ri := pos.1
  cases i with
  | inr i =>
    rw [low_right] at ri
    exact (yes (show v.reg j≤v.reg 20 by omega) (d:=copy src u)
      (pow_ok hr (rb.move st).2.1 pos.2.2)).up (by decide)
  | inl i =>
    rw [low_left] at ri
    have code : Code v t (a₀+i.val*r) (d i) := by
      intro l hl
      have mem : v.mem (a₀+i.val*r+l)=s.mem (a₀+i.val*r+l) := by
        apply fr
        intro i' j'
        have := away i i' j'
        unfold Apart Grid.atCell at this
        omega
      rw [mem]
      exact arr i l hl
    rw [low_left] at pos
    exact no (show ¬v.reg j≤v.reg 20 by omega) (copy_ok P X Y tape v (FM.base_keep base st)
      hp (rt.move st) (pin.move st) pos (by simp [lim]) (by simpa using code)
      (fun _ => fit (by omega) i))

end Emit
end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSPaint
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {C : Arena} {n a m q l k d e x y u v : ℕ} {s z : Data} {R : ℕ}
  {A : SquareZ l} {c : Cmd} {Q : AugZ m q}
theorem paint_room (b : Board C R n a l s) {g : Grid} (x' : Axis l x) (y' : Axis l y)
    (h : InSlot C a k g x y) : Emit.Room g x y C.q R := by
  refine ⟨Nat.mul_pos (Nat.mul_pos x'.1 y'.1) b.room.fixed.qpos,?_,h.fits b.room,h.free⟩
  apply (Nat.mul_le_mul_right C.q (Nat.mul_le_mul (x'.2.trans b.room.dim)
    (y'.2.trans b.room.dim))).trans_lt
  have := b.room.fixed.step
  have := b.room.sizes.2.2.2.2.2.1
  omega

def paintPins (k : ℕ) : Emit.Pins := ⟨122,122,rowPins (110+k),124⟩

def paint (k : ℕ) (c : Cmd) := Emit.run (paintPins k) c

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem paint_correct (b : Board C (radix P n) n a l s) (k : ℕ) (hk : k≤8) (hc : Clean c)
    (spec : Emit.Specs P X Y c s (C.grid a k) C.q A) :
    ∃ z, Timed P X Y (paint k c) s z (paintTime C l) ∧
      Write C (radix P n) n a l k s z ∧ Holds C a k z A := by
  have axis : Axis l l := ⟨b.room.pos,le_rfl⟩
  have slot := b.cell k hk
  obtain ⟨z,ez,sz,fz,out⟩ := Emit.run_correct P X Y tape s (paintPins k) b.bank.base
    ⟨b.read,b.read,b.bank.row _ hk,b.bank.total⟩ (paint_room b axis axis slot) hc spec
  have ch : Changed C s z (C.grid a k) l l := ⟨sz,fun j _ hj => fz j hj⟩
  have loc := slot.locality b.room ch
  exact ⟨z,ez,b.write hk ch loc (b.bank.next ch loc b.room.lo),out⟩

include tape in
theorem paint_unit (b : Board C (radix P n) n a l s) (k : ℕ) (hk : k≤8)
    (rd : Reads s (radix P n) d e) (hc : Clean (Emit.diag (Emit.pow d))) :
    ∃ z, Timed P X Y (paint k (Emit.diag (Emit.pow d))) s z (paintTime C l) ∧
      Write C (radix P n) n a l k s z ∧ Holds C a k z (unitZ (Fin l) e) :=
  paint_correct P X Y tape s b k hk hc
    (Emit.unit_spec (by have := b.room.sizes;omega) rd)

def scales := Cmd.seq (paint 2 (Emit.diag (Emit.pow 126)))
  (.seq (paint 3 (Emit.diag (Emit.pow 142))) (paint 4 (Emit.diag (Emit.pow 143))))

theorem scales_clean : Clean scales := ⟨rfl,rfl⟩

def Factors (C : Arena) (u v : ℕ) (s : Data) :=
  s.reg 142=C.b-(u+1) ∧ s.reg 143=C.b-(u+1+v+(u+1+v))

include tape in
theorem scales_correct {w : Fin m → ℤ} (b : Board C (radix P n) n a (m+q) s)
    (f : Factors C u v s) (arrQ : Holds C a 0 s (flat Q))
    (arrD : Holds C a 1 s (flat (scaling q v w))) :
    ∃ z, Timed P X Y scales s z (3*paintTime C (m+q)) ∧
      Local C s z (a+3) ∧ Board C (radix P n) n a (m+q) z ∧ FormInput C a z u v Q w := by
  have hb : C.b<radix P n := by have := b.room.fixed.2.2.1;have := b.room.sizes.1;omega
  have r₁ : Reads s (radix P n) 126 C.b := ⟨by decide,b.entry.ready.bits,hb⟩
  have r₂ : Reads s (radix P n) 142 (C.b-(u+1)) := ⟨by decide,f.1,by omega⟩
  have r₃ : Reads s (radix P n) 143 (C.b-(u+1+v+(u+1+v))) := ⟨by decide,f.2,by omega⟩
  obtain ⟨s₁,e₁,f₁,I⟩ := paint_unit P X Y tape s b 2 (by decide) r₁ ⟨rfl,rfl⟩
  obtain ⟨s₂,e₂,f₂,J⟩ := paint_unit P X Y tape s₁ f₁.after 3 (by decide) (r₂.move f₁.ch.stable) ⟨rfl,rfl⟩
  obtain ⟨z,e₃,f₃,K⟩ := paint_unit P X Y tape s₂ f₂.after 4 (by decide)
    ((r₃.move f₁.ch.stable).move f₂.ch.stable) ⟨rfl,rfl⟩
  refine ⟨z,(e₁.seq (e₂.seq e₃)).weaken (by omega),(f₁.loc.trans f₂.loc le_rfl).trans
    f₃.loc le_rfl,f₃.after,?_,?_,?_,?_,K⟩
  · exact f₃.other (by decide) (by decide) (f₂.other (by decide) (by decide)
      (f₁.other (by decide) (by decide) arrQ))
  · exact f₃.other (by decide) (by decide) (f₂.other (by decide) (by decide)
      (f₁.other (by decide) (by decide) arrD))
  · exact f₃.other (by decide) (by decide) (f₂.other (by decide) (by decide) I)
  · exact f₃.other (by decide) (by decide) J

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSPaintLeaf
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {C : Arena} {R n a b m q u H : ℕ} {s z : Data} {Q : AugZ m q} {flag : Bool}
def putLeaf := Cmd.seq (paint 1 (Emit.pow 9)) (.seq (paint 3 (Emit.word 145))
  (.seq (paint 5 (Emit.word 146)) (paint 6 (Emit.pow 147))))

structure LeafArgs (s : Data) (R m a u : ℕ) : Prop where
  bias : s.reg 145=bias m a u
  cutoff : s.reg 146=cutoff m a
  factor : Reads s R 147 (factorBits m a)
  low : s.reg 145<R
  high : s.reg 146<R

theorem putLeaf_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (board : Board C (radix P n) n b m s) (args : LeafArgs s (radix P n) m a u)
    (arr : Holds C b 0 s (upper Q)) :
    ∃ z, Timed P X Y putLeaf s z (4*paintTime C m) ∧
      Local C s z (b+3) ∧ Board C (radix P n) n b m z ∧ LeafInput C b a u z Q := by
  have big : 1<radix P n := by have := board.room.sizes;omega
  have r₁ : Reads s (radix P n) 145 (s.reg 145) := ⟨by decide,rfl,args.low⟩
  have r₂ : Reads s (radix P n) 146 (s.reg 146) := ⟨by decide,rfl,args.high⟩
  obtain ⟨s₁,e₁,f₁,o⟩ := paint_correct (c:=Emit.pow 9) P X Y tape s board 1 (by decide) ⟨rfl,rfl⟩
    (Emit.power_spec big board.bank.blank)
  rw [pow_zero] at o
  obtain ⟨s₂,e₂,f₂,h⟩ := paint_correct (c:=Emit.word 145) P X Y tape s₁ f₁.after 3 (by decide) ⟨rfl,rfl⟩
    (Emit.word_spec big (r₁.move f₁.ch.stable) f₁.after.entry.ready.two)
  rw [args.bias] at h
  obtain ⟨s₃,e₃,f₃,t⟩ := paint_correct (c:=Emit.word 146) P X Y tape s₂ f₂.after 5 (by decide) ⟨rfl,rfl⟩
    (Emit.word_spec big ((r₂.move f₁.ch.stable).move f₂.ch.stable) f₂.after.entry.ready.two)
  rw [args.cutoff] at t
  obtain ⟨z,e₄,f₄,d⟩ := paint_correct (c:=Emit.pow 147) P X Y tape s₃ f₃.after 6 (by decide) ⟨rfl,rfl⟩
    (Emit.power_spec big (((args.factor.move f₁.ch.stable).move f₂.ch.stable).move f₃.ch.stable))
  have run := e₁.seq (e₂.seq (e₃.seq e₄))
  refine ⟨z,run.weaken (by omega),((f₁.loc.trans f₂.loc le_rfl).trans f₃.loc le_rfl).trans
    f₄.loc le_rfl,f₄.after,?_,?_,?_,?_,d⟩
  · exact f₄.other (by decide) (by decide) (f₃.other (by decide) (by decide)
      (f₂.other (by decide) (by decide) (f₁.other (by decide) (by decide) arr)))
  · exact f₄.other (by decide) (by decide) (f₃.other (by decide) (by decide)
      (f₂.other (by decide) (by decide) o))
  · exact f₄.other (by decide) (by decide) (f₃.other (by decide) (by decide) h)
  · exact f₄.other (by decide) (by decide) t

def saveBits := straight [.bin 138 .add 2 9,.bin 139 .add 3 9]

def leafScale := paint 1 (Emit.scale ⟨139,131,9⟩ 124 144 147)

def leafNode (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (resize S 144) (.seq putLeaf (.seq (leaf S K)
    (.seq saveBits (.seq (resize S 136) leafScale))))

theorem leafNode_clean (S : Fast.Scheme) (K : ℕ) : Clean (leafNode S K) :=
  Clean.seq ⟨rfl,rfl⟩ (Clean.seq ⟨rfl,rfl⟩ ((leaf_clean S K).seq ⟨rfl,rfl⟩))

theorem saveBits_correct (P : Program) (X Y : Fin n → ℝ) (s : Data)
    (board : Board C (radix P n) n b m s) (r₂ : s.reg 2<radix P n) (r₃ : s.reg 3<radix P n) :
    ∃ z, Timed P X Y saveBits s z 2 ∧ (∀ j, j≠138 → j≠139 → z.reg j=s.reg j) ∧
      z.mem=s.mem ∧ z.reg 138=s.reg 2 ∧ z.reg 139=s.reg 3 ∧ Board C (radix P n) n b m z := by
  let z := (s.write (radix P n) 138 (s.reg 2+s.reg 9)).write (radix P n) 139 (s.reg 3+s.reg 9)
  have st (j : ℕ) (h : j≠138) (k : j≠139) : z.reg j=s.reg j :=
    (if_neg k).trans (if_neg h)
  have ez : Timed P X Y saveBits s z 2 := ⟨2,le_rfl,fun τ =>
    straight_exec P X Y [.bin 138 .add 2 9,.bin 139 .add 3 9] τ s⟩
  refine ⟨z,ez,st,rfl,?_,?_,?_⟩
  · simp [z,Data.write,board.bank.base.2.2,Nat.mod_eq_of_lt r₂]
  · simp [z,Data.write,board.bank.base.2.2,Nat.mod_eq_of_lt r₃]
  · have ent := board.entry
    have bk := board.bank
    have r := ent.ready
    have e : Enter C n z b m 0 := ⟨⟨r.base,r.two,r.precision,r.exp,r.bits,r.delta,r.power,r.zero,
      r.scratch,r.width,r.empty⟩,ent.cur⟩
    have p (j : ℕ) (hj : j≤8) : Reads z (radix P n) (110+j) (C.slot b j+3) :=
      ⟨(bk.ptr _ hj).1,(st _ (by omega) (by omega)).trans (bk.ptr _ hj).2.1,(bk.ptr _ hj).2.2⟩
    exact ⟨board.room,e,⟨bk.base,⟨bk.common.d,bk.common.m,bk.common.q,bk.common.size,
      bk.common.scratch⟩,bk.lo,bk.hi,bk.total,bk.blank,bk.short,bk.sh2,bk.narrow,bk.sh4,bk.col,
      p,bk.zero,bk.empty,bk.cross,bk.trailing,bk.tr,bk.bl,bk.br⟩,board.pos⟩

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSLeafNode
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {C : Arena} {R n a b m q u H j : ℕ} {s z : Data} {Q : AugZ m q} {flag : Bool}
theorem LeafArgs.keep (arg : LeafArgs s R m a u) (st : Stable s z 139) :
    LeafArgs z R m a u :=
  ⟨by rw [st _ (by decide)];exact arg.bias,by rw [st _ (by decide)];exact arg.cutoff,
    ⟨by decide,(st _ (by decide)).trans arg.factor.2.1,arg.factor.2.2⟩,
    (st _ (by decide)).trans_lt arg.low,(st _ (by decide)).trans_lt arg.high⟩

theorem leafScale_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    {d : Fin m → ℤ} (board : Board C (radix P n) n b (m+q) s)
    (hm : 0<m) (hj : j≤8) (ne : j≠1)
    (rm : s.reg 144=m) (ptr : s.reg 139=C.slot b j+3)
    (fact : Reads s (radix P n) 147 (factorBits m a))
    (col : Column s C.q (C.slot b j+3) C.width d) :
    ∃ z, Timed P X Y leafScale s z (paintTime C (m+q)) ∧
      Write C (radix P n) n b (m+q) 1 s z ∧ Holds C b 1 z (flat (scaling q (factorBits m a) d)) := by
  have src := board.cell j hj
  have dst := board.cell 1 (by decide)
  have lim (i : Fin m) : C.slot b j+3+i.val*C.width+C.q<radix P n := by
    simpa [Arena.grid,Grid.row,Arena.width] using src.fits board.room (Fin.castAdd q i) ⟨0,by omega⟩
  have away : Emit.SeparateCol (C.slot b j+3) C.width C.q (C.grid b 1) m q C.q := by
    intro i l r
    simpa [Arena.grid,Grid.row,Arena.width,Grid.atCell] using
      src.disjoint dst ne (Fin.castAdd q i) ⟨0,by omega⟩ l r
  have pin : Stack.Pins.read ⟨139,131,9⟩ s (radix P n) ⟨C.slot b j+3,C.width,0⟩ :=
    ⟨⟨by decide,ptr,board.room.gridPtr j hj⟩,board.bank.col,board.bank.blank⟩
  have row : Reads s (radix P n) 144 m := ⟨by decide,rm,by have := board.read.2.2;omega⟩
  have spec := Emit.scale_spec P X Y tape s board.bank.base board.room.fixed.qpos board.bank.total
    pin row fact lim away col (fun lt => (lt_irrefl _ lt).elim)
  exact paint_correct (c:=Emit.scale ⟨139,131,9⟩ 124 144 147) P X Y tape s board 1
    (by decide) ⟨rfl,rfl⟩ spec

def Preserve (C : Arena) (s z : Data) (a : ℕ) :=
  Stable s z 139 ∧ ∀ i, i<a ∨ C.limit ≤ i → z.mem i=s.mem i

set_option maxHeartbeats 1400000 in
theorem leafNode_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (board : Board C (radix P n) n b (m+q) s)
    (arr : Holds C b 0 s (flat Q)) (hb : 0<C.b) (hm : 0<m)
    (rl : s.reg 136=m+q) (rm : s.reg 144=m) (leafArgs : LeafArgs s (radix P n) m a u)
    (args : Shift C s (factorBits m a+(u-a)) (factorBits m a))
    (hu : a<u) (wide : 2*factorBits m a+3+(u-a)≤C.q) (ok : GainRange a u Q)
    (rh : s.reg 137=2*H) (rf : s.reg 138=flag.toNat) (hh : 0<H) (fit : m*(2*H)<radix P n) :
    let result := stepZ a u H flag Q
    ∃ z, Timed P X Y (leafNode C.S C.K) s z (leafNodeTime C m q) ∧
      Preserve C s z (b+3) ∧ z.reg 138=result.1.toNat ∧
      Holds C b 1 z (flat (scaling q (factorBits m a) result.2)) := by
  let result := stepZ a u H flag Q
  let j := if result.1 then 6 else 2
  have hj : j≤8 := by unfold j;split <;> decide
  have ne : j≠1 := by unfold j;split <;> decide
  obtain ⟨s₁,e₁,f₁,m₁,b₁⟩ := resize_correct P X Y tape s rm board hb
    (smaller board.room hm (by omega))
  obtain ⟨s₂,e₂,f₂,b₂,h₂⟩ := putLeaf_correct P X Y tape s₁ b₁
    (leafArgs.keep (fun _ h => f₁ _ (by omega))) (top_block (Stack.carry s m₁ arr))
  have s₂' : Stable s s₂ 131 := fun _ h => (f₂.keep.1 _ h).trans (f₁ _ (by omega))
  obtain ⟨s₃,e₃,f₃,b₃,r₂,r₃,c⟩ := leaf_correct P X Y tape s₂ b₂ h₂ (args.keep s₂')
    hu wide ok ((s₂' _ (by decide)).trans rh) ((s₂' _ (by decide)).trans rf) hh fit
  change s₃.reg 3=C.slot b j+3 at r₃
  have small₂ : s₃.reg 2<radix P n := by
    rw [r₂];cases (stepZ a u H flag Q).1 <;> simp <;> have := board.room.sizes <;> omega
  obtain ⟨s₄,e₄,f₄,m₄,r₄,p₄,b₄⟩ := saveBits_correct P X Y s₃ b₃ small₂
    (r₃.trans_lt (board.room.gridPtr j hj))
  have s₄' : Stable s s₄ 139 := fun i hi => (f₄ i (by omega) (by omega)).trans
    ((f₃.1 _ (by omega)).trans (s₂' _ (by omega)))
  have l₄ : s₄.reg 136=m+q := (f₄ _ (by decide) (by decide)).trans
    ((f₃.1 _ (by decide)).trans ((s₂' _ (by decide)).trans rl))
  obtain ⟨s₅,e₅,f₅,m₅,b₅⟩ := resize_correct P X Y tape s₄ l₄ b₄ hb board.room
  have s₅' : Stable s s₅ 139 := fun _ h => (f₅ _ (by omega)).trans (s₄' _ h)
  have ptr : s₅.reg 139=C.slot b j+3 := (f₅ _ (by decide)).trans (p₄.trans r₃)
  have col : Column s₅ C.q (C.slot b j+3) C.width result.2 := by
    rw [r₃] at c
    intro i k hk
    rw [m₅,m₄]
    exact c i k hk
  obtain ⟨z,e₆,f₆,out⟩ := leafScale_correct P X Y tape s₅ b₅ hm hj ne
    ((s₅' _ (by decide)).trans rm) ptr (leafArgs.keep s₅').factor col
  have run := e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆))))
  refine ⟨z,run,⟨fun _ h => (f₆.ch.stable _ (by omega)).trans (s₅' _ h),?_⟩,
    (f₆.ch.stable _ (by decide)).trans ((f₅ _ (by decide)).trans (r₄.trans r₂)),out⟩
  intro i h
  rw [f₆.loc.keep.2 i h,m₅,m₄,f₃.2 i h,f₂.keep.2 i h,m₁]

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSAnswer
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix Projection NormalSolve Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C : Arena} {n a b m q e B : ℕ} {Q : AugZ m q}
theorem shift_bound (k : ℕ) (x : ℤ) : |roundShift k x|≤|x|+1 := by
  have lo : -|x|≤x/2^(k+1) := by
    rw [Int.le_ediv_iff_mul_le (by positivity)]
    have := mul_le_mul_of_nonpos_left (one_le_pow₀ (by norm_num : (1:ℤ)≤2) (n:=k+1))
      (neg_nonpos.mpr (abs_nonneg x))
    rw [mul_one] at this
    exact this.trans (neg_abs_le _)
  have hi : x/2^(k+1)≤|x| := by
    have : x/2^(k+1)< |x|+1 := by
      rw [Int.ediv_lt_iff_lt_mul (by positivity)]
      exact (show x < |x|+1 by have := le_abs_self x;omega).trans_le
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    omega
  rw [roundShift_eq,abs_le]
  omega

theorem spread_small (Q : AugZ m q) (B : ℕ) (hm : m≤2^e) (small : Small e (flat Q)) :
    Small (2*e+2) (narrow (2*e+2+(e-10*B)) (2*e+2) (flat Q*flat (spread m q))) := by
  intro i j
  rw [←flat_mul,narrow,map_apply,flat,reindex_apply,submatrix_apply,spread_mul]
  have bound (i : Fin m ⊕ Fin q) (j : Fin m) : |Q i (.inl j)|≤(2:ℤ)^(2*e+2) := by
    have f := small (finSumFinEquiv i) (finSumFinEquiv (.inl j))
    rw [flat,reindex_apply,submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
      Fits,show 2*e+3-1=2*e+2 by omega] at f
    exact abs_le.mpr ⟨f.1,f.2.le⟩
  have total (i) : |rowSum Q i|≤(2:ℤ)^(e+(2*e+2)) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s:=univ) (fun j _ => bound i j)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add _ e]
    exact mul_le_mul_of_nonneg_right (show (m:ℤ)≤2^e by exact_mod_cast hm) (by positivity)
  have lt : (2:ℤ)^(e+(2*e+2))+1 < 2^(2*(2*e+2)+3-1) := by
    have eq := pow_le_pow_right₀ (show (1:ℤ)≤2 by decide)
      (show e+(2*e+2)+2≤2*(2*e+2)+3-1 by omega)
    rw [pow_add _ _ 2,show (2:ℤ)^2=4 by decide] at eq
    have : 0<(2:ℤ)^(e+(2*e+2)) := by positivity
    omega
  have fine := (shift_bound (2*e+2+(e-10*B)-(2*e+2)-1) (rowSum Q (finSumFinEquiv.symm i))).trans_lt
    ((add_le_add_left (total _) _).trans_lt lt)
  exact ⟨(abs_lt.mp fine).1.le,(abs_lt.mp fine).2⟩

def readout (S : Fast.Scheme) (K : ℕ) := Cmd.seq (paint 0 (Emit.targetBits 144))
  (.seq ((prodPins 2 0 1 false false).run S K) (shiftPins.run .shift))

theorem readout_clean (S : Fast.Scheme) (K : ℕ) : Clean (readout S K) :=
  Clean.seq ⟨rfl,rfl⟩ (Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K)) ⟨rfl,rfl⟩)

def readoutTime (C : Arena) (l : ℕ) := paintTime C l+(mulTime C l+mapTime C l)

def answerAddr (C : Arena) (b m : ℕ) := C.slot b 2+3+m*C.width

theorem readout_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (board : Board C (radix P n) n b (m+q) s) (arr : Holds C b 2 s (flat Q))
    (rm : s.reg 144=m) (args : Shift C s (2*e+2+(e-10*B)) (2*e+2))
    (he : 10*B<e) (hm : m≤2^e) (cap : 5*e+7≤C.q) (small : Small e (flat Q)) :
    ∃ z, Timed P X Y (readout C.S C.K) s z (readoutTime C (m+q)) ∧
      Local C s z (b+3) ∧ Column z C.q (answerAddr C b m) C.width (answerZ B e Q) := by
  have row : Reads s (radix P n) 144 m := ⟨by decide,rm,by have := board.read.2.2;omega⟩
  have big : 1<radix P n := by have := board.room.sizes;omega
  obtain ⟨s₁,e₁,f₁,t⟩ := paint_correct (c:=Emit.targetBits 144) P X Y tape s board 0
    (by decide) ⟨rfl,rfl⟩ (Emit.targetBits_spec (q:=q) P X Y big row board.bank.base)
  have q₁ := f₁.other (by decide : 2≤8) (by decide) arr
  obtain ⟨s₂,e₂,f₂,y⟩ := product P X Y tape s₁ f₁.after 2 0 1 false false
    (by decide) (by decide) (by decide) q₁ t
  have args₂ := (args.keep f₁.loc.keep.1).keep f₂.loc.keep.1
  obtain ⟨z,e₃,f₃,out⟩ := final_shift P X Y tape s₂ f₂.after args₂ (by omega) (by omega)
    y (spread_small Q B hm small)
  refine ⟨z,e₁.seq (e₂.seq e₃),(f₁.loc.trans f₂.loc le_rfl).trans f₃.loc le_rfl,?_⟩
  intro i
  have h := out (finSumFinEquiv (.inr i)) ⟨0,board.room.pos⟩
  change Code z C.q (C.slot b 2+3+((@finSumFinEquiv m q) (.inr i)).val*C.width+0*C.q)
    (narrow _ _ (flat Q*flat (spread m q)) _ _) at h
  rw [low_right,add_mul,←add_assoc,zero_mul,add_zero,narrow,map_apply,←flat_mul,flat,
    reindex_apply,submatrix_apply,Equiv.symm_apply_apply,spread_mul,Nat.add_sub_cancel_left] at h
  exact h

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSTree
section
namespace XYSort.RAM.FP.WLS.Tree
open Stack MS Matrix Projection NormalSolve TrialParams
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q a H r b p : ℕ} {F : Fin m → Fin q → ℝ} {w : Vec m}
    {Q : AugZ m q} {flag : Bool} {d : Fin m → ℤ}
def Close (F : Fin m → Fin q → ℝ) (a r : ℕ) (Q : AugZ m q) (w : Vec m) :=
  ‖decode (grid m a r) Q-projection F w‖≤tol (bits a (2^r))

def low (a r : ℕ) (Q : AugZ m q) := narrow (grid m a (r+1)) (grid m a r) Q

def mid (a r : ℕ) (Q : AugZ m q) (d : Fin m → ℤ) :=
  advanceZ a (middle a r) (grid m a (r+1)) (weight m a r) (grid m a r) Q d

theorem Close.low_ok (h : Close F a (r+1) Q w) (ok : DataOK m q a H) :
    Close F a r (low a r Q) w := by
  let M := engineModel F ok.hm ok.hq (show (1:ℝ)≤H by exact_mod_cast ok.hp)
    (eta_pos m) (eta_step ok.hm) ok.big (inverter_ok m q a)
  let p := decode (grid m a (r+1)) Q
  change ‖p-projection F w‖≤tol (bits a (2^(r+1))) at h
  rw [pow_succ'] at h
  rw [Close,low,narrow_eq (grid_lt _ _ _)]
  exact (M.triangle _ p _).trans ((add_le_add (M.truncate_error _ _) h).trans
    (first_budget (Nat.two_pow_pos r)))

theorem Close.mid_ok (h : Close F a (r+1) Q w) (ok : DataOK m q a H)
    (hw : Positive w) (hd : Bounded (2^r) (vec (weight m a r) d)) :
    Close F a r (mid a r Q d) (w*vec (weight m a r) d) := by
  let M := engineModel F ok.hm ok.hq (show (1:ℝ)≤H by exact_mod_cast ok.hp)
    (eta_pos m) (eta_step ok.hm) ok.big (inverter_ok m q a)
  let p := decode (grid m a (r+1)) Q
  change ‖p-projection F w‖≤tol (bits a (2^(r+1))) at h
  rw [pow_succ'] at h
  obtain ⟨lo,hi⟩ := mid_width m q a r
  rw [Close,mid,advanceZ_eq _ _ _ _ _ _ _ lo hi]
  have hb := Nat.two_pow_pos r
  exact M.advance_ok hw hd (show 0<bits a (2^r) by unfold bits;omega)
    (h.trans (tol_anti (split_budget a (2^r) (2^r) hb (by omega)).2))

theorem Close.bound (h : Close F a r Q w) (ok : DataOK m q a H) (hw : Positive w)
    (flag : Bool) :
    Bounded (2^r) (vec (weight m a r) (executeZ a H r flag Q).2) := by
  let M := engineModel F ok.hm ok.hq (show (1:ℝ)≤H by exact_mod_cast ok.hp)
    (eta_pos m) (eta_step ok.hm) ok.big (inverter_ok m q a)
  let p := decode (grid m a r) Q
  let s := if flag then some p else none
  have eq : s.isSome=flag := by cases flag <;> simp [s]
  have obs := congrArg Prod.snd (executeZ_eq ok.hp a r s Q)
  rw [eq] at obs
  rw [show vec (weight m a r) (executeZ a H r flag Q).2=
    (execute (realEngine m q a H) a r s p).2 from obs]
  exact (execute_ok M _ s p w hw h).1

theorem Close.small (h : Close F a r Q w) : Small (grid m a r) (flat Q) :=
  projection_small (h.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num))))

theorem Close.gains (h : Close F a 0 Q w) (ok : DataOK m q a H) : GainRange a (grid m a 0) Q :=
  gain_range F w ok.hm (by unfold grid bits entryBits;omega)
    (show (1:ℝ)≤H by exact_mod_cast ok.hp) (eta_pos m) (eta_step ok.hm) ok.big
    (h.trans (tol_anti (Nat.le_add_right _ _)))

theorem factor_fits (hd : Bounded b (vec r d)) (wide : b+r+2≤p) :
    ∀ i j, Fits p (flat (scaling q r d) i j) := by
  have lim : (2:ℤ)^(b+r)<2^(p-1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hp : 0<(2:ℤ)^(p-1) := by positivity
  rw [flat_scale]
  intro i j
  by_cases eq : i=j
  · subst j
    rw [diagonal_apply_eq]
    cases finSumFinEquiv.symm i with
    | inl k =>
      have le : (d k:ℝ)≤2^(b+r) := by
        rw [pow_add]
        exact (div_le_iff₀ (by positivity)).mp (hd k).2
      have pp : (0:ℝ)≤d k := by
        have pos : 0<(d k:ℝ)/2^r := hd.positive k
        rw [lt_div_iff₀ (by positivity),zero_mul] at pos
        exact pos.le
      have le' : d k≤(2:ℤ)^(b+r) := by exact_mod_cast le
      have pp' : 0≤d k := by exact_mod_cast pp
      exact ⟨by simpa only [Sum.elim_inl] using (by omega : -(2:ℤ)^(p-1)≤d k),le'.trans_lt lim⟩
    | inr k =>
      have sub := pow_le_pow_right₀ (show (1:ℤ)≤2 by decide) (show r≤b+r by omega)
      exact ⟨(neg_nonpos.mpr hp.le).trans (by simp),sub.trans_lt lim⟩
  · rw [diagonal_apply_ne _ eq]
    exact ⟨neg_nonpos.mpr hp.le,hp⟩

theorem join_eq (d f : Fin m → ℤ) :
    flat (scaling q (weight m a r) d)*flat (scaling q (weight m a r) f) =
      flat (scaling q (weight m a (r+1)) (d*f)) := by
  rw [scale_mul,show weight m a (r+1)=weight m a r+weight m a r by
    unfold weight;rw [pow_succ];ring]

end
end XYSort.RAM.FP.WLS.Tree
end

-- Solutions.WLSPlan
section
namespace XYSort.RAM.FP.WLS.Tree
open Stack MS Matrix Projection NormalSolve
noncomputable section
namespace Plan
def width (D : Plan) (r : ℕ) := D.L*D.prec r

def child (D : Plan) (b : ℕ) (right : Bool) := b+offset right*D.span

def Cell (D : Plan) (r b j : ℕ) := (D.board r b).grid b j

def Stored (D : Plan) (r b j : ℕ) (s : Data) (M : SquareZ D.L) :=
  (D.Cell r b j).Holds s (D.prec r) M

def Values (D : Plan) (r b : ℕ) (s : Data) (d : Fin D.m → ℤ) :=
  D.Stored r b 1 s (flat (scaling D.q (weight D.m D.a r) d))

def Within (D : Plan) (s z : Data) (b : ℕ) :=
  Stable s z 159 ∧ ∀ i, i<b ∨ D.limit ≤ i → z.mem i=s.mem i

def System (D : Plan) (n : ℕ) (s : Data) :=
  Base n s ∧ s.reg 123=2 ∧ s.reg 160=D.table ∧ s.reg 161=D.span

def State (D : Plan) (n r b tag : ℕ) (flag : Bool) (s : Data) :=
  D.System n s ∧ Cursor s ⟨tag,b,2^r⟩ ∧ s.reg 138=flag.toNat

variable {D : Plan} {n r b j R t a : ℕ} {s z v : Data} {flag : Bool} {right : Bool}
  {M : SquareZ D.L}
theorem root (D : Plan) : D.Valid D.height D.start := ⟨le_rfl,le_rfl,le_rfl⟩

theorem Valid.limit (h : D.Valid r b) : b+D.span≤D.limit := by have := h.2.2;omega

theorem Valid.next (h : D.Valid (r+1) b) (right : Bool) :
    D.Valid r (D.child b right) := by
  obtain ⟨r₀,lo,hi⟩ := h
  rw [Nat.mul_add,Nat.add_mul] at hi
  cases right <;> simp only [Valid,child,offset,Bool.false_eq_true,if_false,if_true] <;> omega

theorem State.at (h : D.State n r b t flag s) : Branches.At s t :=
  ⟨h.1.1.2.1,h.1.1.2.2,h.2.1.1,h.1.2.1⟩

theorem Within.trans (h : D.Within s v b) (k : D.Within v z a) (le : b≤a) :
    D.Within s z b :=
  ⟨fun _ hi => (k.1 _ hi).trans (h.1 _ hi),fun i hi => (k.2 _ (by omega)).trans (h.2 _ hi)⟩

theorem Within.link (h : D.Within s z (b+3)) {link : Link} (save : Saved s b link) :
    Saved z b link := by
  unfold Saved
  rw [h.2 _ (by omega),h.2 (b+1) (by omega),h.2 (b+2) (by omega)]
  exact save

theorem Within.holds (h : D.Within s z a) (room : D.Room R) (valid : D.Valid r b)
    (le : b+D.span≤a) (hj : j≤8) (arr : D.Stored r b j s M) :
    D.Stored r b j z M := by
  have basis := room.fits _ _ valid
  have slot := basis.row j hj le_rfl le_rfl
  intro i l k hk
  have top := (slot.below basis i l).trans basis.space
  change (D.Cell r b j).atCell i l+D.prec r≤b+D.span at top
  change z.mem ((D.Cell r b j).atCell i l+k)=_
  rw [h.2 _ (by omega)]
  exact arr i l k hk

theorem Within.of_keep (valid : D.Valid r b)
    (keep : (D.board r b).Keep s z (b+3)) : D.Within s z (b+3) :=
  ⟨fun _ hj => keep.1 _ (by omega),fun i hi => keep.2 i (by
    change i<b+3 ∨ b+D.span ≤ i
    have := valid.limit;omega)⟩

theorem Room.prec (room : D.Room R) (valid : D.Valid r b) : 8*D.level r+16≤D.prec r :=
  (room.fits _ _ valid).fixed.2.2.1

theorem level_pos (D : Plan) (r : ℕ) : 0<D.level r := by
  unfold level ibits Schur.dyadicBits extra;omega

theorem level_succ (D : Plan) (r : ℕ) :
    2*(grid D.m D.a (r+1)+1+weight D.m D.a r)≤D.level (r+1) ∧
    grid D.m D.a r<D.level (r+1) := mid_width _ _ _ _

theorem widths (D : Plan) (r : ℕ) : 2^r+weight D.m D.a r+2≤8*D.level r+16 ∧
    2*grid D.m D.a r+3≤8*D.level r+16 := by
  cases r with
  | zero =>
    have h := D.level_succ 0
    rw [show D.level 1=D.level 0 by rfl] at h
    omega
  | succ r =>
    have h := D.level_succ r
    have g : 2^r≤grid D.m D.a (r+1) := by unfold grid bits entryBits;rw [pow_succ];omega
    rw [show weight D.m D.a (r+1)=weight D.m D.a r*2 by unfold weight;rw [pow_succ];ring,pow_succ]
    omega

theorem Room.factors (room : D.Room R) (valid : D.Valid r b)
    {d : Fin D.m → ℤ} (hd : Bounded (2^r) (vec (weight D.m D.a r) d)) :
    ∀ i j, Fits (D.prec r) (flat (scaling D.q (weight D.m D.a r) d) i j) :=
  factor_fits hd ((D.widths r).1.trans (room.prec valid))

end Plan
end
end XYSort.RAM.FP.WLS.Tree
end

-- Solutions.WLSSchedule
section
namespace XYSort.RAM.FP.WLS.Tree
open Stack MS Matrix Projection NormalSolve
noncomputable section
namespace Plan
def Immutable (D : Plan) (I : Data → Prop) :=
  ∀ s z, D.Within s z D.start → I s → I z

def Down (D : Plan) (n r b : ℕ) (right : Bool) (flag : Bool) (Q : AugZ D.m D.q) (z : Data) :=
  let pos := D.child b right
  D.State n r pos 0 flag z ∧ Saved z pos ⟨tag right,b,2^(r+1)⟩ ∧ D.Stored r pos 0 z (flat Q)

def Exit (D : Plan) (n r b : ℕ) (link : Link) (res : Bool × (Fin D.m → ℤ)) (z : Data) :=
  D.System n z ∧ Cursor z link ∧ z.reg 138=res.1.toNat ∧ D.Values r b z res.2

structure Implements (D : Plan) (I : Data → Prop) (B : Branches) (T : Cost)
    (P : Program) {n : ℕ} (X Y : Fin n → ℝ) : Prop where
  leaf : ∀ {s b flag link} {Q : AugZ D.m D.q},
    D.Valid 0 b → I s → D.State n 0 b 0 flag s → Saved s b link → link.fits (radix P n) →
    D.Stored 0 b 0 s (flat Q) → GainRange D.a (grid D.m D.a 0) Q →
    ∃ z, Timed P X Y B.leaf s z T.leaf ∧ D.Within s z (b+3) ∧
      D.Exit n 0 b link (stepZ D.a (grid D.m D.a 0) D.H flag Q) z
  push : ∀ {s b r flag} {Q : AugZ D.m D.q},
    D.Valid (r+1) b → I s → D.State n (r+1) b 0 flag s →
    D.Stored (r+1) b 0 s (flat Q) → Small (grid D.m D.a r) (flat (low D.a r Q)) →
    ∃ z, Timed P X Y B.push s z (T.left r) ∧ D.Within s z (b+3) ∧
      D.Stored (r+1) b 0 z (flat Q) ∧ D.Down n r b false flag (low D.a r Q) z
  right : ∀ {s b r flag} {Q : AugZ D.m D.q} {d : Fin D.m → ℤ}
      {F : Fin D.m → Fin D.q → ℝ} {w : Vec D.m},
    D.Valid (r+1) b → I s → D.State n (r+1) b 1 flag s →
    D.Stored (r+1) b 0 s (flat Q) → D.Values r (D.child b false) s d →
    Close F D.a (r+1) Q w → Bounded (2^r) (vec (weight D.m D.a r) d) →
    Small (grid D.m D.a r) (flat (mid D.a r Q d)) →
    ∃ z, Timed P X Y B.right s z (T.right r) ∧ D.Within s z (b+3) ∧
      D.Values r (D.child b false) z d ∧ D.Down n r b true flag (mid D.a r Q d) z
  join : ∀ {s b r flag link} {d e : Fin D.m → ℤ},
    D.Valid (r+1) b → I s → D.State n (r+1) b 2 flag s → Saved s b link → link.fits (radix P n) →
    D.Values r (D.child b false) s d → D.Values r (D.child b true) s e →
    Bounded (2^r) (vec (weight D.m D.a r) d) → Bounded (2^r) (vec (weight D.m D.a r) e) →
    ∃ z, Timed P X Y B.join s z (T.join r) ∧ D.Within s z (b+3) ∧
      D.Exit n (r+1) b link (flag,d*e) z

variable {D : Plan} {I : Data → Prop} {B : Branches} {T : Cost} {n r b R : ℕ}
  {P : Program} {X Y : Fin n → ℝ} {s z : Data} {link : Link} {flag : Bool}
theorem Room.span (room : D.Room R) : 3<D.span := by
  have h := room.fits _ _ D.root
  have := h.fixed.step
  have := h.ten
  have space : D.start+D.scratch≤D.start+D.span := h.space
  simp only [board] at *
  omega

theorem Room.fits_link (room : D.Room R) (valid : D.Valid (r+1) b) (right : Bool) :
    Link.fits ⟨tag right,b,2^(r+1)⟩ R := by
  have t := (Nat.pow_le_pow_right (by decide : 0<2) valid.1).trans_lt room.clock
  have h := valid.limit.trans_lt room.top
  have := room.span
  unfold Link.fits tag
  split <;> dsimp <;> omega

theorem Immutable.next (hi : D.Immutable I) (valid : D.Valid r b) (h : D.Within s z (b+3))
    (start : I s) : I z :=
  hi _ _ ⟨h.1,fun _ t => h.2 _ (by have := valid.2.1;omega)⟩ start

set_option maxHeartbeats 1600000 in
theorem schedule (room : D.Room (radix P n)) (hi : D.Immutable I)
    (machine : D.Implements I B T P X Y)
    (F : Fin D.m → Fin D.q → ℝ) (w : Vec D.m) (Q : AugZ D.m D.q)
    (valid : D.Valid r b) (env : I s) (state : D.State n r b 0 flag s)
    (saved : Saved s b link) (fit : link.fits (radix P n))
    (arr : D.Stored r b 0 s (flat Q)) (hw : Positive w) (close : Close F D.a r Q w) :
    ∃ z, Advance P X Y B.loop s z (T.time r) ∧ D.Within s z (b+3) ∧
      D.Exit n r b link (executeZ D.a D.H r flag Q) z := by
  induction r generalizing s b flag link w Q with
  | zero =>
    obtain ⟨z,ez,stay,out⟩ := machine.leaf valid env state saved fit arr (close.gains room.numeric)
    exact ⟨z,B.leaf_step state.at state.2.1.2.2 ez,stay,out⟩
  | succ r ih =>
    let L := D.child b false
    let R := D.child b true
    let U := low D.a r Q
    let f := executeZ D.a D.H r flag U
    let V := mid D.a r Q f.2
    let g := executeZ D.a D.H r f.1 V
    have one : 1<s.reg 122 := by
      rw [state.2.1.2.2]
      exact one_lt_pow₀ (by decide) (by omega)
    have left : Close F D.a r U w := close.low_ok room.numeric
    have lbound : Bounded (2^r) (vec (weight D.m D.a r) f.2) := left.bound room.numeric hw flag
    have good := hw.mul lbound.positive
    have right : Close F D.a r V (w*vec (weight D.m D.a r) f.2) :=
      close.mid_ok room.numeric hw lbound
    have rbound : Bounded (2^r) (vec (weight D.m D.a r) g.2) := right.bound room.numeric good f.1
    obtain ⟨s₁,e₁,f₁,q₁,st₁,sl₁,u₁⟩ := machine.push valid env state arr left.small
    have a₁ := B.push_step state.at one e₁
    obtain ⟨s₂,e₂,f₂,sy₂,cu₂,fl₂,d₂⟩ := ih w U (valid.next false) (hi.next valid f₁ env)
      st₁ sl₁ (room.fits_link valid false) u₁ hw left
    have st₂ : D.State n (r+1) b 1 f.1 s₂ := ⟨sy₂,cu₂,fl₂⟩
    have hl : b+D.span≤L := by unfold L child;change b+D.span≤b+2*D.span;omega
    have hr : L+D.span≤R := by unfold L R child;change b+2*D.span+D.span≤b+4*D.span;omega
    have q₂ := f₂.holds room valid (by change b+D.span≤L+3;omega) (by decide) q₁
    have lo := f₁.trans f₂ (by change b+3≤L+3;omega)
    obtain ⟨s₃,e₃,f₃,d₃,st₃,sl₃,v₃⟩ := machine.right valid (hi.next valid lo env) st₂
      q₂ d₂ close lbound right.small
    have a₃ := B.right_step st₂.at e₃
    have lo' := lo.trans f₃ le_rfl
    obtain ⟨s₄,e₄,f₄,sy₄,cu₄,fl₄,d₄⟩ := ih _ V (valid.next true) (hi.next valid lo' env)
      st₃ sl₃ (room.fits_link valid true) v₃ good right
    have st₄ : D.State n (r+1) b 2 g.1 s₄ := ⟨sy₄,cu₄,fl₄⟩
    have keep := lo'.trans f₄ (by change b+3≤R+3;omega)
    have d₅ : D.Values r L s₄ f.2 := f₄.holds room (valid.next false)
      (by change L+D.span≤R+3;omega) (by decide) d₃
    obtain ⟨z,ez,fz,out⟩ := machine.join valid (hi.next valid keep env) st₄ (keep.link saved)
      fit d₅ d₄ lbound rbound
    have last := B.join_step st₄.at ez
    exact ⟨z,(((a₁.trans e₂).trans a₃).trans e₄).trans last,keep.trans fz le_rfl,out⟩

end Plan
end
end XYSort.RAM.FP.WLS.Tree
end

-- Solutions.WLSLinks
section
namespace XYSort.RAM.FP.WLS.Tree.Plan
open Stack MS Matrix Projection
noncomputable section
variable {D : Plan} {n r b t R : ℕ} {s z v : Data} {flag : Bool} {link : Link}
structure Wires (D : Plan) (n r b : ℕ) (flag : Bool) (s : Data) : Prop where
  base : Base n s
  pos : s.reg 150=b
  steps : s.reg 151=2^r
  table : s.reg 160=D.table
  span : s.reg 161=D.span
  stop : s.reg 138=flag.toNat

theorem Wires.keep (h : D.Wires n r b flag s) (st : Stable s z 139)
    {done : Bool} (stop : z.reg 138=done.toNat) : D.Wires n r b done z :=
  ⟨FM.base_keep h.base st,(st _ (by decide)).trans h.pos,(st _ (by decide)).trans h.steps,
    (st _ (by decide)).trans h.table,(st _ (by decide)).trans h.span,stop⟩

theorem Wires.move (h : D.Wires n r b flag s) (st : Stable s z 131) : D.Wires n r b flag z :=
  h.keep (fun _ _ => st _ (by omega)) ((st _ (by decide)).trans h.stop)

def restoreOps : List Prim :=
  [.bin 121 .add 150 9,.bin 122 .add 151 9,.const 123 2,.bin 127 .add 161 9]

def close := Cmd.seq (straight restoreOps) pop

def call (right : Bool) := Cmd.seq (straight restoreOps) (descend right)

theorem close_clean : Clean close := ⟨rfl,rfl⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem restore_correct (room : D.Room (radix P n)) (valid : D.Valid r b)
    (h : D.Wires n r b flag s) :
    ∃ z, Timed P X Y (straight restoreOps) s z 4 ∧ Stable s z 127 ∧ z.mem=s.mem ∧
      D.System n z ∧ z.reg 121=b ∧ z.reg 122=2^r ∧ z.reg 127=D.span := by
  have lt := valid.limit.trans_lt room.top
  have low := room.span
  have steps := (Nat.pow_le_pow_right (by decide : 0<2) valid.1).trans_lt room.clock
  let z := calculate P X Y tape s restoreOps
  have ez : Exec P X Y tape (straight restoreOps) s 4 z := straight_exec _ _ _ _ _ _
  have st : Stable s z 127 := by
    intro i hi
    simp only [z,restoreOps,calculate,Prim.eval,Data.write,if_neg (show i≠121 by omega),
      if_neg (show i≠122 by omega),if_neg (show i≠123 by omega),if_neg (show i≠127 by omega)]
  refine ⟨z,timed_of rfl ez le_rfl,st,rfl,⟨FM.base_keep h.base st,?_,h.table,h.span⟩,?_⟩
  all_goals simp [z,restoreOps,calculate,Prim.eval,Data.write,Op.eval,h.pos,h.steps,h.span,h.base.2.2,
    Nat.mod_eq_of_lt (show 2<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
    Nat.mod_eq_of_lt steps,Nat.mod_eq_of_lt (show D.span<radix P n by omega)]

include tape in
theorem close_correct {d : Fin D.m → ℤ} (room : D.Room (radix P n)) (valid : D.Valid r b)
    (h : D.Wires n r b flag s) (saved : Saved s b link) (fit : link.fits (radix P n))
    (vals : D.Values r b s d) :
    ∃ z, Timed P X Y close s z 9 ∧ D.Within s z (b+3) ∧ D.Exit n r b link (flag,d) z := by
  obtain ⟨v,ev,sv,mv,base,p,_,_⟩ := restore_correct P X Y tape s room valid h
  have lim := valid.limit.trans_lt room.top
  have := room.span
  obtain ⟨z,ez,sz,mz,cur⟩ := pop_correct P X Y tape v base.1 p (by omega)
    (by unfold Saved;rw [mv];exact saved) fit
  have st : Stable s z 127 := fun _ hi => (sz _ (by omega)).trans (sv _ hi)
  have mem := mz.trans mv
  exact ⟨z,ev.seq ez,⟨fun _ _ => st _ (by omega),fun _ _ => congrFun mem _⟩,
    ⟨FM.base_keep h.base st,(sz _ (by decide)).trans base.2.1,
      (st _ (by decide)).trans h.table,(st _ (by decide)).trans h.span⟩,cur,
    (st _ (by decide)).trans h.stop,Stack.carry s mem vals⟩

include tape in
theorem call_correct (right : Bool) {Q : AugZ D.m D.q}
    (room : D.Room (radix P n)) (valid : D.Valid (r+1) b)
    (h : D.Wires n (r+1) b flag s) (arr : D.Stored r (D.child b right) 0 s (flat Q)) :
    ∃ z, Timed P X Y (call right) s z 17 ∧ D.Within s z (D.child b right) ∧
      D.Down n r b right flag Q z := by
  obtain ⟨v,ev,sv,mv,base,p,t,d⟩ := restore_correct P X Y tape s room valid h
  have lim := (valid.next right).limit
  have := room.span
  have := room.top
  have steps := (Nat.pow_le_pow_right (by decide : 0<2) valid.1).trans_lt room.clock
  unfold child at lim
  obtain ⟨z,ez,sz,fz,saved,cur⟩ := descend_correct P X Y tape v right base.1 p t base.2.1 d
    (by omega) (by have := valid.limit;omega) steps
  have st : Stable s z 127 := fun _ hi => (sz _ (by omega)).trans (sv _ hi)
  have eq : order right (2^(r+1))=2^r := by
    cases right <;> simp [order,pow_succ] <;> omega
  rw [eq] at cur
  refine ⟨z,ev.seq ez,⟨fun _ _ => st _ (by omega),fun j hj =>
    (fz j (by unfold child at hj;omega)).trans (congrFun mv _)⟩,
    ⟨⟨FM.base_keep h.base st,(sz _ (by decide)).trans base.2.1,
      (st _ (by decide)).trans h.table,(st _ (by decide)).trans h.span⟩,
    cur,(st _ (by decide)).trans h.stop⟩,saved,?_⟩
  intro i j k hk
  have lo : D.child b right+3≤(D.Cell r (D.child b right) 0).atCell i j :=
    ((room.fits _ _ (valid.next right)).row 0 (by decide) le_rfl le_rfl).low_base i j
  change z.mem ((D.Cell r (D.child b right) 0).atCell i j+k)=_
  rw [fz _ (by change _<D.child b right ∨ D.child b right+3 ≤ _;omega),mv]
  exact arr i j k hk

end
end XYSort.RAM.FP.WLS.Tree.Plan
end

-- Solutions.WLSTransfer
section
namespace XYSort.RAM.FP.WLS.Tree.Plan
open Stack MS Matrix Projection
noncomputable section
variable {D : Plan} {n r b j k R : ℕ} {s z v : Data} {flag : Bool} {right : Bool}
  {M : SquareZ D.L} {Q : AugZ D.m D.q}
def dest (right : Bool) : Stack.Pins := ⟨if right then 153 else 152,149,148⟩

def src (right : Bool) : Stack.Pins := ⟨if right then 155 else 154,149,148⟩

def transferPins (right : Bool) : Emit.Pins := ⟨136,136,dest right,148⟩

def fromTwo := Emit.copy ⟨156,157,158⟩ 158

def send (right : Bool) := Cmd.seq (Emit.run (transferPins right) fromTwo) (call right)

def pull (right : Bool) (j : ℕ) := paint j (Emit.copy (src right) 148)

theorem send_clean (right : Bool) : Clean (send right) := by cases right <;> exact ⟨rfl,rfl⟩

structure Ports (D : Plan) (R r b : ℕ) (s : Data) : Prop where
  size : Reads s R 136 D.L
  child : Reads s R 148 (D.prec r)
  parent : Reads s R 158 (D.prec (r+1))
  write : ∀ side, (dest side).read s R (D.Cell r (D.child b side) 0)
  read : ∀ side, (src side).read s R (D.Cell r (D.child b side) 1)
  source : Stack.Pins.read ⟨156,157,158⟩ s R (D.Cell (r+1) b 2)

theorem Ports.move (h : D.Ports R r b s) (st : Stable s z 131) : D.Ports R r b z := by
  have keep {i x : ℕ} (hi : 131 < i) (a : Reads s R i x) : Reads z R i x :=
    ⟨a.1,(st _ (by omega)).trans a.2.1,a.2.2⟩
  refine ⟨keep (by decide) h.size,keep (by decide) h.child,keep (by decide) h.parent,?_,?_,
    keep (by decide) h.source.1,keep (by decide) h.source.2.1,keep (by decide) h.source.2.2⟩
  · intro side
    exact ⟨keep (by cases side <;> decide) (h.write side).1,keep (by cases side <;> decide)
      (h.write side).2.1,keep (by cases side <;> decide) (h.write side).2.2⟩
  · intro side
    exact ⟨keep (by cases side <;> decide) (h.read side).1,keep (by cases side <;> decide)
      (h.read side).2.1,keep (by cases side <;> decide) (h.read side).2.2⟩

theorem child_far (D : Plan) (b : ℕ) (side : Bool) : b+D.span≤D.child b side := by
  cases side <;> simp only [child,offset,if_true,if_false,Bool.false_eq_true] <;> omega

theorem Room.low (room : D.Room R) (valid : D.Valid r b) (hj : j≤8)
    (i k : Fin D.L) : b+3≤(D.Cell r b j).atCell i k :=
  ((room.fits _ _ valid).row j hj le_rfl le_rfl).low_base i k

theorem Room.high (room : D.Room R) (valid : D.Valid r b) (hj : j≤8)
    (i k : Fin D.L) : (D.Cell r b j).atCell i k+D.prec r≤b+D.span := by
  have h := room.fits _ _ valid
  exact (((h.row j hj le_rfl le_rfl).below h) i k).trans h.space

theorem Room.paint (room : D.Room R) (valid : D.Valid r b) (hj : j≤8) :
    Emit.Room (D.Cell r b j) D.L D.L (D.prec r) R := by
  have h := room.fits _ _ valid
  have slot := h.row j hj le_rfl le_rfl
  refine ⟨Nat.mul_pos (Nat.mul_pos h.pos h.pos) h.fixed.qpos,?_,slot.fits h,slot.free⟩
  have step := h.fixed.step
  have cap := h.sizes.2.2.2.2.2.1
  change 3+D.L*D.L*D.prec r+12*D.prec r+3*(D.board r b).B+2*((2*D.K)*(2*D.K))≤D.step at step
  change D.step<R at cap
  omega

theorem Room.apart (room : D.Room R) (valid : D.Valid (r+1) b)
    (right : Bool) (hj : j≤8) (hk : k≤8) :
    Emit.Away (D.Cell (r+1) b j) (D.Cell r (D.child b right) k)
      D.L D.L (D.prec (r+1)) (D.prec r) := by
  intro i l i' l'
  have := room.high valid hj i l
  have := room.low (valid.next right) hk i' l'
  have := D.child_far b right
  left;omega

theorem Room.retain (room : D.Room R) (valid : D.Valid (r+1) b)
    {t : ℕ} (stay : (D.board (r+1) b).Keep s z t)
    (arr : D.Stored r (D.child b right) j s M) (hj : j≤8) :
    D.Stored r (D.child b right) j z M := by
  intro i l k hk
  have lo := room.low (valid.next right) hj i l
  have := D.child_far b right
  change z.mem ((D.Cell r (D.child b right) j).atCell i l+k)=_
  rw [stay.2 _ (Or.inr (by change b+D.span ≤ _;omega))]
  exact arr i l k hk

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem send_correct (right : Bool) (room : D.Room (radix P n)) (valid : D.Valid (r+1) b)
    (wires : D.Wires n (r+1) b flag s) (ports : D.Ports (radix P n) r b s)
    (arr : D.Stored (r+1) b 2 s (flat Q)) (small : Small (grid D.m D.a r) (flat Q)) :
    ∃ z, Timed P X Y (send right) s z (D.sendTime r) ∧
      D.Within s z (D.child b right) ∧ D.Down n r b right flag Q z := by
  let pos := D.child b right
  have h := room.fits _ _ valid
  have fit (_ : D.prec (r+1)<D.prec r) (i j) : Fits (D.prec (r+1)) (flat Q i j) :=
    (small i j).widen (by have := room.prec valid;have := D.level_succ r;omega)
  have inRoom := room.paint valid (by decide : 2≤8)
  have outRoom := room.paint (valid.next right) (by decide : 0≤8)
  have spec := Emit.copy_spec P X Y tape s wires.base h.fixed.qpos ports.parent ports.source
    inRoom.fits (room.apart valid right (by decide : 2≤8) (by decide : 0≤8)) arr fit
  obtain ⟨v,ev,sv,fv,out⟩ := Emit.run_correct (c:=fromTwo) P X Y tape s (transferPins right)
    wires.base ⟨ports.size,ports.size,ports.write right,ports.child⟩ outRoom ⟨rfl,rfl⟩ spec
  have f : D.Within s v pos := by
    refine ⟨fun _ _ => sv _ (by omega),?_⟩
    intro i hi
    apply fv
    intro j k
    have lo : pos+3≤(D.Cell r pos 0).atCell j k := room.low (valid.next right) (by decide) j k
    have up : (D.Cell r pos 0).atCell j k+D.prec r≤D.limit :=
      (room.high (valid.next right) (by decide) j k).trans (valid.next right).limit
    change i<(D.Cell r pos 0).atCell j k ∨ (D.Cell r pos 0).atCell j k+D.prec r ≤ i
    omega
  obtain ⟨z,ez,fz,d⟩ := call_correct P X Y tape v right room valid
    (wires.move (fun _ _ => sv _ (by omega))) out
  exact ⟨z,ev.seq ez,f.trans fz le_rfl,d⟩

include tape in
theorem pull_correct (right : Bool) (j : ℕ) (hj : j≤8) {d : Fin D.m → ℤ}
    (room : D.Room (radix P n)) (valid : D.Valid (r+1) b)
    (board : Board (D.board (r+1) b) (radix P n) n b D.L s) (ports : D.Ports (radix P n) r b s)
    (arr : D.Values r (D.child b right) s d) (hd : Bounded (2^r) (vec (weight D.m D.a r) d)) :
    ∃ z, Timed P X Y (pull right j) s z (paintTime (D.board (r+1) b) D.L) ∧
      Write (D.board (r+1) b) (radix P n) n b D.L j s z ∧
      D.Stored (r+1) b j z (flat (scaling D.q (weight D.m D.a r) d)) := by
  have h := room.fits _ _ (valid.next right)
  have away := room.apart valid right hj (by decide : 1≤8)
  have spec := Emit.copy_spec P X Y tape s board.bank.base h.fixed.qpos ports.child
    (ports.read right) (room.paint (valid.next right) (by decide : 1≤8)).fits
    (g:=D.Cell (r+1) b j) (p:=D.prec (r+1)) (fun i k i' k' => Or.symm (away i' k' i k))
    (M:=flat (scaling D.q (weight D.m D.a r) d)) arr (fun _ => room.factors (valid.next right) hd)
  exact paint_correct (c:=Emit.copy (src right) 148) P X Y tape s board j hj
    (by cases right <;> exact ⟨rfl,rfl⟩) spec

end
end XYSort.RAM.FP.WLS.Tree.Plan
end

-- Solutions.WLSBranches
section
namespace XYSort.RAM.FP.WLS.Tree.Plan
open Stack MS Matrix Projection
noncomputable section
variable {D : Plan} {n r b R : ℕ} {s z : Data} {flag : Bool} {Q : AugZ D.m D.q}
  {link : Link} {d e : Fin D.m → ℤ}
def shiftFirst (D : Plan) (r : ℕ) := grid D.m D.a (r+1)

def shiftMiddle (D : Plan) (r : ℕ) :=
  total (D.level (r+1)) (grid D.m D.a (r+1)) (weight D.m D.a r)

def shiftLeaf (D : Plan) := factorBits D.m D.a + (grid D.m D.a 0-D.a)

structure LeafRegs (D : Plan) (R n b : ℕ) (flag : Bool) (s : Data) : Prop where
  board : Board (D.board 0 b) R n b D.L s
  wires : D.Wires n 0 b flag s
  full : s.reg 136=D.L
  rows : s.reg 144=D.m
  thresh : s.reg 137=2*D.H
  args : LeafArgs s R D.m D.a (grid D.m D.a 0)
  shift : Shift (D.board 0 b) s D.shiftLeaf (factorBits D.m D.a)

structure NodeRegs (D : Plan) (R n r b : ℕ) (flag right : Bool) (s : Data) : Prop where
  board : Board (D.board (r+1) b) R n b D.L s
  wires : D.Wires n (r+1) b flag s
  ports : D.Ports R r b s
  factors : Factors (D.board (r+1) b) (grid D.m D.a (r+1)) (weight D.m D.a r) s
  shift : Shift (D.board (r+1) b) s (if right then D.shiftMiddle r else D.shiftFirst r) (grid D.m D.a r)

def leafStep (S : Fast.Scheme) (K : ℕ) := Cmd.seq (leafNode S K) close

def leftStep := Cmd.seq (paint 1 (Emit.copy (rowPins 110) 124))
  (.seq (shiftPins.run .shift) (send false))

def rightStep (S : Fast.Scheme) (K : ℕ) := Cmd.seq (pull false 1)
  (.seq scales (.seq (update S K) (send true)))

def joinStep (S : Fast.Scheme) (K : ℕ) := Cmd.seq (pull false 0)
  (.seq (pull true 1) (.seq ((prodPins 0 1 1 false false).run S K) close))

theorem leafStep_clean (S : Fast.Scheme) (K : ℕ) : Clean (leafStep S K) :=
  (leafNode_clean _ _).seq close_clean

theorem leftStep_clean : Clean leftStep := ⟨rfl,rfl⟩

theorem rightStep_clean (S : Fast.Scheme) (K : ℕ) : Clean (rightStep S K) :=
  Clean.seq ⟨rfl,rfl⟩ (scales_clean.seq ((update_clean _ _).seq (send_clean _)))

theorem joinStep_clean (S : Fast.Scheme) (K : ℕ) : Clean (joinStep S K) :=
  Clean.seq ⟨rfl,rfl⟩ (Clean.seq ⟨rfl,rfl⟩ (Clean.seq (Clean.seq ⟨rfl,rfl⟩ (mul_clean S K)) close_clean))

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem do_leaf (room : D.Room (radix P n)) (valid : D.Valid 0 b)
    (h : D.LeafRegs (radix P n) n b flag s) (saved : Saved s b link) (fit : link.fits (radix P n))
    (arr : D.Stored 0 b 0 s (flat Q)) (ok : GainRange D.a (grid D.m D.a 0) Q) :
    ∃ z, Timed P X Y (leafStep D.S D.K) s z D.leafCost ∧ D.Within s z (b+3) ∧
      D.Exit n 0 b link (stepZ D.a (grid D.m D.a 0) D.H flag Q) z := by
  have wide : 2*factorBits D.m D.a+3+(grid D.m D.a 0-D.a)≤D.prec 0 := by
    have a := D.level_succ 0
    rw [show D.level 1=D.level 0 by rfl,weight,pow_zero,mul_one] at a
    have := room.prec valid
    omega
  obtain ⟨v,ev,fv,st,vals⟩ := leafNode_correct P X Y tape s h.board arr (D.level_pos 0)
    room.numeric.hm h.full h.rows h.args h.shift (by unfold grid entryBits bits;omega)
    wide ok h.thresh h.wires.stop room.numeric.hp room.count
  have stay : D.Within s v (b+3) := ⟨fun _ _ => fv.1 _ (by omega),fun i hi =>
    fv.2 _ (by change i<b+3 ∨ b+D.span ≤ i;have := valid.limit;omega)⟩
  obtain ⟨z,ez,fz,out⟩ := close_correct P X Y tape v room valid (h.wires.keep fv.1 st)
    (stay.link saved) fit (d:=(stepZ D.a (grid D.m D.a 0) D.H flag Q).2)
    (by unfold Values weight;rw [pow_zero,mul_one];exact vals)
  exact ⟨z,ev.seq ez,stay.trans fz le_rfl,out⟩

include tape in
theorem do_left (room : D.Room (radix P n)) (valid : D.Valid (r+1) b)
    (h : D.NodeRegs (radix P n) n r b flag false s)
    (arr : D.Stored (r+1) b 0 s (flat Q)) (small : Small (grid D.m D.a r) (flat (low D.a r Q))) :
    ∃ z, Timed P X Y leftStep s z (D.leftCost r) ∧ D.Within s z (b+3) ∧
      D.Stored (r+1) b 0 z (flat Q) ∧ D.Down n r b false flag (low D.a r Q) z := by
  have I := h.board.cell 0 (by decide)
  have J := h.board.cell 1 (by decide)
  have spec := Emit.copy_spec P X Y tape s h.wires.base h.board.room.fixed.qpos h.board.bank.total
    (h.board.bank.row 0 (by decide)) (I.fits h.board.room)
    (g:=(D.board (r+1) b).grid b 1) (p:=D.prec (r+1))
    (I.disjoint J (by decide)) (M:=flat Q) arr (fun lt => (lt_irrefl _ lt).elim)
  obtain ⟨v,ev,fv,a⟩ := paint_correct (c:=Emit.copy (rowPins 110) 124) P X Y tape s h.board
    1 (by decide) ⟨rfl,rfl⟩ spec
  have wide : 2*grid D.m D.a r+3+(grid D.m D.a (r+1)-grid D.m D.a r)≤D.prec (r+1) := by
    have := room.prec valid
    have := D.level_succ r
    omega
  have drop := grid_lt D.m D.a r
  obtain ⟨w,ew,fw,out⟩ := final_shift P X Y tape v fv.after (h.shift.keep fv.loc.keep.1)
    drop wide a small
  have q := fw.other (by decide : 0≤8) (by decide) (fv.other (by decide) (by decide) arr)
  have keep := (fv.loc.trans fw.loc le_rfl).keep
  obtain ⟨z,ez,fz,down⟩ := send_correct (Q:=low D.a r Q) P X Y tape w false room valid
    (h.wires.move keep.1) (h.ports.move keep.1) out small
  have far := D.child_far b false
  exact ⟨z,ev.seq (ew.seq ez),(Within.of_keep valid keep).trans fz
    (by have := room.span;omega),fz.holds room valid far (by decide) q,down⟩

end
end XYSort.RAM.FP.WLS.Tree.Plan
end

-- Solutions.WLSMidpoint
section
namespace XYSort.RAM.FP.WLS.Tree.Plan
open Stack MS Matrix Projection
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {D : Plan} {n r b R : ℕ} {s z : Data} {flag : Bool} {Q : AugZ D.m D.q}
  {link : Link} {d e : Fin D.m → ℤ}
variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem clock_same (D : Plan) (r b k l : ℕ) :
    treeTime (D.board r b) k l = treeTime (D.board r 0) k l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [treeTime,treeTime]
    split
    · rfl
    · rw [ih,ih];rfl

theorem update_same (D : Plan) (r b l : ℕ) :
    updateTime (D.board r b) l = updateTime (D.board r 0) l := by
  unfold updateTime invertTime runtime
  rw [clock_same];rfl

include tape in
theorem do_right {F : Fin D.m → Fin D.q → ℝ} {w : Vec D.m}
    (room : D.Room (radix P n)) (valid : D.Valid (r+1) b)
    (h : D.NodeRegs (radix P n) n r b flag true s)
    (arr : D.Stored (r+1) b 0 s (flat Q)) (vals : D.Values r (D.child b false) s d)
    (near : Close F D.a (r+1) Q w) (hd : Bounded (2^r) (vec (weight D.m D.a r) d))
    (small : Small (grid D.m D.a r) (flat (mid D.a r Q d))) :
    ∃ z, Timed P X Y (rightStep D.S D.K) s z (D.rightCost r) ∧ D.Within s z (b+3) ∧
      D.Values r (D.child b false) z d ∧ D.Down n r b true flag (mid D.a r Q d) z := by
  obtain ⟨v,ev,fv,z₁⟩ := pull_correct P X Y tape s false 1 (by decide) room valid h.board
    h.ports vals hd
  have q₁ := fv.other (by decide : 0≤8) (by decide) arr
  have args : Factors (D.board (r+1) b) (grid D.m D.a (r+1)) (weight D.m D.a r) v :=
    ⟨(fv.ch.stable _ (by decide)).trans h.factors.1,
      (fv.ch.stable _ (by decide)).trans h.factors.2⟩
  obtain ⟨u,eu,fu,bu,data⟩ := scales_correct P X Y tape v fv.after args q₁ z₁
  have l := (fv.loc.trans fu le_rfl).keep
  have sh := h.shift.keep l.1
  have close : ‖decode (grid D.m D.a (r+1)) Q-NormalSolve.projection F w‖≤
      tol (bits D.a (2^r)+8*2^r+6) := by
    apply near.trans
    apply tol_anti
    rw [pow_succ']
    exact (split_budget _ _ _ (Nat.two_pow_pos _) (by omega)).2
  obtain ⟨y,ey,fy,out,_⟩ := verified_update (e:=D.a) (j:=bits D.a (2^r)) (h:=2^r)
    P X Y tape u bu sh data F w room.numeric.hm room.numeric.hq rfl
    (D.level_succ r).1 (D.level_succ r).2 hd close
  rw [update_same] at ey
  have keep := l.trans fy le_rfl
  have saved : D.Values r (D.child b false) y d := room.retain valid keep vals (by decide)
  obtain ⟨z,ez,fz,down⟩ := send_correct (Q:=mid D.a r Q d) P X Y tape y true room valid
    (h.wires.move keep.1) (h.ports.move keep.1) out small
  have far : D.child b false+D.span≤D.child b true := by
    change b+2*D.span+D.span≤b+4*D.span;omega
  have low : b+3≤D.child b true := by have := D.child_far b true;have := room.span;omega
  exact ⟨z,ev.seq (eu.seq (ey.seq ez)),(Within.of_keep valid keep).trans fz low,
    fz.holds room (valid.next false) far (by decide) saved,down⟩

include tape in
theorem do_join (room : D.Room (radix P n)) (valid : D.Valid (r+1) b)
    (h : D.NodeRegs (radix P n) n r b flag false s)
    (saved : Saved s b link) (fit : link.fits (radix P n))
    (left : D.Values r (D.child b false) s d) (right : D.Values r (D.child b true) s e)
    (hd : Bounded (2^r) (vec (weight D.m D.a r) d))
    (he : Bounded (2^r) (vec (weight D.m D.a r) e)) :
    ∃ z, Timed P X Y (joinStep D.S D.K) s z (D.joinCost r) ∧ D.Within s z (b+3) ∧
      D.Exit n (r+1) b link (flag,d*e) z := by
  obtain ⟨v,ev,fv,x⟩ := pull_correct P X Y tape s false 0 (by decide) room valid h.board
    h.ports left hd
  have r' : D.Values r (D.child b true) v e := room.retain valid fv.loc.keep right (by decide)
  obtain ⟨u,eu,fu,y⟩ := pull_correct P X Y tape v true 1 (by decide) room valid fv.after
    (h.ports.move fv.loc.keep.1) r' he
  have x' := fu.other (by decide : 0≤8) (by decide) x
  obtain ⟨w,ew,fw,z₁⟩ := product P X Y tape u fu.after 0 1 1 false false
    (by decide) (by decide) (by decide) x' y
  change D.Stored (r+1) b 1 w (flat (scaling D.q (weight D.m D.a r) d)*
    flat (scaling D.q (weight D.m D.a r) e)) at z₁
  rw [join_eq] at z₁
  have keep := ((fv.loc.trans fu.loc le_rfl).trans fw.loc le_rfl).keep
  have stay := Within.of_keep valid keep
  obtain ⟨z,ez,fz,out⟩ := close_correct P X Y tape w room valid (h.wires.move keep.1)
    (stay.link saved) fit (d:=d*e) z₁
  exact ⟨z,ev.seq (eu.seq (ew.seq ez)),stay.trans fz le_rfl,out⟩

end
end XYSort.RAM.FP.WLS.Tree.Plan
end

-- Solutions.WLSFields
section
namespace XYSort.RAM.FP.WLS.Tree.Plan
open Stack MS
noncomputable section
def key (right : Bool) (j : ℕ) :=
  if right && (j==133 || j==134) then j+32 else j

def fieldOps (right : Bool) (i : ℕ) : List Prim :=
  [.const 3 (key right i),.bin 3 .add 2 3,.load i 3]

def fieldLoad (right : Bool) : List ℕ → Cmd
  | [] => .skip
  | i::is => .seq (straight (fieldOps right i)) (fieldLoad right is)

def beginOps : List Prim :=
  [.const 2 256,.bin 2 .mul 2 122,.bin 2 .add 160 2,.bin 150 .add 121 9,
    .bin 151 .add 122 9,.const 120 0,.bin 132 .add 121 9]

def fieldBoot (right : Bool) := Cmd.seq (straight beginOps) (fieldLoad right fields)

variable {n a R : ℕ} {s z : Data} {xs : List ℕ} {right : Bool}
theorem keys (i : ℕ) (hi : i∈fields) : 122 ≤ i ∧ i<159 ∧ i≠123 ∧ i≠132 ∧ i≠138 ∧ i≠150 ∧ i≠151 := by
  simp [fields] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem key_lt (i : ℕ) (hi : i∈fields) (right : Bool) : key right i<256 := by
  unfold key
  have := keys i hi
  split <;>omega

theorem fields_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (right : Bool) (sub : xs⊆fields) (pos : s.reg 2=a)
    (fit : a+256<radix P n) (f : ℕ → ℕ)
    (get : ∀ i∈xs, s.mem (a+key right i)=f i ∧ f i<radix P n) :
    ∃ z, Timed P X Y (fieldLoad right xs) s z (3*xs.length) ∧ z.mem=s.mem ∧
      (∀ j, j≠3 → j∉xs → z.reg j=s.reg j) ∧ ∀ i∈xs, z.reg i=f i := by
  induction xs generalizing s with
  | nil => exact ⟨s,⟨0,by simp,fun _ => .skip⟩,rfl,fun _ _ _ => rfl,by simp⟩
  | cons i is ih =>
    have hi : i∈fields := sub (by simp)
    have lo := (keys _ hi).1
    have key₀ := key_lt i hi right
    let v := calculate P X Y tape s (fieldOps right i)
    have ev : Timed P X Y (straight (fieldOps right i)) s v 3 :=
      timed_of rfl (straight_exec _ _ _ _ _ _) le_rfl
    have vr (j : ℕ) (hj : j≠3) (ne : j≠i) : v.reg j=s.reg j := by
      simp only [v,fieldOps,calculate,Prim.eval,Data.write,if_neg hj,if_neg ne]
    obtain ⟨cell,cap⟩ := get i (by simp)
    have out : v.reg i=f i := by
      simp [v,fieldOps,calculate,Prim.eval,Data.write,Op.eval,pos,cell,
        Nat.mod_eq_of_lt (show key right i<radix P n by omega),
        Nat.mod_eq_of_lt (show a+key right i<radix P n by omega),Nat.mod_eq_of_lt cap]
    obtain ⟨z,ez,mz,sz,read⟩ := ih v (fun _ h => sub (List.mem_cons_of_mem _ h))
      ((vr _ (by decide) (by omega)).trans pos) (fun _ h => get _ (List.mem_cons_of_mem _ h))
    refine ⟨z,(ev.seq ez).weaken (by rw [List.length_cons];omega),mz,?_,?_⟩
    · intro j hj ne
      simp only [List.mem_cons,not_or] at ne
      exact (sz _ hj ne.2).trans (vr j hj ne.1)
    · intro j hj
      by_cases h : j∈is
      · exact read _ h
      · have he : j=i := (List.mem_cons.mp hj).resolve_right h
        subst j
        exact (sz _ (by omega) h).trans out

def cut (D : Plan) (r : ℕ) (right : Bool) :=
  if r=0 then D.shiftLeaf-factorBits D.m D.a else
    (if right then D.shiftMiddle (r-1) else D.shiftFirst (r-1))-grid D.m D.a (r-1)

def field (D : Plan) (r : ℕ) : ℕ → ℕ
  | 122 => D.L
  | 124 => D.prec r
  | 125 => D.mult r
  | 126 => D.level r
  | 127 => D.step
  | 128 => (2*D.K)^D.mult r
  | 129 => D.zero
  | 130 => D.scratch
  | 131 => D.width r
  | 133 => D.prec r-D.cut r false
  | 134 => D.cut r false-1
  | 136 => D.L
  | 137 => 2*D.H
  | 142 => D.level r-(grid D.m D.a r+1)
  | 143 => D.level r-(grid D.m D.a r+1+weight D.m D.a (r-1)+
      (grid D.m D.a r+1+weight D.m D.a (r-1)))
  | 144 => D.m
  | 145 => (bias D.m D.a (grid D.m D.a 0)).toNat
  | 146 => (cutoff D.m D.a).toNat
  | 147 => factorBits D.m D.a
  | 148 => D.prec (r-1)
  | 149 => D.width (r-1)
  | 152 => 2*D.span+3
  | 153 => 4*D.span+3
  | 154 => 2*D.span+D.step+3
  | 155 => 4*D.span+D.step+3
  | 156 => 2*D.step+3
  | 157 => D.width r
  | 158 => D.prec r
  | 165 => D.prec r-D.cut r true
  | 166 => D.cut r true-1
  | _ => 0

def Sheet (D : Plan) (R : ℕ) (s : Data) :=
  (∀ r≤D.height, D.page r+256<D.start ∧ ∀ i<256,
    s.mem (D.page r+i)=D.field r i ∧ D.field r i<R) ∧
  ∀ r≤D.height, D.zero+D.prec r≤D.start ∧ Code s (D.prec r) D.zero 0

theorem sheet_immutable (D : Plan) (R : ℕ) : D.Immutable (D.Sheet R) := by
  intro s z stay h
  constructor
  · intro r hr
    obtain ⟨bound,row⟩ := h.1 r hr
    refine ⟨bound,fun i hi => ?_⟩
    rw [stay.2 _ (by omega)]
    exact row i hi
  · intro r hr
    obtain ⟨bound,arr⟩ := h.2 r hr
    refine ⟨bound,fun i hi => ?_⟩
    rw [stay.2 _ (by omega)]
    exact arr i hi

end
end XYSort.RAM.FP.WLS.Tree.Plan
end

-- Solutions.WLSBoot
section
namespace XYSort.RAM.FP.WLS.Tree.Plan
open Stack MS
noncomputable section
variable {D : Plan} {n r b t j R : ℕ} {s z : Data} {flag right : Bool}
def adjust : List Prim :=
  [.bin 130 .add 121 130,.bin 152 .add 121 152,.bin 153 .add 121 153,
   .bin 154 .add 121 154,.bin 155 .add 121 155,.bin 156 .add 121 156]

def boot (S : Fast.Scheme) (right : Bool) := Cmd.seq (fieldBoot right)
  (.seq (straight adjust) (Stack.prepare S))

theorem boot_clean (S : Fast.Scheme) (right : Bool) : Clean (boot S right) := by
  cases right <;> exact ⟨rfl,rfl⟩

def relocate (R b i v : ℕ) :=
  if i=130 ∨ i=152 ∨ i=153 ∨ i=154 ∨ i=155 ∨ i=156 then (b+v)%R else v

structure Loaded (D : Plan) (n r b : ℕ) (flag : Bool) (s : Data) : Prop where
  wires : D.Wires n r b flag s
  two : s.reg 123=2
  tag : s.reg 120=0
  addr : s.reg 121=b
  restore : s.reg 132=b

structure Opened (D : Plan) (R n r b : ℕ) (flag right : Bool) (s : Data) : Prop where
  board : Board (D.board r b) R n b D.L s
  wires : D.Wires n r b flag s
  read : ∀ j∈fields, s.reg j=relocate R b j (D.field r (key right j))

theorem Loaded.stay (h : D.Loaded n r b flag s) (st : ∀ j, j≠3 → j∉fields → z.reg j=s.reg j) :
    D.Loaded n r b flag z := by
  have f := h.wires
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals rw [st _ (by decide) (by decide)]
  exact f.base.1
  exact f.base.2.1
  exact f.base.2.2
  exact f.pos
  exact f.steps
  exact f.table
  exact f.span
  exact f.stop
  exact h.two
  exact h.tag
  exact h.addr
  exact h.restore

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem load_correct (right : Bool) (room : D.Room (radix P n)) (valid : D.Valid r b)
    (env : D.Sheet (radix P n) s) (state : D.State n r b t flag s) :
    ∃ z, Timed P X Y (fieldBoot right) s z (7+3*fields.length) ∧
      Stable s z 159 ∧ z.mem=s.mem ∧ D.Loaded n r b flag z ∧
      ∀ i∈fields, z.reg i=D.field r (key right i) := by
  obtain ⟨lim,get⟩ := env.1 r valid.1
  have start := valid.2.1
  have bound := valid.limit.trans_lt room.top
  have cap : D.page r+256<radix P n := by omega
  obtain ⟨⟨base,two,table,span⟩,⟨_,addr,steps⟩,stop⟩ := state
  change s.reg 121=b at addr
  change s.reg 122=2^r at steps
  have small := (Nat.pow_le_pow_right (by decide : 0<2) valid.1).trans_lt room.clock
  let v := calculate P X Y tape s beginOps
  have ev : Timed P X Y (straight beginOps) s v 7 := timed_of rfl
    (straight_exec _ _ _ _ _ _) le_rfl
  have sv (j : ℕ) (h : j≠2 ∧ j≠150 ∧ j≠151 ∧ j≠120 ∧ j≠132) : v.reg j=s.reg j := by
    simp only [v,beginOps,calculate,Prim.eval,Data.write,if_neg h.1,if_neg h.2.1,if_neg h.2.2.1,
      if_neg h.2.2.2.1,if_neg h.2.2.2.2]
  have st : Stable s v 159 := fun _ hj => sv _ (by omega)
  have fill : v.reg 2=D.page r ∧ v.reg 150=b ∧ v.reg 151=2^r ∧ v.reg 120=0 ∧ v.reg 132=b := by
    unfold page at cap ⊢
    simp [v,beginOps,calculate,Prim.eval,Data.write,Op.eval,table,steps,addr,base.2.2,
      Nat.mod_eq_of_lt (show 256<radix P n by omega),
      Nat.mod_eq_of_lt (show 256*2^r<radix P n by omega),
      Nat.mod_eq_of_lt (show D.table+256*2^r<radix P n by omega),
      Nat.mod_eq_of_lt (show b<radix P n by omega),Nat.mod_eq_of_lt small]
  have load : D.Loaded n r b flag v :=
    ⟨⟨FM.base_keep base st,fill.2.1,fill.2.2.1,table,span,stop⟩,two,fill.2.2.2.1,addr,fill.2.2.2.2⟩
  obtain ⟨z,ez,mz,sz,read⟩ := fields_correct P X Y tape v right (xs:=fields)
    (fun _ a => a) fill.1 cap (fun i => D.field r (key right i)) (fun i hi => get _ (key_lt i hi right))
  exact ⟨z,ev.seq ez,fun j hj => (sz j (by omega)
    (fun h => by have := keys j h;omega)).trans (st j hj),mz,load.stay sz,read⟩

include tape in
theorem adjust_correct (load : D.Loaded n r b flag s) :
    ∃ z, Timed P X Y (straight adjust) s z 6 ∧ Stable s z 159 ∧ z.mem=s.mem ∧
      D.Loaded n r b flag z ∧ ∀ i, z.reg i=relocate (radix P n) b i (s.reg i) := by
  let z := calculate P X Y tape s adjust
  have ez : Timed P X Y (straight adjust) s z 6 := timed_of rfl
    (straight_exec _ _ _ _ _ _) le_rfl
  have regs (i : ℕ) : z.reg i=relocate (radix P n) b i (s.reg i) := by
    simp (config := {decide:=true}) only [z,adjust,calculate,Prim.eval,Data.write,Op.eval,
      if_false,load.addr,relocate]
    split_ifs <;> subst_vars <;> first | rfl | omega
  have keep (j : ℕ) (h : j≠130 ∧ j≠152 ∧ j≠153 ∧ j≠154 ∧ j≠155 ∧ j≠156) :
      z.reg j=s.reg j := by rw [regs,relocate,if_neg (by omega)]
  refine ⟨z,ez,fun _ _ => keep _ (by omega),rfl,load.stay ?_,regs⟩
  intro j _ hj
  apply keep
  simp only [fields,List.mem_cons] at hj
  omega

include tape in
theorem boot_correct (right : Bool) (room : D.Room (radix P n)) (valid : D.Valid r b)
    (env : D.Sheet (radix P n) s) (state : D.State n r b t flag s) :
    ∃ z, Timed P X Y (boot D.S right) s z (D.bootTime r) ∧
      Stable s z 159 ∧ z.mem=s.mem ∧ D.Opened (radix P n) n r b flag right z := by
  obtain ⟨v,ev,sv,mv,lv,read⟩ := load_correct P X Y tape s right room valid env state
  obtain ⟨w,ew,sw,mw,lw,regs⟩ := adjust_correct P X Y tape v lv
  have get (i : ℕ) (hi : i∈fields) :
      w.reg i=relocate (radix P n) b i (D.field r (key right i)) := by rw [regs,read _ hi]
  have h := room.fits _ _ valid
  have scratch : w.reg 130=b+D.scratch := by
    rw [get _ (by decide),show key right 130=130 by cases right <;> rfl]
    change (b+D.scratch)%radix P n=b+D.scratch
    exact Nat.mod_eq_of_lt (h.space.trans_lt h.cap)
  have empty : Code w (D.prec r) D.zero 0 := by
    intro i hi
    rw [mw,mv]
    exact (env.2 r valid.1).2 i hi
  have ent : Enter (D.board r b) n w b D.L 0 := by
    cases right <;> exact
      ⟨⟨lw.wires.base,lw.two,get 124 (by decide),get 125 (by decide),get 126 (by decide),
        get 127 (by decide),get 128 (by decide),get 129 (by decide),scratch,get 131 (by decide),empty⟩,
        lw.tag,lw.addr,get 122 (by decide)⟩
  obtain ⟨z,ez,sz,mz,bk⟩ := prepare_correct P X Y tape w h ent (D.level_pos r)
  have wires := lw.wires.move (show Stable w z 131 from fun _ _ => sz _ (by omega))
  refine ⟨z,ev.seq (ew.seq ez),fun _ hj => (sz _ (by omega)).trans ((sw _ hj).trans (sv _ hj)),
    mz.trans (mw.trans mv),⟨h,ent.regs sz mz,bk,(sz _ (by decide)).trans lw.restore⟩,wires,?_⟩
  intro i hi
  exact (sz _ (by have := keys i hi;omega)).trans (get _ hi)

end
end XYSort.RAM.FP.WLS.Tree.Plan
end

-- Solutions.WLSOpened
section
namespace XYSort.RAM.FP.WLS.Tree.Plan
open Stack MS
noncomputable section
variable {D : Plan} {n r b t j R : ℕ} {s z : Data} {flag right : Bool}
theorem Opened.direct (h : D.Opened R n r b flag right s) (j : ℕ)
    (hj : j∈fields) (plain : j≠130 ∧ j≠133 ∧ j≠134 ∧ (j<152 ∨ 156<j)) :
    s.reg j=D.field r j := by
  have eq : key right j=j := by simp [key,plain.2.1,plain.2.2.1]
  rw [h.read _ hj,relocate,if_neg (by omega),eq]

theorem Opened.ptr (h : D.Opened R n r b flag right s) (j : ℕ) (hj : j∈fields)
    (loc : 152≤j ∧ j≤156) : s.reg j=(b+D.field r j)%R := by
  have eq : key right j=j := by simp [key,show j≠133 by omega,show j≠134 by omega]
  rw [h.read _ hj,relocate,if_pos (by omega),eq]

theorem Opened.shifts (h : D.Opened R n r b flag right s) :
    s.reg 133=D.prec r-D.cut r right ∧ s.reg 134=D.cut r right-1 := by
  rw [h.read _ (by decide),h.read 134 (by decide)]
  cases right <;> exact ⟨rfl,rfl⟩

theorem Opened.leaf (h : D.Opened R n 0 b flag right s) (room : D.Room R) (valid : D.Valid 0 b) :
    D.LeafRegs R n b flag s := by
  have bias : s.reg 145=(WLS.bias D.m D.a (grid D.m D.a 0)).toNat :=
    h.direct _ (by decide) (by decide)
  have test : s.reg 146=(cutoff D.m D.a).toNat := h.direct _ (by decide) (by decide)
  have small := (room.fits _ _ valid).sizes.1
  have lim : D.prec 0<R := small
  have fit : factorBits D.m D.a<R := by
    have w := D.widths 0
    have := room.prec valid
    rw [weight,pow_zero,mul_one] at w
    omega
  have low : 0≤cutoff D.m D.a := by unfold cutoff;positivity
  have sh := h.shifts
  exact ⟨h.board,h.wires,h.direct 136 (by decide) (by decide),h.direct 144 (by decide) (by decide),
    h.direct 137 (by decide) (by decide),⟨by rw [bias,Int.toNat_of_nonneg room.leafLo],
      by rw [test,Int.toNat_of_nonneg low],
      ⟨by decide,h.direct 147 (by decide) (by decide),fit⟩,
      by have := room.leafHi;omega,by have := room.testHi;omega⟩,sh⟩

theorem Opened.ports (h : D.Opened R n (r+1) b flag right s)
    (room : D.Room R) (valid : D.Valid (r+1) b) : D.Ports R r b s := by
  have c := room.fits _ _ (valid.next false)
  have d := room.fits _ _ (valid.next true)
  have p := h.board.room
  have q₀ : Reads s R 148 (D.prec r) := ⟨by decide,h.direct _ (by decide) (by decide),c.sizes.1⟩
  have w₀ : Reads s R 149 (D.width r) := ⟨by decide,h.direct _ (by decide) (by decide),c.sizes.2.2.1⟩
  have q₁ : Reads s R 158 (D.prec (r+1)) := ⟨by decide,h.direct _ (by decide) (by decide),p.sizes.1⟩
  have w₁ : Reads s R 157 (D.width (r+1)) := ⟨by decide,h.direct _ (by decide) (by decide),p.sizes.2.2.1⟩
  have rd (j u : ℕ) (hj : j∈fields) (loc : 152≤j ∧ j≤156) (eq : u=b+D.field (r+1) j)
      (fit : u<R) : Reads s R j u :=
    ⟨by omega,(h.ptr j hj loc).trans (by rw [←eq,Nat.mod_eq_of_lt fit]),fit⟩
  refine ⟨⟨by decide,h.direct 136 (by decide) (by decide),h.board.read.2.2⟩,q₀,q₁,?_,?_,
    rd 156 _ (by decide) (by decide) ?_ (p.gridPtr 2 (by decide)),w₁,q₁⟩
  · intro side
    cases side
    · exact ⟨rd 152 _ (by decide) (by decide) (by
        change b+2*D.span+0*D.step+3=b+(2*D.span+3);ring) (c.gridPtr 0 (by decide)),w₀,q₀⟩
    · exact ⟨rd 153 _ (by decide) (by decide) (by
        change b+4*D.span+0*D.step+3=b+(4*D.span+3);ring) (d.gridPtr 0 (by decide)),w₀,q₀⟩
  · intro side
    cases side
    · exact ⟨rd 154 _ (by decide) (by decide) (by
        change b+2*D.span+1*D.step+3=b+(2*D.span+D.step+3);ring) (c.gridPtr 1 (by decide)),w₀,q₀⟩
    · exact ⟨rd 155 _ (by decide) (by decide) (by
        change b+4*D.span+1*D.step+3=b+(4*D.span+D.step+3);ring) (d.gridPtr 1 (by decide)),w₀,q₀⟩
  · change b+2*D.step+3=b+(2*D.step+3);ring

theorem Opened.node (h : D.Opened R n (r+1) b flag right s)
    (room : D.Room R) (valid : D.Valid (r+1) b) : D.NodeRegs R n r b flag right s := by
  have sh := h.shifts
  rw [cut,if_neg (by omega),Nat.add_sub_cancel] at sh
  exact ⟨h.board,h.wires,h.ports room valid,⟨h.direct 142 (by decide) (by decide),
    h.direct 143 (by decide) (by decide)⟩,sh⟩

end
end XYSort.RAM.FP.WLS.Tree.Plan
end

-- Solutions.WLSMachine
section
namespace XYSort.RAM.FP.WLS.Tree.Plan
open Stack MS Matrix Projection
noncomputable section
def branches (S : Fast.Scheme) (K : ℕ) : Branches :=
  ⟨.seq (boot S false) (leafStep S K),.seq (boot S false) leftStep,
    .seq (boot S true) (rightStep S K),.seq (boot S false) (joinStep S K)⟩

def run (S : Fast.Scheme) (K : ℕ) := (branches S K).loop

theorem clean (S : Fast.Scheme) (K : ℕ) : Clean (run S K) := by
  have a := (boot_clean S false).seq (leafStep_clean S K)
  have b := (boot_clean S false).seq leftStep_clean
  have c := (boot_clean S true).seq (rightStep_clean S K)
  have d := (boot_clean S false).seq (joinStep_clean S K)
  exact ⟨(branches S K).safe a.1 b.1 c.1 d.1,(branches S K).det a.2 b.2 c.2 d.2⟩

variable {D : Plan} {n r b t R : ℕ} {s z : Data} {flag : Bool}
theorem store_move {M : SquareZ D.L} {j : ℕ} (s : Data) (mem : z.mem=s.mem)
    (h : D.Stored r b j s M) : D.Stored r b j z M := Stack.carry s mem h

theorem values_move {d : Fin D.m → ℤ} (s : Data) (mem : z.mem=s.mem)
    (h : D.Values r b s d) : D.Values r b z d := store_move s mem h

theorem Within.prior {v : Data} (h : D.Within v z b) (st : Stable s v 159) (mem : v.mem=s.mem) :
    D.Within s z b :=
  ⟨fun _ hj => (h.1 _ hj).trans (st _ hj),fun _ hj => (h.2 _ hj).trans (congrFun mem _)⟩

theorem saved_move {link : Link} (s : Data) (mem : z.mem=s.mem) (h : Saved s b link) :
    Saved z b link := by unfold Saved;rw [mem];exact h

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem implements (room : D.Room (radix P n)) :
    D.Implements (D.Sheet (radix P n)) (branches D.S D.K) D.costs P X Y := by
  constructor
  · intro s b flag link Q valid env state saved fit arr gains
    obtain ⟨v,ev,sv,mv,bv⟩ := boot_correct P X Y tape s false room valid env state
    obtain ⟨z,ez,fz,out⟩ := do_leaf P X Y tape v room valid (bv.leaf room valid)
      (saved_move s mv saved) fit (store_move s mv arr) gains
    exact ⟨z,ev.seq ez,fz.prior sv mv,out⟩
  · intro s b r flag Q valid env state arr small
    obtain ⟨v,ev,sv,mv,bv⟩ := boot_correct P X Y tape s false room valid env state
    obtain ⟨z,ez,fz,q,out⟩ := do_left P X Y tape v room valid (bv.node room valid)
      (store_move s mv arr) small
    exact ⟨z,ev.seq ez,fz.prior sv mv,q,out⟩
  · intro s b r flag Q d F w valid env state arr vals near hd small
    obtain ⟨v,ev,sv,mv,bv⟩ := boot_correct P X Y tape s true room valid env state
    obtain ⟨z,ez,fz,a,out⟩ := do_right P X Y tape v room valid (bv.node room valid)
      (store_move s mv arr) (values_move s mv vals) near hd small
    exact ⟨z,ev.seq ez,fz.prior sv mv,a,out⟩
  · intro s b r flag link d e valid env state saved fit left right hd he
    obtain ⟨v,ev,sv,mv,bv⟩ := boot_correct P X Y tape s false room valid env state
    obtain ⟨z,ez,fz,out⟩ := do_join P X Y tape v room valid (bv.node room valid)
      (saved_move s mv saved) fit (values_move s mv left) (values_move s mv right) hd he
    exact ⟨z,ev.seq ez,fz.prior sv mv,out⟩

def initLink (D : Plan) := Link.mk 3 D.start (2^D.height)

include tape in
theorem run_correct {Q : AugZ D.m D.q}
    (room : D.Room (radix P n)) (env : D.Sheet (radix P n) s)
    (state : D.State n D.height D.start 0 false s) (saved : Saved s D.start D.initLink)
    (arr : D.Stored D.height D.start 0 s (flat Q))
    (F : Fin D.m → Fin D.q → ℝ) (near : Close F D.a D.height Q 1) :
    let ans := executeZ D.a D.H D.height false Q
    ∃ z, Timed P X Y (run D.S D.K) s z D.time ∧ D.Within s z (D.start+3) ∧
      z.reg 138=ans.1.toNat ∧ D.Values D.height D.start z ans.2 := by
  have fit : D.initLink.fits (radix P n) := by
    have := D.root.limit.trans_lt room.top
    have := room.span
    exact ⟨show 3<radix P n by omega,show D.start<radix P n by omega,room.clock⟩
  obtain ⟨z,ez,fz,sy,cur,stop,out⟩ := schedule room (sheet_immutable D _) (implements P X Y tape room)
    F 1 Q D.root env state saved fit arr (fun _ => zero_lt_one) near
  have halt : Branches.At z 3 := ⟨sy.1.2.1,sy.1.2.2,cur.1,sy.2.1⟩
  exact ⟨z,ez _ _ ((branches D.S D.K).halt halt),fz,stop,out⟩

end
end XYSort.RAM.FP.WLS.Tree.Plan
end

-- Solutions.WLSWork
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Projection NormalSolve Tree Filter
noncomputable section
theorem Config.two (C : Config) : 2≤C.K :=
  (show 2≤8 by decide).trans ((Nat.le_self_pow (by decide : 1000≠0) _).trans C.large)

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSFormula
section
namespace XYSort.RAM.FP.WLS.Block
open MS
noncomputable section
abbrev Expr := Context → ℕ

def Poly (f : Expr) := ∃ d : ℕ, ∀ x, f x≤(x.n+1)^d

def Short (f : Expr) := ∃ k : ℕ, ∀ x, f x≤k*ell x.n

variable {f g h : Expr} {x : Context} {s z v : Data} {i : ℕ}
theorem Context.log (x : Context) : 2≤ell x.n :=
  (parameter_bounds (show 2≤x.n by have := x.large;omega)).1

theorem Poly.smaller (hf : Poly f) (le : ∀ x, g x≤f x) : Poly g := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,fun x => (le x).trans (hd x)⟩

theorem Poly.rad (hf : Poly f) :
    ∃ d : ℕ, ∀ (x : Context) (P : Program), d≤P.factor → f x < radix P x.n := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,fun x P le => (hd x).trans_lt
    ((Nat.pow_le_pow_right (Nat.succ_pos _) (le.trans (Nat.le_succ _))).trans_lt (radix_lower P _))⟩

theorem Poly.const (c : ℕ) : Poly (fun _ => c) :=
  ⟨c,fun x => (Nat.lt_two_pow_self (n:=c)).le.trans
    (Nat.pow_le_pow_left (show 2≤x.n+1 by have := x.large;omega) c)⟩

theorem Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x*g x) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  exact ⟨d+e,fun x => (Nat.mul_le_mul (hd x) (he x)).trans_eq (pow_add _ _ _).symm⟩

theorem Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x+g x) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  refine ⟨max d e+1,fun x => ?_⟩
  rw [pow_succ']
  apply le_trans _ (Nat.mul_le_mul_right _ (by have := x.large;omega : 2≤x.n+1))
  rw [two_mul]
  exact Nat.add_le_add ((hd x).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
    ((he x).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))

theorem Poly.pow (hf : Poly f) (c : ℕ) : Poly (fun x => f x^c) := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d*c,fun x => (Nat.pow_le_pow_left (hd x) _).trans_eq (pow_mul _ _ _).symm⟩

theorem Poly.n : Poly Context.n := ⟨1,by simp⟩

theorem Poly.logSize : Poly (fun x => ell x.n) :=
  ((Poly.const 2).mul Poly.n).smaller fun x =>
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=2*x.n)).le

theorem Short.smaller (hf : Short f) (le : ∀ x, g x≤f x) : Short g := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,fun x => (le x).trans (hd x)⟩

theorem Short.const (c : ℕ) : Short (fun _ => c) :=
  ⟨c,fun x => Nat.le_mul_of_pos_right _ (by have := x.log;omega)⟩

theorem Short.add (hf : Short f) (hg : Short g) : Short (fun x => f x+g x) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  exact ⟨d+e,fun x => (Nat.add_le_add (hd x) (he x)).trans_eq (add_mul _ _ _).symm⟩

theorem Short.scale (c : ℕ) (hf : Short f) : Short (fun x => c*f x) := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨c*d,fun x => (Nat.mul_le_mul_left _ (hd x)).trans_eq (mul_assoc _ _ _).symm⟩

theorem Short.poly (hf : Short f) : Poly f := by
  obtain ⟨d,hd⟩ := hf
  exact ((Poly.const d).mul Poly.logSize).smaller hd

theorem Short.expo (hf : Short f) (b : ℕ) : Poly (fun x => b^f x) := by
  obtain ⟨d,hd⟩ := hf
  refine ⟨(b*d)*2,fun x => ?_⟩
  have lp : 2^ell x.n≤(x.n+1)^2 := by
    have h := x.large
    have a : 0<2*x.n := by omega
    have u : 2^ell x.n≤2*(2*x.n) := (Projection.padded_bounds a).2
    nlinarith
  calc
    _ ≤ (2^b)^(d*ell x.n) := (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=b)).le (f x)).trans
      (Nat.pow_le_pow_right (by positivity) (hd x))
    _ = (2^ell x.n)^(b*d) := by rw [←pow_mul,←pow_mul];congr 1;ring
    _ ≤ ((x.n+1)^2)^(b*d) := Nat.pow_le_pow_left lp _
    _ = _ := by rw [←pow_mul,mul_comm 2]

theorem Poly.clog (hf : Poly f) {b : ℕ} (hb : 2≤b) : Short (fun x => Nat.clog b (f x)) := by
  obtain ⟨d,hd⟩ := hf
  refine ⟨d,fun x => Nat.clog_le_of_le_pow ((hd x).trans ?_)⟩
  rw [mul_comm,pow_mul]
  apply Nat.pow_le_pow_left
  have u : 2*x.n≤2^ell x.n := Nat.le_pow_clog (by decide) _
  exact (show x.n+1≤2*x.n by have := x.large;omega).trans (u.trans (Nat.pow_le_pow_left hb _))

def Unchanged (s z : Data) (i : ℕ) := z.mem=s.mem ∧ ∀ j< i, z.reg j=s.reg j

theorem Unchanged.src (h : Unchanged s z i) (hi : 300≤ i) (src : Src x s) : Src x z := by
  obtain ⟨⟨b,c,d⟩,r,H,t,B,m,q⟩ := src
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;> rw [h.2 _ (by omega)] <;> assumption

theorem Unchanged.next (a : Unchanged s v i) (b : Unchanged v z (i+1)) : Unchanged s z i :=
  ⟨b.1.trans a.1,fun j hj => (b.2 _ (by omega)).trans (a.2 _ hj)⟩

theorem Unchanged.trans (a : Unchanged s v i) (b : Unchanged v z i) : Unchanged s z i :=
  ⟨b.1.trans a.1,fun j hj => (b.2 _ hj).trans (a.2 _ hj)⟩

theorem Unchanged.write (s : Data) (R i a : ℕ) : Unchanged s (s.write R i a) i :=
  ⟨rfl,fun _ hj => if_neg (ne_of_lt hj)⟩

structure Calc (f : Expr) : Prop where
  poly : Poly f
  run : ∀ i, 300≤ i → ∃ (c : Cmd) (k w : ℕ), Clean c ∧
    ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    ∀ s, Src x s → ∃ z, Timed P X Y c s z (k*ell x.n) ∧ Unchanged s z i ∧ z.reg i=f x

theorem Calc.eq (hf : Calc f) (e : ∀ x, f x=g x) : Calc g := (funext e) ▸ hf

theorem ord (hi : 43≤ i) : clockOrdinary i=true := by
  simp [clockOrdinary];omega

theorem Calc.const (a : ℕ) : Calc (fun _ => a) := by
  obtain ⟨w,hw⟩ := (Poly.const a).rad
  refine ⟨Poly.const _,fun i hi => ⟨.const i a,1,w,⟨?_,rfl⟩,?_⟩⟩
  · exact ord (by omega)
  intro x P X Y le s _
  exact ⟨s.write (radix P x.n) i a,⟨1,by have := x.log;omega,fun _ => .prim _⟩,
    .write _ _ _ _,by simp [Data.write,Nat.mod_eq_of_lt (hw x P le)]⟩

theorem Calc.reg (hf : Poly f) (j : ℕ) (hj : clockOrdinary j=true)
    (get : ∀ x s, Src x s → s.reg j=f x) : Calc f := by
  obtain ⟨w,hw⟩ := hf.rad
  refine ⟨hf,fun i hi => ⟨.bin i .add j 9,1,w,
    ⟨ord (by omega),Bool.and_eq_true_iff.mpr ⟨hj,rfl⟩⟩,?_⟩⟩
  intro x P X Y le s src
  refine ⟨s.write (radix P x.n) i (s.reg j+s.reg 9),⟨1,by have := x.log;omega,fun _ => .prim _⟩,
    .write _ _ _ _,?_⟩
  simp [Data.write,src.base.2.2,get x s src,Nat.mod_eq_of_lt (hw x P le)]

theorem Calc.n : Calc Context.n := Calc.reg Poly.n 0 rfl fun _ _ h => h.base.1

theorem Calc.m : Calc Context.m := Calc.reg (Poly.n.smaller Context.rows) 186 rfl fun _ _ h => h.m

theorem Calc.q : Calc Context.q := Calc.reg (Calc.m.poly.smaller Context.cols) 187 rfl fun _ _ h => h.q

theorem Calc.H : Calc Context.H := Calc.reg (Poly.n.smaller Context.height) 177 rfl fun _ _ h => h.H

theorem Calc.B : Calc Context.B :=
  Calc.reg (((Poly.const 2).mul Poly.n).smaller Context.bits) 183 rfl fun _ _ h => h.B

theorem Calc.t : Calc Context.t :=
  Calc.reg ((Poly.n.pow 50).smaller Context.output) 179 rfl fun _ _ h => h.t

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCalc
section
namespace XYSort.RAM.FP.WLS.Block
open MS
noncomputable section
variable {f g h : Expr} {x : Context} {s z : Data} {i j : ℕ}
theorem cleanIf {c d : Cmd} (hi : clockOrdinary i=true) (hj : clockOrdinary j=true)
    (a : Clean c) (b : Clean d) : Clean (.ifLE i j c d) :=
  ⟨(a.seq b).1,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hi,hj⟩,(a.seq b).2⟩⟩

theorem Calc.binary (hf : Calc f) (hg : Calc g) (hh : Poly h)
    (cmd : ℕ → Cmd) (cl : ∀ i, 300≤ i → Clean (cmd i))
    (ok : ∀ i, 300≤ i → ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ),
      h x<radix P x.n → ∀ s : Data, Src x s → s.reg i=f x → s.reg (i+1)=g x →
      ∃ z, Timed P X Y (cmd i) s z 3 ∧ Unchanged s z i ∧ z.reg i=h x) : Calc h := by
  obtain ⟨w,hw⟩ := hh.rad
  refine ⟨hh,fun i hi => ?_⟩
  obtain ⟨a,k,u,ca,ea⟩ := hf.run i hi
  obtain ⟨b,l,v,cb,eb⟩ := hg.run (i+1) (by omega)
  refine ⟨.seq a (.seq b (cmd i)),k+l+3,w+u+v,ca.seq (cb.seq (cl i hi)),?_⟩
  intro x P X Y le s src
  obtain ⟨y,ey,sy,ry⟩ := ea x P X Y (by omega) s src
  obtain ⟨z,ez,sz,rz⟩ := eb x P X Y (by omega) y (sy.src hi src)
  have keep := sy.next sz
  obtain ⟨t,et,st,rt⟩ := ok i hi x P X Y (hw x P (by omega)) z (keep.src hi src)
    ((sz.2 _ (by omega)).trans ry) rz
  exact ⟨t,(ey.seq (ez.seq et)).weaken (by have := x.log;rw [add_mul,add_mul];omega),
    keep.trans st,rt⟩

theorem Calc.op (hf : Calc f) (hg : Calc g) (hh : Poly h) (o : Op)
    (val : ∀ x R, o.eval R (f x) (g x)=h x) : Calc h := by
  refine hf.binary hg hh (fun i => .bin i o i (i+1)) (fun i hi =>
    ⟨ord (by omega),Bool.and_eq_true_iff.mpr ⟨ord (by omega),ord (by omega)⟩⟩) ?_
  intro i _ x P X Y cap s _ r₁ r₂
  refine ⟨s.write (radix P x.n) i (o.eval (radix P x.n) (s.reg i) (s.reg (i+1))),
    ⟨1,by decide,fun _ => .prim _⟩,.write _ _ _ _,?_⟩
  simp [Data.write,r₁,r₂,val,Nat.mod_eq_of_lt cap]

theorem Calc.add (hf : Calc f) (hg : Calc g) : Calc (fun x => f x+g x) :=
  hf.op hg (hf.poly.add hg.poly) .add fun _ _ => rfl

theorem Calc.mul (hf : Calc f) (hg : Calc g) : Calc (fun x => f x*g x) :=
  hf.op hg (hf.poly.mul hg.poly) .mul fun _ _ => rfl

theorem Calc.div (hf : Calc f) (hg : Calc g) : Calc (fun x => f x/g x) :=
  hf.op hg (hf.poly.smaller fun x => Nat.div_le_self _ _) .div fun _ _ => rfl

theorem Calc.pow (hf : Calc f) (c : ℕ) : Calc (fun x => f x^c) := by
  induction c with
  | zero => exact (Calc.const 1).eq fun x => (pow_zero _).symm
  | succ c ih => exact (ih.mul hf).eq fun x => (pow_succ _ _).symm

theorem Calc.sub (hf : Calc f) (hg : Calc g) : Calc (fun x => f x-g x) := by
  refine hf.binary hg (hf.poly.smaller fun x => Nat.sub_le _ _)
    (fun i => .ifLE (i+1) i (.bin i .sub i (i+1)) (.const i 0))
    (fun i hi => cleanIf (ord (by omega)) (ord (by omega))
      ⟨ord (by omega),Bool.and_eq_true_iff.mpr ⟨ord (by omega),ord (by omega)⟩⟩
      ⟨ord (by omega),rfl⟩) ?_
  intro i _ x P X Y cap s _ r₁ r₂
  by_cases h : s.reg (i+1)≤s.reg i
  · let z := s.write (radix P x.n) i (s.reg i+radix P x.n-s.reg (i+1))
    have v : Timed P X Y (.bin i .sub i (i+1)) s z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
    refine ⟨z,(v.yes h).weaken (by decide),.write _ _ _ _,?_⟩
    have eq : s.reg i+radix P x.n-s.reg (i+1)=f x-g x+radix P x.n := by omega
    simp only [z,Data.write,if_true,eq,Nat.add_mod_right,Nat.mod_eq_of_lt cap]
  · let z := s.write (radix P x.n) i 0
    have v : Timed P X Y (.const i 0) s z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
    exact ⟨z,v.no h,.write _ _ _ _,by simp [z,Data.write];omega⟩

theorem Calc.max (hf : Calc f) (hg : Calc g) : Calc (fun x => max (f x) (g x)) :=
  ((hf.sub hg).add hg).eq (fun x => by omega)

theorem Calc.choose (hf : Calc f) (hg : Calc g) (hh : Calc h) :
    Calc (fun x => if f x=0 then g x else h x) := by
  refine ⟨(hg.poly.add hh.poly).smaller (fun x => by split <;> omega),fun i hi => ?_⟩
  obtain ⟨a,k,u,ca,ea⟩ := hf.run i hi
  obtain ⟨b,l,v,cb,eb⟩ := hg.run i hi
  obtain ⟨c,p,w,cc,ec⟩ := hh.run i hi
  refine ⟨.seq a (.ifLE i 9 b c),k+l+p+2,u+v+w,
    ca.seq (cleanIf (ord (by omega)) rfl cb cc),?_⟩
  intro x P X Y le s src
  obtain ⟨y,ey,sy,ry⟩ := ea x P X Y (by omega) s src
  have h₉ := (sy.src hi src).base.2.2
  have := x.log
  split
  · obtain ⟨z,ez,sz,rz⟩ := eb x P X Y (by omega) y (sy.src hi src)
    exact ⟨z,(ey.seq (ez.yes (x:=i) (y:=9) (by omega))).weaken
      (by rw [add_mul,add_mul,add_mul];omega),sy.trans sz,rz⟩
  · obtain ⟨z,ez,sz,rz⟩ := ec x P X Y (by omega) y (sy.src hi src)
    exact ⟨z,(ey.seq (ez.no (x:=i) (y:=9) (by omega))).weaken
      (by rw [add_mul,add_mul,add_mul];omega),sy.trans sz,rz⟩

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCalcLog
section
namespace XYSort.RAM.FP.WLS.Block
open MS
noncomputable section
namespace LogLoop
def setup (i b : ℕ) := Cmd.seq (.const (i+1) 1) (.seq (.const (i+2) 0) (.const (i+3) b))

def step (i : ℕ) := Cmd.seq (.bin (i+1) .mul (i+1) (i+3)) (.bin (i+2) .add (i+2) 1)

def loop (i : ℕ) := Cmd.whileLE (i+1) i (step i)

def run (i b : ℕ) :=
  Cmd.seq (setup i b) (.seq (loop i) (.bin i .add (i+2) 9))

variable {i k b n h : ℕ} {s v z : Data}
theorem clean (hi : 300≤ i) (b : ℕ) : Clean (run i b) := by
  simp [Clean,ClockSafe,ClockDeterministic,run,setup,loop,step,Cmd.clockSafe,
    Cmd.clockDeterministic,Prim.clockSafe,Prim.clockDeterministic,clockOrdinary]
  all_goals omega

structure State (i b h k : ℕ) (z : Data) : Prop where
  bound : z.reg i=h-1
  power : z.reg (i+1)=b^k
  index : z.reg (i+2)=k
  base : z.reg (i+3)=b

variable (P : Program) (X Y : Fin n → ℝ)
theorem go (hi : 300≤ i) (hb : 2≤b)
    (fit : b+b^Nat.clog b h+Nat.clog b h<radix P n)
    (one : s.reg 1=1) (init : State i b h 0 s) (hk : k≤Nat.clog b h) :
    ∃ z, Advance P X Y (loop i) s z (4*k) ∧ Unchanged s z i ∧ State i b h k z := by
  induction k with
  | zero => exact ⟨s,fun _ _ ex => by rwa [mul_zero,zero_add],⟨rfl,fun _ _ => rfl⟩,init⟩
  | succ k ih =>
    obtain ⟨v,ev,sv,rv⟩ := ih (by omega)
    have small : b^k<h := (Nat.lt_clog_iff_pow_lt hb).mp hk
    have cond : v.reg (i+1)≤v.reg i := by rw [rv.power,rv.bound];omega
    let w := v.write (radix P n) (i+1) (v.reg (i+1)*v.reg (i+3))
    let z := w.write (radix P n) (i+2) (w.reg (i+2)+w.reg 1)
    have body : Timed P X Y (step i) v z 2 :=
      ⟨1+1,le_rfl,fun _ => .seq (.prim _) (.prim _)⟩
    have pw := Nat.pow_le_pow_right (by omega : 0<b) hk
    have val : v.reg 1=1 := (sv.2 1 (by omega)).trans one
    refine ⟨z,(ev.trans (body.advance cond)).weaken (by omega),
      (sv.next (.write _ _ _ _)).trans ⟨rfl,fun _ hj => if_neg (by omega)⟩,?_⟩
    constructor <;> simp [z,w,Data.write,show i≠0 by omega,rv.bound,rv.power,rv.base,
      rv.index,val,←pow_succ,Nat.mod_eq_of_lt (show b^(k+1)<radix P n by omega),
      Nat.mod_eq_of_lt (show k+1<radix P n by omega)]

theorem execute (hi : 300≤ i) (hb : 2≤b)
    (fit : b+b^Nat.clog b h+Nat.clog b h<radix P n) (one : s.reg 1=1)
    (zero : s.reg 9=0) (arg : s.reg i=h-1) :
    ∃ z, Timed P X Y (run i b) s z (4*Nat.clog b h+6) ∧ Unchanged s z i ∧
      z.reg i=Nat.clog b h := by
  let v := ((s.write (radix P n) (i+1) 1).write (radix P n) (i+2) 0).write (radix P n) (i+3) b
  have init : Timed P X Y (setup i b) s v 3 :=
    ⟨1+(1+1),le_rfl,fun _ => .seq (.prim _) (.seq (.prim _) (.prim _))⟩
  have sv : Unchanged s v i := by
    refine ⟨rfl,fun j hj => ?_⟩
    simp [v,Data.write,show j≠i+1 by omega,show j≠i+2 by omega,show j≠i+3 by omega]
  have st : State i b h 0 v := by
    constructor <;> simp [v,Data.write,arg,Nat.mod_eq_of_lt (show 1<radix P n by omega),
      Nat.mod_eq_of_lt (show b<radix P n by omega)]
  obtain ⟨w,ew,sw,rw'⟩ := go P X Y hi hb fit ((sv.2 _ (by omega)).trans one) st le_rfl
  have top : h≤b^Nat.clog b h := Nat.le_pow_clog hb _
  have pos : 0<b^Nat.clog b h := Nat.pow_pos (by omega)
  have stop : Timed P X Y (loop i) w w 2 :=
    ⟨2,le_rfl,fun _ => .whileFalse (by rw [rw'.power,rw'.bound];omega)⟩
  let z := w.write (radix P n) i (w.reg (i+2)+w.reg 9)
  have close : Timed P X Y (.bin i .add (i+2) 9) w z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  refine ⟨z,(init.seq ((ew _ _ stop).seq close)).weaken (by omega),
    (sv.trans sw).trans (.write _ _ _ _),?_⟩
  simp [z,Data.write,rw'.index,(sv.trans sw).2 9 (by omega),zero,
    Nat.mod_eq_of_lt (show Nat.clog b h<radix P n by omega)]

end LogLoop
variable {f : Expr} {b : ℕ}
theorem Calc.clog (hf : Calc f) (hb : 2≤b) : Calc (fun x => Nat.clog b (f x)) := by
  have h := hf.poly.clog hb
  obtain ⟨w,hw⟩ := (((Poly.const b).add (h.expo b)).add h.poly).rad
  refine ⟨h.poly,fun i hi => ?_⟩
  obtain ⟨u,hu⟩ := h
  obtain ⟨a,k,v,ca,ea⟩ := (hf.sub (.const 1)).run i hi
  refine ⟨.seq a (LogLoop.run i b),k+4*u+6,v+w,ca.seq (LogLoop.clean hi b),?_⟩
  intro x P X Y le s src
  obtain ⟨y,ey,sy,ry⟩ := ea x P X Y (by omega) s src
  have base := (sy.src hi src).base
  obtain ⟨z,ez,sz,rz⟩ := LogLoop.execute P X Y hi hb (hw x P (by omega)) base.2.1 base.2.2 ry
  exact ⟨z,(ey.seq ez).weaken (by have := x.log;have h := hu x;dsimp only at h;rw [add_mul,add_mul,mul_assoc];omega),
    sy.trans sz,rz⟩

theorem Calc.exp2 (hf : Calc f) (h : Short f) : Calc (fun x => 2^f x) :=
  (Calc.const 1).op hf (h.expo 2) .shl (fun _ _ => by simp [Op.eval,Nat.shiftLeft_eq])

theorem Calc.exp (hf : Calc f) (h : Short f) {k : ℕ} (eq : b=2^k) :
    Calc (fun x => b^f x) :=
  (((Calc.const k).mul hf).exp2 (h.scale k)).eq fun x => by rw [eq,pow_mul]

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCalcVars
section
namespace XYSort.RAM.FP.WLS.Block
open MS Projection NormalSolve TrialParams
noncomputable section
def Context.a (x : Context) := 30*ell x.n

def Context.u (x : Context) := grid x.m x.a x.h

def Context.v (x : Context) := weight x.m x.a x.h

def Context.j (x : Context) := x.a+10*x.B

def Context.e (x : Context) := entryBits x.m x.j

def Context.f (x : Context) := inputFrac x.n x.m x.B x.H

namespace Calc
theorem ell' : Calc fun x => ell x.n := ((const 2).mul n).clog (by decide)

theorem a : Calc Context.a := (const 30).mul ell'

theorem a_short : Short Context.a := ⟨30,fun _ => le_rfl⟩

theorem l : Calc Context.l := m.add q

theorem exp_m : Calc fun x => TrialParams.exponent x.m :=
  (const 3).add (((m.clog (by decide : 2≤2)).add (const 1)).div (const 2))

theorem exp_short : Short fun x => TrialParams.exponent x.m :=
  (Short.const 3).add (((m.poly.clog (by decide : 2≤2)).add (.const 1)).smaller
    fun _ => Nat.div_le_self _ _)

theorem T : Calc Context.T := (((const 512).mul B).mul H).mul (exp_m.exp2 exp_short)

theorem h : Calc Context.h := T.clog (by decide)

theorem h_short : Short Context.h := T.poly.clog (by decide)

theorem r_short : Short Context.r := h_short.smaller Context.rank

theorem r : Calc Context.r := reg r_short.poly 176 rfl fun _ _ src => src.r

theorem pad : Calc fun x => padded x.T := h.exp2 h_short

variable {f g u : Expr}
theorem entry (hf : Calc f) : Calc fun x => entryBits x.m (f x) :=
  (hf.add (((const 2).mul m).clog (by decide : 2≤2))).add (const 2)

theorem entry_short (hf : Short f) : Short fun x => entryBits x.m (f x) :=
  (hf.add (((const 2).mul m).poly.clog (by decide : 2≤2))).add (.const 2)

theorem inp (hf : Calc f) : Calc fun x => inputBits x.m (f x) :=
  (hf.add (m.clog (by decide : 2≤2))).add (const 4)

theorem bit (hf : Calc f) : Calc fun x => bits x.a (f x) :=
  a.add ((const 64).mul hf)

theorem inv (hf : Calc f) (hg : Calc g) : Calc fun x => inverseBits (f x) (g x) :=
  (hf.add ((const 2).mul hg)).add (const 4)

theorem grid' (hf : Calc f) (sf : Short f) : Calc fun x => grid x.m x.a (f x) :=
  (hf.exp2 sf).bit.entry

theorem unit : Calc fun x => factorBits x.m x.a := a.add exp_m

theorem unit_short : Short fun x => factorBits x.m x.a := a_short.add exp_short

theorem weight' (hf : Calc f) (sf : Short f) : Calc fun x => weight x.m x.a (f x) :=
  unit.mul (hf.exp2 sf)

theorem initial : Calc Context.i := pad.bit

theorem frac : Calc Context.f := initial.inp

theorem width : Calc Context.p := (B.add frac).add (const 2)

theorem out : Calc Context.w := ((const 11).mul B).add (const 3)

theorem grid_root : Calc Context.u := h.grid' h_short

theorem weight_root : Calc Context.v := h.weight' h_short

theorem acc : Calc Context.j := a.add ((const 10).mul B)

theorem answer : Calc Context.e := acc.entry

theorem dyadic (hf : Calc f) (hg : Calc g) (hu : Calc u) :
    Calc fun x => Schur.dyadicBits (f x) (g x) (g x) (u x) := by
  have d := hf.clog (by decide : 2≤2)
  have c := (hg.add d).add (const 1)
  exact hu.max ((((hg.add (const 4)).add ((const 4).mul c)).add d).add
    (((const 8).add ((const 8).mul c)).mul d))

theorem ibit (hf : Calc f) : Calc fun x => ibits x.m x.q x.a (f x) :=
  l.dyadic hf ((((const 2).mul ((((const 32).mul hf).entry.add (const 1)).add
    (unit.mul hf))).add hf.entry).add (const 1))

theorem gbit (hf : Calc f) : Calc fun x => gbits x.m x.q (f x) :=
  q.dyadic hf (((const 2).mul hf.inp).add hf.entry)

theorem first_b : Calc fun x => gbits x.m x.q (x.i+6*x.B+4) :=
  ((initial.add ((const 6).mul B)).add (const 4)).gbit

theorem last_b : Calc fun x => ibits x.m x.q x.a (finalBits x.a x.T x.B) :=
  (acc.inv pad).ibit

end Calc
end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCalcBoard
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Projection NormalSolve Tree
noncomputable section
namespace Context
end Context
open Context
namespace Calc
variable {f g u : Expr}
theorem side (C : Config) (hf : Calc f) : Calc fun x => Fast.depth C.K (f x) :=
  (const 1).max (hf.clog C.two)

theorem side_short (C : Config) (hf : Calc f) : Short fun x => Fast.depth C.K (f x) :=
  ((Short.const 1).add (hf.poly.clog C.two)).smaller (fun _ => max_le (Nat.le_add_right _ _)
    (Nat.le_add_left _ _))

theorem prec (C : Config) (hf : Calc f) : Calc fun x => C.K^Fast.depth C.K (f x) := by
  obtain ⟨_,eq⟩ := C.power
  exact (hf.side C).exp (hf.side_short C) eq

theorem div_prec (C : Config) (hf : Calc f) : Calc fun x => (2*C.K)^Fast.depth C.K (f x) := by
  obtain ⟨k,eq⟩ := C.power
  exact (hf.side C).exp (hf.side_short C) (k:=k+1) (by rw [pow_succ',eq])

theorem middle' (hf : Calc f) (short : Short f) : Calc fun x => middle x.a (f x) :=
  (hf.exp2 short).bit.inv (hf.exp2 short)

theorem level (C : Config) (hf : Calc f) (short : Short f) :
    Calc fun x => (D C x).level (f x) :=
  ((hf.sub (const 1)).middle' (short.smaller fun _ => Nat.sub_le _ _)).ibit

theorem eight (hf : Calc f) : Calc fun x => 8*f x+16 := ((const 8).mul hf).add (const 16)

theorem precision (C : Config) (hf : Calc f) (short : Short f) :
    Calc fun x => (D C x).prec (f x) := (hf.level C short).eight.prec C

theorem span' : Calc fun x => span x.n := n.pow 30

theorem step : Calc fun x => stride x.n := n.pow 20

theorem zero : Calc fun x => zeroAt x.n := n.pow 53

theorem extra : Calc fun x => scratch x.n := n.pow 25

theorem table : Calc fun x => tableAt x.n := n.pow 54

theorem top : Calc fun x => stackAt x.n := n.pow 64

theorem page (C : Config) : Calc fun x => (D C x).page x.r :=
  table.add ((const 256).mul (r.exp2 r_short))

theorem pred : Calc fun x => x.r-1 := r.sub (const 1)

theorem pred_short : Short fun x => x.r-1 := r_short.smaller fun _ => Nat.sub_le _ _

theorem total' (hf : Calc f) (hg : Calc g) (hu : Calc u) :
    Calc fun x => total (f x) (g x) (u x) :=
  let c := (hg.add (const 1)).add hu
  (c.add hf).add c

theorem cut (C : Config) (rt : Bool) : Calc fun x => (D C x).cut x.r rt := by
  have p := pred.add (const 1)
  have z := pred_short.add (Short.const 1)
  have m := pred.grid' pred_short
  have g := p.grid' z
  have w := pred.weight' pred_short
  have e := (p.level C z).total' g w
  have leaf := (unit.add (((const 0).grid' (.const 0)).sub a)).sub unit
  cases rt
  · exact r.choose leaf (g.sub m)
  · exact r.choose leaf (e.sub m)

theorem bias' : Calc fun x => (bias x.m x.a (grid x.m x.a 0)).toNat := by
  let u := fun x : Context => grid x.m x.a 0
  have eu : Calc u := (const 0).grid' (.const 0)
  have su : Short u := entry_short (a_short.add (.const (64*2^0)))
  have g := (eu.sub a)
  have sg := su.smaller (g:=fun x => u x-x.a) (fun x => Nat.sub_le _ _)
  refine (((eu.exp2 su).add ((unit.exp2 unit_short).mul (g.exp2 sg))).sub
    ((m.mul (g.exp2 sg)).add ((g.sub (const 1)).exp2
      (sg.smaller (fun _ => Nat.sub_le _ _))))).eq ?_
  intro x
  unfold bias
  change _ = ((2:ℤ)^u x+(_-_)*2^(u x-x.a)-2^(u x-x.a-1)).toNat
  rw [sub_mul,←add_sub_assoc,sub_sub]
  norm_cast
  rw [Int.subNatNat_eq_coe,Int.toNat_sub]

theorem cutoff' : Calc fun x => (cutoff x.m x.a).toNat := by
  refine ((unit.exp2 unit_short).add ((a.exp2 a_short).div (const 3))).eq ?_
  intro x
  unfold cutoff
  norm_cast

end Calc
end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCalcFields
section
namespace XYSort.RAM.FP.WLS.Block.Calc
open Context
noncomputable section
set_option maxHeartbeats 1200000 in
theorem field (C : Config) (j : ℕ) : Calc fun x => (D C x).field x.r j := by
  have b := r.level C r_short
  have p := r.precision C r_short
  have t := pred.precision C pred_short
  have g := r.grid' r_short
  have w := pred.weight' pred_short
  have s := ((g.add (const 1)).add w)
  have x := (const 2).mul span'
  have y := (const 4).mul span'
  by_cases h : j∈[122,124,125,126,127,128,129,130,131,133,134,136,137,142,143,144,145,146,147,148,149,152,153,154,155,156,157,158,165,166]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact l
    · exact p
    · exact b.eight.side C
    · exact b
    · exact step
    · exact b.eight.div_prec C
    · exact zero
    · exact extra
    · exact l.mul p
    · exact p.sub (cut C false)
    · exact (cut C false).sub (const 1)
    · exact l
    · exact (const 2).mul H
    · exact b.sub (g.add (const 1))
    · exact b.sub (s.add s)
    · exact m
    · exact bias'
    · exact cutoff'
    · exact unit
    · exact t
    · exact l.mul t
    · exact x.add (const 3)
    · exact y.add (const 3)
    · exact (x.add step).add (const 3)
    · exact (y.add step).add (const 3)
    · exact ((const 2).mul step).add (const 3)
    · exact l.mul p
    · exact p
    · exact p.sub (cut C true)
    · exact (cut C true).sub (const 1)
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    exact (const 0).eq fun x => by symm;rw [Tree.Plan.field] <;> omega

end
end XYSort.RAM.FP.WLS.Block.Calc
end

-- Solutions.WLSSupply
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack
noncomputable section
abbrev Bindings := List (ℕ × Expr)

def Good (bs : Bindings) :=
  (bs.map Prod.fst).Nodup ∧ ∀ j∈bs.map Prod.fst, 97≤j ∧ (j≤175 ∨ 181≤j ∧ j≤185 ∧ j≠183)

def Loadable : Bindings → Prop
  | [] => True
  | (_,f)::xs => Calc f ∧ Loadable xs

def Loaded (x : Context) (R : ℕ) (s : Data) : Bindings → Prop
  | [] => True
  | (i,f)::xs => Reads s R i (f x) ∧ Loaded x R s xs

def SetUp (x : Context) (R : ℕ) (s z : Data) (bs : Bindings) :=
  z.mem=s.mem ∧ (∀ j<300, j∉bs.map Prod.fst → z.reg j=s.reg j) ∧ Loaded x R z bs

def Supply (bs : Bindings) :=
  ∃ (c : Cmd) (k w : ℕ), Clean c ∧
    ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    ∀ s, Src x s → ∃ z, Timed P X Y c s z (k*ell x.n) ∧ SetUp x (radix P x.n) s z bs

variable {bs : Bindings} {x : Context} {s v z : Data} {R i j : ℕ} {f : Expr}
theorem Loaded.move (h : Loaded x R s bs) (st : ∀ j∈bs.map Prod.fst, z.reg j=s.reg j) :
    Loaded x R z bs := by
  induction bs with
  | nil => trivial
  | cons p tail ih =>
    obtain ⟨i,f⟩ := p
    exact ⟨⟨h.1.1,(st i (by simp)).trans h.1.2.1,h.1.2.2⟩,
      ih h.2 (fun j hj => st _ (List.mem_cons_of_mem _ hj))⟩

theorem SetUp.keep (h : SetUp x R s z bs) (good : Good bs) : Keep s z := by
  intro j hj
  unfold Fixed at hj
  apply h.2.1 j (by omega)
  intro mem
  have := good.2 _ mem
  omega

theorem SetUp.src (h : SetUp x R s z bs) (good : Good bs) (src : Src x s) : Src x z := by
  obtain ⟨⟨a,b,c⟩,r,H,t,B,m,q⟩ := src
  have get (j : ℕ) (hj : j<97 ∨ j=176 ∨ j=177 ∨ j=179 ∨ j=183 ∨ j=186 ∨ j=187) :
      z.reg j=s.reg j := h.2.1 j (by omega) (by intro mem;have := good.2 j mem;omega)
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;> rw [get _ (by decide)] <;> assumption

theorem supply (good : Good bs) (doable : Loadable bs) : Supply bs := by
  induction bs with
  | nil =>
    exact ⟨.skip,0,0,⟨rfl,rfl⟩,fun _ _ _ _ _ s _ =>
      ⟨s,⟨0,Nat.zero_le _,fun _ => .skip⟩,rfl,fun _ _ _ => rfl,trivial⟩⟩
  | cons p tail ih =>
    obtain ⟨i,f⟩ := p
    obtain ⟨ni,gd⟩ := List.nodup_cons.mp good.1
    have valid : Good tail := ⟨gd,fun _ h => good.2 _ (List.mem_cons_of_mem _ h)⟩
    have bd := good.2 i (by simp)
    obtain ⟨a,k,u,ca,ea⟩ := ih valid doable.2
    obtain ⟨b,l,v,cb,eb⟩ := doable.1.run 300 le_rfl
    obtain ⟨w,hw⟩ := doable.1.poly.rad
    have ci : Clean (.bin i .add 300 9) := ⟨ord (by omega),rfl⟩
    refine ⟨.seq a (.seq b (.bin i .add 300 9)),k+l+1,u+v+w,ca.seq (cb.seq ci),?_⟩
    intro x P X Y le s src
    obtain ⟨y,ey,sy⟩ := ea x P X Y (by omega) s src
    obtain ⟨t,et,st,rt⟩ := eb x P X Y (by omega) y (sy.src valid src)
    let z := t.write (radix P x.n) i (t.reg 300+t.reg 9)
    have ez : Timed P X Y (.bin i .add 300 9) t z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
    have fix (j : ℕ) (hj : j<300) (ne : j≠i) : z.reg j=y.reg j :=
      (if_neg ne : z.reg j=t.reg j).trans (st.2 j hj)
    have hi := hw x P (by omega)
    have zero := (st.src le_rfl (sy.src valid src)).base.2.2
    refine ⟨z,(ey.seq (et.seq ez)).weaken (by have := x.log;rw [add_mul,add_mul];omega),
      st.1.trans sy.1,?_,⟨Or.inr bd.1,?_,hi⟩,sy.2.2.move ?_⟩
    · intro j hj notin
      simp only [List.map,List.mem_cons,not_or] at notin
      exact (fix j hj notin.1).trans (sy.2.1 _ hj notin.2)
    · simp [z,Data.write,rt,zero,Nat.mod_eq_of_lt hi]
    · intro j hj
      exact fix j (by have := valid.2 j hj;omega) (by intro eq;rw [eq] at hj;exact ni hj)

theorem Src.move (h : Src x s) {j : ℕ} (st : Stable s z j) (low : j<176) : Src x z :=
  ⟨FM.base_keep h.base st,(st _ (by omega)).trans h.r,(st _ (by omega)).trans h.H,
    (st _ (by omega)).trans h.t,(st _ (by omega)).trans h.B,(st _ (by omega)).trans h.m,
    (st _ (by omega)).trans h.q⟩

theorem Keep.trans (a : Keep s v) (b : Keep v z) : Keep s z :=
  fun j hj => (b j hj).trans (a j hj)

theorem Keep.of_stable (st : Stable s z j) (low : j<177) : Keep s z :=
  fun _ hj => st _ (by unfold Fixed at hj;omega)

theorem Frame.trans {n : ℕ} (a : Frame n s v) (b : Frame n v z) : Frame n s z :=
  fun j hj => (b j hj).trans (a j hj)

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSDemand
section
namespace XYSort.RAM.FP.WLS.Block
open Projection NormalSolve TrialParams
noncomputable section
variable {n m q H B T i : ℕ}
theorem budget_le_pad (hn : 32≤n) (m : ℕ) (hb : ell n≤B) (hh : 0<H) :
    B≤padded (length m B H) := by
  have hu := (parameter_bounds (by omega : 2≤n)).1
  have ht : B≤length m B H :=
    ((Nat.le_mul_of_pos_left _ (by decide : 0<512)).trans (Nat.le_mul_of_pos_right _ hh)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  exact ht.trans (padded_bounds (show 0<length m B H by omega)).1

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSAsk
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Context NormalSolve
noncomputable section
variable {x : Context} {s a b z : Data} {n t B q : ℕ}
theorem Returned.before {y : Fin q → ℤ} (r : Returned n a z t B y) (h : Keep s a)
    (m : Frame n s a) : Returned n s z t B y :=
  ⟨h.trans r.keep,r.flag,r.bits,fun i hi sep => (r.frame i hi sep).trans (m i hi),r.value⟩

theorem prepend {y : Option (Fin x.q → ℤ)} (h : Keep s a) (f : Frame x.n s a)
    (v : Outcome x a z y) : Outcome x s z y := by
  cases y with
  | none => exact ⟨h.trans v.1,v.2.1,v.2.2.1,f.trans v.2.2.2⟩
  | some y => exact Returned.before v h f

structure Params (x : Context) (s : Data) : Prop where
  base : Base x.n s
  H : s.reg 177=x.H
  t : s.reg 179=x.t
  m : s.reg 186=x.m
  q : s.reg 187=x.q

def reject := Cmd.seq (.const 140 0) (.bin 141 .add 183 9)

variable (U : Program) (X Y : Fin x.n → ℝ)
theorem reject_run (p : Params x s) (b : s.reg 183=x.B) (fit : x.B<radix U x.n) :
    ∃ z, Timed U X Y reject s z 2 ∧ Outcome x s z none := by
  let a := s.write (radix U x.n) 140 0
  let z := a.write (radix U x.n) 141 (a.reg 183+a.reg 9)
  have ea : Timed U X Y (.const 140 0) s a 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have ez : Timed U X Y (.bin 141 .add 183 9) a z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  refine ⟨z,ea.seq ez,?_,Nat.zero_mod _,?_,fun _ _ => rfl⟩
  · intro j hj
    unfold Fixed at hj
    simp only [z,a,Data.write,if_false,show j≠140 by omega,show j≠141 by omega]
  · simp [z,a,Data.write,b,p.base.2.2,Nat.mod_eq_of_lt fit]

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCanvas
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS
noncomputable section
structure Canvas where
  a : Expr
  d : Expr
  p : Expr
  addr : Calc a
  cols : Calc d
  prec : Calc p

namespace Canvas
def row (A : Canvas) (x : Context) := Grid.row (A.a x) (A.d x) (A.p x)

def size (A : Canvas) (x : Context) (r : ℕ) := r*A.d x*A.p x

def Has (A : Canvas) (x : Context) (r c N : ℕ) :=
  0<r ∧ 0<c ∧ c≤A.d x ∧ 0<A.p x ∧ A.a x+A.size x r<N

variable {A B : Canvas} {x : Context} {r c N : ℕ} {s z : Data}
theorem lim (A : Canvas) (x : Context) (le : c≤A.d x) (i : Fin r) (j : Fin c) :
    A.a x≤(A.row x).atCell i j ∧
    (A.row x).atCell i j+A.p x≤A.a x+A.size x r := by
  have l := Nat.mul_le_mul_right (A.d x) i.isLt
  rw [Nat.succ_mul] at l
  have u := Nat.mul_le_mul_right (A.p x) (by omega : i.val*A.d x+j.val+1≤r*A.d x)
  rw [Nat.succ_mul] at u
  rw [row,Grid.at_row,size]
  omega

theorem Has.room (h : A.Has x r c N) : Emit.Room (A.row x) r c (A.p x) N := by
  obtain ⟨hr,hc,le,hp,b⟩ := h
  refine ⟨Nat.mul_pos (Nat.mul_pos hr hc) hp,
    (Nat.mul_le_mul_right (A.p x) (Nat.mul_le_mul_left r le)).trans_lt
      ((Nat.le_add_left _ _).trans_lt b),
    fun i j => (A.lim x le i j).2.trans_lt b,Grid.row_free _ _ _ le⟩

theorem stays (h : (A.row x).Frame s z r c (A.p x)) (le : c≤A.d x) :
    MS.Frame s z (A.a x) (A.size x r) := by
  intro k hk
  apply h
  intro i j
  have := A.lim x le i j
  change k<(A.row x).atCell i j ∨ (A.row x).atCell i j+A.p x≤k
  omega

theorem away (ha : c≤A.d x) (hb : c≤B.d x)
    (sep : Apart (A.a x) (A.size x r) (B.a x) (B.size x r)) :
    Emit.Away (A.row x) (B.row x) r c (A.p x) (B.p x) := by
  intro i j l k
  have := A.lim x ha i j
  have := B.lim x hb l k
  unfold Apart at *
  omega

def Written (B : Canvas) (x : Context) (s z : Data) (r : ℕ) :=
  Src x z ∧ Keep s z ∧ MS.Frame s z (B.a x) (B.size x r)

def pins : Emit.Pins := ⟨100,101,⟨102,103,104⟩,105⟩

def src : Stack.Pins := ⟨106,107,108⟩

def copyArgs (A B : Canvas) (f g : Expr) : Bindings :=
  [(100,f),(101,g),(102,B.a),(103,fun x => B.d x*B.p x),(104,B.p),(105,B.p),
    (106,A.a),(107,fun x => A.d x*A.p x),(108,A.p),(109,A.p)]

variable {f g : Expr}
def Copy (A B : Canvas) (f g : Expr) (cmd : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    ∀ s, Src x s → A.Has x (f x) (g x) (radix P x.n) → B.Has x (f x) (g x) (radix P x.n) →
    Apart (A.a x) (A.size x (f x)) (B.a x) (B.size x (f x)) →
    ∀ M : Matrix (Fin (f x)) (Fin (g x)) ℤ, (A.row x).Holds s (A.p x) M →
    (A.p x<B.p x → ∀ i j, Fits (A.p x) (M i j)) →
    ∃ z, Timed P X Y cmd s z (k*ell x.n+Emit.time (f x) (g x) (B.p x)) ∧
      B.Written x s z (f x) ∧ (B.row x).Holds z (B.p x) M

theorem copy (A B : Canvas) (hf : Calc f) (hg : Calc g) :
    ∃ c k w, Clean c ∧ A.Copy B f g c k w := by
  have good : Good (copyArgs A B f g) := by simp [Good,copyArgs,List.nodup_cons]
  have loads : Loadable (copyArgs A B f g) :=
    ⟨hf,hg,B.addr,B.cols.mul B.prec,B.prec,B.prec,A.addr,A.cols.mul A.prec,A.prec,A.prec,trivial⟩
  obtain ⟨a,k,w,ca,ea⟩ := supply good loads
  refine ⟨.seq a (Emit.run pins (Emit.copy src 109)),k,w,ca.seq ⟨rfl,rfl⟩,?_⟩
  intro x P X Y le s h ha hb sep M arr fits
  obtain ⟨v,ev,sv⟩ := ea x P X Y le s h
  obtain ⟨r₁,r₂,da,dr,dc,dp,sa,sr,sc,sp,_⟩ := sv.2.2
  have source := sv.src good h
  have mv : (A.row x).Holds v (A.p x) M := fun i j t ht => by rw [sv.1];exact arr i j t ht
  let tape := fun _ : ℕ => (⟨0,radix_pos P _⟩ : Fin (radix P x.n))
  have spec := Emit.copy_spec (h:=A.row x) (g:=B.row x) (src:=src) P X Y tape v source.base ha.2.2.2.1 sp
    ⟨sa,sr,sc⟩ ha.room.fits (away ha.2.2.1 hb.2.2.1 sep) mv fits
  obtain ⟨z,ez,sz,fz,out⟩ := Emit.run_correct (g:=B.row x) (c:=Emit.copy src 109) P X Y tape v pins source.base
    ⟨r₁,r₂,⟨da,dr,dc⟩,dp⟩ hb.room ⟨rfl,rfl⟩ spec
  exact ⟨z,ev.seq ez,⟨source.move sz (by decide),(sv.keep good).trans (.of_stable sz (by decide)),
    fun j hj => (stays (A:=B) (x:=x) fz hb.2.2.1 j hj).trans (congrFun sv.1 j)⟩,out⟩

end Canvas
end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSPrint
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS
noncomputable section
namespace Canvas
def fresh (B : Canvas) (f g : Expr) : Bindings :=
  [(100,f),(101,f),(102,B.a),(103,fun x => B.d x*B.p x),(104,B.p),(105,B.p),(106,g)]

def value (flag : Bool) (r e : ℕ) : SquareZ r := if flag then unitZ (Fin r) e else 0

def gen (flag : Bool) : Cmd := if flag then Emit.diag (Emit.pow 106) else Emit.val 0

def Print (B : Canvas) (f g : Expr) (flag : Bool) (cmd : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    ∀ s, Src x s → B.Has x (f x) (f x) (radix P x.n) →
    ∃ z, Timed P X Y cmd s z (k*ell x.n+Emit.time (f x) (f x) (B.p x)) ∧
      B.Written x s z (f x) ∧ (B.row x).Holds z (B.p x) (value flag (f x) (g x))

theorem print {f g : Expr} (B : Canvas) (hf : Calc f) (hg : Calc g) (flag : Bool) :
    ∃ c k w, Clean c ∧ B.Print f g flag c k w := by
  have good : Good (fresh B f g) := by simp [Good,fresh,List.nodup_cons]
  have loads : Loadable (fresh B f g) :=
    ⟨hf,hf,B.addr,B.cols.mul B.prec,B.prec,B.prec,hg,trivial⟩
  obtain ⟨a,k,w,ca,ea⟩ := supply good loads
  have cl : Clean (gen flag) := by cases flag <;> exact ⟨rfl,rfl⟩
  have run : Clean (Emit.run pins (gen flag)) := Emit.clean ⟨rfl,rfl⟩ cl
  refine ⟨.seq a (Emit.run pins (gen flag)),k,w,ca.seq run,?_⟩
  intro x P X Y le s h hb
  obtain ⟨v,ev,sv⟩ := ea x P X Y le s h
  obtain ⟨r₁,r₂,da,dr,dc,dp,e,_⟩ := sv.2.2
  have source := sv.src good h
  let tape := fun _ : ℕ => (⟨0,radix_pos P _⟩ : Fin (radix P x.n))
  have spec : Emit.Specs P X Y (gen flag) v (B.row x) (B.p x) (value flag (f x) (g x)) := by
    cases flag
    · intro t _ _ i j u _
      have ok := (Emit.zero_ok P X Y t).up (by decide : 1≤32)
      simpa [value] using (show Emit.Bit P X Y (gen false) t (0:ℤ) from ok)
    · exact Emit.unit_spec (by have := r₁.2.2;have := hb.1;omega) e
  obtain ⟨z,ez,sz,fz,out⟩ := Emit.run_correct (g:=B.row x) P X Y tape v pins source.base
    ⟨r₁,r₂,⟨da,dr,dc⟩,dp⟩ hb.room cl spec
  exact ⟨z,ev.seq ez,⟨source.move sz (by decide),(sv.keep good).trans (.of_stable sz (by decide)),
    fun j hj => (stays (A:=B) (x:=x) fz hb.2.2.1 j hj).trans (congrFun sv.1 j)⟩,out⟩

end Canvas
structure Desk (A : Context → Arena) (a : Expr) : Prop where
  addr : Calc a
  bits : Calc fun x => (A x).b
  q : Calc fun x => (A x).q
  m : Calc fun x => (A x).m
  p : Calc fun x => (A x).B
  step : Calc fun x => (A x).step
  zero : Calc fun x => (A x).zero
  scratch : Calc fun x => (A x).scratch
  width : Calc fun x => (A x).width
  dim : ∀ x, (A x).D=x.l

namespace Desk
variable {A : Context → Arena} {a : Expr}
theorem make (C : Config) {b : Expr} (ha : Calc a) (hb : Calc b) :
    Desk (fun x => arena C x.n x.l (a x) (b x)) a :=
  ⟨ha,hb,hb.eight.prec C,hb.eight.side C,hb.eight.div_prec C,Calc.step,Calc.zero,
    ha.add Calc.extra,Calc.l.mul (hb.eight.prec C),fun _ => rfl⟩

theorem gram (C : Config) : Desk (G C) (fun x => firstAt x.n) :=
  make C (Calc.n.pow 55) Calc.first_b

theorem final (C : Config) : Desk (F C) (fun x => lastAt x.n) :=
  make C (Calc.n.pow 60) Calc.last_b

theorem root (C : Config) : Desk (R C) (fun x => stackAt x.n) :=
  make C Calc.top (Calc.h.level C Calc.h_short)

def slot (d : Desk A a) (j : ℕ) : Canvas :=
  ⟨fun x => (A x).slot (a x) j+3, fun x => (A x).D, fun x => (A x).q,
    (d.addr.add ((Calc.const j).mul d.step)).add (.const 3),
    Calc.l.eq (fun x => (d.dim x).symm),d.q⟩

def bottom (d : Desk A a) (j : ℕ) : Canvas :=
  ⟨fun x => (A x).slot (a x) j+3+x.m*(A x).width, fun x => (A x).D, fun x => (A x).q,
    (d.slot j).addr.add (Calc.m.mul d.width),(d.slot j).cols,d.q⟩

end Desk
def blank (C : Config) : Canvas :=
  ⟨fun x => zeroAt x.n,fun _ => 1,zwidth C,Calc.zero,.const 1,
    ((Desk.gram C).q.add (Desk.final C).q).add (Desk.root C).q⟩

def raw : Canvas := ⟨fun x => inputAt x.n,Context.q,Context.p,Calc.n.pow 50,Calc.q,Calc.width⟩

def result : Canvas := ⟨Context.t,fun _ => 1,Context.w,Calc.t,.const 1,Calc.out⟩

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSBand
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS
noncomputable section
structure Band (x : Context) (s z : Data) (a b : ℕ) : Prop where
  src : Src x z
  keep : Keep s z
  mem : ∀ i, i<a ∨ b≤ i → z.mem i=s.mem i

variable {x : Context} {s z v : Data} {a b c d i j m n p N : ℕ}
  {g : Grid} {M : Matrix (Fin m) (Fin n) ℤ}
theorem Band.mono (h : Band x s z a b) (lo : c≤a) (hi : b≤d) : Band x s z c d :=
  ⟨h.src,h.keep,fun _ _ => h.mem _ (by omega)⟩

theorem Band.trans (h : Band x s v a b) (k : Band x v z c d)
    (lo : a≤c) (hi : b≤d) : Band x s z a d :=
  ⟨k.src,h.keep.trans k.keep,fun _ _ => (k.mem _ (by omega)).trans (h.mem _ (by omega))⟩

theorem Band.same (h : Band x s v a b) (k : Band x v z a b) : Band x s z a b :=
  h.trans k le_rfl le_rfl

theorem Band.write {A : Arena} (src : Src x s) (keep : A.Keep s z a) :
    Band x s z a A.limit :=
  ⟨src.move keep.1 (by decide),.of_stable keep.1 (by decide),keep.2⟩

theorem Band.setup (src : Src x z) (keep : Keep s z) (mem : z.mem=s.mem) : Band x s z a b :=
  ⟨src,keep,fun _ _ => congrFun mem _⟩

theorem Band.holds (h : Band x s z a b) (arr : g.Holds s p M)
    (sep : ∀ (i : Fin m) (j : Fin n), g.atCell i j+p≤a ∨ b≤g.atCell i j) : g.Holds z p M :=
  fun i j k hk => (h.mem (g.atCell i j+k) (by have := sep i j;omega)).trans (arr i j k hk)

theorem Band.code (h : Band x s z a b) {t : ℕ} {w : ℤ} (arr : Code s p t w)
    (sep : t+p≤a ∨ b≤t) : Code z p t w :=
  fun k hk => (h.mem (t+k) (by omega)).trans (arr k hk)

theorem Band.frame (h : Band x s z a b) (lo : inputAt x.n≤a) (hi : b≤limit x.n) :
    Frame x.n s z := fun _ _ => h.mem _ (by omega)

theorem Canvas.Written.band {A : Canvas} (h : A.Written x s z m) :
    Band x s z (A.a x) (A.a x+A.size x m) := ⟨h.1,h.2.1,h.2.2⟩

theorem Canvas.retain {A : Canvas} (h : Band x s z a b) (arr : (A.row x).Holds s (A.p x) M)
    (le : n≤A.d x) (sep : A.a x+A.size x m≤a ∨ b≤A.a x) : (A.row x).Holds z (A.p x) M :=
  h.holds arr (fun i j => by have := A.lim x le i j;omega)

theorem Room.layout {C : Config} (h : Room C x N) :
    inputAt x.n≤zeroAt x.n ∧ zeroAt x.n+zwidth C x≤tableAt x.n ∧
    tableAt x.n≤firstAt x.n ∧ firstAt x.n≤lastAt x.n ∧ lastAt x.n≤stackAt x.n ∧
    stackAt x.n≤(D C x).limit ∧ (D C x).limit≤limit x.n := by
  refine ⟨(Nat.le_add_right _ _).trans h.input,h.zero.le,?_,?_,?_,?_,h.endD⟩
  · exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h.table.le)
  · exact (Nat.le_add_right _ _).trans h.endG
  · exact (Nat.le_add_right _ _).trans h.endF
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem Room.base {C : Config} (h : Room C x N) :
    0<x.m ∧ 0<x.l ∧ 0<x.H ∧ 2≤x.B ∧ 0<x.p ∧ 0<x.w :=
  ⟨h.pos.trans_le x.cols,h.gram.pos,h.tree.numeric.hp,x.log.trans h.lo,
    by unfold Context.p inputWidth;omega,by unfold Context.w outputWidth;omega⟩

theorem Room.root {C : Config} (h : Room C x N) :
    (R C x).Room N (stackAt x.n) (Schur.depth x.l+2) x.l :=
  h.tree.fits _ _ (D C x).root

theorem Room.zlo {C : Config} (h : Room C x N) : 0<zwidth C x :=
  h.gram.fixed.qpos.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem Room.blank {C : Config} (h : Room C x N) : (blank C).Has x 1 1 N := by
  refine ⟨by decide,by decide,le_rfl,h.zlo,?_⟩
  change zeroAt x.n+1*1*zwidth C x<N
  obtain ⟨_,z,t,g,f,r,d⟩ := h.layout
  have := h.top
  rw [one_mul,one_mul];omega

theorem Room.inputHas {C : Config} (h : Room C x N) : raw.Has x x.m x.q N :=
  ⟨h.base.1,h.pos,le_rfl,h.base.2.2.2.2.1,
    by obtain ⟨_,z,t,g,f,r,d⟩ := h.layout;exact h.input.trans_lt (by have := h.top;omega)⟩

theorem Room.outHas {C : Config} (h : Room C x N) : result.Has x x.q 1 N := by
  refine ⟨h.pos,by decide,le_rfl,h.base.2.2.2.2.2,?_⟩
  change x.t+x.q*1*x.w<N
  obtain ⟨e,z,t,g,f,r,d⟩ := h.layout
  rw [mul_one]
  exact h.dest.trans_lt (by have := h.top;omega)

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSDesk
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS
noncomputable section
variable {A : Context → Arena} {a f g e : Expr} {x : Context} {s z v : Data}
namespace Desk
def bootArgs (A : Context → Arena) (a f g e : Expr) : Bindings :=
  [(120,fun _ => 0),(121,a),(122,Context.l),(123,fun _ => 2),(124,fun x => (A x).q),
   (125,fun x => (A x).m),(126,fun x => (A x).b),(127,fun x => (A x).step),
   (128,fun x => (A x).B),(129,fun x => (A x).zero),(130,fun x => (A x).scratch),
   (131,fun x => (A x).width),(132,a),(133,fun x => (A x).q-(f x-g x)),
   (134,fun x => f x-g x-1),(135,Context.q),(136,Context.l),
   (142,fun x => (A x).b-(x.u+1)),(143,fun x => (A x).b-(x.u+1+x.v+(x.u+1+x.v))),
   (144,Context.m),(147,e)]

structure Params (B : Arena) (x : Context) (base u j y N : ℕ) (s : Data) : Prop where
  board : Board B N x.n base x.l s
  shift : Shift B s u j
  q : s.reg 135=x.q
  l : s.reg 136=x.l
  factors : Factors B x.u x.v s
  m : s.reg 144=x.m
  pow : Reads s N 147 y

def Prepare (A : Context → Arena) (a f g e : Expr) (cmd : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    ∀ s, Src x s → (A x).Room (radix P x.n) (a x) (Schur.depth x.l+2) x.l →
    0<(A x).b → Code s (A x).q (A x).zero 0 →
    ∃ z, Timed P X Y cmd s z (k*ell x.n+setupTime (A x) x.l) ∧
      Keep s z ∧ Src x z ∧ z.mem=s.mem ∧
      Params (A x) x (a x) (f x) (g x) (e x) (radix P x.n) z

set_option maxHeartbeats 1200000 in
theorem prepare (d : Desk A a) (hf : Calc f) (hg : Calc g) (he : Calc e)
    (S : Fast.Scheme) (scheme : ∀ x, (A x).S=S) :
    ∃ c k w, Clean c ∧ Prepare A a f g e c k w := by
  have good : Good (bootArgs A a f g e) := by simp [Good,bootArgs,List.nodup_cons]
  have g₀ := Calc.grid_root.add (.const 1)
  have g₁ := g₀.add Calc.weight_root
  have doIt : Loadable (bootArgs A a f g e) :=
    ⟨.const 0,d.addr,Calc.l,.const 2,d.q,d.m,d.bits,d.step,d.p,d.zero,d.scratch,d.width,
      d.addr,d.q.sub (hf.sub hg),(hf.sub hg).sub (.const 1),Calc.q,Calc.l,d.bits.sub g₀,
      d.bits.sub (g₁.add g₁),Calc.m,he,trivial⟩
  obtain ⟨c,k,w,cc,ec⟩ := supply good doIt
  refine ⟨.seq c (Stack.prepare S),k,w,cc.seq ⟨prepare_safe _,prepare_det _⟩,?_⟩
  intro x P X Y le s src room hb zero
  obtain ⟨v,ev,sv⟩ := ec x P X Y le s src
  obtain ⟨t,b,l,two,q,m,bt,dt,p,zr,sc,wd,ptr,cut,off,cols,rows,fa,fb,orig,po,_⟩ := sv.2.2
  have vs := sv.src good src
  have empty : Code v (A x).q (A x).zero 0 := fun i hi => by rw [sv.1];exact zero i hi
  have ent : Enter (A x) x.n v (a x) x.l 0 :=
    ⟨⟨vs.base,two.2.1,q.2.1,m.2.1,bt.2.1,dt.2.1,p.2.1,zr.2.1,sc.2.1,wd.2.1,empty⟩,
      t.2.1,b.2.1,l.2.1⟩
  let tape := fun _ : ℕ => (⟨0,radix_pos P _⟩ : Fin (radix P x.n))
  obtain ⟨z,ez,sz,mz,bk⟩ := prepare_correct P X Y tape v room ent hb
  rw [scheme] at ez
  have st : Stable v z 131 := fun j hj => sz _ (by omega)
  exact ⟨z,ev.seq ez,(sv.keep good).trans (.of_stable sz (by decide)),
    vs.move sz (by decide),mz.trans sv.1,
    ⟨room,ent.regs sz mz,bk,(sz _ (by decide)).trans ptr.2.1⟩,
    Shift.keep ⟨cut.2.1,off.2.1⟩ st,(sz _ (by decide)).trans cols.2.1,
    (sz _ (by decide)).trans rows.2.1,⟨(sz _ (by decide)).trans fa.2.1,
      (sz _ (by decide)).trans fb.2.1⟩,(sz _ (by decide)).trans orig.2.1,
    ⟨po.1,(sz _ (by decide)).trans po.2.1,po.2.2⟩⟩

end Desk
end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSSlot
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS
noncomputable section
variable {A : Context → Arena} {a : Expr} {x : Context} {s z : Data}
  {m n i j N : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
namespace Desk
variable (d : Desk A a)
    (room : (A x).Room N (a x) (Schur.depth x.l+2) x.l)
include room in
theorem cap (hj : j≤8) (hm : m≤x.l) :
    (d.slot j).a x+(d.slot j).size x m ≤ (A x).slot (a x) j+(A x).step ∧
    (A x).slot (a x) j+(A x).step ≤ (A x).limit := by
  have le := Nat.mul_le_mul_right (A x).q
    (Nat.mul_le_mul_right (A x).D (hm.trans_eq (d.dim x).symm))
  have bound := room.fixed.step
  have ten := room.ten.trans room.space
  have next := (A x).slot_lt (a x) (by omega : j<10)
  change (A x).slot (a x) j+3+m*(A x).D*(A x).q ≤ _ ∧ _
  exact ⟨by omega,next.trans ten⟩

include room in
theorem endSlot (hj : j≤8) (hm : m≤x.l) :
    (d.slot j).a x+(d.slot j).size x m ≤ (A x).limit :=
  (d.cap room hj hm).1.trans (d.cap room hj hm).2

theorem beginSlot (j : ℕ) : a x≤(d.slot j).a x :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

include room in
theorem has (hj : j≤8) (hm : 0<m) (mle : m≤x.l) (hn : 0<n) (nle : n≤x.l) :
    (d.slot j).Has x m n N :=
  ⟨hm,hn,nle.trans_eq (d.dim x).symm,room.fixed.qpos,(d.endSlot room hj mle).trans_lt room.cap⟩

include room in
theorem full (hj : j≤8) : (d.slot j).Has x x.l x.l N :=
  d.has room hj room.pos le_rfl room.pos le_rfl

theorem beginBottom (j : ℕ) : (d.slot j).a x+(d.slot j).size x x.m=(d.bottom j).a x := by
  change _+x.m*(A x).D*(A x).q=_+x.m*((A x).D*(A x).q)
  rw [mul_assoc];rfl

include room in
theorem endBottom (hj : j≤8) :
    (d.bottom j).a x+(d.bottom j).size x x.q≤(A x).limit := by
  rw [← d.beginBottom]
  have le := d.endSlot room hj (le_refl x.l)
  change _+(x.m+x.q)*(A x).D*(A x).q≤_ at le
  rw [add_mul,add_mul,← add_assoc] at le
  exact le

include room in
theorem lower (hj : j≤8) (pos : 0<x.q) : (d.bottom j).Has x x.q x.q N :=
  ⟨pos,pos,(Nat.le_add_left _ _).trans_eq (d.dim x).symm,room.fixed.qpos,
    (d.endBottom room hj).trans_lt room.cap⟩

include room in
theorem overwrite (hj : j≤8) (hm : m≤x.l)
    (h : (d.slot j).Written x s z m) : Band x s z (a x) (A x).limit :=
  h.band.mono (d.beginSlot j) (d.endSlot room hj hm)

include d room in
theorem save (hj : j≤8) (hm : m≤x.l) (hn : n≤x.l)
    (arr : ((A x).grid (a x) j).Holds s (A x).q M)
    {u v : ℕ} (h : Band x s z u v) (sep : (A x).limit≤u ∨ v≤a x) :
    ((A x).grid (a x) j).Holds z (A x).q M := by
  apply Canvas.retain (A:=d.slot j) h arr (hn.trans_eq (d.dim x).symm)
  exact sep.imp (fun lt => (d.endSlot room hj hm).trans lt) (fun lt => lt.trans (d.beginSlot _))

end Desk
theorem Room.firstPos {C : Config} (h : Room C x N) : 0<(G C x).b := by
  change 0<gbits x.m x.q (x.i+6*x.B+4)
  unfold gbits Schur.dyadicBits NormalSolve.inputBits Projection.entryBits
  omega

theorem Room.lastPos {C : Config} (h : Room C x N) : 0<(F C x).b := by
  change 0< ibits x.m x.q x.a (finalBits x.a x.T x.B)
  unfold ibits Schur.dyadicBits extra Projection.entryBits
  omega

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSMeter
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS
noncomputable section
def ticks (C : Config) (x : Context) := work C x.n x.m x.q x.B x.H

structure Meter (C : Config) (x : Context) : Prop where
  poly : (ell x.n+1)^2≤ticks C x
  gram : stage (G C x) x.l≤ticks C x
  final : stage (F C x) x.l≤ticks C x
  root : paintTime (R C x) x.l≤ticks C x
  project : projectTime (G C x) x.l x.q≤ticks C x
  update : updateTime (F C x) x.l≤ticks C x
  tree : (D C x).time≤ticks C x
  out : Emit.time x.q 1 x.w≤ticks C x

theorem meter (C : Config) (x : Context) : Meter C x := by
  have eq : ticks C x=(ell x.n+1)^2+stage (G C x) x.l+stage (F C x) x.l+
      paintTime (R C x) x.l+projectTime (G C x) x.l x.q+updateTime (F C x) x.l+
      (D C x).time+Emit.time x.q 1 x.w := rfl
  constructor <;> omega

variable {x : Context} {C : Config} {n m t u k p a b l j : ℕ} {A : Arena}
theorem Meter.log (h : Meter C x) : ell x.n≤ticks C x :=
  (Nat.le_succ _).trans ((Nat.le_self_pow (by decide : 2≠0) _).trans h.poly)

theorem Meter.pos (h : Meter C x) : 1≤ticks C x := (by have := x.log;omega : 1≤ell x.n).trans h.log

theorem Meter.pre (h : Meter C x) (ht : t≤ticks C x) :
    k*ell x.n+t ≤ (k+1)*ticks C x := by
  rw [Nat.succ_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h.log) ht

theorem emit_mono (mle : m≤l) (nle : n≤l) (p : ℕ) : Emit.time m n p≤Emit.time l l p := by
  unfold Emit.time;gcongr

theorem Meter.g (h : Meter C x) (mle : m≤x.l) (nle : n≤x.l) :
    Emit.time m n (G C x).q≤ticks C x :=
  (emit_mono mle nle _).trans ((show paintTime (G C x) x.l≤stage (G C x) x.l by
    unfold stage;omega).trans h.gram)

theorem Meter.f (h : Meter C x) : paintTime (F C x) x.l≤ticks C x :=
  (show paintTime (F C x) x.l≤stage (F C x) x.l by unfold stage;omega).trans h.final

theorem Meter.blank (h : Meter C x) (hl : 0<x.l) :
    Emit.time 1 1 (zwidth C x)≤3*ticks C x := by
  have a := h.g hl hl
  have b := (emit_mono hl hl _).trans h.f
  have c := (emit_mono hl hl _).trans h.root
  simp only [Emit.time,one_mul,zwidth] at *
  omega

theorem money (a : t≤k*u) (b : m≤n*u) : t+m≤(k+n)*u := by rw [add_mul];omega

theorem Context.ml (x : Context) : x.m≤x.l := Nat.le_add_right _ _

theorem Context.ql (x : Context) : x.q≤x.l := Nat.le_add_left _ _

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSAugment
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS Projection NormalSolve Matrix
noncomputable section
variable {x : Context} {s z : Data} {C : Config} {N : ℕ}
theorem signed_input {M : Fin x.m → Fin x.q → ℝ} (h : FitsInput M x.B) :
    ∀ i j, Fits x.p (inputZ M x.i i j) := by
  intro i j
  let v := M i j*2^x.f
  have a : |v|≤(2:ℝ)^(x.B+x.f) := by
    rw [pow_add]
    unfold v
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤2^x.f)]
    exact mul_le_mul_of_nonneg_right (h i j) (by positivity)
  have b := abs_le.mp (abs_sub_round v)
  have c := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=x.B+x.f)
  have d : |(round v:ℝ)| < 2^(x.p-1) := by
    rw [show x.p-1=x.B+x.f+1 by rfl,pow_succ,abs_lt]
    obtain ⟨l,u⟩ := abs_le.mp a
    constructor <;> linarith
  have e : |round v| < 2^(x.p-1) := by exact_mod_cast d
  exact ⟨(abs_lt.mp e).1.le,(abs_lt.mp e).2⟩

def gramScale (C : Config) (x : Context) := (G C x).b-(x.f+x.f)

def GramInput (C : Config) (x : Context) (s : Data) (M : Fin x.m → Fin x.q → ℝ) :=
  ((G C x).grid (firstAt x.n) 0).Holds s (G C x).q (startX M x.i) ∧
    Holds (G C x) (firstAt x.n) 1 s (unitZ (Fin x.q) (gramScale C x))

def Augment (C : Config) (c : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    Room C x (radix P x.n) → ∀ s, Src x s → ∀ M, Input x s M →
    ∃ z, Timed P X Y c s z (k*ticks C x) ∧
      Band x s z (firstAt x.n) (G C x).limit ∧ GramInput C x z M

set_option maxHeartbeats 800000 in
theorem augment (C : Config) : ∃ c k w, Clean c ∧ Augment C c k w := by
  let d := Desk.gram C
  have gs : Calc (gramScale C) := d.bits.sub (Calc.frac.add Calc.frac)
  obtain ⟨a,k,u,ca,ea⟩ := Canvas.copy raw (d.slot 0) Calc.m Calc.q
  obtain ⟨b,l,v,cb,eb⟩ := Canvas.print (d.bottom 0) Calc.q Calc.frac true
  obtain ⟨e,p,w,ce,ee⟩ := Canvas.print (d.slot 1) Calc.q gs true
  refine ⟨.seq a (.seq b e),k+1+(l+1+(p+1)),u+v+w,ca.seq (cb.seq ce),?_⟩
  intro x P X Y le h s src M arr
  obtain ⟨_,z,t,g,f,r,lim⟩ := h.layout
  have sep : Apart (raw.a x) (raw.size x x.m) ((d.slot 0).a x) ((d.slot 0).size x x.m) :=
    Or.inl (h.input.trans ((show zeroAt x.n≤firstAt x.n by omega).trans (d.beginSlot 0)))
  obtain ⟨s₁,e₁,f₁,m₁⟩ := ea x P X Y (by omega) s src h.inputHas
    (d.has h.gram (by decide) h.base.1 x.ml h.pos x.ql) sep _ arr.2 (fun _ => signed_input arr.1)
  obtain ⟨s₂,e₂,f₂,m₂⟩ := eb x P X Y (by omega) s₁ f₁.1 (d.lower h.gram (by decide) h.pos)
  have save := Canvas.retain (A:=d.slot 0) f₂.band m₁ x.ql (Or.inl (d.beginBottom 0).le)
  have full : ((d.slot 0).row x).Holds s₂ (G C x).q (startX M x.i) :=
    startX_of (g:=(d.slot 0).row x) save m₂
  obtain ⟨s₃,e₃,f₃,m₃⟩ := ee x P X Y (by omega) s₂ f₂.1
    (d.has h.gram (by decide) h.pos x.ql h.pos x.ql)
  have separate : (d.slot 0).a x+(d.slot 0).size x x.l≤(d.slot 1).a x :=
    (d.cap h.gram (by decide) (le_refl x.l)).1.trans
      (((G C x).slot_lt (firstAt x.n) (by decide : 0<1)).trans (Nat.le_add_right _ _))
  have save' := Canvas.retain (A:=d.slot 0) f₃.band full x.ql (Or.inl separate)
  have b₁ := d.overwrite h.gram (by decide) x.ml f₁
  have b₂ := f₂.band.mono ((d.beginSlot 0).trans
    ((Nat.le_add_right _ _).trans_eq (d.beginBottom 0))) (d.endBottom h.gram (by decide))
  have b₃ := d.overwrite h.gram (by decide) x.ql f₃
  have rate := meter C x
  exact ⟨s₃,(e₁.seq (e₂.seq e₃)).weaken (money (rate.pre (rate.g x.ml x.ql))
    (money (rate.pre (rate.g x.ql x.ql)) (rate.pre (rate.g x.ql x.ql)))),
    (b₁.same b₂).same b₃,save',m₃⟩

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSPage
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Context
noncomputable section
variable {x : Context} {s z : Data} {j n i : ℕ}
def Lower (s z : Data) := ∀ j<300, z.reg j=s.reg j

theorem Lower.src (st : Lower s z) (src : Src x s) : Src x z := by
  obtain ⟨⟨a,b,c⟩,r,H,t,B,m,q⟩ := src
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;> rw [st _ (by decide)] <;> assumption

def Row (C : Config) (j : ℕ) (x : Context) (R : ℕ) (s z : Data) :=
  let d := D C x
  Lower s z ∧ MS.Frame s z (d.page x.r) j ∧
    ∀ i<j, z.mem (d.page x.r+i)=d.field x.r i ∧ d.field x.r i<R

def Fill (C : Config) (j : ℕ) (c : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    ∀ s, Src x s → ∃ z, Timed P X Y c s z (k*ell x.n) ∧ Row C j x (radix P x.n) s z

theorem fill (C : Config) (j : ℕ) : ∃ c k w, Clean c ∧ Fill C j c k w := by
  induction j with
  | zero =>
    exact ⟨.skip,0,0,⟨rfl,rfl⟩,fun _ _ _ _ _ s _ =>
      ⟨s,⟨0,Nat.zero_le _,fun _ => .skip⟩,fun _ _ => rfl,fun _ _ => rfl,fun _ h => by omega⟩⟩
  | succ j ih =>
    obtain ⟨a,k,u,ca,ea⟩ := ih
    obtain ⟨b,l,v,cb,eb⟩ := ((Calc.page C).add (.const j)).run 300 le_rfl
    obtain ⟨d,p,t,cd,ed⟩ := (Calc.field C j).run 301 (by decide)
    obtain ⟨w,hw⟩ := (Calc.field C j).poly.rad
    refine ⟨.seq a (.seq b (.seq d (.store 300 301))),k+l+p+1,u+v+t+w,
      ca.seq (cb.seq (cd.seq ⟨rfl,rfl⟩)),?_⟩
    intro x P X Y le s src
    obtain ⟨y,ey,ry,fy,arr⟩ := ea x P X Y (by omega) s src
    obtain ⟨g,eg,sg,rg⟩ := eb x P X Y (by omega) y (ry.src src)
    obtain ⟨h,eh,sh,rh⟩ := ed x P X Y (by omega) g (sg.src le_rfl (ry.src src))
    let z := h.store 300 301
    have ez : Timed P X Y (.store 300 301) h z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
    have reg := (sh.2 _ (by decide : 300<301)).trans rg
    have mem (i : ℕ) : z.mem i=if i=(D C x).page x.r+j then (D C x).field x.r j else y.mem i := by
      simp only [z,Data.store,reg,rh,sh.1,sg.1]
    refine ⟨z,(ey.seq (eg.seq (eh.seq ez))).weaken (by have := x.log;rw [add_mul,add_mul,add_mul];omega),fun i hi => ((sg.next sh).2 i hi).trans (ry i hi),?_,?_⟩
    · intro i hi
      rw [mem,if_neg (by omega)]
      exact fy i (by omega)
    · intro i hi
      rw [mem]
      by_cases e : i=j
      · subst i
        exact ⟨if_pos rfl,hw x P (by omega)⟩
      · rw [if_neg (by omega)]
        exact arr i (by omega)

def Context.atRow (x : Context) (i : ℕ) (hi : i≤x.h) : Context := {x with r:=i,rank:=hi}

def StartRow (x : Context) (i : ℕ) (s : Data) :=
  Base x.n s ∧ s.reg 175=x.h ∧ s.reg 176=i ∧ s.reg 177=x.H ∧ s.reg 179=x.t ∧
  s.reg 183=x.B ∧ s.reg 186=x.m ∧ s.reg 187=x.q

def PreserveRow (s z : Data) := ∀ j<300, j≠176 → z.reg j=s.reg j

theorem StartRow.source (src : StartRow x i s) (hi : i≤x.h) : Src (x.atRow i hi) s :=
  ⟨src.1,src.2.2.1,src.2.2.2.1,src.2.2.2.2.1,src.2.2.2.2.2.1,src.2.2.2.2.2.2.1,src.2.2.2.2.2.2.2⟩

theorem StartRow.move (src : StartRow x i s) (st : PreserveRow s z) (next : z.reg 176=j) :
    StartRow x j z := by
  obtain ⟨⟨a,b,c⟩,d,_,H,t,B,m,q⟩ := src
  refine ⟨⟨?_,?_,?_⟩,?_,next,?_,?_,?_,?_,?_⟩ <;> rw [st _ (by decide) (by decide)] <;> assumption

def Pages (C : Config) (x : Context) (R i : ℕ) (s z : Data) :=
  let d := D C x
  PreserveRow s z ∧ StartRow x i z ∧
  (∀ j, j<d.table ∨ d.page x.h+256≤j → z.mem j=s.mem j) ∧
  ∀ j< i, ∀ k<256, z.mem (d.page j+k)=d.field j k ∧ d.field j k<R

def tableLoop (c : Cmd) := Cmd.whileLE 176 175 (.seq c (.bin 176 .add 176 1))

theorem tableLoop_clean {c : Cmd} (h : Clean c) : Clean (tableLoop c) :=
  ⟨(h.seq (show Clean (.bin 176 .add 176 1) from ⟨rfl,rfl⟩)).1,
    Bool.and_eq_true_iff.mpr ⟨rfl,(h.seq (show Clean (.bin 176 .add 176 1) from ⟨rfl,rfl⟩)).2⟩⟩

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSTable
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Context
noncomputable section
variable {x : Context} {s z : Data} {j n k w i : ℕ} {C : Config} {c : Cmd}
theorem pageMono (D : Tree.Plan) (le : i≤j) : D.page i≤D.page j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)) _

theorem pageGap (D : Tree.Plan) (lt : i<j) : D.page i+256≤D.page j := by
  have h := Nat.pow_lt_pow_right (by decide : 1<2) lt
  unfold Tree.Plan.page
  omega

theorem tablePrefix (ok : Fill C 256 c k w) (P : Program) (X Y : Fin x.n → ℝ) (le : w≤P.factor)
    (fit : x.h+1<radix P x.n) (init : StartRow x 0 s) (hi : i≤x.h+1) :
    ∃ z, Advance P X Y (tableLoop c) s z (i*(k*ell x.n+3)) ∧ Pages C x (radix P x.n) i s z := by
  induction i with
  | zero =>
    exact ⟨s,fun _ _ e => by rwa [zero_mul,zero_add],fun _ _ _ => rfl,init,
      fun _ _ => rfl,fun _ h => by omega⟩
  | succ i ih =>
    obtain ⟨v,ev,sv,rv,fv,arr⟩ := ih (by omega)
    have ih' : i≤x.h := by omega
    obtain ⟨y,ey,sy,fy,ay⟩ := ok (x.atRow i ih') P X Y le v (rv.source ih')
    change Timed P X Y c v y (k*ell x.n) at ey
    let z := y.write (radix P x.n) 176 (y.reg 176+y.reg 1)
    have ez : Timed P X Y (.bin 176 .add 176 1) y z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
    have reg : z.reg 176=i+1 := by
      simp [z,Data.write,sy 176 (by decide),sy 1 (by decide),rv.2.2.1,rv.1.2.1,
        Nat.mod_eq_of_lt (hi.trans_lt fit)]
    have cond : v.reg 176≤v.reg 175 := by rw [rv.2.2.1,rv.2.1];exact ih'
    have mov : PreserveRow v z := fun j hj ne => (if_neg ne : z.reg j=y.reg j).trans (sy _ hj)
    change MS.Frame v y ((D C x).page i) 256 at fy
    refine ⟨z,(ev.trans ((ey.seq ez).advance cond)).weaken (by rw [Nat.succ_mul];omega),
      fun j hj ne => (mov j hj ne).trans (sv j hj ne),rv.move mov reg,?_,?_⟩
    · intro j hj
      have low : (D C x).table≤(D C x).page i := Nat.le_add_right _ _
      have hig := pageMono (D C x) ih'
      exact (fy j (by omega)).trans (fv _ hj)
    · intro j hj t ht
      by_cases eq : j=i
      · subst j;exact ay _ ht
      · have lt : j< i := by omega
        have gap := pageGap (D C x) lt
        exact ⟨(fy _ (Or.inl (by omega))).trans (arr j lt t ht).1,(arr j lt t ht).2⟩

def Table (C : Config) (x : Context) (R : ℕ) (s z : Data) :=
  let d := D C x
  Keep s z ∧ Src x z ∧ (∀ j, j<d.table ∨ d.page x.h+256≤j → z.mem j=s.mem j) ∧
    ∀ r≤x.h, ∀ i<256, z.mem (d.page r+i)=d.field r i ∧ d.field r i<R

theorem table (C : Config) : ∃ (c : Cmd) (k w : ℕ), Clean c ∧
    ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
      ∀ s, x.r=0 → Src x s → ∃ z, Timed P X Y c s z (k*(ell x.n+1)^2) ∧
        Table C x (radix P x.n) s z := by
  let b : Bindings := [(175,Context.h)]
  have good : Good b := by simp [b,Good]
  obtain ⟨a,l,u,ca,ea⟩ := supply good ⟨Calc.h,trivial⟩
  obtain ⟨c,k,w,cc,ec⟩ := fill C 256
  obtain ⟨p,hp⟩ := Calc.h_short
  obtain ⟨v,hv⟩ := (Calc.h.poly.add (Poly.const 1)).rad
  refine ⟨.seq a (.seq (tableLoop c) (.const 176 0)),l+(p+1)*(k+3)+3,u+v+w,
    ca.seq ((tableLoop_clean cc).seq ⟨rfl,rfl⟩),?_⟩
  intro x P X Y le s hr src
  obtain ⟨y,ey,sy⟩ := ea x P X Y (by omega) s src
  have rs := sy.src good src
  have init : StartRow x 0 y := ⟨rs.base,sy.2.2.1.2.1,rs.r.trans hr,rs.H,rs.t,rs.B,rs.m,rs.q⟩
  have fit := hv x P (by omega)
  obtain ⟨m,em,sm,rm,fm,am⟩ := tablePrefix ec P X Y (by omega) fit init le_rfl
  have done : Timed P X Y (tableLoop c) m m 2 :=
    ⟨2,le_rfl,fun _ => .whileFalse (by rw [rm.2.2.1,rm.2.1];omega)⟩
  let z := m.write (radix P x.n) 176 0
  have ez : Timed P X Y (.const 176 0) m z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have mv : PreserveRow y z := fun j hj ne => (if_neg ne : z.reg j=m.reg j).trans (sm _ hj ne)
  have rs' : StartRow x x.r z := init.move mv (by simp [z,Data.write,hr])
  have time : (x.h+1)*(k*ell x.n+3)≤(p+1)*(k+3)*(ell x.n+1)^2 := by
    have h₁ : x.h+1≤(p+1)*(ell x.n+1) := by have := hp x;rw [add_mul,mul_add];omega
    have h₂ : k*ell x.n+3≤(k+3)*(ell x.n+1) := by rw [add_mul,mul_add];omega
    exact (Nat.mul_le_mul h₁ h₂).trans_eq (by ring)
  refine ⟨z,(ey.seq ((em _ _ done).seq ez)).weaken ?_,(sy.keep good).trans
    (fun j hj => mv j (by unfold Fixed at hj;omega) (by unfold Fixed at hj;omega)),
    ⟨rs'.1,rs'.2.2.1,rs'.2.2.2.1,rs'.2.2.2.2.1,rs'.2.2.2.2.2.1,rs'.2.2.2.2.2.2.1,
      rs'.2.2.2.2.2.2.2⟩,fun j hj => (fm j hj).trans (congrFun sy.1 j),fun r hr => am _ (by omega)⟩
  have e := Nat.le_self_pow (by decide : 2≠0) (ell x.n+1)
  have g := Nat.mul_le_mul_left l (show ell x.n≤(ell x.n+1)^2 by omega)
  conv_rhs => rw [add_mul,add_mul]
  omega

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSPrefill
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS Projection NormalSolve
noncomputable section
variable {x : Context} {s z : Data} {C : Config} {N p a i j : ℕ}
theorem precMono (D : Tree.Plan) (hk : 2≤D.K) (le : i≤j) : D.prec i≤D.prec j := by
  apply Nat.pow_le_pow_right (by omega : 0<D.K)
  unfold Tree.Plan.mult Fast.depth
  apply max_le_max le_rfl
  apply Nat.clog_mono_right
  have u := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le_sub_right le 1)
  have v : middle D.a (i-1)≤middle D.a (j-1) := by unfold middle Projection.bits inverseBits;omega
  unfold Tree.Plan.level ibits Schur.dyadicBits Schur.requiredBits extra entryBits
  gcongr

def Cache (C : Config) (x : Context) (N : ℕ) (s : Data) :=
  Code s (zwidth C x) (zeroAt x.n) 0 ∧
    ∀ r≤x.h, ∀ i<256, s.mem ((D C x).page r+i)=(D C x).field r i ∧ (D C x).field r i<N

theorem shortenZero (h : Code s p a 0) (le : i≤p) : Code s i a 0 := by
  intro k hk
  rw [h k (hk.trans_le le)]
  simp [res]

theorem Cache.gram (h : Cache C x N s) : Code s (G C x).q (G C x).zero 0 :=
  shortenZero h.1 ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem Cache.final (h : Cache C x N s) : Code s (F C x).q (F C x).zero 0 :=
  shortenZero h.1 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem Cache.sheet (h : Cache C x N s) (room : Room C x N) : (D C x).Sheet N s := by
  obtain ⟨_,z,t,g,f,_,_⟩ := room.layout
  have table := room.table
  constructor
  · intro r hr
    have := pageMono (D C x) (show r≤x.h from hr)
    exact ⟨show (D C x).page r+256<stackAt x.n by omega,h.2 r hr⟩
  · intro r hr
    have le : (D C x).prec r≤zwidth C x :=
      (precMono _ room.tree.k hr).trans (Nat.le_add_left _ _)
    exact ⟨show zeroAt x.n+(D C x).prec r≤stackAt x.n by omega,shortenZero h.1 le⟩

theorem Cache.after {a b : ℕ} (h : Cache C x N s) (room : Room C x N)
    (band : Band x s z a b) (le : firstAt x.n≤a) : Cache C x N z := by
  obtain ⟨_,v,t,_,_,_,_⟩ := room.layout
  refine ⟨band.code h.1 (Or.inl (by omega)),fun r hr i hi => ?_⟩
  have := room.table
  have := pageMono (D C x) hr
  rw [band.mem _ (Or.inl (by omega))]
  exact h.2 _ hr _ hi

def Prefill (C : Config) (c : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    Room C x (radix P x.n) → ∀ s, Src x s →
    ∃ z, Timed P X Y c s z (k*ticks C x) ∧
      Band x s z (zeroAt x.n) (firstAt x.n) ∧ Cache C x (radix P x.n) z

theorem prefill (C : Config) : ∃ c k w, Clean c ∧ Prefill C c k w := by
  obtain ⟨a,k,u,ca,ea⟩ := Canvas.print (blank C) (f:=fun _ => 1) (g:=fun _ => 0)
    (.const 1) (.const 0) false
  obtain ⟨b,l,v,cb,eb⟩ := table C
  refine ⟨.seq a b,k+3+l,u+v,ca.seq cb,?_⟩
  intro x P X Y le h s src
  obtain ⟨y,ey,fy,arr⟩ := ea x P X Y (by omega) s src h.blank
  obtain ⟨z,ez,keep,sz,mz,read⟩ := eb x P X Y (by omega) y h.rank fy.1
  have zero : Code y (zwidth C x) (zeroAt x.n) 0 := by
    have q := arr (0:Fin 1) (0:Fin 1)
    simpa [blank,Canvas.row,Canvas.value,Grid.row] using q
  have lo : Band x s y (zeroAt x.n) (tableAt x.n) := by
    apply fy.band.mono le_rfl
    change zeroAt x.n+1*1*zwidth C x≤_
    rw [one_mul,one_mul];exact h.zero.le
  have hi : Band x y z (tableAt x.n) (firstAt x.n) :=
    ⟨sz,keep,fun j hj => mz j (hj.imp_right (fun h' => h.table.le.trans h'))⟩
  have rate := meter C x
  obtain ⟨_,z₀,t,_,_,_,_⟩ := h.layout
  exact ⟨z,(ey.seq ez).weaken
    (money (money (Nat.mul_le_mul_left k rate.log) (rate.blank h.base.2.1))
      (Nat.mul_le_mul_left l rate.poly)),
    lo.trans hi (by omega) t,hi.code zero (Or.inl z₀),read⟩

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSInitialize
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS Projection NormalSolve Matrix
noncomputable section
def firstQ (x : Context) (M : Fin x.m → Fin x.q → ℝ) := initialized x.B x.i (inputZ M x.i)

def firstMem (C : Config) (x : Context) (s : Data) (Q : AugZ x.m x.q) :=
  Holds (G C x) (firstAt x.n) 2 s (flat Q)

def near (x : Context) (M : Fin x.m → Fin x.q → ℝ) (Q : AugZ x.m x.q) :=
  Tree.Close M x.a x.h Q 1

variable {x : Context} {s z : Data} {C : Config} {N : ℕ}
theorem Room.range (h : Room C x N) : 2≤(2:ℝ)^x.B ∧ (x.m:ℝ)≤2^x.B := by
  have hn : 2*x.n ≤ 2^x.B :=
    (Nat.le_pow_clog (by decide : 1<2) (2*x.n)).trans (Nat.pow_le_pow_right (by decide) h.lo)
  have := x.large
  have := x.rows
  exact ⟨by exact_mod_cast (show 2≤2^x.B by omega),by exact_mod_cast (show x.m≤2^x.B by omega)⟩

theorem GramInput.move {M : Fin x.m → Fin x.q → ℝ}
    (arr : GramInput C x s M) (mem : z.mem=s.mem) : GramInput C x z M :=
  ⟨fun i j k hk => by rw [mem];exact arr.1 i j k hk,
    fun i j k hk => by rw [mem];exact arr.2 i j k hk⟩

def Initialize (C : Config) (c : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    Room C x (radix P x.n) → ∀ s, Src x s → ∀ M, Input x s M →
    ∃ z, Timed P X Y c s z (k*ticks C x) ∧
      Band x s z (zeroAt x.n) (G C x).limit ∧ Cache C x (radix P x.n) z ∧
      firstMem C x z (firstQ x M) ∧ near x M (firstQ x M)

set_option maxHeartbeats 900000 in
theorem beginTrial (C : Config) : ∃ c k w, Clean c ∧ Initialize C c k w := by
  let d := Desk.gram C
  have args := (Calc.frac.add d.bits).add Calc.frac
  obtain ⟨a,k,u,ca,ea⟩ := prefill C
  obtain ⟨b,l,v,cb,eb⟩ := augment C
  obtain ⟨e,p,w,ce,ee⟩ := d.prepare args Calc.grid_root (Calc.const 0) C.S (fun _ => rfl)
  refine ⟨.seq a (.seq b (.seq e (project C.S C.K))),k+(l+(p+1+1)),u+v+w,
    ca.seq (cb.seq (ce.seq (project_clean _ _))),?_⟩
  intro x P X Y le h s src M arr
  obtain ⟨s₁,e₁,b₁,cache⟩ := ea x P X Y (by omega) h s src
  have m₁ : Input x s₁ M := ⟨arr.1, Canvas.retain (A:=raw) b₁ arr.2 le_rfl (Or.inl h.input)⟩
  obtain ⟨s₂,e₂,b₂,m₂⟩ := eb x P X Y (by omega) h s₁ b₁.src M m₁
  obtain ⟨s₃,e₃,k₃,sr₃,mem₃,v₃⟩ :=
    ee x P X Y (by omega) s₂ b₂.src h.gram h.firstPos (cache.after h b₂ le_rfl).gram
  let tape := fun _ : ℕ => (⟨0,radix_pos P _⟩ : Fin (radix P x.n))
  have arr₃ := m₂.move mem₃
  obtain ⟨z,e₄,b₄,out,err⟩ := verified_initial (C:=G C x) (i:=x.i) (B:=x.B)
    P X Y tape s₃ M rfl h.pos x.cols h.range.1 h.range.2 arr.1
    v₃.board v₃.q v₃.l v₃.shift arr₃.1 arr₃.2
  have last : Band x s₁ z (firstAt x.n) (G C x).limit :=
    (b₂.same (.setup sr₃ k₃ mem₃)).same ((Band.write sr₃ b₄).mono (Nat.le_add_right _ _) le_rfl)
  have rate := meter C x
  have cost := rate.gram
  unfold stage at cost
  have time := rate.pre (k:=p) (show setupTime (G C x) x.l≤ticks C x by omega)
  have pz := rate.project
  have firstEnd : firstAt x.n≤(G C x).limit := Nat.le_add_right _ _
  obtain ⟨_,zero,t,_,_,_,_⟩ := h.layout
  refine ⟨z,(e₁.seq (e₂.seq (e₃.seq e₄))).weaken ?_,
    b₁.trans last (by omega) firstEnd,cache.after h last le_rfl,out,err⟩
  apply money le_rfl
  apply money le_rfl
  apply money time
  rw [one_mul]
  exact pz

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSFinalInput
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS Projection NormalSolve Matrix
noncomputable section
def FinalInput (C : Config) (x : Context) (s : Data) (Q : AugZ x.m x.q) (d : Fin x.m → ℤ) :=
  Holds (F C x) (lastAt x.n) 0 s (flat Q) ∧
  Holds (F C x) (lastAt x.n) 1 s (flat (scaling x.q x.v d))

def Check (C : Config) (c : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    Room C x (radix P x.n) → ∀ s, Src x s → Cache C x (radix P x.n) s →
    ∀ Q d, FinalInput C x s Q d → Bounded (2^x.h) (vec x.v d) →
    ∃ z, Timed P X Y c s z (k*ticks C x) ∧
      Band x s z (lastAt x.n) (F C x).limit ∧ FinalInput C x z Q d ∧
      (z.reg 3=0 ↔ cap x.B x.v d)

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSTraverse
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS Projection NormalSolve Matrix
noncomputable section
variable {x : Context} {s z : Data} {C : Config} {N : ℕ}
def treeArgs : Bindings :=
  [(120,fun _ => 0),(121,fun x => stackAt x.n),(122,fun x => 2^x.h),
    (123,fun _ => 2),(138,fun _ => 0),(160,fun x => tableAt x.n),(161,fun x => span x.n)]

def TreeInput (C : Config) (x : Context) (s : Data) (Q : AugZ x.m x.q) :=
  Holds (R C x) (stackAt x.n) 0 s (flat Q)

def exec (x : Context) (Q : AugZ x.m x.q) := executeZ x.a x.H x.h false Q

def Traverse (C : Config) (c : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    Room C x (radix P x.n) → ∀ s, Src x s → Cache C x (radix P x.n) s →
    ∀ M Q, near x M Q → TreeInput C x s Q →
    ∃ z, Timed P X Y c s z (k*ticks C x) ∧
      Band x s z (stackAt x.n) (D C x).limit ∧ z.reg 138=(exec x Q).1.toNat ∧
      (D C x).Values x.h (stackAt x.n) z (exec x Q).2

theorem root_store (P : Program) (X Y : Fin x.n → ℝ) (s : Data)
    (h : Room C x (radix P x.n)) (state : (D C x).State x.n x.h (stackAt x.n) 0 false s) :
    ∃ z, Timed P X Y Stack.root s z 7 ∧ Stable s z 4 ∧ MS.Frame s z (stackAt x.n) 3 ∧
      Saved z (stackAt x.n) (D C x).initLink := by
  have base := state.1.1
  have cap : stackAt x.n+2<radix P x.n ∧ 3<radix P x.n := by
    have b := h.tree.span
    have d := (D C x).root.limit.trans_lt h.tree.top
    change stackAt x.n+(D C x).span<radix P x.n at d
    omega
  have addr : s.reg 121=stackAt x.n := state.2.1.2.1
  have order : s.reg 122=2^x.h := state.2.1.2.2
  let v := s.write (radix P x.n) 2 (s.reg 121+s.reg 9)
  have ev : Timed P X Y (.bin 2 .add 121 9) s v 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have vs : Stable s v 4 := fun j hj => if_neg (by omega)
  have ptr : v.reg 2=stackAt x.n := by
    simp [v,Data.write,addr,base.2.2,Nat.mod_eq_of_lt (show stackAt x.n<radix P x.n by omega)]
  let tape := fun _ : ℕ => (⟨0,radix_pos P _⟩ : Fin (radix P x.n))
  obtain ⟨z,ez,sz,_,fz,out⟩ := save_correct P X Y tape v (FM.base_keep base vs)
    (show v.reg 121=stackAt x.n from addr) (show v.reg 122=2^x.h from order) ptr cap.1 cap.2
  exact ⟨z,ev.seq ez,fun _ hj => (sz _ hj).trans (vs _ hj),fz,out⟩

theorem treeState (h : (D C x).State x.n x.h (stackAt x.n) 0 false s) (st : Stable s z 4) :
    (D C x).State x.n x.h (stackAt x.n) 0 false z :=
  ⟨⟨FM.base_keep h.1.1 st,(st _ (by decide)).trans h.1.2.1,
    (st _ (by decide)).trans h.1.2.2.1,(st _ (by decide)).trans h.1.2.2.2⟩,
    ⟨(st _ (by decide)).trans h.2.1.1,(st _ (by decide)).trans h.2.1.2.1,
      (st _ (by decide)).trans h.2.1.2.2⟩,(st _ (by decide)).trans h.2.2⟩

set_option maxHeartbeats 800000 in
theorem traverse (C : Config) : ∃ c k w, Clean c ∧ Traverse C c k w := by
  have good : Good treeArgs := by simp [Good,treeArgs,List.nodup_cons]
  have loadable : Loadable treeArgs := ⟨.const 0,Calc.top,Calc.pad,.const 2,.const 0,
    Calc.table,Calc.span',trivial⟩
  obtain ⟨a,k,w,ca,ea⟩ := supply good loadable
  refine ⟨.seq a (.seq Stack.root (Tree.Plan.run C.S C.K)),k+(7+1),w,
    ca.seq (Clean.seq ⟨rfl,rfl⟩ (Tree.Plan.clean _ _)),?_⟩
  intro x P X Y le h s src cache M Q nearQ arr
  obtain ⟨v,ev,sv⟩ := ea x P X Y le s src
  have srcv := sv.src good src
  obtain ⟨t,b,p,two,f,tbl,sp,_⟩ := sv.2.2
  have state : (D C x).State x.n x.h (stackAt x.n) 0 false v :=
    ⟨⟨srcv.base,two.2.1,tbl.2.1,sp.2.1⟩,⟨t.2.1,b.2.1,p.2.1⟩,f.2.1⟩
  obtain ⟨u,eu,su,fu,save⟩ := root_store P X Y v h state
  have init : Band x s u (stackAt x.n) (stackAt x.n+3) :=
    ⟨srcv.move su (by decide),(sv.keep good).trans (.of_stable su (by decide)),
      fun i hi => (fu i hi).trans (congrFun sv.1 i)⟩
  have cell : TreeInput C x u Q := by
    apply Canvas.retain (A:=(Desk.root C).slot 0) init arr le_rfl
    right
    change stackAt x.n+3≤stackAt x.n+0*(R C x).step+3
    simp
  have low : firstAt x.n≤stackAt x.n := h.layout.2.2.2.1.trans h.layout.2.2.2.2.1
  have env := (cache.after h init low).sheet h
  let tape := fun _ : ℕ => (⟨0,radix_pos P _⟩ : Fin (radix P x.n))
  obtain ⟨z,ez,fz,stop,out⟩ := Tree.Plan.run_correct P X Y tape u h.tree env (treeState state su)
    save cell M nearQ
  have last : Band x u z (stackAt x.n+3) (D C x).limit :=
    ⟨init.src.move fz.1 (by decide),.of_stable fz.1 (by decide),fz.2⟩
  have rate := meter C x
  have top : stackAt x.n+3≤(D C x).limit :=
    (Nat.add_le_add_left h.tree.span.le _).trans (D C x).root.limit
  refine ⟨z,(ev.seq (eu.seq ez)).weaken ?_,init.trans last (by omega) top,stop,out⟩
  apply money (Nat.mul_le_mul_left k rate.log)
  apply money (by have := rate.pos;omega)
  rw [one_mul];exact rate.tree

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSExchange
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS Projection NormalSolve Matrix
noncomputable section
variable {x : Context} {s z : Data} {C : Config} {N : ℕ}
  {Q : AugZ x.m x.q} {M : Fin x.m → Fin x.q → ℝ}
theorem firstFits (h : Room C x N) (close : near x M Q) :
    ∀ i j, Fits (G C x).q (flat Q i j) := by
  have width := h.gram.fixed.2.2.1
  have hu : x.f+x.f≤(G C x).b := (gram_width x.m x.q x.B x.i).1
  have lim : x.u ≤ x.f := by
    change x.i + Nat.clog 2 (2*x.m)+2≤x.i +Nat.clog 2 x.m+4
    have log : Nat.clog 2 (2*x.m)≤ Nat.clog 2 x.m+1 :=
      Nat.clog_le_of_le_pow (by rw [pow_succ'];exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
    omega
  exact fun i j => (Tree.Close.small close i j).widen (show 2*x.u+3≤(G C x).q by omega)

def Steps (C : Config) (c : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    Room C x (radix P x.n) → ∀ s, Src x s → Cache C x (radix P x.n) s →
    ∀ M Q, near x M Q → firstMem C x s Q →
    ∃ z, Timed P X Y c s z (k*ticks C x) ∧
      Band x s z (stackAt x.n) (D C x).limit ∧ z.reg 138=(exec x Q).1.toNat ∧
      (D C x).Values x.h (stackAt x.n) z (exec x Q).2 ∧ firstMem C x z Q

theorem steps (C : Config) : ∃ c k w, Clean c ∧ Steps C c k w := by
  let g := Desk.gram C
  let r := Desk.root C
  obtain ⟨a,k,u,ca,ea⟩ := Canvas.copy (g.slot 2) (r.slot 0) Calc.l Calc.l
  obtain ⟨b,l,v,cb,eb⟩ := traverse C
  refine ⟨.seq a b,k+1+l,u+v,ca.seq cb,?_⟩
  intro x P X Y le h s src cache M Q close arr
  have firstEnd := h.endG.trans h.layout.2.2.2.2.1
  have sep : Apart ((g.slot 2).a x) ((g.slot 2).size x x.l) ((r.slot 0).a x) ((r.slot 0).size x x.l) :=
    Or.inl ((g.endSlot h.gram (by decide) le_rfl).trans (firstEnd.trans (r.beginSlot 0)))
  obtain ⟨y,ey,fy,my⟩ := ea x P X Y (by omega) s src (g.full h.gram (by decide))
    (r.full h.root (by decide)) sep (flat Q) arr (fun _ => firstFits h close)
  have by' := (r.overwrite h.root (by decide) le_rfl fy).mono le_rfl (D C x).root.limit
  have low := (show firstAt x.n≤(G C x).limit from Nat.le_add_right _ _).trans firstEnd
  obtain ⟨z,ez,bz,reg,mz⟩ := eb x P X Y (by omega) h y fy.1 (cache.after h by' low) M Q close my
  have rate := meter C x
  exact ⟨z,(ey.seq ez).weaken (money (rate.pre rate.root) le_rfl),by'.same bz,reg,mz,
    g.save h.gram (by decide : 2≤8) le_rfl le_rfl arr (by'.same bz) (Or.inl firstEnd)⟩

def Exchange (C : Config) (c : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    Room C x (radix P x.n) → ∀ s, Src x s →
    ∀ M Q d, near x M Q → firstMem C x s Q → (D C x).Values x.h (stackAt x.n) s d →
    Bounded (2^x.h) (vec x.v d) →
    ∃ z, Timed P X Y c s z (k*ticks C x) ∧
      Band x s z (lastAt x.n) (F C x).limit ∧ FinalInput C x z Q d

set_option maxHeartbeats 900000 in
theorem exchange (C : Config) : ∃ c k w, Clean c ∧ Exchange C c k w := by
  let g := Desk.gram C
  let r := Desk.root C
  let f := Desk.final C
  obtain ⟨a,k,u,ca,ea⟩ := Canvas.copy (g.slot 2) (f.slot 0) Calc.l Calc.l
  obtain ⟨b,l,v,cb,eb⟩ := Canvas.copy (r.slot 1) (f.slot 1) Calc.l Calc.l
  refine ⟨.seq a b,k+1+(l+1),u+v,ca.seq cb,?_⟩
  intro x P X Y le h s src M Q d close arr vals hd
  have sep : Apart ((g.slot 2).a x) ((g.slot 2).size x x.l) ((f.slot 0).a x) ((f.slot 0).size x x.l) :=
    Or.inl ((g.endSlot h.gram (by decide) le_rfl).trans (h.endG.trans (f.beginSlot 0)))
  obtain ⟨y,ey,fy,my⟩ := ea x P X Y (by omega) s src (g.full h.gram (by decide))
    (f.full h.final (by decide)) sep (flat Q) arr (fun _ => firstFits h close)
  have by' := f.overwrite h.final (by decide) le_rfl fy
  have live := r.save h.root (by decide : 1≤8) (le_refl x.l) (le_refl x.l)
    (M:=flat (scaling x.q x.v d)) vals by' (Or.inr h.endF)
  have sep' : Apart ((r.slot 1).a x) ((r.slot 1).size x x.l) ((f.slot 1).a x) ((f.slot 1).size x x.l) :=
    Or.inr ((f.endSlot h.final (by decide) le_rfl).trans (h.endF.trans (r.beginSlot 1)))
  obtain ⟨z,ez,fz,mz⟩ := eb x P X Y (by omega) y fy.1 (r.full h.root (by decide))
    (f.full h.final (by decide)) sep' (flat (scaling x.q x.v d)) live
    (fun _ => h.tree.factors (D C x).root hd)
  have separate : (f.slot 0).a x+(f.slot 0).size x x.l≤(f.slot 1).a x :=
    (f.cap h.final (by decide) (le_refl x.l)).1.trans
      (((F C x).slot_lt (lastAt x.n) (by decide : 0<1)).trans (Nat.le_add_right _ _))
  have out := Canvas.retain (A:=f.slot 0) fz.band my le_rfl (Or.inl separate)
  have bz := f.overwrite h.final (by decide) le_rfl fz
  have rate := meter C x
  exact ⟨z,(ey.seq ez).weaken (money (rate.pre rate.f) (rate.pre rate.f)),
    by'.same bz,out,mz⟩

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCheckScan
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS Projection NormalSolve Matrix Finset
noncomputable section
variable {C : Config} {x : Context} {s z : Data} {N : ℕ} {d : Fin x.m → ℤ}
theorem FinalInput.move {Q : AugZ x.m x.q}
    (arr : FinalInput C x s Q d) (mem : z.mem=s.mem) : FinalInput C x z Q d :=
  ⟨fun i j k hk => by rw [mem];exact arr.1 i j k hk,
    fun i j k hk => by rw [mem];exact arr.2 i j k hk⟩

def diff (x : Context) (d : Fin x.m → ℤ) (i : Fin x.m) := (2:ℤ)^(6*x.B+x.v)-d i

theorem Room.diffFits (h : Room C x N) (hd : Bounded (2^x.h) (vec x.v d)) (i : Fin x.m) :
    Fits (F C x).q (diff x d i) := by
  have h₁ : 2*(x.u+1+x.v)≤(F C x).b := (final_width x.m x.q x.a x.T x.B).1
  have h₂ : entryBits x.m (x.a+10*x.B)<(F C x).b := (final_width x.m x.q x.a x.T x.B).2
  have h₃ := h.final.fixed.2.2.1
  have h₄ : 2^x.h≤x.u := by unfold Context.u grid entryBits Projection.bits;omega
  unfold entryBits at h₂
  have lim₁ : (2:ℤ)^(2^x.h+x.v)<2^((F C x).q-1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have lim₂ : (2:ℤ)^(6*x.B+x.v)<2^((F C x).q-1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have small : (d i:ℝ)≤2^(2^x.h+x.v) := by
    rw [pow_add]
    exact (div_le_iff₀ (by positivity)).mp (hd i).2
  have pos : 0<(d i:ℝ)/2^x.v := hd.positive i
  rw [lt_div_iff₀ (by positivity),zero_mul] at pos
  have small' : d i≤(2:ℤ)^(2^x.h+x.v) := by exact_mod_cast small
  have pos' : 0<d i := by exact_mod_cast pos
  have : 0<(2:ℤ)^(6*x.B+x.v) := by positivity
  unfold Fits diff
  omega

local notation "A" => (F C x)
local notation "b" => (lastAt x.n)
local notation "a" => (Arena.slot A b 4+3)
local notation "r" => (Arena.width A+Arena.q A)
def compare := Cmd.seq (.bin 131 .add 131 124) (.seq (.bin 122 .add 144 9) scan)

theorem compare_run (P : Program) (X Y : Fin x.n → ℝ) (tape : ℕ → Fin (radix P x.n))
    (h : Room C x (radix P x.n)) (hd : Bounded (2^x.h) (vec x.v d))
    (board : Board A (radix P x.n) x.n b x.l s)
    (rm : s.reg 144=x.m)
    (arr : Holds A b 4 s (unitZ (Fin (x.m+x.q)) (6*x.B+x.v)-flat (scaling x.q x.v d))) :
    ∃ z, Timed P X Y compare s z (2+scanTime x.m) ∧
      Stable s z 131 ∧ z.mem=s.mem ∧ (z.reg 3=0 ↔ cap x.B x.v d) := by
  have fit (i : Fin x.m) : a+i.val*r+(A).q<radix P x.n := by
    let j := (@finSumFinEquiv x.m x.q) (.inl i)
    simpa only [j,Arena.grid,Grid.row,Arena.width,low_left,Nat.mul_add,Nat.add_assoc]
      using (board.cell 4 (by decide)).fits board.room j j
  have read (i : Fin x.m) : Code s (A).q (a+i.val*r) (diff x d i) := by
    let j := (@finSumFinEquiv x.m x.q) (.inl i)
    have g := arr j j
    simp only [j,Arena.grid,Grid.row,low_left,Matrix.sub_apply,unit_diag,flat_scale,
      diagonal_apply_eq,Equiv.symm_apply_apply,Sum.elim_inl] at g
    simpa only [Arena.width,Nat.mul_add,Nat.add_assoc,diff] using g

  have size : 1+x.m<radix P x.n := by
    have := h.final.sizes.2.2.2.2.2.2.1
    have := h.pos
    unfold Context.l at *
    omega
  have stride : r<radix P x.n := by
    have := h.final.fixed.step
    have := h.final.sizes.2.2.2.2.2.1
    have := Nat.mul_le_mul_right (A).q
      (Nat.le_mul_of_pos_right (A).D h.final.fixed.2.2.2.1)
    unfold Arena.width
    omega
  let u := s.write (radix P x.n) 131 (s.reg 131+s.reg 124)
  let v := u.write (radix P x.n) 122 (u.reg 144+u.reg 9)
  have eu : Timed P X Y (.bin 131 .add 131 124) s u 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have ev : Timed P X Y (.bin 122 .add 144 9) u v 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have rr : v.reg 131=r := by
    simp [v,u,Data.write,board.bank.col.2.1,board.bank.total.2.1,Nat.mod_eq_of_lt stride]
  have m : v.reg 122=x.m := by
    simp [v,u,Data.write,rm,board.bank.base.2.2,Nat.mod_eq_of_lt (by omega : x.m<radix P x.n)]
  obtain ⟨z,ez,sz,mz,flag⟩ := scan_correct P X Y tape v (diff x d) m
    (board.bank.ptr 4 (by decide)).2.1 board.bank.total.2.1 rr board.bank.base size
    h.final.fixed.qpos fit read (h.diffFits hd)
  refine ⟨z,((eu.seq (ev.seq ez))).weaken (by omega),?_,mz,?_⟩
  · intro j hj
    exact (sz _ (by omega)).trans ((if_neg (show j≠122 by omega)).trans
      (if_neg (show j≠131 by omega)))
  · rw [flag,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    simp [diff,cap,sub_neg]

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCheck
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS Projection NormalSolve Matrix
noncomputable section
def capScan := Cmd.seq (paint 3 (Emit.diag (Emit.pow 147)))
  (.seq ((sumPins 3 1 4 false false).run Update.sub) compare)

theorem capScan_clean : Clean capScan := ⟨rfl,rfl⟩

set_option maxHeartbeats 900000 in
theorem check (C : Config) : ∃ c k w, Clean c ∧ Check C c k w := by
  obtain ⟨a,k,w,ca,ea⟩ := (Desk.final C).prepare (Calc.const 0) (Calc.const 0)
    (((Calc.const 6).mul Calc.B).add Calc.weight_root) C.S (fun _ => rfl)
  refine ⟨.seq a capScan,k+3,w,ca.seq capScan_clean,?_⟩
  intro x P X Y fw room s src cache Q d arr hd
  obtain ⟨s₁,e₁,k₁,sr₁,m₁,v₁⟩ := ea x P X Y fw s src room.final room.lastPos cache.final
  have input := arr.move m₁
  let tape := fun _ : ℕ => (⟨0,radix_pos P _⟩ : Fin (radix P x.n))
  obtain ⟨s₂,e₂,w₂,i₂⟩ := paint_unit P X Y tape s₁ v₁.board 3 (by decide) v₁.pow ⟨rfl,rfl⟩
  have a₂ : FinalInput C x s₂ Q d := ⟨w₂.other (by decide) (by decide) input.1,
    w₂.other (by decide) (by decide) input.2⟩
  obtain ⟨s₃,e₃,w₃,d₃⟩ := binary P X Y tape s₂ w₂.after 3 1 4 false false true
    (by decide) (by decide) (by decide) (by decide) (by decide) i₂ a₂.2
  have a₃ : FinalInput C x s₃ Q d := ⟨w₃.other (by decide) (by decide) a₂.1,
    w₃.other (by decide) (by decide) a₂.2⟩
  have loc := w₂.loc.trans w₃.loc le_rfl
  obtain ⟨z,e₄,st,mem,test⟩ := compare_run P X Y tape room hd w₃.after
    ((loc.stable _ (by decide)).trans v₁.m) d₃
  have b₁ : Band x s s₁ (lastAt x.n) (F C x).limit := .setup sr₁ k₁ m₁
  have b₃ := Band.write sr₁ loc.keep
  have b₄ : Band x s₃ z (lastAt x.n) (F C x).limit :=
    .setup (b₃.src.move st (by decide)) (.of_stable st (by decide)) mem
  refine ⟨z,(e₁.seq (e₂.seq (e₃.seq e₄))).weaken ?_,
    (b₁.same (b₃.mono (Nat.le_add_right _ _) le_rfl)).same b₄,a₃.move mem,test⟩
  have rate := meter C x
  have le := rate.final
  have small := x.ml
  have t := Nat.mul_le_mul_left k rate.log
  have pos := rate.pos
  rw [Nat.add_mul]
  unfold stage scanTime at *
  omega

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSFinalUpdate
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS Projection NormalSolve Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {x : Context} {s z : Data} {C : Config} {N : ℕ}
  {Q : AugZ x.m x.q} {M : Fin x.m → Fin x.q → ℝ}
def lastQ (x : Context) (Q : AugZ x.m x.q) (d : Fin x.m → ℤ) :=
  advanceZ x.a (finalBits x.a x.T x.B) x.u x.v x.e Q d

theorem width_final (C : Config) (x : Context) :
    2*(x.u+1+x.v)≤(F C x).b ∧ x.e<(F C x).b :=
  final_width x.m x.q x.a x.T x.B

theorem Room.steps (h : Room C x N) : x.B≤2^x.h :=
  budget_le_pad x.large x.m h.lo h.base.2.2.1

theorem near.last (a : near x M Q) (h : Room C x N) :
    ‖decode x.u Q-projection M 1‖≤tol (x.j+8*2^x.h+6) := by
  apply a.trans
  apply tol_anti
  change x.a+10*x.B+8*2^x.h+6 ≤ x.a+64*2^x.h
  have := h.steps
  have := x.log.trans h.lo
  omega

def Finish (C : Config) (c : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    Room C x (radix P x.n) → ∀ s, Src x s → Cache C x (radix P x.n) s →
    ∀ M Q d, near x M Q → FinalInput C x s Q d → Bounded (2^x.h) (vec x.v d) →
    ∃ z, Timed P X Y c s z (k*ticks C x) ∧
      Band x s z (lastAt x.n) (F C x).limit ∧
      Holds (F C x) (lastAt x.n) 2 z (flat (lastQ x Q d)) ∧ Small x.e (flat (lastQ x Q d))

set_option maxHeartbeats 900000 in
theorem finish (C : Config) : ∃ c k w, Clean c ∧ Finish C c k w := by
  let f := Desk.final C
  have arg := f.bits.total' Calc.grid_root Calc.weight_root
  obtain ⟨a,k,w,ca,ea⟩ := f.prepare arg Calc.answer (Calc.const 0) C.S (fun _ => rfl)
  refine ⟨.seq a (.seq scales (update C.S C.K)),k+5,w,
    ca.seq (scales_clean.seq (update_clean _ _)),?_⟩
  intro x P X Y le h s src cache M Q d close arr hd
  obtain ⟨v,ev,kv,sv,mv,pv⟩ := ea x P X Y le s src h.final h.lastPos cache.final
  have input := arr.move mv
  let tape := fun _ : ℕ => (⟨0,radix_pos P _⟩ : Fin (radix P x.n))
  obtain ⟨y,ey,fy,by',my⟩ := scales_correct P X Y tape v pv.board pv.factors input.1 input.2
  have shift := pv.shift.keep fy.keep.1
  have high := width_final C x
  obtain ⟨z,ez,fz,out,err⟩ := verified_update (e:=x.a) (j:=x.j) (h:=2^x.h)
    P X Y tape y by' shift my M 1 h.base.1 x.cols rfl high.1 high.2 hd (close.last h)
  have valid : Band x s v (lastAt x.n) (F C x).limit := .setup sv kv mv
  have clean := (Band.write sv (fy.keep.trans fz le_rfl)).mono (Nat.le_add_right _ _) le_rfl
  have rate := meter C x
  have bound := rate.final
  unfold stage at bound
  refine ⟨z,(ev.seq (ey.seq ez)).weaken ?_,valid.same clean,out,?_⟩
  · change k*ell x.n+setupTime (F C x) x.l + (3*paintTime (F C x) x.l+updateTime (F C x) x.l)≤_
    have := rate.update
    have := Nat.mul_le_mul_left k rate.log
    rw [add_mul]
    omega
  · exact projection_small (err.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num))))

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSPackSpec
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS
noncomputable section
def Pack (C : Config) (c : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    Room C x (radix P x.n) → ∀ s, Src x s →
    ∀ y : Fin x.q → ℤ, Column s (F C x).q (answerAddr (F C x) (lastAt x.n) x.m) (F C x).width y →
    ∃ z, Timed P X Y c s z (k*ticks C x) ∧ Returned x.n s z x.t x.B y

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSPack
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS Projection NormalSolve Matrix
noncomputable section
variable {C : Config} {x : Context} {N : ℕ}
theorem Room.outputWidth_le (h : Room C x N) : x.w≤(F C x).q := by
  have wide := h.final.fixed.2.2.1
  have bits : entryBits x.m (x.a+10*x.B)<(F C x).b := (final_width x.m x.q x.a x.T x.B).2
  unfold entryBits at bits
  unfold Context.w outputWidth
  omega

def markSuccess := Cmd.seq (.const 140 1) (.bin 141 .add 183 9)

theorem markSuccess_run (P : Program) (X Y : Fin x.n → ℝ)
    (h : Room C x (radix P x.n)) (s : Data) (src : Src x s) :
    ∃ z, Timed P X Y markSuccess s z 2 ∧ Keep s z ∧ z.mem=s.mem ∧
      z.reg 140=1 ∧ z.reg 141=x.B := by
  let v := s.write (radix P x.n) 140 1
  let z := v.write (radix P x.n) 141 (v.reg 183+v.reg 9)
  have ev : Timed P X Y (.const 140 1) s v 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have ez : Timed P X Y (.bin 141 .add 183 9) v z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have width := h.outputWidth_le.trans_lt h.final.sizes.1
  unfold Context.w outputWidth at width
  refine ⟨z,ev.seq ez,?_,rfl,?_,?_⟩
  · intro j hj
    unfold Fixed at hj
    exact (if_neg (show j≠141 by omega)).trans (if_neg (show j≠140 by omega))
  · exact Nat.mod_eq_of_lt (show 1<radix P x.n by omega)
  · simp [z,v,Data.write,src.B,src.base.2.2,Nat.mod_eq_of_lt (show x.B<radix P x.n by omega)]

theorem pack (C : Config) : ∃ c k w, Clean c ∧ Pack C c k w := by
  let f := Desk.final C
  let A := f.bottom 2
  obtain ⟨c,k,w,cc,ec⟩ := Canvas.copy A result Calc.q (Calc.const 1)
  refine ⟨.seq c markSuccess,k+1+2,w,cc.seq ⟨rfl,rfl⟩,?_⟩
  intro x P X Y le h s src y col
  obtain ⟨r,_,q,p,lim⟩ := f.lower h.final (by decide : 2≤8) h.pos
  have ha : A.Has x x.q 1 (radix P x.n) := ⟨r,by decide,h.pos.trans_le q,p,lim⟩
  have size : result.size x x.q=x.q*x.w := by simp [result,Canvas.size]
  have sep : Apart (A.a x) (A.size x x.q) (result.a x) (result.size x x.q) := by
    apply Or.inr
    rw [size]
    obtain ⟨low,z,t,g,_,_,_⟩ := h.layout
    exact h.dest.trans (low.trans ((Nat.le_add_right _ _).trans (z.trans (t.trans (g.trans
      ((f.beginSlot 2).trans (Nat.le_add_right _ _)))))))
  let M := Matrix.of (fun i (_ : Fin 1) => y i)
  have arr : (A.row x).Holds s (A.p x) M := by
    intro i j
    have : j.val=0 := by omega
    simp only [this,Nat.zero_mul,Nat.add_zero,M,Matrix.of_apply]
    exact col i
  have wide : result.p x≤A.p x := h.outputWidth_le
  obtain ⟨v,ev,wv,mv⟩ := ec x P X Y le s src ha h.outHas sep M arr
    (fun bad => (Nat.not_lt_of_ge wide bad).elim)
  obtain ⟨z,ez,kz,mz,flag,bits⟩ := markSuccess_run P X Y h v wv.1
  have rate := meter C x
  have time := rate.pre (k:=k) rate.out
  refine ⟨z,(ev.seq ez).weaken (money time (by have := rate.pos;omega)),wv.2.1.trans kz,
    flag,bits,?_,?_⟩
  · intro i _ hi
    exact (congrFun mz i).trans (wv.2.2 i (by rw [size];exact hi))
  · intro j t ht
    rw [mz]
    simpa only [Grid.row,Canvas.row,result,Fin.val_zero,Nat.zero_mul,Nat.add_zero,
      Nat.one_mul,M,Matrix.of_apply,Context.w] using mv j 0 t ht

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSExtract
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS Projection NormalSolve Matrix
noncomputable section
variable {x : Context} {s z : Data} {C : Config} {N : ℕ}
theorem Room.frameLast (h : Room C x N) (b : Band x s z (lastAt x.n) (F C x).limit) :
    Frame x.n s z := by
  obtain ⟨a,d,t,g,f,r,l⟩ := h.layout
  exact b.frame (by omega) (h.endF.trans (r.trans l))

theorem Room.frameAll (h : Room C x N) (b : Band x s z (zeroAt x.n) (D C x).limit) :
    Frame x.n s z := b.frame h.layout.1 h.endD

def Extract (C : Config) (c : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    Room C x (radix P x.n) → ∀ s, Src x s → Cache C x (radix P x.n) s →
    ∀ Q : AugZ x.m x.q, Holds (F C x) (lastAt x.n) 2 s (flat Q) →
    Small x.e (flat Q) →
    ∃ z, Timed P X Y c s z (k*ticks C x) ∧ Returned x.n s z x.t x.B (answerZ x.B x.e Q)

set_option maxHeartbeats 800000 in
theorem extract (C : Config) : ∃ c k w, Clean c ∧ Extract C c k w := by
  have e := Calc.answer
  have f := ((Calc.const 2).mul e).add (.const 2)
  have g := f.add (e.sub ((Calc.const 10).mul Calc.B))
  obtain ⟨a,k,u,ca,ea⟩ := (Desk.final C).prepare g f (Calc.const 0) C.S (fun _ => rfl)
  obtain ⟨b,l,v,cb,eb⟩ := pack C
  refine ⟨.seq a (.seq (readout C.S C.K) b),k+2+l,u+v,ca.seq ((readout_clean _ _).seq cb),?_⟩
  intro x P X Y le h s src cache Q arr small
  obtain ⟨y,ey,ky,sy,my,py⟩ := ea x P X Y (by omega) s src h.final h.lastPos cache.final
  have live : Holds (F C x) (lastAt x.n) 2 y (flat Q) :=
    fun i j t ht => by rw [my];exact arr i j t ht
  have he : 10*x.B<x.e := by unfold Context.e Context.j entryBits;omega
  have hm : x.m≤2^x.e := by
    have le : 2*x.m≤2^Nat.clog 2 (2*x.m) := Nat.le_pow_clog (by decide) _
    exact (show x.m≤2^Nat.clog 2 (2*x.m) by omega).trans
      (Nat.pow_le_pow_right (by decide) (by unfold Context.e entryBits;omega))
  have cap : 5*x.e+7≤(F C x).q := by
    have := h.final.fixed.2.2.1
    have := (width_final C x).2
    omega
  let tape := fun _ : ℕ => (⟨0,radix_pos P _⟩ : Fin (radix P x.n))
  obtain ⟨t,et,ft,col⟩ := readout_correct P X Y tape y py.board live py.m py.shift he hm cap small
  have mv : Band x s y (lastAt x.n) (F C x).limit := .setup sy ky my
  have bt := mv.same ((Band.write sy ft.keep).mono (Nat.le_add_right _ _) le_rfl)
  obtain ⟨z,ez,out⟩ := eb x P X Y (by omega) h t bt.src _ col
  refine ⟨z,(ey.seq (et.seq ez)).weaken ?_,out.before bt.keep (h.frameLast bt)⟩
  rw [←add_assoc]
  apply money _ le_rfl
  change k*ell x.n+setupTime (F C x) x.l+readoutTime (F C x) x.l≤_
  have rate := meter C x
  have bound := rate.final
  have := Nat.mul_le_mul_left k rate.log
  unfold stage at bound
  unfold readoutTime
  rw [add_mul];omega

def Accept (C : Config) (c : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    Room C x (radix P x.n) → ∀ s, Src x s → Cache C x (radix P x.n) s →
    ∀ M Q d, near x M Q → FinalInput C x s Q d → Bounded (2^x.h) (vec x.v d) →
    ∃ z, Timed P X Y c s z (k*ticks C x) ∧
      Returned x.n s z x.t x.B (answerZ x.B x.e (lastQ x Q d))

theorem accept (C : Config) : ∃ c k w, Clean c ∧ Accept C c k w := by
  obtain ⟨a,k,u,ca,ea⟩ := finish C
  obtain ⟨b,l,v,cb,eb⟩ := extract C
  refine ⟨.seq a b,k+l,u+v,ca.seq cb,?_⟩
  intro x P X Y le h s src cache M Q d close arr hd
  obtain ⟨y,ey,by',out,small⟩ := ea x P X Y (by omega) h s src cache M Q d close arr hd
  have env := cache.after h by' h.layout.2.2.2.1
  obtain ⟨z,ez,ret⟩ := eb x P X Y (by omega) h y by'.src env _ out small
  exact ⟨z,(ey.seq ez).weaken (money le_rfl le_rfl),ret.before by'.keep (h.frameLast by')⟩

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSResolve
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS Projection NormalSolve Matrix
noncomputable section
variable {x : Context} {s z : Data} {C : Config} {N : ℕ}
def decision (x : Context) (Q : AugZ x.m x.q) :=
  let res := exec x Q
  if res.1=true ∧ cap x.B x.v res.2 then some (answerZ x.B x.e (lastQ x Q res.2)) else none

theorem decision_eq (h : Room C x N) {M : Fin x.m → Fin x.q → ℝ}
    (ok : FitsInput M x.B) : actual M x.n x.B x.H=decision x (firstQ x M) := by
  rw [← trialZ_eq M h.base.2.2.1 x.n x.B (eligible:=true)
    ⟨fun _ => ok,fun _ => rfl⟩]
  rfl

theorem Room.bfit (h : Room C x N) : x.B<N :=
  h.steps.trans_lt h.tree.clock

theorem Src.reject (src : Src x s) (P : Program) (X Y : Fin x.n → ℝ)
    (h : Room C x (radix P x.n)) :
    ∃ z, Timed P X Y reject s z 2 ∧ Outcome x s z none :=
  reject_run P X Y (x:=x) ⟨src.base,src.H,src.t,src.m,src.q⟩ src.B h.bfit

def RejectOrReturn (C : Config) (c : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    Room C x (radix P x.n) → ∀ s, Src x s → Cache C x (radix P x.n) s →
    ∀ M Q, near x M Q → firstMem C x s Q → s.reg 138=(exec x Q).1.toNat →
    (D C x).Values x.h (stackAt x.n) s (exec x Q).2 →
    ∃ z, Timed P X Y c s z (k*ticks C x) ∧ Outcome x s z (decision x Q)

set_option maxHeartbeats 1200000 in
theorem resolve (C : Config) : ∃ c k w, Clean c ∧ RejectOrReturn C c k w := by
  obtain ⟨a,k,u,ca,ea⟩ := exchange C
  obtain ⟨b,l,v,cb,eb⟩ := check C
  obtain ⟨c,p,w,cc,ec⟩ := accept C
  have r : Clean reject := ⟨rfl,rfl⟩
  let tail := Cmd.seq a (.seq b (.ifLE 3 9 c reject))
  have ct : Clean tail := ca.seq (cb.seq (cleanIf rfl rfl cc r))
  refine ⟨.ifLE 138 9 reject tail,k+l+p+6,u+v+w,cleanIf rfl rfl r ct,?_⟩
  intro x P X Y le h s src cache M Q close mem flag vals
  have big := (meter C x).pos
  have zero := src.base.2.2
  by_cases stop : (exec x Q).1=true
  · have cond : ¬ s.reg 138≤s.reg 9 := by rw [flag,stop,zero];decide
    have bounded : Bounded (2^x.h) (vec x.v (exec x Q).2) :=
      Tree.Close.bound close h.tree.numeric (fun _ => zero_lt_one) false
    obtain ⟨y,ey,by',my⟩ := ea x P X Y (by omega) h s src M Q _ close mem vals bounded
    have env := cache.after h by' h.layout.2.2.2.1
    obtain ⟨u₁,eu,bu,mu,test⟩ := eb x P X Y (by omega) h y by'.src env Q _ my bounded
    have band := by'.same bu
    have env' := env.after h bu h.layout.2.2.2.1
    have z₀ := bu.src.base.2.2
    by_cases bound : cap x.B x.v (exec x Q).2
    · obtain ⟨z,ez,out⟩ := ec x P X Y (by omega) h u₁ bu.src env' M Q _ close mu bounded
      have ok : u₁.reg 3≤u₁.reg 9 := by rw [test.mpr bound,z₀]
      have seq : Timed P X Y tail s z (k*ticks C x+(l*ticks C x+(1+p*ticks C x))) :=
        ey.seq (eu.seq (ez.yes ok))
      refine ⟨z,(seq.no cond).weaken (by rw [add_mul,add_mul,add_mul];omega),?_⟩
      simp only [decision,if_pos (And.intro stop bound)]
      exact out.before band.keep (h.frameLast band)
    · obtain ⟨z,ez,out⟩ := bu.src.reject P X Y h
      have fail : ¬ u₁.reg 3≤u₁.reg 9 := by
        have := mt test.mp bound
        omega
      have seq : Timed P X Y tail s z (k*ticks C x+(l*ticks C x+(1+2+1))) :=
        ey.seq (eu.seq (ez.no fail))
      refine ⟨z,(seq.no cond).weaken (by rw [add_mul,add_mul,add_mul];omega),?_⟩
      simp only [decision,if_neg (show ¬ ((exec x Q).1=true ∧ cap x.B x.v (exec x Q).2)
        from fun u => bound u.2)]
      exact prepend band.keep (h.frameLast band) out
  · have cond : s.reg 138≤s.reg 9 := by
      rw [flag,Bool.eq_false_iff.mpr stop,zero];decide
    obtain ⟨z,ez,out⟩ := src.reject P X Y h
    refine ⟨z,(ez.yes cond).weaken (by rw [add_mul];omega),?_⟩
    simp only [decision,if_neg (show ¬ ((exec x Q).1=true ∧ cap x.B x.v (exec x Q).2)
      from fun u => stop u.1)]
    exact out

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSComplete
section
namespace XYSort.RAM.FP.WLS.Block
open Stack Context MS
noncomputable section


end
end XYSort.RAM.FP.WLS.Block
end

section
open XYSort XYSort.RAM XYSort.RAM.FP XYSort.RAM.FP.WLS XYSort.RAM.FP.WLS.Block
open Stack Context MS
noncomputable section
theorem solution (C : Config) : ∃ body k w, Clean body ∧ OneTrial C body k w := by
  obtain ⟨a,k,u,ca,ea⟩ := beginTrial C
  obtain ⟨b,l,v,cb,eb⟩ := steps C
  obtain ⟨c,p,w,cc,ec⟩ := resolve C
  refine ⟨.seq a (.seq b c),k+(l+p),u+v+w,ca.seq (cb.seq cc),?_⟩
  intro x P X Y le h s src M input
  obtain ⟨y,ey,fy,env,my,close⟩ := ea x P X Y (by omega) h s src M input
  obtain ⟨t,et,ft,stop,vals,mt⟩ := eb x P X Y (by omega) h y fy.src env M _ close my
  obtain ⟨_,zero,tbl,g,f,_,_⟩ := h.layout
  have next := env.after h ft (g.trans f)
  obtain ⟨z,ez,out⟩ := ec x P X Y (by omega) h t ft.src next M _ close mt stop vals
  have band := fy.trans ft (by omega) (h.endG.trans (f.trans h.layout.2.2.2.2.2.1))
  rw [XYSort.RAM.FP.WLS.Block.decision_eq h input.1]
  exact ⟨z,(ey.seq (et.seq ez)).weaken (money le_rfl (money le_rfl le_rfl)),
    prepend band.keep (h.frameAll band) out⟩
end
end
