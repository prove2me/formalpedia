-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.phase_finite_twirl_even
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:09.935899+00:00
-- url     : https://prove2.me/submissions/9fa6f294-88b1-416b-822e-254cc328fa32

import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
open QAlgorithms Matrix MeasureTheory QAlgorithms.Papers.Independent.Extend50.P47
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace CollectivePhase
abbrev wt {n : ℕ} (x : Qubits n) := bitHammingWeight x
def freq {n : ℕ} (x : Qubits n) : ℤ := 2*(wt x : ℤ)-n
def wave (m : ℤ) (t : ℝ) : ℂ := Complex.exp ((Complex.I*(m:ℂ)/2)*(t:ℂ))
private theorem rotation (n : ℕ) (t : ℝ) : collectiveZRotation n t = diagonal (fun x => wave (freq x) t) := by
  unfold collectiveZRotation wave freq wt
  congr 1; funext x; congr 1; push_cast; ring

private theorem wave_integral (m : ℤ) :
    (4*Real.pi:ℂ)⁻¹ * (∫ t in (0:ℝ)..4*Real.pi, wave m t) = if m=0 then 1 else 0 := by
  by_cases hm : m=0
  · subst m; simp [wave,Complex.real_smul]; field_simp [Real.pi_ne_zero]
  · rw [if_neg hm]; unfold wave
    rw [integral_exp_mul_complex (by exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)) (by norm_num))]
    have e : Complex.I*(m:ℂ)/2*(↑(4*Real.pi:ℝ):ℂ) = (m:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by push_cast; ring
    rw [e,Complex.exp_int_mul_two_pi_mul_I]; simp

private theorem integral_entry {S : Type*} [Fintype S] [DecidableEq S] (f : ℝ → Matrix S S ℂ)
    (h : Continuous f) (i j : S) :
    (∫ t in (0:ℝ)..4*Real.pi, f t) i j = ∫ t in (0:ℝ)..4*Real.pi, f t i j := by
  let L : Matrix S S ℂ →L[ℂ] ℂ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_apply_apply i j }
  exact (L.intervalIntegral_comp_comm (h.intervalIntegrable _ _)).symm

private theorem rot_cont (n : ℕ) : Continuous (collectiveZRotation n) := by
  apply continuous_matrix; intro x y
  simp_rw [rotation]; by_cases e : x=y
  · subst y; simp only [diagonal_apply_eq]; unfold wave; fun_prop
  · simp [diagonal_apply_ne _ e,continuous_const]

theorem average_entry {n : ℕ} (x y : Qubits n) : collectiveZAverage n x y =
    if x=y ∧ freq x=0 then 1 else 0 := by
  unfold collectiveZAverage
  rw [Matrix.smul_apply,integral_entry _ (rot_cont n),smul_eq_mul]
  simp_rw [rotation]
  by_cases e : x=y
  · subst y; simpa using wave_integral (freq x)
  · simp [e,diagonal_apply_ne _ e]

theorem average_even {n k : ℕ} (hn : n=2*k) : collectiveZAverage n=weightProjector n k := by
  ext x y; rw [average_entry]; by_cases e : x=y
  · subst y; simp only [true_and,weightProjector,diagonal_apply_eq]; congr 1
    simp only [freq,wt]; exact propext (by omega)
  · simp [weightProjector,e,diagonal_apply_ne _ e]

theorem average_odd {n : ℕ} (hn : Odd n) : collectiveZAverage n=0 := by
  obtain ⟨k,hk⟩ := hn
  ext x y; rw [average_entry,if_neg]; rfl
  rintro ⟨_,h⟩; unfold freq at h; omega

private theorem wave_conj (m : ℤ) (t : ℝ) : conj (wave m t)=wave (-m) t := by
  unfold wave; rw [← Complex.exp_conj]; congr 1; push_cast; simp; left
  rw [show (starRingEnd ℂ) (2:ℂ)=2 by exact map_ofNat _ _]

private theorem twirl_coeff {n : ℕ} (A : Matrix (Qubits n) (Qubits n) ℂ) (x y : Qubits n) (t : ℝ) :
    (collectiveZRotation n t*A*(collectiveZRotation n t)ᴴ) x y =
    wave (freq x-freq y) t * A x y := by
  rw [rotation,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  change wave (freq x) t * A x y * conj (wave (freq y) t) = _
  rw [wave_conj,mul_right_comm]; unfold wave; rw [← Complex.exp_add]; push_cast; ring_nf

theorem twirl_entry {n : ℕ} (A : Matrix (Qubits n) (Qubits n) ℂ) (x y : Qubits n) :
    collectiveZTwirl n A x y = if wt x=wt y then A x y else 0 := by
  unfold collectiveZTwirl
  have hc : Continuous (fun t => collectiveZRotation n t * A * (collectiveZRotation n t)ᴴ) := ((rot_cont n).mul continuous_const).mul (rot_cont n).matrix_conjTranspose
  rw [Matrix.smul_apply,integral_entry _ hc,smul_eq_mul]
  simp_rw [twirl_coeff]
  rw [intervalIntegral.integral_mul_const,← mul_assoc,wave_integral]
  by_cases h : wt x=wt y
  · simp [freq,h]
  · have ne : freq x-freq y ≠ 0 := by unfold freq; omega
    simp [h,ne]

theorem pinch {n : ℕ} (A : Matrix (Qubits n) (Qubits n) ℂ) : collectiveZTwirl n A =
    ∑ k : Fin (n+1), weightProjector n k.val * A * weightProjector n k.val := by
  ext x y
  rw [twirl_entry,Matrix.sum_apply]
  have hx : wt x < n+1 := by
    have h := Finset.card_filter_le (s := Finset.univ) (fun i => x i=true)
    simpa [wt,bitHammingWeight] using Nat.lt_succ_of_le h
  let j : Fin (n+1) := ⟨_,hx⟩
  rw [Finset.sum_eq_single j]
  · simp [weightProjector,mul_diagonal,diagonal_mul,j,wt,eq_comm]
  · intro k _ h
    have ne : wt x ≠ k.val := fun e => h (Fin.ext e.symm)
    change bitHammingWeight x ≠ k.val at ne
    simp [weightProjector,mul_diagonal,diagonal_mul,ne]
  · simp
end CollectivePhase
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace CollectivePhase
def sample (n : ℕ) (m : ℤ) (y : Fin (n+1)) : ℂ :=
  Complex.exp (Complex.I*(Real.pi:ℂ)*(2*(y.val:ℂ)-n)*m/((n:ℂ)+1))
lemma finite_diag (n : ℕ) (y : Fin (n+1)) : finitePhase n y=diagonal (fun x => sample n (freq x) y) := by
  unfold finitePhase sample freq wt; congr 1; funext x; congr 1; push_cast; ring

lemma sample_diff (n : ℕ) (a b : ℤ) (y : Fin (n+1)) :
    sample n a y * conj (sample n b y)=sample n (a-b) y := by
  unfold sample; rw [← Complex.exp_conj,← Complex.exp_add]; congr 1
  push_cast; simp; rw [show (starRingEnd ℂ) (2:ℂ)=2 by exact map_ofNat _ _]; ring

theorem finite_unitary (n : ℕ) (y : Fin (n+1)) : finitePhase n y ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose,finite_diag,diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
  congr 1; funext x
  change sample n (freq x) y * conj (sample n (freq x) y)=1
  rw [sample_diff,sub_self]; simp [sample]

private lemma sample_zero_sum (n : ℕ) (m : ℤ) (h : ¬ ((n:ℤ)+1) ∣ m) :
    ∑ y : Fin (n+1), sample n m y=0 := by
  let D : ℂ := (n:ℂ)+1
  let T : ℂ := 2*(Real.pi:ℂ)*Complex.I
  let z := T*m/D
  let offset := -Complex.I*(Real.pi:ℂ)*n*m/D
  have hn : D≠0 := by dsimp [D]; exact_mod_cast Nat.succ_ne_zero n
  have ht : T≠0 := by simp [T,Real.pi_ne_zero]
  have neq : Complex.exp z ≠ 1 := by
    intro he
    obtain ⟨l,hl⟩ := Complex.exp_eq_one_iff.mp he
    change T*m/D=l*T at hl
    have e : T*(m:ℂ)=T*(D*l) := by rw [div_eq_iff hn] at hl; linear_combination hl
    have e' := mul_left_cancel₀ ht e
    dsimp [D] at e'
    apply h; use l; exact_mod_cast e'
  have pow1 : (Complex.exp z)^(n+1)=1 := by
    rw [← Complex.exp_nat_mul]
    have e : ((n+1:ℕ):ℂ)*z=(m:ℂ)*T := by dsimp [z,D]; push_cast; field_simp
    rw [e]; exact Complex.exp_int_mul_two_pi_mul_I _
  have geo := geom_sum_mul (Complex.exp z) (n+1)
  rw [pow1,sub_self,mul_eq_zero] at geo
  have gz := geo.resolve_right (sub_ne_zero.mpr neq)
  have term y : sample n m y = Complex.exp offset * (Complex.exp z)^y.val := by
    rw [← Complex.exp_nat_mul,← Complex.exp_add]; unfold sample; congr 1; dsimp [z,offset,T,D]; ring
  simp_rw [term]
  rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range,gz,mul_zero]

theorem wt_le {n : ℕ} (x : Qubits n) : wt x ≤ n := by
  simpa [wt,bitHammingWeight] using (Finset.card_filter_le (s := Finset.univ) (fun i => x i=true))

private lemma small_zero {n : ℕ} {m : ℤ} (lo : -(n:ℤ) ≤ m) (hi : m ≤ n)
    (d : (n:ℤ)+1 ∣ m) : m=0 := by
  by_cases h : 0 ≤ m
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt h (by omega) d
  · have z := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ -m) (by omega : -m < (n:ℤ)+1) (dvd_neg.mpr d)
    omega

theorem finite_average (n : ℕ) : symmetryControlAverage (finitePhase n)=collectiveZAverage n := by
  ext x y; rw [average_entry]
  simp only [symmetryControlAverage,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Fintype.card_fin]
  simp_rw [finite_diag]
  by_cases e : x=y
  · subst y; simp only [diagonal_apply_eq,true_and]
    by_cases hz : freq x=0
    · simp [hz,sample,show (n:ℂ)+1≠0 by exact_mod_cast Nat.succ_ne_zero n]
    · have hx := wt_le x
      have nd : ¬ (n:ℤ)+1 ∣ freq x := fun h => hz (small_zero (by unfold freq; omega) (by unfold freq; omega) h)
      rw [sample_zero_sum _ _ nd,if_neg hz,mul_zero]
  · simp [e,diagonal_apply_ne _ e]

theorem finite_twirl {n : ℕ} (hn : Even n) (A : Matrix (Qubits n) (Qubits n) ℂ) :
    collectiveZTwirl n A=(n+1:ℂ)⁻¹ • ∑ y : Fin (n+1), finitePhase n y * A * (finitePhase n y)ᴴ := by
  ext x y
  rw [twirl_entry,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  have term (k : Fin (n+1)) :
      (finitePhase n k*A*(finitePhase n k)ᴴ) x y = sample n (freq x-freq y) k * A x y := by
    rw [finite_diag,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
    change sample n (freq x) k * A x y * conj (sample n (freq y) k) = _
    rw [mul_right_comm]; exact congrArg (· * A x y) (sample_diff _ _ _ _)
  simp_rw [term]; rw [← Finset.sum_mul]
  by_cases h : wt x=wt y
  · have eq : freq x-freq y=0 := by unfold freq; omega
    simp [h,eq,sample,← mul_assoc,show (n:ℂ)+1≠0 by exact_mod_cast Nat.succ_ne_zero n]
  · obtain ⟨k,hk⟩ := hn
    have hx := wt_le x
    have hy := wt_le y
    have nd : ¬ (n:ℤ)+1 ∣ freq x-freq y := by
      rintro ⟨l,hl⟩
      let d : ℤ := (wt x:ℤ)-wt y
      have e : 2*d=((n:ℤ)+1)*l := by dsimp [d]; unfold freq at hl; omega
      have nk : (n:ℤ)=2*k := by omega
      have dv : (n:ℤ)+1 ∣ d := by
        use d-k*l; rw [nk] at e ⊢; linear_combination -(k:ℤ)*e
      have q := small_zero (n:=n) (m:=d) (by dsimp [d]; omega) (by dsimp [d]; omega) dv
      dsimp [d] at q; omega
    simp [h,sample_zero_sum n _ nd]
end CollectivePhase
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder
namespace CollectivePhase

/-- Every odd system size admits a density matrix whose discrete twirl differs
from its continuous twirl. The entry joining weights (n+1)/2 and 0 survives. -/
theorem odd_alias {n : ℕ} (hn : Odd n) :
    ∃ A : Matrix (Qubits n) (Qubits n) ℂ,
      IsDensityMatrix A ∧ collectiveZTwirl n A ≠ (n+1:ℂ)⁻¹ • ∑ j : Fin (n+1), finitePhase n j * A * (finitePhase n j)ᴴ := by
  obtain ⟨k,hk⟩ := hn
  let p : Fin n := ⟨k,by omega⟩
  let x : Qubits n := fun i => decide (i≤p)
  let y : Qubits n := fun _ => false
  have wx : wt x=k+1 := by
    change (Finset.univ.filter (fun i : Fin n => decide (i≤p)=true)).card=k+1
    rw [show Finset.univ.filter (fun i : Fin n => decide (i≤p)=true)=Finset.Iic p by ext; simp]
    exact Fin.card_Iic p
  have wy : wt y=0 := by simp [y,wt,bitHammingWeight]
  have diff : freq x-freq y = (n:ℤ)+1 := by unfold freq; rw [wx,wy]; omega
  have phase (j : Fin (n+1)) : sample n ((n:ℤ)+1) j = -1 := by
    unfold sample
    have e : Complex.I*(Real.pi:ℂ)*(2*(j.val:ℂ)-n)*((↑((n:ℤ)+1)):ℂ)/((n:ℂ)+1) =
        (((j.val:ℤ)-k:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) - (Real.pi:ℂ)*Complex.I := by
      have hN : (n:ℂ)=2*k+1 := by exact_mod_cast hk
      push_cast; rw [hN]; field_simp [show (2*(k:ℂ)+1+1)≠0 by exact_mod_cast (by omega : 2*k+1+1≠0)]; ring
    rw [e,Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_pi_mul_I]; norm_num
  let d : ℝ := Fintype.card (Qubits n)
  have dp : 0<d := by dsimp [d]; positivity
  let J : Matrix (Qubits n) (Qubits n) ℂ := fun _ _ => 1
  have jpos : J.PosSemidef := by
    have eq : J=Matrix.vecMulVec (fun _ => (1:ℂ)) (star (fun _ : Qubits n => (1:ℂ))) := by ext; simp [J,Matrix.vecMulVec]
    rw [eq]; exact Matrix.posSemidef_vecMulVec_self_star _
  let A := d⁻¹ • J
  have ha : IsDensityMatrix A := by
    refine ⟨jpos.smul (inv_nonneg.mpr dp.le),?_⟩
    have tr : J.trace=(Fintype.card (Qubits n):ℂ) := by simp [Matrix.trace,Matrix.diag,J]
    change (d⁻¹ • J).trace=1
    rw [Matrix.trace_smul,tr]; simp [d,Complex.real_smul]
  let c : ℂ := (d⁻¹ : ℝ)
  have cn : c≠0 := by dsimp [c]; exact_mod_cast inv_ne_zero dp.ne'
  have entryA : A x y=c := by dsimp only [A]; rw [Matrix.smul_apply]; simp [J,c,Complex.real_smul]
  refine ⟨A,ha,?_⟩
  intro eq
  have entry := congrArg (fun B : Matrix (Qubits n) (Qubits n) ℂ => B x y) eq
  change collectiveZTwirl n A x y = _ at entry
  simp only [twirl_entry,wx,wy,Nat.succ_ne_zero,if_false,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul] at entry
  have terms (j : Fin (n+1)) : (finitePhase n j*A*(finitePhase n j)ᴴ) x y = -c := by
    rw [finite_diag,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
    change sample n (freq x) j * A x y * conj (sample n (freq y) j) = -c
    rw [mul_right_comm,sample_diff,diff,phase,entryA,neg_one_mul]
  simp only [terms,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at entry
  have nz : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  simp [← mul_assoc,nz,cn] at entry

/-- Agreement on all density matrices characterizes the even system sizes. -/
theorem finite_twirl_iff_even (n : ℕ) :
    (∀ A : Matrix (Qubits n) (Qubits n) ℂ, IsDensityMatrix A →
      collectiveZTwirl n A = (n+1:ℂ)⁻¹ • ∑ j : Fin (n+1), finitePhase n j * A * (finitePhase n j)ᴴ) ↔ Even n := by
  constructor
  · intro all
    by_contra h
    obtain ⟨A,ha,ne⟩ := odd_alias (Nat.not_even_iff_odd.mp h)
    exact ne (all A ha)
  · exact fun h A _ => finite_twirl h A
end CollectivePhase
end

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P47

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator Manifold ContDiff

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P60 (Mat)

open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)

variable {G S R P T A B C D R2 S2 : Type*}

variable [Fintype G] [Group G] [DecidableEq G]

variable [Fintype S] [DecidableEq S] [Nonempty S]

variable [Fintype R] [DecidableEq R] [Nonempty R]

variable [Fintype P] [DecidableEq P] [Nonempty P]

variable [Fintype T] [DecidableEq T] [Nonempty T]

variable [Fintype A] [DecidableEq A] [Nonempty A]

variable [Fintype B] [DecidableEq B] [Nonempty B]

variable [Fintype C] [DecidableEq C] [Nonempty C]

variable [Fintype D] [DecidableEq D] [Nonempty D]

variable [Fintype R2] [DecidableEq R2] [Nonempty R2]

variable [Fintype S2] [DecidableEq S2] [Nonempty S2]

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2BorelSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2BorelSpace

/-- PDF pp.27–28, corrected even-n specialization of (206)–(208).
The unrestricted printed assertion is separately deferred: at odd n its
frequencies alias. Even n includes the implemented n=2 example and n=0. -/
theorem _root_.solution (n : ℕ) (hn : Even n)
    (rho : Mat (Qubits n)) :
    collectiveZTwirl n rho = (n + 1 : ℂ)⁻¹ •
      ∑ y : Fin (n + 1), finitePhase n y * rho * (finitePhase n y)ᴴ := CollectivePhase.finite_twirl hn rho

end QAlgorithms.Papers.Independent.Extend50.P47

end
