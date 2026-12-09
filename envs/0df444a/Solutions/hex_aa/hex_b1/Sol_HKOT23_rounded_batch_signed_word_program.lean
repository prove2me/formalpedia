-- Prove2me | solution 1 for HKOT23.rounded_batch_signed_word_program
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:54:23.25667+00:00
-- url     : https://prove2.me/submissions/9c7f3859-a290-45ec-bb90-507c1ccec745

import Theorems.hex_0f.hex_1c.Thm_HKOT23_FiniteDecoder_exact_rounded_batch_operator
import Theorems.hex_61.hex_fa.Thm_HKOT23_FiniteDecoder_rounded_estimator_event_measurable
import Theorems.hex_ec.hex_03.Thm_HKOT23_FiniteDecoder_batch_word_width_bounds
import Theorems.hex_c6.hex_52.Thm_HKOT23_FiniteDecoder_initialized_rounded_batch_trace
import Theorems.hex_34.hex_59.Thm_HKOT23_FiniteDecoder_exact_dyadic_powered_column
import Theorems.hex_3a.hex_47.Thm_HKOT23_FiniteDecoder_rational_walk_column_entries
import Theorems.hex_1c.hex_08.Thm_HKOT23_FiniteDecoder_precision_and_power_budget
import Theorems.hex_02.hex_de.Thm_HKOT23_FiniteDecoder_word_program_polynomial_growth
import Theorems.hex_20.hex_0e.Thm_HKOT23_FiniteDecoder_word_program_parameter_envelopes
import Mathlib
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_dc.hex_3b.Def_QAlgorithms_Defs_SchurUnitaryEnsembles
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option linter.all false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator
open Section5Verified.HermiteArithmetic

open HKOT23.FiniteDecoder

private theorem estimator_event_borel (d m f : ℕ) (B : Matrix (Fin d) (Fin d) ℂ) (r₀ : ℝ) :
    let chop (z : ℝ) : ℤ := if z < 0 then -⌊(2:ℝ)^f*(-z)⌋ else ⌊(2:ℝ)^f*z⌋
    let R (U : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
      fun i k => ((2:ℂ)^f)⁻¹ * ((chop (columnProjector U.val j i k).re:ℂ) +
        (chop (columnProjector U.val j i k).im:ℂ)*Complex.I)
    MeasurableSet {z : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d |
      2*r₀ < ‖B-((((d:ℝ)+1)/(m:ℝ)) • (∑ j, R (z j).1 (z j).2)-1)‖} := by
  intro chop R
  have E (A : Matrix (Fin d) (Fin d) ℂ) : B-(A-1) = B-A+1 := by abel
  simp_rw [E]
  exact rounded_estimator_event_measurable d m f B r₀

open Classical in
theorem solution
    (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ C ≤ C' ∧ ∃ k' : ℕ, k ≤ k' ∧
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∀ (m : ℕ) (P : PureTomography b m) (h : ℕ)
        (seed : Qubits P.seedBits ≃ (Fin m → Qubits h))
        (V : Qubits h → Matrix.unitaryGroup (Fin (2^b)) ℂ)
        (L h₀ : ℕ) (loc : Fin m → Fin L → Fin h₀ ↪ Fin P.seedBits)
        (num : Qubits h₀ → Section5IntegerMatrix (2^b)),
        (m : ℝ) ≤ C*(2:ℝ)^b/τ →
        (∃ hbatch : ℕ, m = 2^hbatch) →
        (L:ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ)) →
        (2:ℝ)^h₀ ≤ C*(b+1)^k →
        (∀ w, (num w).Bounded 5) →
        (∀ r j, (V (seed r j)).val = ((5:ℂ)^L)⁻¹ •
          ((List.ofFn (fun t : Fin L => num (r ∘ loc j t))).foldl
            (fun A B => B.mul A) (Section5IntegerMatrix.one (2^b))).toRational.toComplex) →
        ∃ (rword fractionalBits : ℕ)
          (inputs : ℕ → Option (Fin (P.seedBits+m*b))) (code : List Instruction)
          (reReg imReg : Qubits b → ℕ) (reValue imValue : Qubits (P.seedBits+m*b) → Qubits b → ℤ),
          3 ≤ rword ∧
          ((3*(3+64*(rword*2+1)^2*code.length)+2*((2^b*2)*(rword*2)) : ℕ):ℝ)
            ≤ C'*((2:ℝ)^b/τ)^k' ∧
          (rword*2 : ℝ)+(fractionalBits : ℝ) ≤ C'*(1+Real.log ((2:ℝ)^b/τ))^k' ∧
          (∀ y : Qubits (P.seedBits+m*b),
            let u : ℕ → ℤ := fun i => if (inputs i).any y then -1 else 0
            safe (rword*2) u code ∧ ∀ j,
              (-(2:ℤ)^(rword*2-1) ≤ reValue y j ∧
                run u code (reReg j) = reValue y j+(2:ℤ)^(rword*2-1)) ∧
              (-(2:ℤ)^(rword*2-1) ≤ imValue y j ∧
                run u code (imReg j) = imValue y j+(2:ℤ)^(rword*2-1))) ∧
          let d : ℕ := 2^b
          let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
          let Y := Qubits (P.seedBits+m*b)
          let r0 := Real.sqrt τ/2000
          ∃ (kpow : ℕ) (A : Y → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
            (jmax : Y → Fin d)
            (R : Matrix.unitaryGroup (Fin d) ℂ → Fin d → Matrix (Fin d) (Fin d) ℂ),
            400*(d:ℝ)/Real.sqrt τ ≤ (2:ℝ)^(kpow+1) ∧
            (∀ y : Y, IsSelfAdjoint (A y) ∧
              (∀ i, ‖((A y)^(kpow+1)) (section5_coordinate_ket i)‖ ≤
                ‖((A y)^(kpow+1)) (section5_coordinate_ket (jmax y))‖) ∧
              F (WithLp.toLp 2 (fun i : Qubits b =>
                (reValue y i : ℂ)/(2:ℂ)^fractionalBits +
                  Complex.I * ((imValue y i : ℂ)/(2:ℂ)^fractionalBits))) =
                ((A y)^(kpow+1)) (section5_coordinate_ket (jmax y))) ∧
            (∀ V j, ‖R V j - columnProjector V.val j‖ ≤ r0/((d:ℝ)+1)) ∧
            ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
              let B := Matrix.vecMulVec (F u).ofLp (star (F u).ofLp)
              let rounded (x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d) :=
                (((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t).1 (x t).2) - 1
              MeasurableSet {x | 2*r0 < ‖B - rounded x‖} ∧
              ∀ r : Qubits P.seedBits, ∀ x : Fin m → Qubits b,
                ‖A (Fin.append r (PureTomography.flatSamples x)) - rankOne ℂ (F u) (F u)‖ =
                  ‖B-rounded (fun j => (V (seed r j),bitsEquivFin b (x j)))‖ := by 
  let Dprec : ℝ := 2*(Real.log 8000+2)/Real.log 2+3
  have hDprec : 0 ≤ Dprec := by
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    have := Real.log_nonneg (by norm_num : (1:ℝ)≤8000)
    dsimp [Dprec]
    positivity
  obtain ⟨a,ha,haC,hMajor⟩ := word_program_parameter_envelopes C Dprec hC hDprec k
  let C' := 1+C+300*a^3+1000000000*a^11
  let k' := 11*(k+1)
  have appos : 0 < a := by linarith
  have hC1 : 300*a^3 ≤ C' := by dsimp [C']; nlinarith [show 0 ≤ 1000000000*a^11 by positivity]
  have hC2 : 1000000000*a^11 ≤ C' := by dsimp [C']; nlinarith [show 0 ≤ 300*a^3 by positivity]
  have hC' : C ≤ C' := by dsimp [C']; nlinarith [show 0 ≤ 300*a^3 by positivity, show 0 ≤ 1000000000*a^11 by positivity]
  refine ⟨C',lt_of_lt_of_le hC hC',hC',k',by dsimp [k']; omega,?_⟩
  intro b hb τ hτ hτ' m P h seed V L h₀ loc num hm hm2 hL hSeeds hnum hV
  obtain ⟨hbatch,hm'⟩ := hm2
  subst m
  let m := 2^hbatch
  let d := 2^b
  let N := P.seedBits+m*b
  let Y := Qubits N
  let r₀ := Real.sqrt τ/2000
  let x := (2:ℝ)^b/τ
  let t := 1+Real.log x
  let Z := a*t^(k+1)
  let X := a*x^(k+1)
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hx : 1 ≤ x := by
    have H : (1:ℝ) ≤ d := by exact_mod_cast hdpos
    change 1 ≤ (2:ℝ)^b/τ
    apply (le_div_iff₀ hτ).mpr
    simpa [d] using (show τ ≤ 1 by linarith).trans H
  have ht : 1 ≤ t := by dsimp [t]; linarith [Real.log_nonneg hx]
  obtain ⟨f,kpow,hPrec,hSep,hfv⟩ := precision_and_power_budget d hdpos τ hτ (by linarith)
  let v := kpow+1
  let g := f+1+2*((b+4)*L)
  let e := b+2+hbatch+g
  let p := (1+b+e)*v
  let r := 8+6*L+f+hbatch+b+e+2*p
  let q := (f+hbatch)*v
  have hr : 3 ≤ r := by dsimp [r]; omega
  have hhm : (2:ℝ)^hbatch ≤ C*((2:ℝ)^b/τ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,mul_div_assoc] using hm
  obtain ⟨hZ,hZX,hbZ,hhZ,hLZ,hfZ,hvZ,hdX,hmX,hgX⟩ := hMajor b hbatch L f v (2^h₀) τ hτ (by linarith)
    hhm (by simpa only [Nat.cast_add,Nat.cast_one] using hL)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using hSeeds)
    (by simpa only [d,Nat.cast_pow,Nat.cast_ofNat,v,Dprec] using hfv)
  obtain ⟨hwidth,hcost⟩ := word_program_polynomial_growth Z X hZ hZX b hbatch L f v d m (2^h₀)
    hbZ hhZ hLZ hfZ hvZ (by simpa [d] using hdX) (by simpa [m] using hmX) hgX
  have hwidth' : 2*(r:ℝ)+(q:ℝ) ≤ C'*t^k' := by
    apply hwidth.trans
    have ePow : 3*(k+1) ≤ k' := by dsimp [k']; omega
    calc
      300*Z^3 = (300*a^3)*t^(3*(k+1)) := by dsimp [Z]; rw [mul_pow,mul_comm 3, pow_mul]; ring
      _ ≤ C'*t^k' := mul_le_mul hC1 (pow_le_pow_right₀ ht ePow) (by positivity) (hC.le.trans hC')
  let M := (10*d)^L
  let S := 2^f
  let D := 5^(2*L)
  let O := 2^(f+hbatch)
  let G := S*(2*(M*M))
  let B := (d+1)*(m*G)+O
  let TBound := (2*d*B)^v
  obtain ⟨h5,hM,hProd,hG,hD,hSum,hB,hTBound,hScore⟩ := batch_word_width_bounds b hbatch L f v
  have hBias : TBound < 2^(r*2-1) := by
    have H : r ≤ r*2-1 := by omega
    exact hTBound.trans_le (Nat.pow_le_pow_right (by decide) H)
  have hOff : TBound+2^(r*2-1) < 2^(r*2) := by
    have E : 2^(r*2) = 2^(r*2-1)+2^(r*2-1) := by
      conv_lhs => rw [show r*2 = (r*2-1)+1 by omega, pow_succ, Nat.mul_two]
    rw [E]
    exact Nat.add_lt_add_right hBias _
  have Wle {u : ℕ} (H : u ≤ 2^r) : u ≤ 2^(r*2) :=
    H.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have Wlt {u : ℕ} (H : u < 2^r) : u < 2^(r*2) :=
    H.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let loc' (j : Fin m) (t : Fin L) (i : Fin h₀) : Fin N := (loc j t i).castAdd (m*b)
  let bits' (j : Fin m) (i : Fin b) : Fin N := Fin.natAdd P.seedBits (finProdFinEquiv (j,i))
  obtain ⟨code,re,im,hLen,hCode⟩ := initialized_rounded_batch_trace N b L h₀ hbatch f v (r*2) num loc' bits'
    (fun s i j => by
      have aux (z : ℤ) (hz : |z| ≤ 5) : z.natAbs ≤ 5 := by
        apply Int.ofNat_le.mp
        rw [Int.natCast_natAbs]
        change |z| ≤ (5:ℤ)
        exact hz
      exact ⟨aux _ ((hnum s).1 i j),aux _ ((hnum s).2 i j)⟩)
    (Wlt h5) (Wlt hM) (Wlt hProd) (Wlt hG) (Wle hD) (Wlt hSum) (Wlt hB) hBias hOff (Wlt hScore)
  let inputs (i : ℕ) : Option (Fin N) := if hi : i < N then some ⟨i,hi⟩ else none
  let W (y : Y) (j : Fin m) := (List.ofFn (fun t : Fin L => num (fun i => y (loc' j t i)))).foldl
      (fun A B => B.mul A) (Section5IntegerMatrix.one d)
  let jRead (y : Y) (j : Fin m) := bitsEquivFin b (fun i => y (bits' j i))
  let Round (s : ℤ) := if s < 0 then -((S:ℤ)*(-s)/(D:ℤ)) else (S:ℤ)*s/(D:ℤ)
  let Gm (y : Y) (t : Fin m) : Section5IntegerMatrix d :=
    ⟨fun i j => Round ((W y t).re i (jRead y t)*(W y t).re j (jRead y t)+
        (W y t).im i (jRead y t)*(W y t).im j (jRead y t)),
      fun i j => Round ((W y t).im i (jRead y t)*(W y t).re j (jRead y t)-
        (W y t).re i (jRead y t)*(W y t).im j (jRead y t))⟩
  let Bm (y : Y) : Section5IntegerMatrix d :=
    ⟨fun i j => ((d:ℤ)+1)*(∑ t, (Gm y t).re i j) + (if i=j then -(O:ℤ) else 0),
      fun i j => ((d:ℤ)+1)*(∑ t, (Gm y t).im i j)⟩
  have H (y : Y) := hCode y
  let jmax (y : Y) : Fin d := (H y).2.choose
  have hj (y : Y) := (H y).2.choose_spec
  let RV (y : Y) (i : Qubits b) := ((Bm y).power v).re (bitsEquivFin b i) (jmax y)
  let IV (y : Y) (i : Qubits b) := ((Bm y).power v).im (bitsEquivFin b i) (jmax y)
  refine ⟨r,q,inputs,code,re ∘ bitsEquivFin b,im ∘ bitsEquivFin b,RV,IV,hr,?_,?_,?_,?_⟩
  · have Hcost : 1000000000*X^11 = (1000000000*a^11)*x^k' := by
      dsimp [X,k']; rw [mul_pow, mul_comm 11, pow_mul]; ring
    let exe : ℕ := 7 + m * (L * 2 * d * d * (2 * 2^h₀) + 9 * d^3 * L + 26 * d * d) +
              2 * d * d * (m + 2) + (9 * d^3 * v + d * (4 * d) + (2*d+3)*d) + 2*d
    have Elen : (code.length:ℝ) ≤ (exe:ℝ) := Nat.cast_le.mpr hLen
    have h01 : 0 ≤ x := by linarith
    have hmid :
        3*(3+64*(2*(r:ℝ)+1)^2*(code.length:ℝ))+2*((2*(d:ℝ))*(2*(r:ℝ))) ≤
        3*(3+64*(2*(r:ℝ)+1)^2*(exe:ℝ))+2*((2*(d:ℝ))*(2*(r:ℝ))) := by gcongr
    push_cast
    calc
      _ = 3*(3+64*(2*(r:ℝ)+1)^2*(code.length:ℝ))+2*((2*(d:ℝ))*(2*(r:ℝ))) := by
        simp only [d,Nat.cast_pow,Nat.cast_ofNat]; ring
      _ ≤ _ := hmid
      _ ≤ 1000000000*X^11 := hcost
      _ ≤ _ := by
        rw [Hcost]
        exact mul_le_mul_of_nonneg_right hC2 (pow_nonneg h01 _)
  · simpa only [x,d,t,Nat.cast_pow,Nat.cast_ofNat,mul_comm] using hwidth'
  · intro y
    have E : (fun i => if (inputs i).any y then (-1:ℤ) else 0) =
      fun i => if hi : i < N then if y ⟨i,hi⟩ then -1 else 0 else 0 := by
        funext i; by_cases hi : i < N <;> simp [inputs,hi]
    rw [E]
    refine ⟨(H y).1,fun j => ?_⟩
    let u : ℕ → ℤ := fun i => if hi : i < N then if y ⟨i,hi⟩ then -1 else 0 else 0
    let i := bitsEquivFin b j
    let mRe := ((Bm y).power v).re i (jmax y)
    let mIm := ((Bm y).power v).im i (jmax y)
    let bias : ℕ := 2^(r*2-1)
    have Hread := (hj y).2 i
    change (-(bias:ℤ) ≤ mRe ∧ run u code (re i) = mRe+(bias:ℤ)) ∧
      (-(bias:ℤ) ≤ mIm ∧ run u code (im i) = mIm+(bias:ℤ)) at Hread
    simpa only [RV,IV,i,u,mRe,mIm,bias,Function.comp_apply,Nat.cast_pow,Nat.cast_ofNat] using Hread
  let A (y : Y) := (Bm y).dyadicOperator (f+hbatch)
  let seedRead (y : Y) : Qubits P.seedBits := fun i => y (i.castAdd (m*b))
  let chop (z : ℝ) : ℤ := if z < 0 then -⌊(2:ℝ)^f*(-z)⌋ else ⌊(2:ℝ)^f*z⌋
  let R (U : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
    fun i k => ((2:ℂ)^f)⁻¹ * ((chop (columnProjector U.val j i k).re:ℂ) +
      (chop (columnProjector U.val j i k).im:ℂ)*Complex.I)
  have hDpow : (5^L:ℕ)^2 = D := by dsimp [D]; rw [← pow_mul,Nat.mul_comm]
  have Ana (y : Y) :
      (∀ U j, ‖R U j - columnProjector U.val j‖ ≤ 2*(d:ℝ)/(2:ℝ)^f) ∧ IsSelfAdjoint (A y) ∧
        ∀ u : EuclideanSpace ℂ (Fin d),
          ‖A y - rankOne ℂ u u‖ = ‖vecMulVec u.ofLp (star u.ofLp) -
            ((((d:ℝ)+1)/(m:ℝ)) • (∑ j, R (V (seed (seedRead y) j)) (jRead y j))-1)‖ := by
    have Hentry (j : Fin m) (i : Fin d) :
        (V (seed (seedRead y) j)).val i (jRead y j) =
          (((W y j).re i (jRead y j):ℂ) + ((W y j).im i (jRead y j):ℂ)*Complex.I)/((5^L:ℕ):ℂ) :=
      rational_walk_column_entries L (W y j) _ (hV (seedRead y) j) i (jRead y j)
    have proof := exact_rounded_batch_operator hdpos f hbatch (5^L) (by positivity)
      (fun j i => (W y j).re i (jRead y j)) (fun j i => (W y j).im i (jRead y j))
      (fun j => V (seed (seedRead y) j)) (jRead y) Hentry
    dsimp only at proof
    simpa only [chop,R,A,Bm,Gm,Round,hDpow,m,Nat.cast_pow,Nat.cast_ofNat,
      O,S,sub_eq_add_neg,apply_ite ((- ·) : ℤ → ℤ),neg_zero] using proof
  refine ⟨kpow,A,jmax,R,?_,?_,?_,?_⟩
  · simpa only [v,d,Nat.cast_pow,Nat.cast_ofNat] using hSep
  · intro y
    have hMax : ∀ i, ((Bm y).power v).columnScore i ≤ ((Bm y).power v).columnScore (jmax y) :=
      (hj y).1
    have HC := exact_dyadic_powered_column (Bm y) (f+hbatch) v (jmax y) hMax
    refine ⟨(Ana y).2.1,HC.1,?_⟩
    change WithLp.toLp 2 (fun i : Fin d =>
      (RV y ((bitsEquivFin b).symm i):ℂ)/(2:ℂ)^q +
        Complex.I*((IV y ((bitsEquivFin b).symm i):ℂ)/(2:ℂ)^q)) = _
    simpa only [RV,IV,q,v,A,Equiv.apply_symm_apply] using HC.2
  · intro U j
    exact ((Ana (fun _ => false)).1 U j).trans hPrec
  · intro u hu B₀ rounded
    refine ⟨?_,?_⟩
    · exact estimator_event_borel d m f B₀ r₀
    · intro r' x'
      have hs : seedRead (Fin.append r' (PureTomography.flatSamples x')) = r' := by
        funext i
        exact Fin.append_left _ _ _
      have hx' (j : Fin m) : jRead (Fin.append r' (PureTomography.flatSamples x')) j = bitsEquivFin b (x' j) := by
        apply congrArg (bitsEquivFin b)
        funext i
        simp only [bits',Fin.append_right,PureTomography.flatSamples,Equiv.symm_apply_apply]
      simpa only [rounded,hs,hx'] using
        (Ana (Fin.append r' (PureTomography.flatSamples x'))).2.2
          ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)) u)
