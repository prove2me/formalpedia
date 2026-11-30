-- Prove2me | solution 1 for InvariantEKF.deyst_price_kalman_stable
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T15:31:03.340336+00:00
-- url     : https://prove2.me/submissions/e96872ca-8649-48cb-b1fa-1d1269d624f5

import Mathlib
import Definitions.hex_68.hex_7e.Def_InvariantEKF_Basic

open MeasureTheory Matrix Filter Topology

namespace InvariantEKF

theorem _root_.solution {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (H : Matrix ι (Fin d) ℝ)
    (Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ) (hPhi : IsTransitionMatrix A Phi)
    (Q : ℝ → Matrix (Fin d) (Fin d) ℝ) (Nm : ℕ → Matrix ι ι ℝ) (dt : ℝ) (hdt : 0 < dt)
    (α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c : ℝ) (M : ℕ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) (hM : 1 ≤ M)
    (hDP : DeystPriceConditions dt Phi Q H Nm α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ M)
    (hbdd : BoundedTransition dt Phi c)
    (x : ℝ → Fin d → ℝ) (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (A t *ᵥ x t) (Set.Ici 0) t)
    (t0 : ℝ) (ht0 : 0 ≤ t0) (xhat0 : Fin d → ℝ)
    (P0 : Matrix (Fin d) (Fin d) ℝ) (hP0 : P0.PosDef)
    (xs : ℕ → ℝ → Fin d → ℝ) (Ps : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hrun : IsKalmanRun A H Q Nm dt x t0 xhat0 P0 xs Ps) :
    ∃ γmin γmax : ℝ, 0 < γmin ∧ 0 < γmax ∧
      (∀ t, t0 ≤ t → LoewnerLE (γmin • (1 : Matrix (Fin d) (Fin d) ℝ)) (piecewiseRun Ps dt t) ∧
        LoewnerLE (piecewiseRun Ps dt t) (γmax • 1)) ∧
      (∃ C r : ℝ, 0 < r ∧ ∀ t, t0 ≤ t →
        (piecewiseRun xs dt t - x t) ⬝ᵥ ((piecewiseRun Ps dt t)⁻¹ *ᵥ (piecewiseRun xs dt t - x t)) ≤
          C * Real.exp (-r * (t - t0))) ∧
      Tendsto (fun t => ‖piecewiseRun xs dt t - x t‖) atTop (𝓝 0) := by
  have hQpos (s : ℝ) (hs : 0 < s) : (Q s).PosSemidef := by
    obtain ⟨q, _, D, hD, hfac⟩ := hDP.2.1
    obtain ⟨B, hB⟩ := hfac s hs
    have hp : D.PosSemidef := by
      simpa using hD.add (Matrix.PosSemidef.one.smul hδ₂.le)
    rw [hB]
    simpa using hp.mul_mul_conjTranspose_same B
  have hNpos (n : ℕ) (hn : 1 ≤ n) : (Nm n).PosDef := by
    have hs := hDP.2.2.1 n hn
    simpa using Matrix.PosDef.posSemidef_add hs (Matrix.PosDef.one.smul hδ₃)
  let e := fun n t => xs n t - x t
  have he (n : ℕ) (hn : t0 < ((n : ℝ) + 1) * dt) (t : ℝ) (ht : t ∈ segIcc t0 dt n) :
      HasDerivWithinAt (e n) (A t *ᵥ e n t) (segIcc t0 dt n) t := by
    have hsub : segIcc t0 dt n ⊆ Set.Ici 0 := fun s hs =>
      ht0.trans ((le_max_left _ _).trans hs.1)
    change HasDerivWithinAt (xs n - x) (A t *ᵥ (xs n t - x t)) _ _
    rw [Matrix.mulVec_sub]
    exact ((hrun.2 n hn).2.1 t ht).sub ((hx t (hsub ht)).mono hsub)
  have hjump (n : ℕ) (hn : t0 < ((n : ℝ) + 1) * dt) :
      let t := ((n : ℝ) + 1) * dt
      e (n+1) t = (1 - kalmanGain (Ps n t) H (Nm (n+1)) * H) *ᵥ e n t := by
    dsimp only [e]
    rw [(hrun.2 n hn).2.2]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
    abel
  have posterior (P : Matrix (Fin d) (Fin d) ℝ) (N : Matrix ι ι ℝ)
      (hp : P.PosDef) (hn : N.PosDef) :
      (1 - kalmanGain P H N * H) * P = (P⁻¹ + Hᵀ * N⁻¹ * H)⁻¹ := by
    letI := hp.isUnit.invertible
    letI := hn.isUnit.invertible
    have hobs : (H * P * Hᵀ).PosSemidef := by
      simpa using hp.posSemidef.mul_mul_conjTranspose_same H
    have hu := (hn.add_posSemidef hobs).isUnit
    have hw := Matrix.add_mul_mul_inv_eq_sub P⁻¹ Hᵀ N⁻¹ H hp.inv.isUnit hn.inv.isUnit
      (by simpa only [Matrix.inv_inv_of_invertible] using hu)
    rw [hw]
    simp only [Matrix.inv_inv_of_invertible, kalmanGain, sub_mul, one_mul, add_comm N]
  have posterior_pos (P : Matrix (Fin d) (Fin d) ℝ) (N : Matrix ι ι ℝ)
      (hp : P.PosDef) (hn : N.PosDef) : ((1 - kalmanGain P H N * H) * P).PosDef := by
    rw [posterior P N hp hn]
    apply Matrix.PosDef.inv
    apply hp.inv.add_posSemidef
    simpa using hn.inv.posSemidef.conjTranspose_mul_mul_same H
  have excess (P : Matrix (Fin d) (Fin d) ℝ) (N : Matrix ι ι ℝ)
      (hp : P.PosSemidef) (hn : N.PosDef) (L : Matrix (Fin d) ι ℝ) :
      (1 - L * H) * P * (1 - L * H)ᵀ + L * N * Lᵀ - (1 - kalmanGain P H N * H) * P =
        (L - kalmanGain P H N) * (H * P * Hᵀ + N) * (L - kalmanGain P H N)ᵀ := by
    let S := H * P * Hᵀ + N
    let K := kalmanGain P H N
    have hS : S.PosDef := by
      apply Matrix.PosDef.posSemidef_add _ hn
      simpa using hp.mul_mul_conjTranspose_same H
    have ks : K * S = P * Hᵀ :=
      Matrix.nonsing_inv_mul_cancel_right S _ ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
    have sk : S * Kᵀ = H * P := by
      have h := congrArg Matrix.transpose ks
      have hs : Sᵀ = S := by simpa using hS.isHermitian.eq
      have hpt : Pᵀ = P := by simpa using hp.isHermitian.eq
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hs, hpt] using h
    have sym : P * Hᵀ * Kᵀ = K * (H * P) := by
      rw [← ks, Matrix.mul_assoc, sk]
    change _ - (1 - K * H) * P = (L - K) * S * (L - K)ᵀ
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ks, sym]
    rw [Matrix.mul_assoc L S Kᵀ, sk]
    dsimp only [S]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have optimal (P : Matrix (Fin d) (Fin d) ℝ) (N : Matrix ι ι ℝ)
      (hp : P.PosSemidef) (hn : N.PosDef) (L : Matrix (Fin d) ι ℝ) :
      LoewnerLE ((1 - kalmanGain P H N * H) * P)
        ((1 - L * H) * P * (1 - L * H)ᵀ + L * N * Lᵀ) := by
    unfold LoewnerLE
    rw [excess P N hp hn L]
    have hs : (H * P * Hᵀ + N).PosSemidef :=
      (by simpa using hp.mul_mul_conjTranspose_same H : (H * P * Hᵀ).PosSemidef).add hn.posSemidef
    simpa using hs.mul_mul_conjTranspose_same (L - kalmanGain P H N)
  have joseph (P : Matrix (Fin d) (Fin d) ℝ) (N : Matrix ι ι ℝ)
      (hp : P.PosSemidef) (hn : N.PosDef) :
      let K := kalmanGain P H N
      (1 - K * H) * P * (1 - K * H)ᵀ + K * N * Kᵀ = (1 - K * H) * P := by
    apply sub_eq_zero.mp
    simpa using excess P N hp hn (kalmanGain P H N)
  have upper_update (P : Matrix (Fin d) (Fin d) ℝ) (N : Matrix ι ι ℝ)
      (hp : P.PosSemidef) (hn : N.PosDef) : LoewnerLE ((1 - kalmanGain P H N * H) * P) P := by
    simpa using optimal P N hp hn 0
  have inv_order (B D : Matrix (Fin d) (Fin d) ℝ)
      (hb : B.PosDef) (hd : D.PosDef) (h : LoewnerLE B D) : LoewnerLE D⁻¹ B⁻¹ := by
    letI := hb.isUnit.invertible
    letI := hb.inv.isUnit.invertible
    letI := hd.isUnit.invertible
    have hs := (Matrix.PosDef.fromBlocks₁₁ 1 B⁻¹ hd).mp
      ((Matrix.PosDef.fromBlocks₂₂ D 1 hb.inv).mpr (by simpa [LoewnerLE,Matrix.inv_inv_of_invertible] using h))
    simpa [LoewnerLE] using hs
  let obsTerm (n i : ℕ) := (Phi ((n : ℝ) * dt) ((i : ℝ) * dt))ᵀ *
    Hᵀ * (Nm i)⁻¹ * H * Phi ((n : ℝ) * dt) ((i : ℝ) * dt)
  have obs_pos (n i : ℕ) (hi : 1 ≤ i) : (obsTerm n i).PosSemidef := by
    let F := Phi ((n : ℝ) * dt) ((i : ℝ) * dt)
    have hp := (hNpos i hi).inv.posSemidef.conjTranspose_mul_mul_same (H * F)
    simpa [obsTerm, F, Matrix.transpose_mul, Matrix.mul_assoc] using hp
  have compose_solution (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
      (A : ℝ → R) (Phi : ℝ → ℝ → R) (diag : ∀ a, Phi a a = 1)
      (derivPhi : ∀ a b, HasDerivAt (Phi a) (A b * Phi a b) b) (s r t : ℝ) :
      Phi r t * Phi s r = Phi s t := by
    let X := fun u => Phi r u * Phi s r - Phi s u
    have dx (u : ℝ) : HasDerivAt X (A u * X u) u := by
      simpa [X, mul_sub, mul_assoc] using ((derivPhi r u).mul_const (Phi s r)).fun_sub (derivPhi s u)
    let S := {u : ℝ | X u = 0}
    have closed : IsClosed S := isClosed_eq (continuous_iff_continuousAt.mpr fun u => (dx u).continuousAt) continuous_const
    have opened : IsOpen S := by
      apply isOpen_iff_mem_nhds.mpr
      intro a ha
      have hunit : {u | IsUnit (Phi a u)} ∈ 𝓝 a := by
        change (Phi a) ⁻¹' {z : R | IsUnit z} ∈ 𝓝 a
        apply (derivPhi a a).continuousAt.preimage_mem_nhds
        rw [(diag a)]
        exact Units.nhds 1
      obtain ⟨l,b,haI,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hunit
      apply Filter.mem_of_superset (Ioo_mem_nhds haI.1 haI.2)
      intro v hv
      let Y := fun u => Ring.inverse (Phi a u) * X u
      have dy (u : ℝ) (hu : u ∈ Set.Ioo l b) : HasDerivAt Y 0 u := by
        obtain ⟨g,hg⟩ := hI hu
        have hf := (hasFDerivAt_ringInverse (𝕜 := ℝ) g).comp_hasDerivAt_of_eq u (derivPhi a u) hg
        have hprod := hf.fun_mul (dx u)
        apply hprod.congr_deriv
        symm
        change 0 = (-((↑g⁻¹ : R) * (A u * Phi a u) * ↑g⁻¹)) * X u +
          Ring.inverse (Phi a u) * (A u * X u)
        rw [← hg, Ring.inverse_unit]
        simp [mul_assoc]
      have hy := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun u hu => (dy u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => (dy u hu).deriv) hv haI
      change X v = 0
      change X a = 0 at ha
      change Ring.inverse (Phi a v) * X v = Ring.inverse (Phi a a) * X a at hy
      rw [ha, mul_zero] at hy
      simpa only [Ring.mul_inverse_cancel_left _ _ (hI hv), mul_zero] using
        congrArg (fun z => Phi a v * z) hy
    have hrS : r ∈ S := by simp [S, X, (diag r)]
    have hall := isClopen_iff.mp (show IsClopen S from ⟨closed, opened⟩)
    have htS : t ∈ S := by
      rcases hall with h|h
      · exact False.elim (h ▸ hrS : r ∈ (∅ : Set ℝ))
      · rw [h]; exact Set.mem_univ _
    exact sub_eq_zero.mp htS
  have cocycle (s r t : ℝ) : Phi r t * Phi s r = Phi s t := open scoped Matrix.Norms.Operator in by
    letI : NormedRing (Matrix (Fin d) (Fin d) ℝ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.linftyOpNormedAlgebra
    apply compose_solution _ A Phi (fun a => (hPhi a).1) _ s r t
    intro a b
    have recov (Z : Matrix (Fin d) (Fin d) ℝ) :
        (∑ i, ∑ j, Matrix.single i j (Z i j)) = Z := (Matrix.matrix_eq_sum_single Z).symm
    have hentry (i j : Fin d) := ((hPhi a).2 b i j).smul_const
      (Matrix.single i j (1 : ℝ) : Matrix (Fin d) (Fin d) ℝ)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hentry i j))
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one, recov] using hsum
  have transition_inv (s t : ℝ) : (Phi s t)⁻¹ = Phi t s :=
    Matrix.inv_eq_left_inv ((cocycle s t s).trans (hPhi s).1)
  have backward (a b : ℝ) : HasMatDerivAt (fun u => Phi u b) (- (Phi a b * A a)) a := by
    let R := Matrix (Fin d) (Fin d) ℝ
    letI : NormedRing R := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ R := Matrix.linftyOpNormedAlgebra
    have recov (Z : R) : (∑ i, ∑ j, Matrix.single i j (Z i j)) = Z :=
      (Matrix.matrix_eq_sum_single Z).symm
    have hentry (i j : Fin d) := ((hPhi a).2 a i j).smul_const
      (Matrix.single i j (1 : ℝ) : R)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hentry i j))
    simp only [Matrix.smul_single, smul_eq_mul, mul_one, recov, (hPhi a).1] at hsum
    have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Rˣ)).comp_hasDerivAt_of_eq a hsum (hPhi a).1.symm
    have heq : (fun u => Phi u b) = (fun u => Phi a b * Ring.inverse (Phi a u)) := by
      funext u
      have hu : IsUnit (Phi a u) := isUnit_iff_exists.mpr ⟨Phi u a,
        (cocycle u a u).trans (hPhi u).1, (cocycle a u a).trans (hPhi a).1⟩
      rw [← cocycle a u b, Ring.mul_inverse_cancel_right _ _ hu]
    have hmul := hi.const_mul (Phi a b)
    intro i j
    let E : R →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    have hval := E.hasFDerivAt.comp_hasDerivAt a hmul
    rw [heq]
    simpa [Function.comp_def, E, ContinuousLinearMap.mulLeftRight_apply, LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply] using! hval
  have dprod (F G : ℝ → Matrix (Fin d) (Fin d) ℝ) (D E : Matrix (Fin d) (Fin d) ℝ)
      (I : Set ℝ) (t : ℝ) (hf : HasMatDerivWithinAt F D I t)
      (hg : HasMatDerivWithinAt G E I t) :
      HasMatDerivWithinAt (fun u => F u * G u) (D * G t + F t * E) I t := by
    intro i j
    simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
      HasDerivWithinAt.fun_sum (u := Finset.univ) (fun k _ => (hf i k).fun_mul (hg k j))
  have transported (n : ℕ) (hn : t0 < ((n:ℝ)+1)*dt) (b t : ℝ)
      (ht : t ∈ segIcc t0 dt n) :
      HasMatDerivWithinAt (fun u => Phi u b * Ps n u * (Phi u b)ᵀ)
        (Phi t b * Q t * (Phi t b)ᵀ) (segIcc t0 dt n) t := by
    have hback : HasMatDerivWithinAt (fun u => Phi u b) (-(Phi t b * A t)) (segIcc t0 dt n) t :=
      fun i j => (backward t b i j).hasDerivWithinAt
    have htr : HasMatDerivWithinAt (fun u => (Phi u b)ᵀ) (-(Phi t b * A t))ᵀ (segIcc t0 dt n) t :=
      fun i j => hback j i
    have h1 := dprod _ _ _ _ _ _ hback ((hrun.1 n hn).2.1 t ht)
    have h2 := dprod _ _ _ _ _ _ h1 htr
    convert h2 using 1
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, mul_neg, neg_mul, mul_add,
      add_mul, mul_assoc]
    abel
  have segment_prediction (n : ℕ) (hn : t0 < ((n:ℝ)+1)*dt) (a b : ℝ)
      (hab : a ≤ b) (ha : a ∈ segIcc t0 dt n) (hb : b ∈ segIcc t0 dt n)
      (hint : ∀ i j, IntervalIntegrable (fun u => (Phi u b * Q u * (Phi u b)ᵀ) i j) volume a b)
      (i j : Fin d) :
      Ps n b i j - (Phi a b * Ps n a * (Phi a b)ᵀ) i j =
        ∫ u in a..b, (Phi u b * Q u * (Phi u b)ᵀ) i j := by
    have hs : Set.Icc a b ⊆ segIcc t0 dt n := fun u hu => ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
    have hd (u : ℝ) (hu : u ∈ Set.Icc a b) :=
      (transported n hn b u (hs hu) i j).mono hs
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u ⟨hu.1.le,hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2)) (hint i j)
    simpa only [(hPhi b).1, Matrix.transpose_one, one_mul, mul_one] using heq.symm
  have integrable_cong (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (T : Matrix (Fin d) (Fin d) ℝ)
      (a b : ℝ) (h : ∀ i j, IntervalIntegrable (fun u => K u i j) volume a b) (i j : Fin d) :
      IntervalIntegrable (fun u => (T * K u * Tᵀ) i j) volume a b := by
    have h1 (l : Fin d) := IntervalIntegrable.sum Finset.univ
      (fun k _ => (h k l).const_mul (T i k))
    have h2 := IntervalIntegrable.sum Finset.univ (fun l _ => (h1 l).mul_const (Tᵀ l j))
    convert! h2 using 1 <;> first | rfl | (funext u; simp only [Finset.sum_apply, Matrix.mul_apply])
  have segment_integrable (n : ℕ) (a b : ℝ) (hab : a ≤ b)
      (ha : a ∈ segIcc t0 dt n) (hb : b ∈ segIcc t0 dt n) (i j : Fin d) :
      IntervalIntegrable (fun u => (Phi u b * Q u * (Phi u b)ᵀ) i j) volume a b := by
    let v := ((n+M : ℕ) : ℝ) * dt
    let K := fun u => Phi u v * Q u * (Phi u v)ᵀ
    have hl : (n:ℝ)*dt ≤ a := (le_max_right _ _).trans ha.1
    have hu : b ≤ v := by
      apply hb.2.trans
      apply mul_le_mul_of_nonneg_right _ hdt.le
      exact_mod_cast (by omega : n+1 ≤ n+M)
    have hint (i j : Fin d) : IntervalIntegrable (fun u => K u i j) volume a b := by
      have hw := (hDP.2.2.2.1 (n+M) (by omega)).1 i j
      rw [Nat.add_sub_cancel] at hw
      apply hw.mono_set
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (hl.trans (hab.trans hu))]
      exact Set.Icc_subset_Icc hl hu
    have eqK (u : ℝ) : Phi v b * K u * (Phi v b)ᵀ = Phi u b * Q u * (Phi u b)ᵀ := by
      dsimp only [K]
      rw [← cocycle u v b, Matrix.transpose_mul]
      simp only [mul_assoc]
    simpa only [eqK] using integrable_cong K (Phi v b) a b hint i j
  let W (a b : ℝ) : Matrix (Fin d) (Fin d) ℝ := fun i j =>
    ∫ u in a..b, (Phi u b * Q u * (Phi u b)ᵀ) i j
  have predict (n : ℕ) (hn : t0 < ((n:ℝ)+1)*dt) (a b : ℝ) (hab : a ≤ b)
      (ha : a ∈ segIcc t0 dt n) (hb : b ∈ segIcc t0 dt n) :
      Ps n b = Phi a b * Ps n a * (Phi a b)ᵀ + W a b := by
    ext i j
    have h := segment_prediction n hn a b hab ha hb (segment_integrable n a b hab ha hb) i j
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  let Inc (z a b : ℝ) : Matrix (Fin d) (Fin d) ℝ := fun i j =>
    ∫ u in a..b, (Phi u z * Q u * (Phi u z)ᵀ) i j
  have inc_pos (z a b : ℝ) (hab : a ≤ b) (h0 : 0 ≤ a)
      (hi : ∀ i j, IntervalIntegrable (fun u => (Phi u z * Q u * (Phi u z)ᵀ) i j) volume a b) :
      (Inc z a b).PosSemidef := by
    let K := fun u => Phi u z * Q u * (Phi u z)ᵀ
    change ∀ i j, IntervalIntegrable (fun u => K u i j) volume a b at hi
    have hp (u : ℝ) (hu : 0 < u) : (K u).PosSemidef := by
      simpa [K] using (hQpos u hu).mul_mul_conjTranspose_same (Phi u z)
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      change star (∫ u in a..b, K u j i) = ∫ u in a..b, K u i j
      rw [star_trivial]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with u hu
      rw [Set.uIoc_of_le hab] at hu
      simpa using congrArg (fun T : Matrix (Fin d) (Fin d) ℝ => T i j)
        (hp u (h0.trans_lt hu.1)).isHermitian.eq
    · intro v
      have ht (i j : Fin d) := ((hi i j).mul_const (v j)).const_mul (v i)
      have hr (i : Fin d) : IntervalIntegrable (fun u => ∑ j, v i * (K u i j * v j)) volume a b := by
        convert! IntervalIntegrable.sum Finset.univ (fun j _ => ht i j) using 1 <;> first | rfl | (funext u; simp)
      have hn : 0 ≤ ∫ u in a..b, ∑ i, ∑ j, v i * (K u i j * v j) := by
        rw [intervalIntegral.integral_of_le hab]
        apply setIntegral_nonneg_of_ae_restrict
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
        simpa [Matrix.mulVec, dotProduct, Finset.mul_sum] using
          (hp u (h0.trans_lt hu.1)).dotProduct_mulVec_nonneg v
      rw [intervalIntegral.integral_finsetSum (fun i _ => hr i)] at hn
      simp_rw [intervalIntegral.integral_finsetSum (fun j _ => ht _ j),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const] at hn
      simpa [Inc, K, Matrix.mulVec, dotProduct, Finset.mul_sum] using hn
  have process_pos (n : ℕ) (a b : ℝ) (hab : a ≤ b)
      (ha : a ∈ segIcc t0 dt n) (hb : b ∈ segIcc t0 dt n) : (W a b).PosSemidef :=
    inc_pos b a b hab (ht0.trans ((le_max_left _ _).trans ha.1)) (segment_integrable n a b hab ha hb)
  have phi_unit (a b : ℝ) : IsUnit (Phi a b) := isUnit_iff_exists.mpr
    ⟨Phi b a, (cocycle b a b).trans (hPhi b).1, (cocycle a b a).trans (hPhi a).1⟩
  have pos_after (n : ℕ) (hn : t0 < ((n:ℝ)+1)*dt) (a b : ℝ) (hab : a ≤ b)
      (ha : a ∈ segIcc t0 dt n) (hb : b ∈ segIcc t0 dt n) (hp : (Ps n a).PosDef) :
      (Ps n b).PosDef := by
    rw [predict n hn a b hab ha hb]
    apply Matrix.PosDef.add_posSemidef _ (process_pos n a b hab ha hb)
    simpa using hp.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr (phi_unit a b))
  have segment_pos (n : ℕ) (hn : t0 < ((n:ℝ)+1)*dt) (t : ℝ)
      (ht : t ∈ segIcc t0 dt n) : (Ps n t).PosDef := by
    by_cases hstart : (n:ℝ)*dt ≤ t0
    · exact pos_after n hn t0 t ((le_max_left ..).trans ht.1) ⟨max_le le_rfl hstart, hn.le⟩ ht
        (by rwa [(hrun.1 n hn).1 hstart])
    · induction n generalizing t with
      | zero => exact (hstart (by simpa using ht0)).elim
      | succ n ih =>
        push_cast at hn ht hstart ⊢
        have hprev : t0 < ((n:ℝ)+1)*dt := lt_of_not_ge hstart
        let b := ((n:ℝ)+1)*dt
        have hp : (Ps n b).PosDef := by
          by_cases hleft : (n:ℝ)*dt ≤ t0
          · apply pos_after n hprev t0 b hprev.le ⟨max_le le_rfl hleft,hprev.le⟩
              ⟨max_le hprev.le (by dsimp [b]; linarith only [hdt]),le_rfl⟩
            rwa [(hrun.1 n hprev).1 hleft]
          · apply ih hprev b ⟨max_le hprev.le (by dsimp [b]; linarith only [hdt]),le_rfl⟩ hleft
        have hz : (Ps (n+1) b).PosDef := by
          rw [(hrun.1 n hprev).2.2]
          exact posterior_pos _ _ hp (hNpos _ (by omega))
        have hbt : b ≤ t := by simpa [b] using (le_max_right _ _).trans ht.1
        apply pos_after (n+1) (by simpa using hn) b t hbt _ ht hz
        constructor
        · simp [b, hprev.le]
        · exact hbt.trans ht.2
  have observed_iff (B : Matrix (Fin d) (Fin d) ℝ) (N : Matrix ι ι ℝ)
      (T : Matrix ι (Fin d) ℝ) (hb : B.PosDef) (hn : N.PosDef) :
      LoewnerLE (T * B * Tᵀ) N ↔ LoewnerLE (Tᵀ * N⁻¹ * T) B⁻¹ := by
    letI := hb.isUnit.invertible
    letI := hb.inv.isUnit.invertible
    letI := hn.isUnit.invertible
    simpa [LoewnerLE, Matrix.inv_inv_of_invertible] using
      (Matrix.PosDef.fromBlocks₂₂ N T hb.inv).symm.trans (Matrix.PosDef.fromBlocks₁₁ T B⁻¹ hn)
  have observed_retention (B D : Matrix (Fin d) (Fin d) ℝ) (N : Matrix ι ι ℝ)
      (T : Matrix ι (Fin d) ℝ) (hd : D.PosDef) (hn : N.PosDef) (w b : ℝ)
      (hw : 0 ≤ w) (hb : 0 < b) (hDB : LoewnerLE D (B + w • 1))
      (hB : LoewnerLE (T * B * Tᵀ) N) (hT : LoewnerLE (Tᵀ * N⁻¹ * T) (b • 1)) :
      LoewnerLE ((1+w*b)⁻¹ • (Tᵀ * N⁻¹ * T)) D⁻¹ := by
    have hi : ((b⁻¹ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (inv_pos.mpr hb)
    letI : Invertible b⁻¹ := invertibleOfNonzero (inv_ne_zero hb.ne')
    have ht := (observed_iff _ N T hi hn).mpr (by
      simpa [Matrix.inv_smul, invOf_eq_inv] using hT)
    unfold LoewnerLE at ht hDB hB
    have htw := ht.smul (mul_nonneg hw hb.le)
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_sub, smul_smul,
      mul_inv_cancel_right₀ hb.ne'] at htw
    have hx := hDB.mul_mul_conjTranspose_same T
    have hk : 0 < 1+w*b := by positivity
    have hbound : LoewnerLE (T * D * Tᵀ) ((1+w*b) • N) := by
      unfold LoewnerLE
      rw [add_smul, one_smul]
      convert (hB.add htw).add hx using 1
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one]
      abel
    letI : Invertible (1+w*b) := invertibleOfNonzero hk.ne'
    have hz := (observed_iff D _ T hd (hn.smul hk)).mp hbound
    simpa [Matrix.inv_smul N _ (N.isUnit_iff_isUnit_det.mp hn.isUnit), invOf_eq_inv,
      Matrix.mul_smul, Matrix.smul_mul] using hz
  let tm (i : ℕ) := (i : ℝ) * dt
  have monoTm : Monotone tm := fun i j hij => mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hdt.le
  have sucTm (i : ℕ) : tm (i+1) = ((i:ℝ)+1)*dt := by simp [tm]
  let coast (z : ℝ) (i : ℕ) := Phi (tm i) z * Ps i (tm i) * (Phi (tm i) z)ᵀ
  have coast_bound (n i : ℕ) (hn : M ≤ n) (hi : n-M ≤ i) (hin : i ≤ n) (hst : t0 ≤ tm i) :
      LoewnerLE (Ps n (tm n)) (coast (tm n) i + α₂ • 1) := by
    let z := tm n
    let l := tm (n-M)
    have subint (a b : ℝ) (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ z) (u v : Fin d) :
        IntervalIntegrable (fun t => (Phi t z * Q t * (Phi t z)ᵀ) u v) volume a b := by
      apply ((hDP.2.2.2.1 n hn).1 u v).mono_set
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans (hab.trans hb))]
      exact Set.Icc_subset_Icc ha hb
    have split (a b c' : ℝ) (ha : l ≤ a) (hab : a ≤ b) (hbc : b ≤ c') (hc : c' ≤ z) :
        Inc z a b + Inc z b c' = Inc z a c' := by
      ext u v
      exact intervalIntegral.integral_add_adjacent_intervals (subint a b ha hab (hbc.trans hc) u v)
        (subint b c' (ha.trans hab) hbc hc u v)
    have acc (j : ℕ) (hl : i ≤ j) (hu : j ≤ n) :
        LoewnerLE (coast z j) (coast z i + Inc z (tm i) (tm j)) := by
      induction j, hl using Nat.le_induction with
      | base =>
        have hz : Inc z (tm i) (tm i) = 0 := by ext; simp [Inc]
        simpa [hz, LoewnerLE] using (Matrix.PosSemidef.zero : (0 : Matrix (Fin d) (Fin d) ℝ).PosSemidef)
      | succ j hj ih =>
        have hjn : j ≤ n := by omega
        have ha : t0 ≤ tm j := hst.trans (monoTm hj)
        have hlt : tm j < tm (j+1) := by rw [sucTm]; dsimp [tm]; linarith only [hdt]
        have hj' : t0 < ((j:ℝ)+1)*dt := (ha.trans_lt hlt).trans_eq (sucTm j)
        have hs : Set.Icc (tm j) (tm (j+1)) ⊆ segIcc t0 dt j := by
          intro t ht
          exact ⟨max_le (ha.trans ht.1) ht.1, ht.2.trans_eq (sucTm j)⟩
        let F := Phi (tm (j+1)) z
        let Y := F * Ps j (tm (j+1)) * Fᵀ
        have eqY : Y - coast z j = Inc z (tm j) (tm (j+1)) := by
          ext u v
          symm
          apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
            (f := fun t => (Phi t z * Ps j t * (Phi t z)ᵀ) u v)
            (f' := fun t => (Phi t z * Q t * (Phi t z)ᵀ) u v) hlt.le
          · intro t ht
            exact ((transported j hj' z t (hs ht) u v).mono hs).continuousWithinAt
          · intro t ht
            exact ((transported j hj' z t (hs ⟨ht.1.le,ht.2.le⟩) u v).mono hs).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
          · exact subint _ _ (monoTm (hi.trans hj)) hlt.le (monoTm hu) u v
        have hp := segment_pos j hj' _ (hs ⟨hlt.le,le_rfl⟩)
        have jump := upper_update _ _ hp.posSemidef (hNpos (j+1) (by omega))
        have hjump' : LoewnerLE (Ps (j+1) (tm (j+1))) (Ps j (tm (j+1))) := by
          simpa only [sucTm, (hrun.1 j hj').2.2] using jump
        have hdiff : (Y - coast z (j+1)).PosSemidef := by
          unfold LoewnerLE at hjump'
          simpa [Y, F, coast, Matrix.mul_sub, Matrix.sub_mul] using hjump'.mul_mul_conjTranspose_same F
        have hprev := ih hjn
        unfold LoewnerLE at hprev ⊢
        rw [← split (tm i) (tm j) (tm (j+1)) (monoTm hi) (monoTm hj) hlt.le (monoTm hu), ← eqY]
        convert hprev.add hdiff using 1 <;> abel
    have htail := acc n hin le_rfl
    have hprefix := inc_pos z l (tm i) (monoTm hi) (mul_nonneg (Nat.cast_nonneg _) hdt.le)
      (subint _ _ le_rfl (monoTm hi) (monoTm hin))
    have hfull : (α₂ • 1 - Inc z l z).PosSemidef := (hDP.2.2.2.1 n hn).2.2
    rw [← split l (tm i) z le_rfl (monoTm hi) (monoTm hin) le_rfl] at hfull
    have hend : coast z n = Ps n (tm n) := by simp [coast, z, (hPhi _).1]
    unfold LoewnerLE at htail ⊢
    rw [hend] at htail
    convert (htail.add hprefix).add hfull using 1 <;> abel
  let disc := (1+α₂*β₂)⁻¹
  have disc_pos : 0 < disc := by dsimp [disc]; positivity
  have sample_information (n : ℕ) (hn : M+1 ≤ n) (hst : t0 < tm (n-M)) :
      LoewnerLE ((disc*β₁) • 1) (((M+1 : ℕ):ℝ) • (Ps n (tm n))⁻¹) := by
    let S := Finset.Icc (n-M) n
    let D := Ps n (tm n)
    have hPD (j : ℕ) (hj : t0 ≤ tm j) : (Ps j (tm j)).PosDef := by
      have h : tm j < ((j:ℝ)+1)*dt := by dsimp [tm]; linarith only [hdt]
      exact segment_pos j (hj.trans_lt h) _ ⟨max_le hj le_rfl,h.le⟩
    have hd := hPD n (hst.le.trans (monoTm (Nat.sub_le ..)))
    have term (i : ℕ) (hi : i ∈ S) : (D⁻¹ - disc • obsTerm n i).PosSemidef := by
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
      have hi0 : 1 ≤ i := by omega
      have hsi := hst.trans_le (monoTm hl)
      let T := H * Phi (tm n) (tm i)
      have eqO : Tᵀ * (Nm i)⁻¹ * T = obsTerm n i := by simp [T, obsTerm, tm, Matrix.transpose_mul, Matrix.mul_assoc]
      have hb := (hDP.2.2.2.2 n hn).2
      change (β₂ • 1 - ∑ j ∈ S, obsTerm n j).PosSemidef at hb
      have he := Matrix.posSemidef_sum (S.erase i) (fun j hj => obs_pos n j (by
        have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1; omega))
      have ht : LoewnerLE (obsTerm n i) (β₂ • 1) := by
        unfold LoewnerLE
        rw [← Finset.sum_erase_add _ _ hi] at hb
        convert hb.add he using 1 <;> abel
      have hm : LoewnerLE (H * Ps i (tm i) * Hᵀ) (Nm i) := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        have hj : t0 < ((j:ℝ)+1)*dt := hsi.trans_eq (sucTm j)
        have hp := segment_pos j hj (((j:ℝ)+1)*dt) ⟨max_le hj.le (by linarith),le_rfl⟩
        have hn' := hNpos _ hi0
        apply (observed_iff _ _ H (hPD _ hsi.le) hn').mpr
        rw [sucTm, (hrun.1 j hj).2.2, posterior _ _ hp hn']
        have hz := hp.inv.add_posSemidef (by simpa using hn'.inv.posSemidef.conjTranspose_mul_mul_same H :
          (Hᵀ * (Nm (j+1))⁻¹ * H).PosSemidef)
        letI := hz.isUnit.invertible
        simpa [LoewnerLE, Matrix.inv_inv_of_invertible] using hp.inv.posSemidef
      have mulT : T * Phi (tm i) (tm n) = H := by
        simp [T, Matrix.mul_assoc, cocycle, (hPhi _).1]
      have hB : LoewnerLE (T * coast (tm n) i * Tᵀ) (Nm i) := by
        have htr := congrArg Matrix.transpose mulT
        rw [Matrix.transpose_mul] at htr
        simpa only [coast, ← Matrix.mul_assoc T, mulT, Matrix.mul_assoc, htr] using hm
      rw [← eqO] at ht ⊢
      exact observed_retention _ D _ T hd (hNpos _ hi0) α₂ β₂ hα₂.le hβ₂
        (coast_bound n i (by omega) hl hu hsi.le) hB ht
    have total := Matrix.posSemidef_sum S term
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.smul_sum] at total
    have hc : S.card = M+1 := by dsimp [S]; rw [Nat.card_Icc]; omega
    rw [hc, ← Nat.cast_smul_eq_nsmul ℝ] at total
    have hob := (hDP.2.2.2.2 n hn).1
    unfold LoewnerLE at hob
    have hβ := hob.smul disc_pos.le
    rw [smul_sub] at hβ
    unfold LoewnerLE
    rw [mul_smul]
    change (disc • (∑ j ∈ S, obsTerm n j) - disc • (β₁ • 1)).PosSemidef at hβ
    convert total.add hβ using 1 <;> abel
  let infoFloor := ((M+1 : ℕ):ℝ)⁻¹ * (disc * β₁)
  have hFloor : 0 < infoFloor := by dsimp [infoFloor]; positivity
  have sample_upper (n : ℕ) (hn : M+1 ≤ n) (hst : t0 < tm (n-M)) :
      LoewnerLE (Ps n (tm n)) (infoFloor⁻¹ • 1) := by
    have h := sample_information n hn hst
    have hc : 0 < ((M+1 : ℕ):ℝ) := by positivity
    unfold LoewnerLE at h
    have hi := h.smul (inv_pos.mpr hc).le
    rw [smul_sub, inv_smul_smul₀ hc.ne', smul_smul] at hi
    have hl : t0 ≤ tm n := hst.le.trans (monoTm (Nat.sub_le ..))
    have hs : tm n < ((n:ℝ)+1)*dt := by dsimp [tm]; linarith only [hdt]
    have hp := segment_pos n (hl.trans_lt hs) _ ⟨max_le hl le_rfl,hs.le⟩
    have hrev := inv_order _ _ (Matrix.PosDef.one.smul hFloor) hp.inv hi
    letI := hp.isUnit.invertible
    letI : Invertible infoFloor := invertibleOfNonzero hFloor.ne'
    simpa [Matrix.inv_inv_of_invertible, Matrix.inv_smul, invOf_eq_inv] using hrev
  let Tobs (n i : ℕ) := H * Phi (tm n) (tm i)
  let reachPrefix (n i : ℕ) := Inc (tm n) (tm (n-M)) (tm i)
  let weight (j : ℕ) := disc * (1/2:ℝ)^j
  have wpos (j : ℕ) : 0 < weight j := by dsimp [weight]; positivity
  have wle (j : ℕ) : weight j ≤ disc := by
    simpa [weight] using mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num) (n := j)) disc_pos.le
  have ds1 : disc ≤ 1 := by dsimp [disc]; apply inv_le_one_of_one_le₀; nlinarith
  have half_joseph (P R : Matrix (Fin d) (Fin d) ℝ) (N : Matrix ι ι ℝ)
      (L : Matrix (Fin d) ι ℝ) (T : Matrix ι (Fin d) ℝ) (hr : R.PosSemidef)
      (hpr : LoewnerLE R P) (hrn : LoewnerLE (T * R * Tᵀ) N) :
      LoewnerLE ((1/2:ℝ) • R) ((1-L*T)*P*(1-L*T)ᵀ + L*N*Lᵀ) := by
    let U := 1-L*T
    unfold LoewnerLE at hpr hrn ⊢
    have h1 := hpr.mul_mul_conjTranspose_same U
    have h2 := hrn.mul_mul_conjTranspose_same L
    have h3 := (hr.mul_mul_conjTranspose_same (U-L*T)).smul (by norm_num : 0 ≤ (1/2:ℝ))
    convert (h1.add h2).add h3 using 1
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, U, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, smul_sub]
    module
  have reach_window (n : ℕ) (hn : M+1 ≤ n) (Y : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (L : ℕ → Matrix (Fin d) ι ℝ) (hy : (Y (n-M)).PosSemidef)
      (step : ∀ j, n-M ≤ j → j < n →
        let U := 1 - L (j+1) * Tobs n (j+1)
        Y (j+1) = U * (Y j + Inc (tm n) (tm j) (tm (j+1))) * Uᵀ + L (j+1) * Nm (j+1) * (L (j+1))ᵀ) :
      LoewnerLE ((weight M * α₁) • 1) (Y n) := by
    let S := Finset.Icc (n-M) n
    have hi (a b : ℕ) (ha : n-M ≤ a) (hab : a ≤ b) (hb : b ≤ n) (u v : Fin d) :
        IntervalIntegrable (fun t => (Phi t (tm n) * Q t * (Phi t (tm n))ᵀ) u v) volume (tm a) (tm b) := by
      apply ((hDP.2.2.2.1 n (by omega)).1 u v).mono_set
      rw [Set.uIcc_of_le (monoTm hab), Set.uIcc_of_le (monoTm (Nat.sub_le n M))]
      exact Set.Icc_subset_Icc (monoTm ha) (monoTm hb)
    have split (a b : ℕ) (ha : n-M ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
        reachPrefix n a + Inc (tm n) (tm a) (tm b) = reachPrefix n b := by
      ext u v
      exact intervalIntegral.integral_add_adjacent_intervals (hi _ _ le_rfl ha (hab.trans hb) u v)
        (hi _ _ ha hab hb u v)
    have ip (a b : ℕ) (ha : n-M ≤ a) (hab : a ≤ b) (hb : b ≤ n) :=
      inc_pos (tm n) (tm a) (tm b) (monoTm hab) (mul_nonneg (Nat.cast_nonneg _) hdt.le) (hi a b ha hab hb)
    have acc (j : ℕ) (hj : n-M ≤ j) (hu : j ≤ n) : LoewnerLE (weight (j-(n-M)) • reachPrefix n j) (Y j) := by
      induction j, hj using Nat.le_induction with
      | base =>
        have eq0 : reachPrefix n (n-M) = 0 := by ext; simp [reachPrefix, Inc]
        simpa [LoewnerLE, eq0] using hy
      | succ j hj ih =>
        let k := weight (j-(n-M))
        let D := Inc (tm n) (tm j) (tm (j+1))
        let R := k • reachPrefix n (j+1)
        let T := Tobs n (j+1)
        have hk : 0 < k := wpos _
        have hj' : n-M ≤ j+1 := by omega
        have hN := hNpos (j+1) (by omega)
        have hR : R.PosSemidef := (ip _ _ le_rfl hj' hu).smul hk.le
        have hp := ih (by omega)
        have hD := (ip j (j+1) hj (by omega) hu).smul (sub_nonneg.mpr ((wle (j-(n-M))).trans ds1))
        have hpr : LoewnerLE R (Y j + D) := by
          unfold LoewnerLE at hp ⊢
          dsimp only [R]
          rw [← split j (j+1) hj (by omega) hu, smul_add]
          rw [sub_smul, one_smul] at hD
          convert hp.add hD using 1 <;> abel
        have hprefix : LoewnerLE (reachPrefix n (j+1)) (α₂ • 1) := by
          have hfull : (α₂ • 1 - reachPrefix n n).PosSemidef := (hDP.2.2.2.1 n (by omega)).2.2
          rw [← split (j+1) n hj' hu le_rfl] at hfull
          unfold LoewnerLE
          convert hfull.add (ip _ _ hj' hu le_rfl) using 1 <;> abel
        have ht : LoewnerLE (Tᵀ * (Nm (j+1))⁻¹ * T) (β₂ • 1) := by
          have hfull : (β₂ • 1 - ∑ i ∈ S, obsTerm n i).PosSemidef := (hDP.2.2.2.2 n hn).2
          have hm : j+1 ∈ S := Finset.mem_Icc.mpr ⟨hj',hu⟩
          have hs := Matrix.posSemidef_sum (S.erase (j+1)) (fun i hi => obs_pos n i (by
            have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).1; omega))
          rw [← Finset.sum_erase_add _ _ hm] at hfull
          have heq : Tᵀ * (Nm (j+1))⁻¹ * T = obsTerm n (j+1) := by
            simp [T,Tobs,tm,obsTerm,Matrix.transpose_mul,Matrix.mul_assoc]
          rw [heq]; unfold LoewnerLE
          convert hfull.add hs using 1 <;> abel
        have hRn : LoewnerLE (T * R * Tᵀ) (Nm (j+1)) := by
          have hb : (β₂⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hβ₂)
          letI : Invertible β₂⁻¹ := invertibleOfNonzero (inv_ne_zero hβ₂.ne')
          have hT := (observed_iff (β₂⁻¹ • 1) _ T hb hN).mpr (by simpa [Matrix.inv_smul, invOf_eq_inv] using ht)
          have hcoef : k*α₂ ≤ β₂⁻¹ := by
            rw [← one_div, le_div_iff₀ hβ₂]
            have hdisc : disc * (1+α₂*β₂) = 1 := inv_mul_cancel₀ (by positivity)
            calc k*α₂*β₂ ≤ disc*α₂*β₂ := by gcongr; exact wle _
                 _ ≤ 1 := by nlinarith only [hdisc,disc_pos]
          unfold LoewnerLE at hprefix hT ⊢
          have h1 := hprefix.smul hk.le
          have h2 := (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul (sub_nonneg.mpr hcoef)
          rw [smul_sub, smul_smul] at h1
          rw [sub_smul] at h2
          have h3 : (β₂⁻¹ • 1 - R).PosSemidef := by convert h1.add h2 using 1 <;> abel
          have h4 := h3.mul_mul_conjTranspose_same T
          simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] at h4
          convert hT.add h4 using 1 <;> abel
        have hh := half_joseph (Y j+D) R _ (L (j+1)) T hR hpr hRn
        rw [step j hj (by omega)]
        have ix : j+1-(n-M) = j-(n-M)+1 := by omega
        have hw : weight (j+1-(n-M)) = (1/2:ℝ)*k := by rw [ix]; dsimp [weight,k]; rw [pow_succ]; ring
        rw [hw,mul_smul]; exact hh
    have hz := acc n (Nat.sub_le ..) le_rfl
    have ix : n-(n-M) = M := by omega
    rw [ix] at hz
    have hα : (reachPrefix n n - α₁ • 1).PosSemidef := (hDP.2.2.2.1 n (by omega)).2.1
    have hh := hα.smul (wpos M).le
    rw [smul_sub] at hh
    unfold LoewnerLE at hz ⊢
    rw [mul_smul]; convert hz.add hh using 1 <;> abel
  let G (i : ℕ) := kalmanGain (Ps (i-1) (tm i)) H (Nm i)
  let Lg (n i : ℕ) := Phi (tm i) (tm n) * G i
  let Ug (n i : ℕ) := 1 - Lg n i * Tobs n i
  have factorU (n i : ℕ) : Ug n i * Phi (tm i) (tm n) = Phi (tm i) (tm n) * (1-G i*H) := by
    simp [Ug,Lg,Tobs,Matrix.sub_mul,Matrix.mul_sub, Matrix.mul_assoc,cocycle,(hPhi _).1]
  have coast_eq (n j : ℕ) (hn : M ≤ n) (hj : n-M ≤ j) (hu : j < n) (hst : t0 ≤ tm j) :
      coast (tm n) (j+1) = Ug n (j+1) * (coast (tm n) j + Inc (tm n) (tm j) (tm (j+1))) * (Ug n (j+1))ᵀ +
        Lg n (j+1) * Nm (j+1) * (Lg n (j+1))ᵀ := by
    let z := tm n
    let b := tm (j+1)
    let F := Phi b z
    have hlt : tm j < b := by dsimp [b]; rw [sucTm]; dsimp [tm]; linarith only [hdt]
    have hj' := (hst.trans_lt hlt).trans_eq (sucTm j)
    have hs : Set.Icc (tm j) b ⊆ segIcc t0 dt j := fun t ht => ⟨max_le (hst.trans ht.1) ht.1,ht.2.trans_eq (sucTm j)⟩
    have hpred : coast z j + Inc z (tm j) b = F * Ps j b * Fᵀ := by
      apply eq_comm.mp
      rw [add_comm, ← sub_eq_iff_eq_add]
      ext u v
      symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun t => (Phi t z * Ps j t * (Phi t z)ᵀ) u v)
        (f' := fun t => (Phi t z * Q t * (Phi t z)ᵀ) u v) hlt.le
      · intro t ht
        exact ((transported j hj' z t (hs ht) u v).mono hs).continuousWithinAt
      · intro t ht
        exact ((transported j hj' z t (hs ⟨ht.1.le,ht.2.le⟩) u v).mono hs).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      · apply ((hDP.2.2.2.1 n hn).1 u v).mono_set
        rw [Set.uIcc_of_le hlt.le,Set.uIcc_of_le (monoTm (Nat.sub_le n M))]
        exact Set.Icc_subset_Icc (monoTm hj) (monoTm hu)
    have hp := segment_pos j hj' b (hs ⟨hlt.le,le_rfl⟩)
    let V := 1-G (j+1)*H
    have post : Ps (j+1) b = V * Ps j b * Vᵀ + G (j+1) * Nm (j+1) * (G (j+1))ᵀ := by
      simpa only [V,G,Nat.add_sub_cancel,b,sucTm,(hrun.1 j hj').2.2] using
        (joseph (Ps j b) _ hp.posSemidef (hNpos (j+1) (by omega))).symm
    have heq : Ug n (j+1) * F = F * V := factorU n (j+1)
    have htr := congrArg Matrix.transpose heq
    simp only [Matrix.transpose_mul] at htr
    change F * Ps (j+1) b * Fᵀ = Ug n (j+1) * (coast z j + Inc z (tm j) b) * (Ug n (j+1))ᵀ +
      (F * G (j+1)) * Nm (j+1) * (F * G (j+1))ᵀ
    rw [hpred,post]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, ← Matrix.mul_assoc (Ug n (j+1)),
      heq, Matrix.mul_assoc, htr]
  have sample_lower (n : ℕ) (hn : M+1 ≤ n) (hst : t0 ≤ tm (n-M)) :
      LoewnerLE ((weight M * α₁) • 1) (Ps n (tm n)) := by
    let i := n-M
    have hs : tm i < ((i:ℝ)+1)*dt := by dsimp [tm]; linarith only [hdt]
    have hp := segment_pos i (hst.trans_lt hs) _ ⟨max_le hst le_rfl,hs.le⟩
    have hy : (coast (tm n) i).PosSemidef := by
      simpa [coast] using hp.posSemidef.mul_mul_conjTranspose_same (Phi (tm i) (tm n))
    simpa [coast,(hPhi _).1] using reach_window n hn (coast (tm n)) (Lg n) hy
      (fun j hj hu => coast_eq n j (by omega) hj hu (hst.trans (monoTm hj)))
  have const_error (j : ℕ) (hj : t0 < ((j:ℝ)+1)*dt) (z a b : ℝ) (hab : a ≤ b)
      (ha : a ∈ segIcc t0 dt j) (hb : b ∈ segIcc t0 dt j) :
      Phi b z *ᵥ e j b = Phi a z *ᵥ e j a := by
    have hs : Set.Icc a b ⊆ segIcc t0 dt j := fun u hu => ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
    ext i
    have hd (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivWithinAt (fun u => (Phi u z *ᵥ e j u) i) 0 (Set.Icc a b) t := by
      have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun k _ =>
        ((backward t z i k).hasDerivWithinAt (s := Set.Icc a b)).fun_mul
          ((hasDerivWithinAt_pi.mp (he j hj t (hs ht)) k).mono hs))
      have hc : (-(Phi t z * A t)) *ᵥ e j t + Phi t z *ᵥ (A t *ᵥ e j t) = 0 := by
        rw [Matrix.neg_mulVec,Matrix.mulVec_mulVec,neg_add_cancel]
      have heq := congrFun hc i
      simpa only [Matrix.mulVec,dotProduct,Finset.sum_add_distrib,Pi.add_apply,Pi.zero_apply] using
        h.congr_deriv (by simpa only [Matrix.mulVec,dotProduct,Finset.sum_add_distrib,Pi.add_apply,Pi.zero_apply] using heq)
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u ⟨hu.1.le,hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
      (intervalIntegrable_const (c := (0:ℝ)))
    exact sub_eq_zero.mp (by simpa using hft.symm)
  let propag (n : ℕ) (k : ℕ) : Matrix (Fin d) (Fin d) ℝ := Nat.rec (Phi (tm (n-M)) (tm n))
    (fun r F => Ug n (n-M+r+1) * F) k
  let path (n j : ℕ) := propag n (j-(n-M))
  have path_start (n : ℕ) : path n (n-M) = Phi (tm (n-M)) (tm n) := by simp [path,propag]
  have path_step (n j : ℕ) (hj : n-M ≤ j) : path n (j+1) = Ug n (j+1) * path n j := by
    have heq : j+1-(n-M) = j-(n-M)+1 := by omega
    dsimp only [path]; rw [heq]
    change Ug n (n-M+(j-(n-M))+1) * _ = _
    rw [show n-M + (j-(n-M)) = j by omega]
  have flow_slack (n : ℕ) (hn : M+1 ≤ n) (hst : t0 ≤ tm (n-M)) :
      LoewnerLE ((weight M * α₁) • 1) (Ps n (tm n) - path n n * Ps (n-M) (tm (n-M)) * (path n n)ᵀ) := by
    let i := n-M
    let P := Ps i (tm i)
    let Y := fun j => coast (tm n) j - path n j * P * (path n j)ᵀ
    have hy : (Y (n-M)).PosSemidef := by
      simpa [Y,P,i,coast,path_start] using (Matrix.PosSemidef.zero : (0 : Matrix (Fin d) (Fin d) ℝ).PosSemidef)
    have h := reach_window n hn Y (Lg n) hy (by
      intro j hj hu
      change coast (tm n) (j+1) - path n (j+1) * P * (path n (j+1))ᵀ =
        Ug n (j+1) * (Y j + Inc (tm n) (tm j) (tm (j+1))) * (Ug n (j+1))ᵀ + _
      rw [coast_eq n j (by omega) hj hu (hst.trans (monoTm hj)),path_step n j hj]
      simp only [Y, Matrix.transpose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      abel)
    simpa [Y,coast,(hPhi _).1] using h
  have error_path (n : ℕ) (hn : M+1 ≤ n) (hst : t0 ≤ tm (n-M)) :
      e n (tm n) = path n n *ᵥ e (n-M) (tm (n-M)) := by
    have acc (j : ℕ) (hj : n-M ≤ j) : Phi (tm j) (tm n) *ᵥ e j (tm j) = path n j *ᵥ e (n-M) (tm (n-M)) := by
      induction j, hj using Nat.le_induction with
      | base => rw [path_start]
      | succ j hj ih =>
        have hlo := hst.trans (monoTm hj)
        have hlt : tm j < tm (j+1) := by rw [sucTm]; dsimp [tm]; linarith only [hdt]
        have hj' := (hlo.trans_lt hlt).trans_eq (sucTm j)
        have hco := const_error j hj' (tm n) (tm j) (tm (j+1)) hlt.le
          ⟨max_le hlo le_rfl,hlt.le.trans_eq (sucTm j)⟩ ⟨max_le (hlo.trans hlt.le) hlt.le, le_of_eq (sucTm j)⟩
        have hup : e (j+1) (tm (j+1)) = (1-G (j+1)*H) *ᵥ e j (tm (j+1)) := by
          simpa [G,sucTm] using hjump j hj'
        rw [hup,Matrix.mulVec_mulVec,← factorU,path_step n j hj,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hco,ih]
    simpa [(hPhi _).1] using acc n (Nat.sub_le ..)
  let energy (P : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) := v ⬝ᵥ (P⁻¹ *ᵥ v)
  have energy_map (P D F : Matrix (Fin d) (Fin d) ℝ) (hp : P.PosDef) (hd : D.PosDef)
      (q : ℝ) (hq : 0 < q) (h : LoewnerLE (F * P * Fᵀ) (q • D)) (v : Fin d → ℝ) :
      energy D (F *ᵥ v) ≤ q * energy P v := by
    letI := hp.isUnit.invertible
    letI := hp.inv.isUnit.invertible
    letI : Invertible q := invertibleOfNonzero hq.ne'
    letI := (hd.smul hq).isUnit.invertible
    have hb := (Matrix.PosDef.fromBlocks₁₁ F P⁻¹ (hd.smul hq)).mp
      ((Matrix.PosDef.fromBlocks₂₂ (q • D) F hp.inv).mpr (by simpa [LoewnerLE, Matrix.inv_inv_of_invertible] using h))
    have hu := hb.smul hq.le
    simp only [smul_sub,Matrix.inv_smul D q (D.isUnit_iff_isUnit_det.mp hd.isUnit), invOf_eq_inv,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul,Matrix.smul_mul,smul_inv_smul₀ hq.ne'] at hu
    have hv := hu.dotProduct_mulVec_nonneg v
    simp only [star_trivial,Matrix.sub_mulVec,sub_dotProduct,dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec] at hv
    simpa only [energy, dotProduct_comm (F *ᵥ v), sub_nonneg] using hv
  let frac := min (1/2:ℝ) ((weight M * α₁) * infoFloor)
  have hf : 0 < frac := lt_min (by norm_num) (mul_pos (mul_pos (wpos M) hα₁) hFloor)
  have hq : 0 < 1-frac := by have := min_le_left (1/2:ℝ) ((weight M*α₁)*infoFloor); dsimp [frac]; linarith only [this]
  have window_decay (n : ℕ) (hn : M+1 ≤ n) (hst : t0 < tm (n-M)) :
      energy (Ps n (tm n)) (e n (tm n)) ≤ (1-frac) * energy (Ps (n-M) (tm (n-M))) (e (n-M) (tm (n-M))) := by
    let D := Ps n (tm n)
    let P := Ps (n-M) (tm (n-M))
    let F := path n n
    have bd := sample_upper n hn hst
    unfold LoewnerLE at bd
    have hh := bd.smul hf.le
    rw [smul_sub,smul_smul] at hh
    have hc : frac * infoFloor⁻¹ ≤ weight M * α₁ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hFloor]; exact min_le_right ..
    have hs := (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul (sub_nonneg.mpr hc)
    rw [sub_smul] at hs
    have hsl := flow_slack n hn hst.le
    unfold LoewnerLE at hsl
    have hfD : LoewnerLE (F * P * Fᵀ) ((1-frac) • D) := by
      unfold LoewnerLE
      rw [sub_smul,one_smul]
      convert (hh.add hs).add hsl using 1 <;> abel
    have pos (j : ℕ) (hj : t0 ≤ tm j) : (Ps j (tm j)).PosDef := by
      have h : tm j < ((j:ℝ)+1)*dt := by dsimp [tm]; linarith only [hdt]
      exact segment_pos j (hj.trans_lt h) _ ⟨max_le hj le_rfl,h.le⟩
    rw [error_path n hn hst.le]
    exact energy_map P D F (pos _ hst.le) (pos _ (hst.le.trans (monoTm (Nat.sub_le ..)))) _ hq hfD _
  let start (j : ℕ) := max t0 (tm j)
  let K := ⌊t0/dt⌋₊ + 1 + M
  have late (j : ℕ) (hj : K ≤ j) : M+1 ≤ j ∧ t0 < tm (j-M) := by
    have hi : t0 < tm (⌊t0/dt⌋₊+1) := by
      rw [sucTm]; exact (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one _)
    dsimp only [K] at hj
    exact ⟨by omega,hi.trans_le (monoTm (by omega))⟩
  let rate := -Real.log (1-frac) / ((M:ℝ)*dt)
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have ratePos : 0 < rate := div_pos (neg_pos.mpr (Real.log_neg hq (by linarith only [hf]))) (mul_pos hm hdt)
  let E (j : ℕ) := energy (Ps j (start j)) (e j (start j))
  let B := 1 + ∑ j ∈ Finset.range K, |Real.exp (rate * start j) * E j|
  have BP : 0 < B := by dsimp only [B]; positivity
  have sampled (n : ℕ) : Real.exp (rate * start n) * E n ≤ B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < K
      · have hs := Finset.single_le_sum (f := fun j => |Real.exp (rate * start j) * E j|)
          (fun j _ => abs_nonneg _) (Finset.mem_range.mpr hn)
        dsimp only [B]; linarith only [hs,le_abs_self (Real.exp (rate * start n) * E n)]
      · obtain ⟨hMn,hst⟩ := late n (by omega)
        have hs : t0 ≤ tm n := hst.le.trans (monoTm (Nat.sub_le ..))
        have hE : E n ≤ (1-frac)*E (n-M) := by
          simpa only [E,start,max_eq_right hs,max_eq_right hst.le] using window_decay n hMn hst
        have hex : Real.exp (rate * start n) * (1-frac) = Real.exp (rate * start (n-M)) := by
          rw [← Real.exp_log hq,← Real.exp_add]
          congr 1
          simp only [start,max_eq_right hs,max_eq_right hst.le,rate,tm,Nat.cast_sub (show M ≤ n by omega)]
          field_simp; ring
        calc Real.exp (rate * start n) * E n ≤ Real.exp (rate * start n) * ((1-frac)*E (n-M)) :=
                mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
             _ = Real.exp (rate * start (n-M)) * E (n-M) := by rw [← mul_assoc,hex]
             _ ≤ B := ih _ (by omega)
  have within_energy (j : ℕ) (hj : t0 < ((j:ℝ)+1)*dt) (t : ℝ) (ht : t ∈ segIcc t0 dt j) :
      energy (Ps j t) (e j t) ≤ E j := by
    have ha : start j ∈ segIcc t0 dt j := ⟨le_rfl,ht.1.trans ht.2⟩
    have hp := segment_pos j hj _ ha
    have hD := segment_pos j hj _ ht
    have hs : LoewnerLE (Phi (start j) t * Ps j (start j) * (Phi (start j) t)ᵀ) ((1:ℝ) • Ps j t) := by
      rw [one_smul,predict j hj (start j) t ht.1 ha ht]; unfold LoewnerLE
      simpa using process_pos j (start j) t ht.1 ha ht
    have heq := const_error j hj t _ _ ht.1 ha ht
    rw [(hPhi t).1,Matrix.one_mulVec] at heq
    rw [heq]
    simpa [E] using energy_map _ _ _ hp hD 1 zero_lt_one hs (e j (start j))
  have locate (t : ℝ) (ht : t0 ≤ t) :
      let j := ⌊t/dt⌋₊
      t0 < ((j:ℝ)+1)*dt ∧ t ∈ segIcc t0 dt j := by
    have hl := (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg (ht0.trans ht) hdt.le))
    have hu := (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t/dt))
    exact ⟨ht.trans_lt hu,max_le ht hl,hu.le⟩
  let C := B * Real.exp (rate*dt)
  have CP : 0 < C := mul_pos BP (Real.exp_pos _)
  have decay (t : ℝ) (ht : t0 ≤ t) :
      energy (piecewiseRun Ps dt t) (piecewiseRun xs dt t - x t) ≤ C * Real.exp (-rate*(t-t0)) := by
    let j := ⌊t/dt⌋₊
    obtain ⟨hj,hmem⟩ := locate t ht
    have hts : t-start j ≤ dt := by
      have h1 : tm j ≤ start j := le_max_right ..
      have h2 := hmem.2; change t ≤ ((j:ℝ)+1)*dt at h2
      dsimp only [tm] at h1; linarith only [h1,h2]
    have hE : E j ≤ B / Real.exp (rate*start j) := (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm (E j)] using sampled j)
    change energy (Ps j t) (e j t) ≤ _
    apply (within_energy j hj t hmem).trans (hE.trans _)
    dsimp only [C]
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ BP.le
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hts ratePos.le,mul_nonneg ratePos.le ht0]
  let cg (F P : Matrix (Fin d) (Fin d) ℝ) := F * P * Fᵀ
  have transL {X Y Z : Matrix (Fin d) (Fin d) ℝ} (h : LoewnerLE X Y) (k : LoewnerLE Y Z) : LoewnerLE X Z :=
    Matrix.instPreOrder.le_trans X Y Z h k
  have scalarL {a b : ℝ} (h : a ≤ b) : LoewnerLE (a • (1 : Matrix (Fin d) (Fin d) ℝ)) (b • 1) := by
    unfold LoewnerLE; rw [← sub_smul]; exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr h)
  have cgL (F : Matrix (Fin d) (Fin d) ℝ) {X Y} (h : LoewnerLE X Y) : LoewnerLE (cg F X) (cg F Y) := by
    unfold LoewnerLE at h ⊢; simpa [cg,Matrix.mul_sub, Matrix.sub_mul] using h.mul_mul_conjTranspose_same F
  have smulL {X Y : Matrix (Fin d) (Fin d) ℝ} (h : LoewnerLE X Y) {a : ℝ} (ha : 0 ≤ a) : LoewnerLE (a • X) (a • Y) := by
    unfold LoewnerLE at h ⊢; simpa only [smul_sub] using h.smul ha
  let cap := max c 1
  have capPos : 0 < cap := zero_lt_one.trans_le (le_max_right ..)
  have phiCap (n : ℕ) (s t : ℝ) (hs : s ∈ Set.Icc (tm n) (((n:ℝ)+1)*dt))
      (ht : t ∈ Set.Icc (tm n) (((n:ℝ)+1)*dt)) : LoewnerLE (cg (Phi s t) 1) (cap • 1) := by
    let F := Phi s t
    have h := transL (hbdd n s hs t ht) (scalarL (le_max_left c 1))
    change LoewnerLE (Fᵀ * F) (cap • 1) at h
    letI : Invertible cap := invertibleOfNonzero capPos.ne'
    have hd : (cap • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul capPos
    letI := hd.isUnit.invertible
    letI : Invertible (1 : Matrix (Fin d) (Fin d) ℝ) := invertibleOne
    have hh := smulL h (inv_pos.mpr capPos).le
    have hi := (Matrix.PosDef.fromBlocks₂₂ (cap • 1) F (Matrix.PosDef.one (n := Fin d) (R := ℝ))).mp
      ((Matrix.PosDef.fromBlocks₁₁ F 1 hd).mpr (by
        simpa [LoewnerLE,Matrix.inv_smul,invOf_eq_inv,Matrix.mul_smul,Matrix.smul_mul,inv_smul_smul₀ capPos.ne'] using hh))
    simpa [LoewnerLE,cg,F] using hi
  have cap_map (n : ℕ) (s t : ℝ) (hs : s ∈ Set.Icc (tm n) (((n:ℝ)+1)*dt))
      (ht : t ∈ Set.Icc (tm n) (((n:ℝ)+1)*dt)) (b : ℝ) (hb : 0 ≤ b) :
      LoewnerLE (cg (Phi s t) (b • 1)) ((b*cap) • 1) := by
    simpa [cg,Matrix.mul_smul,Matrix.smul_mul,mul_smul] using smulL (phiCap n s t hs ht) hb
  have cg_back (a b : ℝ) (X : Matrix (Fin d) (Fin d) ℝ) : cg (Phi b a) (cg (Phi a b) X) = X := by
    have heq := (cocycle a b a).trans (hPhi a).1
    have htr := congrArg Matrix.transpose heq
    dsimp only [cg]
    simpa only [← Matrix.mul_assoc (Phi b a), heq, one_mul,Matrix.mul_assoc,← Matrix.transpose_mul,
      heq,Matrix.transpose_one,mul_one]
  have field_bound (P : Matrix (Fin d) (Fin d) ℝ) (hp : P.PosDef) : ∃ b : ℝ, 0 < b ∧ LoewnerLE P (b • 1) := by
    obtain ⟨b,hb⟩ := (Set.finite_range hp.isHermitian.eigenvalues).bddAbove
    refine ⟨max 1 b,zero_lt_one.trans_le (le_max_left ..),?_⟩
    let U := hp.isHermitian.eigenvectorUnitary
    let D := diagonal (RCLike.ofReal ∘ hp.isHermitian.eigenvalues : Fin d → ℝ)
    let r := max 1 b
    have he : P = Unitary.conjStarAlgAut ℝ _ U D := hp.isHermitian.spectral_theorem
    have hd : (r • (1 : Matrix (Fin d) (Fin d) ℝ) - D).PosSemidef := by
      have heq : r • (1 : Matrix (Fin d) (Fin d) ℝ) - D = diagonal (fun i => r - hp.isHermitian.eigenvalues i) := by
        ext i j; by_cases hij : i=j <;> simp [D,diagonal_apply,one_apply,hij]
      rw [heq,posSemidef_diagonal_iff]
      intro i; exact sub_nonneg.mpr ((hb (Set.mem_range_self i)).trans (le_max_right ..))
    have h := hd.mul_mul_conjTranspose_same (↑U : Matrix (Fin d) (Fin d) ℝ)
    change (Unitary.conjStarAlgAut ℝ _ U (r • 1 - D)).PosSemidef at h
    rwa [map_sub,map_smul,map_one,← he] at h
  have field_lower (P : Matrix (Fin d) (Fin d) ℝ) (hp : P.PosDef) : ∃ b : ℝ, 0 < b ∧ LoewnerLE (b • 1) P := by
    obtain ⟨b,hb,hu⟩ := field_bound _ hp.inv
    letI := hp.isUnit.invertible
    letI : Invertible b := invertibleOfNonzero hb.ne'
    refine ⟨b⁻¹,inv_pos.mpr hb,?_⟩
    simpa [Matrix.inv_inv_of_invertible, Matrix.inv_smul, invOf_eq_inv] using inv_order _ _ hp.inv (Matrix.PosDef.one.smul hb) hu
  have wEnd (n : ℕ) (hn : M ≤ n+1) : LoewnerLE (W (tm n) (tm (n+1))) (α₂ • 1) := by
    let i := n+1-M
    let z := tm (n+1)
    have hl : tm i ≤ tm n := monoTm (by dsimp only [i]; omega)
    have hu : tm n ≤ z := monoTm (Nat.le_succ _)
    have hint := (hDP.2.2.2.1 (n+1) hn).1
    have hi (a b : ℝ) (ha : tm i ≤ a) (hab : a ≤ b) (hb : b ≤ z) (u v : Fin d) :
        IntervalIntegrable (fun t => (Phi t z * Q t * (Phi t z)ᵀ) u v) volume a b := by
      apply (hint u v).mono_set
      rw [Set.uIcc_of_le hab,Set.uIcc_of_le (hl.trans hu)]
      exact Set.Icc_subset_Icc ha hb
    have hsum : Inc z (tm i) (tm n) + W (tm n) z = reachPrefix (n+1) (n+1) := by
      ext u v; exact intervalIntegral.integral_add_adjacent_intervals (hi _ _ le_rfl hl hu u v) (hi _ _ hl hu le_rfl u v)
    have hp := inc_pos z (tm i) (tm n) hl (mul_nonneg (Nat.cast_nonneg _) hdt.le) (hi _ _ le_rfl hl hu)
    have hh : (α₂ • 1 - reachPrefix (n+1) (n+1)).PosSemidef := (hDP.2.2.2.1 (n+1) hn).2.2
    rw [← hsum] at hh
    unfold LoewnerLE; convert hh.add hp using 1 <;> abel
  let br (l u : ℝ) (n : ℕ) := ∀ hn : t0 < ((n:ℝ)+1)*dt,
    LoewnerLE (l • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ps n (start n)) ∧ LoewnerLE (Ps n (tm (n+1))) (u • 1)
  have geom (n : ℕ) (hn : t0 < ((n:ℝ)+1)*dt) : start n ∈ segIcc t0 dt n ∧ tm (n+1) ∈ segIcc t0 dt n := by
    have hs : start n ≤ ((n:ℝ)+1)*dt := max_le hn.le (by dsimp [tm]; linarith only [hdt])
    exact ⟨⟨le_rfl,hs⟩,⟨hs.trans_eq (sucTm n).symm,(sucTm n).le⟩⟩
  have br_late (n : ℕ) (hn : K ≤ n) : br (weight M * α₁) (infoFloor⁻¹ * cap + α₂) n := by
    intro hact
    obtain ⟨hM',hstart⟩ := late n hn
    have ha : t0 ≤ tm n := hstart.le.trans (monoTm (Nat.sub_le ..))
    have hst : start n = tm n := max_eq_right ha
    have ⟨hs,he'⟩ := geom n hact
    rw [hst] at hs ⊢
    refine ⟨sample_lower n hM' hstart.le,?_⟩
    rw [predict n hact _ _ (monoTm (Nat.le_succ _)) hs he',add_smul]
    have hpred := transL (cgL (Phi (tm n) (tm (n+1))) (sample_upper n hM' hstart))
      (cap_map n _ _ ⟨le_rfl,hs.2⟩ ⟨monoTm (Nat.le_succ _),he'.2⟩ _ (inv_pos.mpr hFloor).le)
    have hw := wEnd n (by omega)
    unfold LoewnerLE at hw hpred ⊢; dsimp only [cg] at hpred
    convert hpred.add hw using 1 <;> abel
  have br_weaken {l u l' u' : ℝ} {n : ℕ} (h : br l u n) (hl : l' ≤ l) (hu : u ≤ u') : br l' u' n :=
    fun hn => ⟨transL (scalarL hl) (h hn).1,transL (h hn).2 (scalarL hu)⟩
  have br_fin (k : ℕ) : ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ n < k, br l u n := by
    induction k with
    | zero => exact ⟨1,1,zero_lt_one,zero_lt_one,fun n h => (Nat.not_lt_zero n h).elim⟩
    | succ k ih =>
      obtain ⟨l,u,hl,hu,hbr⟩ := ih
      by_cases hk : t0 < ((k:ℝ)+1)*dt
      · have ⟨hs,he'⟩ := geom k hk
        obtain ⟨l',hl',hb⟩ := field_lower _ (segment_pos k hk _ hs)
        obtain ⟨u',hu',hc⟩ := field_bound _ (segment_pos k hk _ he')
        refine ⟨min l l',max u u',lt_min hl hl',hu.trans_le (le_max_left ..),fun n hn => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hn|rfl
        · exact br_weaken (hbr n hn) (min_le_left ..) (le_max_left ..)
        · exact br_weaken (show br l' u' n from fun _ => ⟨hb,hc⟩) (min_le_right ..) (le_max_right ..)
      · refine ⟨l,u,hl,hu,fun n hn => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hn|rfl
        · exact hbr n hn
        · exact fun ha => (hk ha).elim
  obtain ⟨learly,uearly,hlo,huo,hbr⟩ := br_fin K
  let lower := min learly (weight M * α₁)
  let upper := max uearly (infoFloor⁻¹ * cap + α₂)
  have lp : 0 < lower := lt_min hlo (mul_pos (wpos M) hα₁)
  have up : 0 < upper := huo.trans_le (le_max_left ..)
  have allbr (n : ℕ) : br lower upper n := by
    by_cases hn : n < K
    · exact br_weaken (hbr n hn) (min_le_left ..) (le_max_left ..)
    · exact br_weaken (br_late n (Nat.le_of_not_gt hn)) (min_le_right ..) (le_max_right ..)
  let gl := lower / cap
  let gu := upper * cap
  have glp : 0 < gl := div_pos lp capPos
  have gup : 0 < gu := mul_pos up capPos
  have bounds (t : ℝ) (ht : t0 ≤ t) : LoewnerLE (gl • 1) (piecewiseRun Ps dt t) ∧ LoewnerLE (piecewiseRun Ps dt t) (gu • 1) := by
    let j := ⌊t/dt⌋₊
    obtain ⟨hj,hmem⟩ := locate t ht
    obtain ⟨hs,hr⟩ := geom j hj
    obtain ⟨hleft,hright⟩ := allbr j hj
    have sub : segIcc t0 dt j ⊆ Set.Icc (tm j) (((j:ℝ)+1)*dt) := fun _ h => ⟨(le_max_right ..).trans h.1,h.2⟩
    have forward (a b : ℝ) (hab : a ≤ b) (ha : a ∈ segIcc t0 dt j) (hb : b ∈ segIcc t0 dt j) :
        LoewnerLE (cg (Phi a b) (Ps j a)) (Ps j b) := by
      have h := predict j hj _ _ hab ha hb
      unfold LoewnerLE; rw [h]; simpa [cg] using process_pos j a b hab ha hb
    have hl := cap_map j t (start j) (sub hmem) (sub hs) gl glp.le
    have hl' : gl*cap = lower := div_mul_cancel₀ _ capPos.ne'
    rw [hl'] at hl
    have ha := cgL (Phi (start j) t) (transL hl hleft)
    rw [cg_back] at ha
    have hb := cgL (Phi (tm (j+1)) t) (transL (forward t _ (hmem.2.trans_eq (sucTm j).symm) hmem hr) hright)
    rw [cg_back] at hb
    exact ⟨transL ha (forward _ t hmem.1 hs hmem), transL hb (cap_map j _ _ (sub hr) (sub hmem) _ up.le)⟩
  refine ⟨gl,gu,glp,gup,bounds,⟨C,rate,ratePos,decay⟩,?_⟩
  let v := fun t => piecewiseRun xs dt t - x t
  have cb (t : ℝ) (ht : t0 ≤ t) : ‖v t‖ ≤ Real.sqrt ((gu*C)*Real.exp (-rate*(t-t0))) := by
    obtain ⟨hj,hmem⟩ := locate t ht
    have hp := segment_pos _ hj _ hmem
    have hi := inv_order _ _ hp (Matrix.PosDef.one.smul gup) (bounds t ht).2
    letI : Invertible gu := invertibleOfNonzero gup.ne'
    unfold LoewnerLE at hi
    have hv := hi.dotProduct_mulVec_nonneg (v t)
    simp only [Matrix.inv_smul, Matrix.det_one,isUnit_one, invOf_eq_inv,inv_one,Matrix.sub_mulVec,
      dotProduct_sub,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul,star_trivial] at hv
    have he := decay t ht
    change energy _ (v t) ≤ _ at he
    have hnorm : (v t ⬝ᵥ v t) ≤ gu * (C*Real.exp (-rate*(t-t0))) := by
      rw [← div_le_iff₀' gup]
      rw [div_eq_inv_mul]
      exact (sub_nonneg.mp hv).trans he
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]; apply Real.abs_le_sqrt
    have h := Finset.single_le_sum (f := fun j => v t j * v t j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    simpa only [pow_two,mul_assoc] using h.trans hnorm
  have htend : Tendsto (fun t : ℝ => t-t0) atTop atTop := by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t0) tendsto_id
  have hex := Real.tendsto_exp_neg_atTop_nhds_zero.comp (htend.const_mul_atTop ratePos)
  have hlim : Tendsto (fun t : ℝ => Real.sqrt ((gu*C)*Real.exp (-rate*(t-t0)))) atTop (𝓝 0) := by
    simpa [Function.comp_def,neg_mul] using (Real.continuous_sqrt.tendsto _).comp (hex.const_mul (gu*C))
  exact squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg (v t))) ((eventually_ge_atTop t0).mono cb) hlim

end InvariantEKF
