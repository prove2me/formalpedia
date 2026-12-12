-- Prove2me | solution 1 for LindbladQueryOptimal.Simulation.corollary_4
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:10:24.428141+00:00
-- url     : https://prove2.me/submissions/aa7b9239-654e-42a1-8293-c9bcd7116ced

import Definitions.hex_2c.hex_0c.Def_LindbladQueryOptimal_Simulation_Local
import Theorems.hex_82.hex_89.Thm_HKOT23_LocalTraceNorm_trace_pairing_contraction
import Theorems.hex_f3.hex_ef.Thm_WildeQIT_DiamondDist_property_9_1_6

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open LindbladQueryOptimal.Simulation
open QAlgorithms (traceNorm)

namespace LindbladQueryOptimal.Simulation

variable {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b] [Nonempty b]

private theorem traceNorm_eq_wilde (X : Op a) : traceNorm X = WildeQIT.traceNorm X := by
  unfold traceNorm WildeQIT.traceNorm
  rw [CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self X).nonneg, cfcₙ_eq_cfc]

private theorem unitary_norm_le (U : Op a) (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  nlinarith only [h, (le_of_eq (CStarRing.norm_one (E := Op a))), norm_nonneg U]

private theorem trace_pair_bound (X B : Op a) (hB : ‖B‖ ≤ 1) :
    ‖(X * B).trace‖ ≤ traceNorm X := by
  rw [traceNorm_eq_wilde]
  exact HKOT23.LocalTraceNorm.trace_pairing_contraction X B hB

private theorem trace_norm_le_of_pairing {X : Op a} {c : ℝ}
    (h : ∀ B : Op a, ‖B‖ ≤ 1 → ‖(X * B).trace‖ ≤ c) : traceNorm X ≤ c := by
  rw [traceNorm_eq_wilde]
  obtain ⟨U, hu, htrace⟩ := (WildeQIT.DiamondDist.property_9_1_6 X).1
  rw [htrace]
  exact h U (unitary_norm_le U (Unitary.star_mul_self_of_mem hu))

private theorem trace_norm_nonneg (X : Op a) : 0 ≤ traceNorm X := by
  simpa using trace_pair_bound X 0 (by simp)

private theorem trace_norm_add_le (X Y : Op a) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  apply trace_norm_le_of_pairing
  intro B hB
  rw [add_mul, trace_add]
  exact (norm_add_le _ _).trans (add_le_add (trace_pair_bound X B hB) (trace_pair_bound Y B hB))

private theorem trace_norm_smul_le (c : ℂ) (X : Op a) :
    traceNorm (c • X) ≤ ‖c‖ * traceNorm X := by
  apply trace_norm_le_of_pairing
  intro B hB
  rw [smul_mul_assoc, trace_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (trace_pair_bound X B hB) (norm_nonneg _)

private theorem trace_pair_scaled (X B : Op a) : ‖(X * B).trace‖ ≤ traceNorm X * ‖B‖ := by
  by_cases h : B = 0
  · simp [h]
  have hb : 0 < ‖B‖ := norm_pos_iff.mpr h
  have heq : ‖((‖B‖⁻¹ : ℝ) : ℂ)‖ = ‖B‖⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn : ‖(((‖B‖⁻¹ : ℝ) : ℂ) • B)‖ ≤ 1 := by
    rw [norm_smul, heq, inv_mul_cancel₀ hb.ne']
  have hp := trace_pair_bound X _ hn
  rw [mul_smul_comm, trace_smul, norm_smul, heq, ← div_eq_inv_mul, div_le_iff₀ hb] at hp
  exact hp

private theorem trace_norm_sandwich (A X B : Op a) :
    traceNorm (A * X * B) ≤ ‖A‖ * ‖B‖ * traceNorm X := by
  apply trace_norm_le_of_pairing
  intro T hT
  rw [mul_assoc (A * X), trace_mul_cycle, trace_mul_comm (B * T * A) X]
  calc
    _ ≤ traceNorm X * ‖B * T * A‖ := trace_pair_scaled _ _
    _ ≤ traceNorm X * (‖B‖ * ‖T‖ * ‖A‖) := by
      exact mul_le_mul_of_nonneg_left
        ((norm_mul_le (B * T) A).trans (mul_le_mul_of_nonneg_right (norm_mul_le B T) (norm_nonneg A)))
        (trace_norm_nonneg X)
    _ ≤ traceNorm X * (‖B‖ * 1 * ‖A‖) := by gcongr; exact trace_norm_nonneg X
    _ = _ := by ring

private def amplify {r : Type} [Fintype r] [DecidableEq r] : Op a →⋆ₐ[ℂ] Op (r × a) where
  toFun A := (1 : Op r) ⊗ₖ A
  map_one' := one_kronecker_one
  map_mul' A B := by rw [← mul_kronecker_mul, mul_one]
  map_zero' := kronecker_zero _
  map_add' A B := kronecker_add _ _ _
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one,
    Algebra.algebraMap_eq_smul_one]
  map_star' A := by simp [conjTranspose_kronecker, star_eq_conjTranspose]

private theorem amplify_norm {r : Type} [Fintype r] [DecidableEq r] [Nonempty r] (A : Op a) :
    ‖amplify (r := r) A‖ = ‖A‖ := by
  apply NonUnitalStarAlgHom.norm_map
  intro B C h
  let i : r := Classical.choice inferInstance
  ext j k
  simpa [amplify, Matrix.one_apply] using congrFun (congrFun h (i,j)) (i,k)

private def pairColumn (A B : Op a) : Matrix (Fin 2 × a) a ℂ :=
  fun i j => (if i.1 = 0 then A else B) i.2 j

private theorem pairColumn_gram (A B : Op a) :
    (pairColumn A B)ᴴ * pairColumn A B = Aᴴ * A + Bᴴ * B := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    pairColumn]

private theorem pairColumn_compress (A B T : Op a) :
    (pairColumn A B)ᴴ * amplify (r := Fin 2) T * pairColumn A B = Aᴴ * T * A + Bᴴ * T * B := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    pairColumn, amplify, Matrix.one_apply]

private theorem kraus_contraction (A B : Op a) (hK : Aᴴ * A + Bᴴ * B = 1) (X : Op a) :
    traceNorm (A * X * Aᴴ + B * X * Bᴴ) ≤ traceNorm X := by
  apply trace_norm_le_of_pairing
  intro T hT
  let K := pairColumn A B
  have hKn : ‖K‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self K
    rw [show Kᴴ * K = 1 from (pairColumn_gram A B).trans hK] at h
    nlinarith only [h, (le_of_eq (CStarRing.norm_one (E := Op a))), norm_nonneg K]
  have hC : ‖Kᴴ * amplify (r := Fin 2) T * K‖ ≤ 1 := calc
    _ ≤ ‖Kᴴ‖ * ‖amplify (r := Fin 2) T‖ * ‖K‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose, amplify_norm]; simpa using
        (show ‖K‖ * ‖T‖ * ‖K‖ ≤ 1 * 1 * 1 by gcongr)
  have hcycle (M : Op a) : ((M * X * Mᴴ) * T).trace = (X * (Mᴴ * T * M)).trace := by
    rw [mul_assoc (M * X), Matrix.trace_mul_cycle]
    simp [mul_assoc, Matrix.trace_mul_comm X]
  rw [add_mul, trace_add, hcycle, hcycle, ← trace_add, ← mul_add, ← pairColumn_compress]
  exact trace_pair_bound X _ hC

private abbrev Super (a : Type) := Op (a × a)

private def act (S : Super a) : Op a →ₗ[ℂ] Op a where
  toFun X i j := (S *ᵥ fun k => X k.1 k.2) (i,j)
  map_add' X Y := by
    ext i j
    exact congrFun (Matrix.mulVec_add S (fun k => X k.1 k.2) (fun k => Y k.1 k.2)) (i,j)
  map_smul' c X := by
    ext i j
    exact congrFun (Matrix.mulVec_smul S c (fun k => X k.1 k.2)) (i,j)

@[local simp] private theorem act_one (X : Op a) : act 1 X = X := by
  ext i j
  exact congrFun (Matrix.one_mulVec (fun k : a × a => X k.1 k.2)) (i,j)

private theorem act_mul (S T : Super a) (X : Op a) : act (S * T) X = act S (act T X) := by
  ext i j
  exact (congrFun (Matrix.mulVec_mulVec (fun k : a × a => X k.1 k.2) S T) (i,j)).symm

private def actOn (X : Op a) : Super a →ₗ[ℂ] Op a where
  toFun S := act S X
  map_add' S T := by
    ext i j
    exact congrFun (Matrix.add_mulVec S T (fun k : a × a => X k.1 k.2)) (i,j)
  map_smul' c S := by
    ext i j
    exact congrFun (Matrix.smul_mulVec c S (fun k : a × a => X k.1 k.2)) (i,j)

private def sandwich (A B : Op a) : Super a := A ⊗ₖ Bᵀ

private theorem act_sandwich (A B X : Op a) : act (sandwich A B) X = A * X * B := by
  ext i j
  have h := congrFun (Matrix.kronecker_mulVec_vec Bᵀ Xᵀ A) (i,j)
  rw [show Bᵀ * Xᵀ * Aᵀ = (A * X * B)ᵀ by simp only [transpose_mul, mul_assoc]] at h
  exact h

private def dissipator (J : Op a) : Super a :=
  sandwich J Jᴴ - (1/2 : ℂ) • (sandwich (Jᴴ * J) 1 + sandwich 1 (Jᴴ * J))

private theorem act_dissipator (J X : Op a) :
    act (dissipator J) X = J * X * Jᴴ - (1/2 : ℂ) • ((Jᴴ * J) * X + X * (Jᴴ * J)) := by
  change actOn X (_ - _ • (_ + _)) = _
  rw [map_sub, map_smul, map_add]
  change act (sandwich J Jᴴ) X - (1/2 : ℂ) •
    (act (sandwich (Jᴴ * J) 1) X + act (sandwich 1 (Jᴴ * J)) X) = _
  simp only [act_sandwich, mul_one, one_mul]

private theorem generator_eq_dissipator (J : Op a) :
    generator 0 (fun _ : Fin 1 => J) = dissipator J := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [generator, dissipator, sandwich, Matrix.one_apply, Matrix.conjTranspose_apply,
    -Matrix.transpose_mul]
  split_ifs <;> ring

private theorem act_norm_dissipator (J X : Op a) (hJ : ‖J‖ ≤ 1) :
    traceNorm (act (dissipator J) X) ≤ 2 * traceNorm X := by
  have hG : ‖Jᴴ * J‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose_mul_self]
    simpa using mul_le_mul hJ hJ (norm_nonneg _) zero_le_one
  have h1 : ‖(1 : Op a)‖ = 1 := CStarRing.norm_one
  have hL := trace_norm_sandwich (Jᴴ * J) X 1
  have hR := trace_norm_sandwich 1 X (Jᴴ * J)
  rw [mul_one, h1, mul_one] at hL
  rw [one_mul, h1, one_mul] at hR
  have hmain := trace_norm_sandwich J X Jᴴ
  rw [l2_opNorm_conjTranspose] at hmain
  rw [act_dissipator, sub_eq_add_neg, ← neg_smul]
  refine (trace_norm_add_le _ _).trans ((add_le_add hmain (trace_norm_smul_le _ _)).trans ?_)
  rw [norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  have hX := trace_norm_nonneg X
  calc
    _ ≤ 1 * 1 * traceNorm X + (1 / 2) * (traceNorm ((Jᴴ * J) * X) + traceNorm (X * (Jᴴ * J))) := by
      gcongr
      exact trace_norm_add_le _ _
    _ ≤ 1 * 1 * traceNorm X + (1 / 2) * (1 * traceNorm X + 1 * traceNorm X) := by
      gcongr
      · exact hL.trans (mul_le_mul_of_nonneg_right hG hX)
      · exact hR.trans (mul_le_mul_of_nonneg_right hG hX)
    _ = _ := by ring

private theorem gram_normalized (L : Op a) (α : ℝ) :
    gram L α = (((α : ℂ)⁻¹) • L)ᴴ * (((α : ℂ)⁻¹) • L) := by
  unfold gram
  rw [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  simp [pow_two, _root_.mul_inv_rev, ← Complex.ofReal_inv]

private theorem local_normalized (L : Op a) (α δ : ℝ) :
    localChannel L α δ = localChannel ((α : ℂ)⁻¹ • L) 1 δ := by
  have hG : gram (((α : ℂ)⁻¹) • L) 1 = gram L α := by
    rw [gram_normalized L α]
    simp [gram]
  have h0 : K0 L α δ = K0 (((α : ℂ)⁻¹) • L) 1 δ := by simp only [K0, hG]
  have h1 : K1 L α δ = K1 (((α : ℂ)⁻¹) • L) 1 δ := by
    simp only [K1, hG, Complex.ofReal_one, inv_one, smul_mul_assoc, smul_smul, div_eq_mul_inv, mul_one]
  funext X
  rw [localChannel, localChannel, h0, h1]

private theorem block_norm {e : Type} [Fintype e] [DecidableEq e] [Nonempty e]
    (L : Op a) (α : ℝ) (O : Op e) (P : Matrix e a ℂ) (hA : exactAccess L α O P P) :
    ‖(((α : ℂ)⁻¹) • L)‖ ≤ 1 := by
  have hP : ‖P‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self P
    rw [hA.2.2.1, CStarRing.norm_one] at h
    nlinarith only [h, norm_nonneg P]
  rw [← hA.2.2.2.2]
  calc
    _ ≤ ‖Pᴴ‖ * ‖O‖ * ‖P‖ :=
      (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 := by
      rw [l2_opNorm_conjTranspose]
      have ho := unitary_norm_le O hA.2.1.1
      simpa using (show ‖P‖ * ‖O‖ * ‖P‖ ≤ 1 * 1 * 1 by gcongr)

private theorem nu_bounds {δ : ℝ} (hδ : 0 ≤ δ) (hhalf : δ ≤ 1/2) :
    0 ≤ nu δ ∧ nu δ ≤ δ ∧ 0 ≤ 4 * nu δ - δ ∧ 4 * nu δ - δ ≤ 4 * δ^2 := by
  let s := Real.sqrt (1 - δ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s^2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hs1 : s ≤ 1 := by nlinarith only [hs_sq,hδ, sq_nonneg (s - 1)]
  have hsδ : 1 - s ≤ δ := by nlinarith only [hs_sq, mul_nonneg hs0 (show 0 ≤ 1 - s by linarith)]
  have hsp : 0 < 1 + s := by positivity
  have hq : 0 ≤ nu δ := div_nonneg (sub_nonneg.mpr hs1) hsp.le
  have hqδ : nu δ ≤ δ := by
    apply (div_le_iff₀ hsp).mpr
    linarith only [hsδ, mul_nonneg hδ hs0]
  have hqs : nu δ * (1 + s) = 1 - s := div_mul_cancel₀ _ hsp.ne'
  have hδq : δ = nu δ * (1+s)^2 := by
    rw [pow_two, ← mul_assoc, hqs]
    nlinarith only [hs_sq]
  have hdiff : 4 * nu δ - δ = nu δ * (1-s) * (3+s) := by nth_rw 2 [hδq]; ring
  rw [hdiff]
  exact ⟨hq,hqδ,by positivity,by
    calc
      _ ≤ δ * δ * 4 := by gcongr; linarith
      _ = _ := by ring⟩

private def cayleyArgument (J : Op a) (δ : ℝ) : Op a := (nu δ : ℂ) • (Jᴴ * J)

private def resolvent (J : Op a) (δ : ℝ) : Op a := (1 + cayleyArgument J δ)⁻¹

private theorem cayleyArgument_norm (J : Op a) {δ : ℝ} (hδ : 0 ≤ δ) (hh : δ ≤ 1/2)
    (hJ : ‖J‖ ≤ 1) : ‖cayleyArgument J δ‖ ≤ δ := by
  obtain ⟨hq,hqδ,-⟩ := nu_bounds hδ hh
  unfold cayleyArgument
  rw [norm_smul, l2_opNorm_conjTranspose_mul_self, Complex.norm_real, Real.norm_of_nonneg hq]
  calc
    _ ≤ δ * (1 * 1) := by gcongr
    _ = _ := by ring

private theorem resolvent_identities (J : Op a) {δ : ℝ} (hδ : 0 ≤ δ) (hh : δ ≤ 1/2)
    (hJ : ‖J‖ ≤ 1) :
    let Q := cayleyArgument J δ
    let R := resolvent J δ
    (1 + Q) * R = 1 ∧ R * (1 + Q) = 1 ∧ Rᴴ = R ∧ Qᴴ = Q := by
  dsimp only
  let Q := cayleyArgument J δ
  have h := cayleyArgument_norm J hδ hh hJ
  have hu : IsUnit (1 + Q) := by
    rw [← sub_neg_eq_add]
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_neg]
    linarith
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hQ : Qᴴ = Q := by
    simp [Q, cayleyArgument, Matrix.conjTranspose_smul]
  exact ⟨mul_nonsing_inv _ hd, nonsing_inv_mul _ hd,
    by change ((1 + Q)⁻¹)ᴴ = (1 + Q)⁻¹
       rw [conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_one, hQ], hQ⟩

private theorem resolvent_bounds (J : Op a) {δ : ℝ} (hδ : 0 ≤ δ) (hh : δ ≤ 1/2)
    (hJ : ‖J‖ ≤ 1) : ‖resolvent J δ‖ ≤ 2 ∧ ‖resolvent J δ - 1‖ ≤ 2 * δ := by
  obtain ⟨hR,-⟩ := resolvent_identities J hδ hh hJ
  let Q := cayleyArgument J δ
  let R := resolvent J δ
  have heq : R - 1 = -(Q * R) := by
    change (1 + Q) * R = 1 at hR
    rw [add_mul, one_mul] at hR
    rw [← hR]
    abel
  have hQR : ‖R - 1‖ ≤ δ * ‖R‖ := by
    rw [heq, norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (cayleyArgument_norm J hδ hh hJ) (norm_nonneg _))
  have hNR : ‖R‖ ≤ 2 := by
    have hadd := norm_add_le (R - 1) 1
    rw [sub_add_cancel, CStarRing.norm_one] at hadd
    nlinarith only [hadd, hQR, mul_nonneg (sub_nonneg.mpr hh) (norm_nonneg R)]
  exact ⟨hNR,hQR.trans ((mul_le_mul_of_nonneg_left hNR hδ).trans_eq (mul_comm _ _))⟩

private def jumpScalar (δ : ℝ) : ℂ := -2 * Complex.I * (Real.sqrt (nu δ) : ℂ)

private theorem jumpScalar_sq (δ : ℝ) (hq : 0 ≤ nu δ) :
    jumpScalar δ * star (jumpScalar δ) = (4 : ℂ) * (nu δ : ℂ) := by
  have hs := Real.sq_sqrt hq
  apply Complex.ext
  · simp [jumpScalar, Complex.mul_re, Complex.mul_im]
    nlinarith only [hs]
  · simp [jumpScalar, Complex.mul_re, Complex.mul_im]

private theorem normalized_kraus (J : Op a) (δ : ℝ) :
    K0 J 1 δ = (1 - cayleyArgument J δ) * resolvent J δ ∧
    K1 J 1 δ = jumpScalar δ • (J * resolvent J δ) := by
  simp [K0, K1, gram, cayleyArgument, resolvent, jumpScalar]

private theorem local_cayley (J X : Op a) {δ : ℝ} (hδ : 0 ≤ δ) (hh : δ ≤ 1/2)
    (hJ : ‖J‖ ≤ 1) :
    (K0 J 1 δ)ᴴ * K0 J 1 δ + (K1 J 1 δ)ᴴ * K1 J 1 δ = 1 ∧
    localChannel J 1 δ X = X + ((4 * nu δ : ℝ) : ℂ) •
      act (dissipator J) (resolvent J δ * X * resolvent J δ) := by
  obtain ⟨hq,-⟩ := nu_bounds hδ hh
  obtain ⟨hDR,hRD,hRt,hQt⟩ := resolvent_identities J hδ hh hJ
  obtain ⟨hK₀,hK₁⟩ := normalized_kraus J δ
  let Q := cayleyArgument J δ
  let R := resolvent J δ
  change (1 + Q) * R = 1 at hDR
  change R * (1 + Q) = 1 at hRD
  change Rᴴ = R at hRt
  change Qᴴ = Q at hQt
  have hS := jumpScalar_sq δ hq
  have h0 : K0 J 1 δ = (1-Q)*R := hK₀
  have h1 : K1 J 1 δ = jumpScalar δ • (J*R) := hK₁
  have h0t : (K0 J 1 δ)ᴴ = R * (1-Q) := by
    rw [h0, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hRt, hQt]
  have h1t : (K1 J 1 δ)ᴴ = star (jumpScalar δ) • (R*Jᴴ) := by
    rw [h1, conjTranspose_smul, conjTranspose_mul, hRt]
  constructor
  · rw [h0t, h0, h1t, h1, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm _ (jumpScalar δ), hS]
    have hscalar : ((4 : ℂ) * (nu δ : ℂ)) • ((R * Jᴴ) * (J * R)) = R * ((4 : ℂ) • Q) * R := by
      simp only [Q, cayleyArgument, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    rw [hscalar]
    have hsum : R * (1-Q) * ((1-Q)*R) + R * ((4 : ℂ) • Q) * R =
        R * (1+Q) * ((1+Q)*R) := by
      rw [show (4 : ℂ) • Q = Q+Q+Q+Q by module]
      noncomm_ring
    rw [hsum, hDR, hRD, mul_one]
  · have hS' : star (jumpScalar δ) * jumpScalar δ = (4 : ℂ) * (nu δ : ℂ) := by rw [mul_comm, hS]
    rw [localChannel, h0t, h0, h1t, h1, act_dissipator, Complex.ofReal_mul, Complex.ofReal_ofNat]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hS']
    let Y := R * X * R
    have hX : (1+Q) * Y * (1+Q) = X := by
      calc
        _ = ((1+Q)*R) * X * (R*(1+Q)) := by dsimp [Y]; noncomm_ring
        _ = X := by rw [hDR,hRD,one_mul,mul_one]
    have hY0 : (1-Q) * R * X * (R * (1-Q)) = (1-Q) * Y * (1-Q) := by
      dsimp [Y]; simp only [mul_assoc]
    have hY1 : J * R * X * (R * Jᴴ) = J * Y * Jᴴ := by
      dsimp [Y]; simp only [mul_assoc]
    rw [hY0, hY1]
    change (1-Q)*Y*(1-Q) + ((4 : ℂ) * (nu δ : ℂ)) • (J*Y*Jᴴ) =
      X + ((4 : ℂ) * (nu δ : ℂ)) •
        (J*Y*Jᴴ - (1/2 : ℂ) • ((Jᴴ*J)*Y + Y*(Jᴴ*J)))
    have hlin : ((4 : ℂ) * (nu δ : ℂ)) • ((1/2 : ℂ) • ((Jᴴ*J)*Y + Y*(Jᴴ*J))) =
        (2 : ℂ) • (Q * Y + Y * Q) := by
      simp only [Q, cayleyArgument, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 2 <;> ring
    rw [← hX, smul_sub, hlin, show (2 : ℂ) • (Q * Y + Y * Q) = (Q * Y + Y * Q) + (Q * Y + Y * Q) by module]
    noncomm_ring

private theorem trace_norm_neg_le (X : Op a) : traceNorm (-X) ≤ traceNorm X := by
  simpa using trace_norm_smul_le (-1 : ℂ) X

private theorem trace_norm_finset {ι : Type} (s : Finset ι) (f : ι → Op a) :
    traceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceNorm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (trace_norm_add_le _ _).trans (add_le_add_right ih _)

private theorem trace_norm_hasSum {f : ℕ → Op a} {X : Op a} (h : HasSum f X)
    {C : ℝ} (hC : ∀ n, (∑ i ∈ Finset.range n, traceNorm (f i)) ≤ C) : traceNorm X ≤ C := by
  apply trace_norm_le_of_pairing
  intro B hB
  let ftrace : Op a → ℂ := fun Z => (Z * B).trace
  have hcont : Continuous ftrace :=
    (Matrix.traceLinearMap (n := a) (R := ℂ) ℂ).continuous_of_finiteDimensional.comp
      (continuous_id.mul continuous_const)
  refine le_of_tendsto ((hcont.tendsto X).comp h.tendsto_sum_nat).norm
    (Filter.Eventually.of_forall fun n => ?_)
  exact (trace_pair_bound _ _ hB).trans ((trace_norm_finset _ _).trans (hC n))

private theorem act_pow_bound (S : Super a) (c : ℝ) (hc : 0 ≤ c)
    (hS : ∀ X : Op a, traceNorm (act S X) ≤ c * traceNorm X) (n : ℕ) (X : Op a) :
    traceNorm (act (S ^ n) X) ≤ c^n * traceNorm X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' S, act_mul, pow_succ' c]
    exact (hS _).trans ((mul_le_mul_of_nonneg_left ih hc).trans_eq (mul_assoc _ _ _).symm)

private theorem local_euler_error (J X : Op a) (hJ : ‖J‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hh : δ ≤ 1/2) :
    traceNorm (localChannel J 1 δ X - (X + (δ : ℂ) • act (dissipator J) X)) ≤
      56 * δ^2 * traceNorm X := by
  obtain ⟨hq,hqδ,hd0,hd⟩ := nu_bounds hδ hh
  obtain ⟨hR,hRm⟩ := resolvent_bounds J hδ hh hJ
  let R := resolvent J δ
  let D := act (dissipator J)
  let N := traceNorm X
  have hN : 0 ≤ N := trace_norm_nonneg X
  have hRx : traceNorm (R * X * R - X) ≤ (6 * δ) * N := by
    rw [show R * X * R - X = (R - 1) * X * R + 1 * X * (R - 1) by noncomm_ring]
    refine (trace_norm_add_le _ _).trans ((add_le_add (trace_norm_sandwich _ _ _) (trace_norm_sandwich _ _ _)).trans ?_)
    calc
      _ ≤ (2*δ)*2*N + 1*(2*δ)*N := by rw [CStarRing.norm_one]; gcongr
      _ = _ := by ring
  have hsplit : localChannel J 1 δ X - (X + (δ : ℂ) • D X) =
      ((4 * nu δ : ℝ) : ℂ) • D (R * X * R - X) +
        ((4 * nu δ - δ : ℝ) : ℂ) • D X := by
    rw [(local_cayley J X hδ hh hJ).2]
    change X + ((4 * nu δ : ℝ) : ℂ) • D (R*X*R) - (X + (δ : ℂ) • D X) = _
    rw [map_sub, Complex.ofReal_sub]
    module
  rw [hsplit]
  refine (trace_norm_add_le _ _).trans ((add_le_add (trace_norm_smul_le _ _) (trace_norm_smul_le _ _)).trans ?_)
  rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * nu δ),
    Real.norm_of_nonneg hd0]
  calc
    _ ≤ (4 * δ) * (2 * ((6 * δ) * N)) + (4 * δ^2) * (2 * N) := by
      have hD := act_norm_dissipator J X hJ
      have hDX := act_norm_dissipator J (R * X * R - X) hJ
      change traceNorm (D X) ≤ 2 * N at hD
      change traceNorm (D (R * X * R - X)) ≤ 2 * traceNorm (R * X * R - X) at hDX
      have hb := hDX.trans (mul_le_mul_of_nonneg_left hRx (by norm_num : (0 : ℝ) ≤ 2))
      gcongr <;> exact trace_norm_nonneg _
    _ = _ := by ring

private def exactStep (J : Op a) (s : ℝ) : Op a →ₗ[ℂ] Op a :=
  act (NormedSpace.exp ((s : ℂ) • dissipator J))

private theorem exp_euler_error (J X : Op a) (hJ : ‖J‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hh : δ ≤ 1/2) :
    traceNorm (exactStep J δ X - (X + (δ : ℂ) • act (dissipator J) X)) ≤
      (4 * Real.exp 1) * δ^2 * traceNorm X := by
  let c := 2 * δ
  let S := (δ : ℂ) • dissipator J
  let N := traceNorm X
  have hN : 0 ≤ N := trace_norm_nonneg X
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  have hS (Z : Op a) : traceNorm (act S Z) ≤ c * traceNorm Z := by
    change traceNorm (actOn Z ((δ : ℂ) • dissipator J)) ≤ _
    rw [map_smul]
    refine (trace_norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hδ]
    exact (mul_le_mul_of_nonneg_left (act_norm_dissipator J Z hJ) hδ).trans_eq (by dsimp [c]; ring)
  let f (n : ℕ) : Super a := ((n.factorial : ℂ)⁻¹) • S ^ n
  have hsum : HasSum f (NormedSpace.exp S) := NormedSpace.exp_series_hasSum_exp' S
  have hf : Summable (fun n => f (n+2)) := hsum.summable.comp_injective (by
    intro m n h; exact Nat.add_right_cancel h)
  have hsplit : 1 + S + ∑' n : ℕ, f (n+2) = NormedSpace.exp S := by
    have ht := hsum.summable.sum_add_tsum_nat_add 2
    rw [hsum.tsum_eq] at ht
    simpa [Finset.sum_range_succ, f] using ht
  have hTail : HasSum (fun n => actOn X (f (n+2)))
      (exactStep J δ X - (X + (δ : ℂ) • act (dissipator J) X)) := by
    have ht := hf.hasSum.map (actOn X) (actOn X).continuous_of_finiteDimensional
    rw [eq_sub_of_add_eq' hsplit] at ht
    suffices heq : actOn X (NormedSpace.exp S - (1 + S)) =
        exactStep J δ X - (X + (δ : ℂ) • act (dissipator J) X) by
      rw [← heq]
      exact ht
    rw [map_sub, map_add]
    change act (NormedSpace.exp S) X - (act 1 X + actOn X ((δ : ℂ) • dissipator J)) = _
    rw [act_one, map_smul]
    rfl
  have hterm (n : ℕ) : traceNorm (actOn X (f (n+2))) ≤ (c^2 * N) * ((n.factorial : ℝ)⁻¹) := by
    change traceNorm (actOn X (((n+2).factorial : ℂ)⁻¹ • S^(n+2))) ≤ _
    rw [map_smul]
    have hcast : ‖(((n+2).factorial : ℂ)⁻¹)‖ = ((n+2).factorial : ℝ)⁻¹ := by simp
    have hfac : ((n+2).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2)
    refine (trace_norm_smul_le _ _).trans ?_
    rw [hcast]
    calc
      _ ≤ ((n+2).factorial : ℝ)⁻¹ * (c^(n+2) * N) :=
        mul_le_mul_of_nonneg_left (act_pow_bound S c hc0 hS _ X) (by positivity)
      _ ≤ (n.factorial : ℝ)⁻¹ * (c^2 * N) := by
        have hp : c ^ (n+2) ≤ c^2 := by
          rw [pow_add]
          exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc0 hc1)
        gcongr
      _ = _ := by ring
  have hExp : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (1 : ℝ))
  apply trace_norm_hasSum hTail
  intro n
  calc
    _ ≤ ∑ k ∈ Finset.range n, (c^2 * N) * (k.factorial : ℝ)⁻¹ :=
      Finset.sum_le_sum (fun k _ => hterm k)
    _ ≤ c^2 * N * Real.exp 1 := by
      rw [← Finset.mul_sum, ← hExp.tsum_eq]
      exact mul_le_mul_of_nonneg_left (hExp.summable.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
    _ = _ := by dsimp [c,N]; ring

private def errorConstant : ℝ := 56 + 4 * Real.exp 1

private theorem errorConstant_pos : 0 < errorConstant := by
  unfold errorConstant
  positivity

private theorem step_error (J X : Op a) (hJ : ‖J‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (hh : δ ≤ 1/2) :
    traceNorm (localChannel J 1 δ X - exactStep J δ X) ≤ errorConstant * δ^2 * traceNorm X := by
  let U := X + (δ : ℂ) • act (dissipator J) X
  rw [show localChannel J 1 δ X - exactStep J δ X =
    (localChannel J 1 δ X - U) + -(exactStep J δ X - U) by abel]
  calc
    _ ≤ traceNorm (localChannel J 1 δ X - U) + traceNorm (exactStep J δ X - U) :=
      (trace_norm_add_le _ _).trans (add_le_add le_rfl (trace_norm_neg_le _))
    _ ≤ 56 * δ^2 * traceNorm X + (4 * Real.exp 1) * δ^2 * traceNorm X :=
      add_le_add (local_euler_error J X hJ hδ hh) (exp_euler_error J X hJ hδ hh)
    _ = _ := by unfold errorConstant; ring

private theorem local_contraction (J X : Op a) (hJ : ‖J‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hh : δ ≤ 1/2) : traceNorm (localChannel J 1 δ X) ≤ traceNorm X :=
  kraus_contraction _ _ (local_cayley J X hδ hh hJ).1 X

private theorem small_step_growth (J X : Op a) (hJ : ‖J‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hh : δ ≤ 1/2) : traceNorm (exactStep J δ X) ≤ (1 + errorConstant * δ^2) * traceNorm X := by
  let P := localChannel J 1 δ X
  let E := exactStep J δ X
  have heq : E = P + -(P - E) := by abel
  calc
    traceNorm E = traceNorm (P + -(P - E)) := congrArg traceNorm heq
    _ ≤ traceNorm P + traceNorm (P - E) :=
      (trace_norm_add_le _ _).trans (add_le_add le_rfl (trace_norm_neg_le _))
    _ ≤ traceNorm X + errorConstant * δ^2 * traceNorm X :=
      add_le_add (local_contraction J X hJ hδ hh) (step_error J X hJ hδ hh)
    _ = _ := by ring

private theorem exp_div_pow (D : Super a) (s : ℝ) (m : ℕ) (hm : 0 < m) :
    NormedSpace.exp (((s / m : ℝ) : ℂ) • D) ^ m = NormedSpace.exp ((s : ℂ) • D) := by
  let _ : NormedAlgebra ℚ (Super a) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [show (m : ℝ) * (s / m) = s by field_simp]

private theorem act_pow_eq_iterate (S : Super a) (m : ℕ) (X : Op a) :
    act (S^m) X = (act S)^[m] X := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', act_mul, Function.iterate_succ_apply', ih]

private theorem exact_contraction (J X : Op a) (hJ : ‖J‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    traceNorm (exactStep J s X) ≤ traceNorm X := by
  open Filter in
  have hlim : Tendsto (fun m : ℕ => Real.exp (errorConstant * s^2 / m) * traceNorm X)
      atTop (nhds (traceNorm X)) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat (errorConstant * s^2))).mul_const (traceNorm X)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [Filter.eventually_ge_atTop 1,
    Filter.Tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)
      (tendsto_const_div_atTop_nhds_zero_nat s)] with m hm hsmall
  have hm' : 0 < m := hm
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hsmall0 : 0 ≤ s / (m : ℝ) := by positivity
  have hC : 0 ≤ errorConstant := errorConstant_pos.le
  change traceNorm (act (NormedSpace.exp ((s : ℂ) • dissipator J)) X) ≤ _
  rw [← exp_div_pow _ s m hm', show errorConstant * s^2 / (m : ℝ) =
    (m : ℝ) * (errorConstant * (s / m)^2) by field_simp, Real.exp_nat_mul]
  refine (act_pow_bound _ (1 + errorConstant * (s / m)^2) (by positivity)
    (fun Z => small_step_growth J Z hJ hsmall0 hsmall.le) m X).trans ?_
  apply mul_le_mul_of_nonneg_right _ (trace_norm_nonneg X)
  apply pow_le_pow_left₀ (by positivity)
  simpa only [add_comm (1 : ℝ)] using Real.add_one_le_exp (errorConstant * (s / m)^2)

private def localStep (J : Op a) (δ : ℝ) : Op a →ₗ[ℂ] Op a :=
  act (sandwich (K0 J 1 δ) (K0 J 1 δ)ᴴ + sandwich (K1 J 1 δ) (K1 J 1 δ)ᴴ)

@[local simp] private theorem localStep_apply (J X : Op a) (δ : ℝ) :
    localStep J δ X = localChannel J 1 δ X := by
  change actOn X (_ + _) = _
  rw [map_add]
  change act (sandwich _ _) X + act (sandwich _ _) X = _
  rw [act_sandwich, act_sandwich]
  rfl

private theorem iterate_contract_bound (P E : Op a →ₗ[ℂ] Op a) (c : ℝ) (hc : 0 ≤ c)
    (hP : ∀ X, traceNorm (P X) ≤ traceNorm X) (hE : ∀ X, traceNorm (E X) ≤ traceNorm X)
    (hDiff : ∀ X, traceNorm (P X - E X) ≤ c * traceNorm X) (m : ℕ) (X : Op a) :
    traceNorm (P^[m] X - E^[m] X) ≤ m * c * traceNorm X := by
  have hEm (k : ℕ) : traceNorm (E^[k] X) ≤ traceNorm X := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hE _).trans ih
  induction m with
  | zero => simp [traceNorm]
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [show P (P^[m] X) - E (E^[m] X) =
        P (P^[m] X - E^[m] X) + (P (E^[m] X) - E (E^[m] X)) by rw [map_sub]; abel]
    calc
      _ ≤ traceNorm (P (P^[m] X - E^[m] X)) + traceNorm (P (E^[m] X) - E (E^[m] X)) :=
        trace_norm_add_le _ _
      _ ≤ m * c * traceNorm X + c * traceNorm X :=
        add_le_add ((hP _).trans ih) ((hDiff _).trans (mul_le_mul_of_nonneg_left (hEm m) hc))
      _ = _ := by push_cast; ring

private theorem normalized_iteration_error (J X : Op a) (hJ : ‖J‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    (m : ℕ) (hm : 0 < m) (hh : s / m ≤ 1/2) :
    traceNorm ((localChannel J 1 (s / m))^[m] X - exactStep J s X) ≤
      errorConstant * s^2 / m * traceNorm X := by
  have hδ : 0 ≤ s / (m : ℝ) := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hC : 0 ≤ errorConstant := errorConstant_pos.le
  have heq : (localStep J (s/m) : Op a → Op a) = localChannel J 1 (s/m) :=
    funext fun X => localStep_apply J X _
  rw [← heq, exactStep, ← exp_div_pow _ s m hm, act_pow_eq_iterate]
  have h := iterate_contract_bound (localStep J (s/m)) (exactStep J (s/m))
    (errorConstant * (s/m)^2) (by positivity)
    (fun Y => localStep_apply J Y _ ▸ local_contraction J Y hJ hδ hh)
    (fun Y => exact_contraction J Y hJ hδ)
    (fun Y => localStep_apply J Y _ ▸ step_error J Y hJ hδ hh) m X
  exact h.trans_eq (by congr 1; field_simp)

open RandomDimReduction.Channel (stabilize)

private def superLift : Super a →ₐ[ℂ] Super (b × a) :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodProdProdComm b b a a)).toAlgHom.comp
    (amplify (r := b × b)).toAlgHom

private theorem superLift_apply (S : Super a) (i j : (b × a) × (b × a)) :
    superLift S i j = (1 : Op (b × b)) (i.1.1,i.2.1) (j.1.1,j.2.1) *
      S (i.1.2,i.2.2) (j.1.2,j.2.2) := rfl

private theorem superLift_act (S : Super a) (X : Op (b × a)) :
    act (superLift S) X = stabilize (act S) X := by
  ext i j
  change (∑ k : (b × a) × (b × a), superLift S (i,j) k * X k.1 k.2) =
    ∑ k : a × a, S (i.2,j.2) k * X (i.1,k.1) (j.1,k.2)
  rw [← (Equiv.prodProdProdComm b b a a).sum_comp, Fintype.sum_prod_type]
  simp [superLift_apply, Matrix.one_apply, ite_mul]

private theorem superLift_sandwich (A B : Op a) :
    superLift (b := b) (sandwich A B) = sandwich (amplify A) (amplify B) := by
  ext ⟨⟨i,j⟩,⟨k,l⟩⟩ ⟨⟨p,q⟩,⟨r,s⟩⟩
  rw [superLift_apply]
  change (1 : Op (b × b)) (i,k) (p,r) * (A j q * B s l) =
    ((1 : Op b) i p * A j q) * ((1 : Op b) r k * B s l)
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : i = p <;> by_cases h₂ : k = r <;>
    simp [h₁, h₂, eq_comm, mul_assoc]

private theorem amplify_adj (A : Op a) : amplify (r := b) Aᴴ = (amplify A)ᴴ := by
  exact map_star (amplify (r := b)) A

private theorem amplify_inv (A : Op a) : amplify (r := b) A⁻¹ = (amplify A)⁻¹ := by
  change (1 : Op b) ⊗ₖ A⁻¹ = ((1 : Op b) ⊗ₖ A)⁻¹
  rw [Matrix.inv_kronecker]
  simp

private theorem superLift_dissipator (J : Op a) :
    superLift (b := b) (dissipator J) = dissipator (amplify J) := by
  simp only [dissipator, map_sub, map_smul, map_add, superLift_sandwich,
    map_mul, map_one, amplify_adj]

private theorem stabilize_exact (J : Op a) (s : ℝ) (X : Op (b × a)) :
    stabilize (exactStep J s) X = exactStep (amplify J) s X := by
  let _ : NormedAlgebra ℚ (Super a) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (Super (b × a)) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold exactStep
  rw [← superLift_act, NormedSpace.map_exp (superLift (a := a) (b := b))
    ((superLift (a := a) (b := b)).toLinearMap.continuous_of_finiteDimensional),
    map_smul, superLift_dissipator]

private theorem amplify_kraus (J : Op a) (δ : ℝ) :
    amplify (r := b) (K0 J 1 δ) = K0 (amplify J) 1 δ ∧
      amplify (r := b) (K1 J 1 δ) = K1 (amplify J) 1 δ := by
  obtain ⟨h0,h1⟩ := normalized_kraus J δ
  obtain ⟨h0',h1'⟩ := normalized_kraus (amplify (r := b) J) δ
  rw [h0,h1,h0',h1']
  simp only [resolvent, cayleyArgument, map_mul, map_smul, map_add, map_sub, map_one,
    amplify_inv, amplify_adj, and_self]

private theorem stabilize_local (J : Op a) (δ : ℝ) (X : Op (b × a)) :
    stabilize (localChannel J 1 δ) X = localChannel (amplify J) 1 δ X := by
  have heq : (localStep J δ : Op a → Op a) = localChannel J 1 δ := funext fun X => localStep_apply J X _
  have heq' : (localStep (amplify (r := b) J) δ : Op (b × a) → Op (b × a)) =
      localChannel (amplify J) 1 δ := funext fun X => localStep_apply _ X _
  rw [← heq, ← heq']
  unfold localStep
  rw [← superLift_act, map_add, superLift_sandwich, superLift_sandwich, amplify_adj, amplify_adj,
    (amplify_kraus J δ).1, (amplify_kraus J δ).2]

private theorem stabilize_iterate (f : Op a → Op a) (m : ℕ) (X : Op (b × a)) :
    stabilize (f^[m]) X = (stabilize (b := a) f)^[m] X := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih =>
    ext i j
    rw [Function.iterate_succ' f m, Function.iterate_succ_apply']
    change f (fun k l => f^[m] (fun p q => X (i.1,p) (j.1,q)) k l) i.2 j.2 = _
    rw [show (fun k l => f^[m] (fun p q => X (i.1,p) (j.1,q)) k l) =
        (fun k l => ((stabilize (b := a) f)^[m] X) (i.1,k) (j.1,l)) by
      funext k l
      exact congrFun (congrFun (ih X) (i.1,k)) (j.1,l)]
    rfl

private theorem dissipator_scale (L : Op a) (c : ℝ) :
    dissipator ((c : ℂ) • L) = ((c^2 : ℝ) : ℂ) • dissipator L := by
  simp only [dissipator, sandwich, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.transpose_smul, smul_kronecker, kronecker_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, smul_add, pow_two]
  module

private theorem exact_normalized (L : Op a) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    dissipativeEvolution L t = exactStep ((α : ℂ)⁻¹ • L) (α^2*t) := by
  have hα' : α ≠ 0 := hα.ne'
  rw [← Complex.ofReal_inv, exactStep, dissipator_scale, smul_smul]
  rw [← Complex.ofReal_mul, show (α^2 * t) * (α⁻¹)^2 = t by field_simp]
  unfold dissipativeEvolution evolution
  rw [generator_eq_dissipator]
  rfl

private theorem normalized_diamond (J : Op a) (hJ : ‖J‖ ≤ 1) (s : ℝ) (hs : 0 ≤ s)
    (r : ℕ) (hr : 0 < r) (hh : s / r ≤ 1/2) :
    RandomDimReduction.Channel.diamond (fun X =>
      (localChannel J 1 (s / r))^[r] X - exactStep J s X) ≤
        ENNReal.ofReal (errorConstant * s^2 / r) := by
  let δ := s / r
  unfold RandomDimReduction.Channel.diamond
  refine iSup_le fun Y => iSup_le fun hY => ENNReal.ofReal_le_ofReal ?_
  have hstab : stabilize (fun X => (localChannel J 1 δ)^[r] X - exactStep J s X) Y =
      (localChannel (amplify J) 1 δ)^[r] Y - exactStep (amplify J) s Y := by
    change stabilize ((localChannel J 1 δ)^[r]) Y - stabilize (exactStep J s) Y = _
    rw [stabilize_iterate, stabilize_exact]
    rw [show (stabilize (b := a) (localChannel J 1 δ) : Op (a × a) → _) =
      localChannel (amplify J) 1 δ from funext (stabilize_local J δ)]
  rw [hstab]
  have hd : @instDecidableEqProd a a (Classical.decEq a) (Classical.decEq a) =
      (inferInstance : DecidableEq (a × a)) := Subsingleton.elim _ _
  rw [hd] at hY ⊢
  have hJ' : ‖amplify (r := a) J‖ ≤ 1 := by rwa [amplify_norm]
  refine (normalized_iteration_error (amplify J) Y hJ' hs r hr hh).trans ?_
  have hc : 0 ≤ errorConstant * s^2 / r := by have := errorConstant_pos; positivity
  calc
    _ ≤ (errorConstant * s^2 / r) * 1 := mul_le_mul_of_nonneg_left hY hc
    _ = _ := mul_one _

end LindbladQueryOptimal.Simulation

attribute [local instance] Classical.propDecidable Classical.decEq

open LindbladQueryOptimal.Simulation

/-- Time discretization for the computed two-Kraus channel. -/
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ (n a : ℕ) (L : Op (Bits n)) (α : ℝ) (O : Op (Bits a))
      (ha : n ≤ a) (hA : exactAccess L α O (padding n a) (padding n a)) (t : ℝ) (r : ℕ),
    0 ≤ t → 0 < r → 2 * α^2 * t ≤ r →
    RandomDimReduction.Channel.diamond (fun X =>
      (localChannel L α (α^2*t/r))^[r] X - dissipativeEvolution L t X) ≤
      ENNReal.ofReal (C * α^4 * t^2 / r) := by
  refine ⟨errorConstant, errorConstant_pos, ?_⟩
  intro n a L α O ha hA t r ht hr hrt
  let J := (α : ℂ)⁻¹ • L
  let s := α^2*t
  let δ := s / r
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hδ : δ ≤ 1/2 := by
    apply (div_le_iff₀ hr').2
    dsimp [s]
    linarith
  have hJ : ‖J‖ ≤ 1 := block_norm L α O (padding n a) hA
  have h := normalized_diamond J hJ s hs r hr hδ
  change RandomDimReduction.Channel.diamond (fun X => (localChannel L α δ)^[r] X -
      dissipativeEvolution L t X) ≤ _
  rw [local_normalized L α δ, exact_normalized L hA.1 t]
  refine h.trans_eq ?_
  congr 1
  dsimp [s]
  ring
