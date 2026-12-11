-- Prove2me | solution 1 for MFHeisGibbs.oft_filter_comparison
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:43:53.224608+00:00
-- url     : https://prove2.me/submissions/ce693de9-935f-4256-b463-9dd7958cd5bf

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_f8.hex_e2.Def_MFHeisGibbs_KMS
import Definitions.hex_40.hex_c1.Def_MFHeisGibbs_Supplement_Transfer
import Theorems.hex_35.hex_e3.Thm_MFHeisGibbs_lemma_20_corollary_5
import Theorems.hex_fe.hex_d8.Thm_MFHeisGibbs_lemma_1

open Matrix MFHeisGibbs MFHeisGibbs.Supplement MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace OFTCompAux

variable {n : ℕ}

/-! ### Nonnegativity of the KMS norm -/

/-- `e^{−rH_n}`. -/
noncomputable def expH (n : ℕ) (r : ℝ) : Op n := NormedSpace.exp ((-(r : ℂ)) • Hn n)

theorem smulH_herm (r : ℝ) : ((-(r : ℂ)) • Hn n).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, (Hn_isHermitian n).eq]
  simp

theorem expH_herm (r : ℝ) : (expH n r).IsHermitian := (smulH_herm r).exp

theorem expH_mul (a b : ℝ) : expH n a * expH n b = expH n (a + b) := by
  unfold expH
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl (Hn n)).smul_left _ |>.smul_right _)]
  congr 1
  push_cast
  rw [neg_add, add_smul]

theorem trace_expH_pos (r : ℝ) : 0 < trace (expH n r) := by
  have hsplit : expH n r = (expH n (r / 2))ᴴ * expH n (r / 2) := by
    rw [(expH_herm (r / 2)).eq, expH_mul]; congr 1; ring
  rw [hsplit]
  refine lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg ?_
  intro h
  have h0 := trace_conjTranspose_mul_self_eq_zero_iff.mp h.symm
  have hu : IsUnit (expH n (r / 2)) := Matrix.isUnit_exp _
  have : Nonempty (Fin n → Bool) := ⟨fun _ => false⟩
  exact hu.ne_zero h0

theorem partition_pos (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (trace_expH_pos (n := n) β)).1

theorem trace_expH_eq (β : ℝ) : trace (expH n β) = (partition β n : ℂ) := by
  have h := Complex.pos_iff.mp (trace_expH_pos (n := n) β)
  apply Complex.ext
  · rfl
  · simp [← h.2]

theorem rhoPow_eq (β a : ℝ) :
    rhoPow β a n = ((partition β n ^ (-a) : ℝ) : ℂ) • expH n (a * β) := rfl

theorem rhoPow_herm (β a : ℝ) : (rhoPow β a n).IsHermitian := by
  rw [rhoPow_eq]
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, (expH_herm _).eq]
  simp

theorem rhoPow_mul (β a b : ℝ) : rhoPow β a n * rhoPow β b n = rhoPow β (a + b) n := by
  rw [rhoPow_eq, rhoPow_eq, rhoPow_eq, smul_mul_smul_comm, expH_mul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos β)]
  congr 2
  · ring_nf
  · ring

theorem trace_rho (β : ℝ) : trace (rhoPow β 1 n) = 1 := by
  rw [rhoPow_eq, trace_smul, one_mul, trace_expH_eq, smul_eq_mul, ← Complex.ofReal_mul,
    Real.rpow_neg_one, inv_mul_cancel₀ (partition_pos β).ne']
  simp

theorem kmsNormSq_nonneg (β : ℝ) (X : Op n) : 0 ≤ kmsNormSq β X := by
  set R := rhoPow β (1 / 4) n
  have hR : Rᴴ = R := (rhoPow_herm β (1 / 4)).eq
  have hP : rhoPow β (1 / 2) n = R * R := by rw [rhoPow_mul]; norm_num
  have key : kmsInner β X X = trace ((R * X * R)ᴴ * (R * X * R)) := by
    rw [kmsInner, hP, conjTranspose_mul, conjTranspose_mul, hR]
    rw [show R * R * Xᴴ * (R * R) * X = R * (R * Xᴴ * R * (R * X)) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h := (posSemidef_conjTranspose_mul_self (R * X * R)).trace_nonneg
  rw [← key] at h
  exact (Complex.nonneg_iff.mp h).1

/-! ### Identification of the Appendix B generators with `LF`, `LC` -/

theorem specProj_eq_cfc {H : Op n} (hH : H.IsHermitian) (E : ℝ) :
    specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl

theorem herm_mul_cfc {H : Op n} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    H * cfc f H = cfc (fun x ↦ x * f x) H := by
  rw [_root_.cfc_mul _ _ _ (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _), cfc_id' ℝ H hH.isSelfAdjoint]

theorem herm_cfc_mul {H : Op n} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    cfc f H * H = cfc (fun x ↦ f x * x) H := by
  rw [_root_.cfc_mul _ _ _ (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _), cfc_id' ℝ H hH.isSelfAdjoint]

theorem mul_specProj {H : Op n} (hH : H.IsHermitian) (E : ℝ) :
    H * specProj hH E = (E : ℂ) • specProj hH E := by
  rw [specProj_eq_cfc, herm_mul_cfc hH, Complex.coe_smul,
    ← cfc_smul E _ H (H.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = E <;> simp [hx]

theorem specProj_mul {H : Op n} (hH : H.IsHermitian) (E : ℝ) :
    specProj hH E * H = (E : ℂ) • specProj hH E := by
  rw [specProj_eq_cfc, herm_cfc_mul hH, Complex.coe_smul,
    ← cfc_smul E _ H (H.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = E <;> simp [hx]

theorem proj_sandwich_eq_zero {H D : Op n} (hH : H.IsHermitian) (hD : H * D = D * H)
    {E' E : ℝ} (hne : E' ≠ E) : specProj hH E' * D * specProj hH E = 0 := by
  have key : (E' : ℂ) • (specProj hH E' * D * specProj hH E) =
      (E : ℂ) • (specProj hH E' * D * specProj hH E) := by
    calc (E' : ℂ) • (specProj hH E' * D * specProj hH E)
        = specProj hH E' * H * D * specProj hH E := by
          rw [specProj_mul, smul_mul_assoc, smul_mul_assoc]
      _ = specProj hH E' * D * (H * specProj hH E) := by
          rw [Matrix.mul_assoc (specProj hH E') H D, hD, ← Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (E : ℂ) • (specProj hH E' * D * specProj hH E) := by
          rw [mul_specProj, Matrix.mul_smul]
  have h2 : ((E' : ℂ) - E) • (specProj hH E' * D * specProj hH E) = 0 := by
    rw [sub_smul, key, sub_self]
  have h3 : ((E' : ℂ) - E) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hne
  exact (smul_eq_zero.mp h2).resolve_left h3

theorem bohrComp_eq_zero_of_comm {H D : Op n} (hH : H.IsHermitian) (hD : H * D = D * H)
    {ξ : ℝ} (hξ : ξ ≠ 0) : bohrComp hH D ξ = 0 := by
  unfold bohrComp
  refine Finset.sum_eq_zero fun E' _ => Finset.sum_eq_zero fun E _ => ?_
  split_ifs with h
  · exact proj_sandwich_eq_zero hH hD (by intro e; apply hξ; rw [← h, e, sub_self])
  · rfl

theorem cohCorr_eq_zero {H D : Op n} (hH : H.IsHermitian) (hD : H * D = D * H) (β : ℝ) :
    cohCorr hH β D = 0 := by
  unfold cohCorr
  refine Finset.sum_eq_zero fun ξ _ => ?_
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [bohrComp_eq_zero_of_comm hH hD hξ, smul_zero]

theorem genT_eq_lindbladOf {H : Op n} (hH : H.IsHermitian) (β : ℝ) (T : Op n →ₗ[ℂ] Op n)
    (hT : H * T 1 = T 1 * H) : genT hH β T = lindbladOf T := by
  rw [genT, cohCorr_eq_zero hH hT, lindbladOf]
  ext1 X
  simp


noncomputable def bohrPart {H : Op n} (hH : H.IsHermitian) (ξ : ℝ) : Op n →ₗ[ℂ] Op n where
  toFun A := bohrComp hH A ξ
  map_add' A B := by
    classical
    simp only [bohrComp, mul_add, add_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    split <;> simp_all
  map_smul' c A := by
    classical
    simp only [bohrComp, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    split <;> simp_all

noncomputable def correctionMap {H : Op n} (hH : H.IsHermitian) (β : ℝ) : Op n →ₗ[ℂ] Op n :=
  ∑ ξ ∈ bohrFreqs hH, ((Complex.I / 2) * (Real.tanh (β * ξ / 4) : ℂ)) • bohrPart hH ξ

theorem correction_eval {H : Op n} (hH : H.IsHermitian) (β : ℝ) (A : Op n) :
    correctionMap hH β A = cohCorr hH β A := by
  simp [correctionMap, cohCorr, bohrPart, LinearMap.sum_apply]

/-- `genT` is linear in the transition map. -/
noncomputable def genTMap {H : Op n} (hH : H.IsHermitian) (β : ℝ) :
    Module.End ℂ (Op n) →ₗ[ℂ] Module.End ℂ (Op n) where
  toFun := genT hH β
  map_add' T U := by
    ext1 X
    simp only [genT, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← correction_eval hH β, map_add,
      add_mul, mul_add, smul_add]
    module
  map_smul' c T := by
    ext1 X
    simp only [genT, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← correction_eval hH β, map_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_comm c, RingHom.id_apply]

/-- The single-site Pauli jumps, indexed by `(i, α)`. -/
def paulis (n : ℕ) : Fin n × Fin 3 → Op n := fun a => pauliAt a.1 a.2

theorem paulis_herm (n : ℕ) (a : Fin n × Fin 3) : (paulis n a).IsHermitian :=
  pauliAt_isHermitian a.1 a.2

theorem LFfam_eq (β s : ℝ) (f : ℝ → ℂ) (hc : comm (Hn n) (transF β s f n 1) = 0) :
    LFfam (Hn_isHermitian n) β s f (paulis n) = LF β s f n := by
  have hsum : ∑ a, transFK (Hn_isHermitian n) β s f (paulis n a) = transF β s f n := by
    rw [Fintype.sum_prod_type]; rfl
  have h1 : LFfam (Hn_isHermitian n) β s f (paulis n) =
      genTMap (Hn_isHermitian n) β (∑ a, transFK (Hn_isHermitian n) β s f (paulis n a)) := by
    rw [map_sum]; rfl
  rw [h1, hsum]
  exact genT_eq_lindbladOf _ β _ (sub_eq_zero.mp hc)

theorem LCh_eq (β : ℝ) (h : ℝ → ℂ) (hc : comm (Hn n) (transC (fun ν => h (β * ν)) n 1) = 0) :
    LCh (Hn_isHermitian n) β h (paulis n) = LC β h n := by
  have hsum : ∑ a, sandwich (filtJump (Hn_isHermitian n) β h (paulis n a)) =
      transC (fun ν => h (β * ν)) n := by
    rw [Fintype.sum_prod_type]; rfl
  have h1 : LCh (Hn_isHermitian n) β h (paulis n) =
      genTMap (Hn_isHermitian n) β
        (∑ a, sandwich (filtJump (Hn_isHermitian n) β h (paulis n a))) := by
    rw [map_sum]; rfl
  rw [h1, hsum]
  exact genT_eq_lindbladOf _ β _ (sub_eq_zero.mp hc)




/-! ### The filters `h_{ω,±}` -/

theorem phase_conj (pm : Bool) : conj (pmPhase pm) = -pmPhase pm := by
  cases pm <;> simp [pmPhase] <;> rw [map_ofNat]

theorem kOm_reflect (β s ω x : ℝ) (pm : Bool) : conj (kOm β s ω pm (-x)) = kOm β s ω pm x := by
  simp only [kOm, map_mul, map_add, Complex.conj_ofReal, ← Complex.exp_conj, phase_conj, map_neg,
    neg_neg, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem hOm_KMS (β s ω : ℝ) (pm : Bool) : KMSRel (hOm β s ω pm) := by
  refine ⟨?_, ?_⟩
  · unfold hOm kOm gHat
    fun_prop
  · intro x
    simp only [hOm, map_mul, Complex.conj_ofReal, neg_neg, kOm_reflect, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add]
    rw [show -x / 2 + x / 4 = -x / 4 by ring]

theorem positive_phase_kernel (β s ω x : ℝ) :
    kOm β s ω true x =
      (((gHat β s (ω-x/β)+gHat β s (ω+x/β))/2 : ℝ) : ℂ) +
       (((gHat β s (ω-x/β)-gHat β s (ω+x/β))/2 : ℝ) : ℂ) * Complex.I := by
  unfold kOm
  simp only [pmPhase, ↓reduceIte, mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  field_simp
  ring

theorem negative_phase_kernel (β s ω x : ℝ) : kOm β s ω false x = conj (kOm β s ω true x) := by
  simp only [kOm, pmPhase, Bool.false_eq_true, ↓reduceIte, neg_neg, map_mul, map_add, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.conj_I, map_neg, neg_mul, neg_neg]


theorem polarized_key (ex ey a1 a2 b1 b2 : ℝ) :
    conj ((ex : ℂ) * (((a1 + a2) / 2 : ℝ) + ((a1 - a2) / 2 : ℝ) * Complex.I)) *
        ((ey : ℂ) * (((b1 + b2) / 2 : ℝ) + ((b1 - b2) / 2 : ℝ) * Complex.I)) +
      conj ((ex : ℂ) * conj (((a1 + a2) / 2 : ℝ) + ((a1 - a2) / 2 : ℝ) * Complex.I)) *
        ((ey : ℂ) * conj (((b1 + b2) / 2 : ℝ) + ((b1 - b2) / 2 : ℝ) * Complex.I)) =
      ((ex * ey * (a1 * b1 + a2 * b2) : ℝ) : ℂ) := by
  simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_neg, neg_neg]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Averaging the two complex phases cancels both cross terms. -/
theorem transfer_polarized (β s ω x y : ℝ) :
    (conj (hOm β s ω true x) * hOm β s ω true y + conj (hOm β s ω false x) * hOm β s ω false y) =
    (((Real.exp (-(x+y)/4) * (gHat β s (ω-x/β) * gHat β s (ω-y/β) +
      gHat β s (ω+x/β) * gHat β s (ω+y/β))) : ℝ) : ℂ) := by
  have e : Real.exp (-(x+y)/4) = Real.exp (-x/4) * Real.exp (-y/4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  simp only [hOm, negative_phase_kernel, positive_phase_kernel]
  exact polarized_key _ _ _ _ _ _

/-! ### The weight of a general KMS filter -/

/-- `w_f(ω) = e^{−σ²/8} |f(βω)|² e^{βω/2}`; `w_{f_M} = w`. -/
noncomputable def wF (β s : ℝ) (f : ℝ → ℂ) (ω : ℝ) : ℝ :=
  Real.exp (-s ^ 2 / 8) * ‖f (β * ω)‖ ^ 2 * Real.exp (β * ω / 2)

theorem wF_fM (β s ω : ℝ) : wF β s fM ω = wM β s ω := rfl

theorem norm_sq_KMS {f : ℝ → ℂ} (hf : KMSRel f) (x : ℝ) :
    ‖f (-x)‖ ^ 2 = Real.exp x * ‖f x‖ ^ 2 := by
  have h := hf.2 (-x)
  rw [neg_neg] at h
  rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_conj]
  congr 1
  rw [sq, ← Real.exp_add]
  ring_nf

theorem wF_even {f : ℝ → ℂ} (hf : KMSRel f) (β s ω : ℝ) : wF β s f (-ω) = wF β s f ω := by
  unfold wF
  rw [show β * -ω = -(β * ω) by ring, norm_sq_KMS hf, mul_assoc, mul_assoc, mul_assoc]
  congr 1
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem wF_nonneg (β s : ℝ) (f : ℝ → ℂ) (ω : ℝ) : 0 ≤ wF β s f ω := by unfold wF; positivity

/-- For `ω ≤ 0`: `w_f(ω) ≤ e^{−σ²/8} e^{−β|ω|/2}`. -/
theorem wF_le_of_nonpos {f : ℝ → ℂ} (hf1 : ∀ ν, ‖f ν‖ ≤ 1) (β s : ℝ) {ω : ℝ} (hω : ω ≤ 0) :
    wF β s f ω ≤ Real.exp (-s ^ 2 / 8) * Real.exp (-(β * |ω|) / 2) := by
  unfold wF
  rw [abs_of_nonpos hω, show -(β * -ω) / 2 = β * ω / 2 by ring]
  have h1 : ‖f (β * ω)‖ ^ 2 ≤ 1 := by
    have := hf1 (β * ω); nlinarith [norm_nonneg (f (β * ω))]
  calc Real.exp (-s ^ 2 / 8) * ‖f (β * ω)‖ ^ 2 * Real.exp (β * ω / 2)
      ≤ Real.exp (-s ^ 2 / 8) * 1 * Real.exp (β * ω / 2) := by gcongr
    _ = _ := by ring

theorem wF_le {f : ℝ → ℂ} (hf : KMSRel f) (hf1 : ∀ ν, ‖f ν‖ ≤ 1) (β s ω : ℝ) :
    wF β s f ω ≤ Real.exp (-s ^ 2 / 8) * Real.exp (-(β * |ω|) / 2) := by
  rcases le_total ω 0 with h | h
  · exact wF_le_of_nonpos hf1 β s h
  · rw [← wF_even hf, ← abs_neg]; exact wF_le_of_nonpos hf1 β s (by linarith)

theorem wM_eq {β : ℝ} (hβ : 0 ≤ β) (s ω : ℝ) :
    wM β s ω = Real.exp (-s ^ 2 / 8) * Real.exp (-(β * |ω|) / 2) := by
  by_cases h : ω ≤ 0
  · simp [wM, fM, mul_nonpos_of_nonneg_of_nonpos hβ h, abs_of_nonpos h]
  · have hw := lt_of_not_ge h
    by_cases hb : β = 0
    · simp [wM, hb, fM]
    have p := mul_pos (lt_of_le_of_ne hβ (Ne.symm hb)) hw
    rw [wM, fM, if_neg p.not_ge, abs_of_pos hw, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem fM_KMS : KMSRel fM := by
  have e : fM = fun ν : ℝ => ((Real.exp (-(max ν 0) / 2) : ℝ) : ℂ) := by
    funext ν
    unfold fM
    split_ifs with h
    · simp [max_eq_right h]
    · simp [max_eq_left (le_of_not_ge h)]
  rw [e]
  refine ⟨by fun_prop, fun ν => ?_⟩
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  rcases le_total ν 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- `c⋆ w ≤ w_f`. -/
theorem cStar_wM_le (f : ℝ → ℂ) (hf : IsKMSFilter f) {β : ℝ} (hβ : 0 ≤ β) (s ω : ℝ) :
    cStar f * wM β s ω ≤ wF β s f ω := by
  have key : ∀ ω : ℝ, ω ≤ 0 → cStar f * wM β s ω ≤ wF β s f ω := by
    intro ω hω
    have hb : cStar f ≤ ‖f (β * ω)‖ ^ 2 :=
      csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; positivity⟩
        ⟨β * ω, Set.mem_Iic.mpr (mul_nonpos_of_nonneg_of_nonpos hβ hω), rfl⟩
    have hM : wM β s ω = Real.exp (-s ^ 2 / 8) * Real.exp (β * ω / 2) := by
      rw [wM_eq hβ, abs_of_nonpos hω]; congr 2; ring
    rw [hM, wF]
    have := Real.exp_pos (-s ^ 2 / 8)
    have := Real.exp_pos (β * ω / 2)
    calc cStar f * (Real.exp (-s ^ 2 / 8) * Real.exp (β * ω / 2))
        = Real.exp (-s ^ 2 / 8) * cStar f * Real.exp (β * ω / 2) := by ring
      _ ≤ _ := by gcongr
  rcases le_total ω 0 with h | h
  · exact key ω h
  · have := key (-ω) (by linarith)
    rwa [wF_even hf.1, ← wF_fM, wF_even fM_KMS, wF_fM] at this

theorem wF_continuous {f : ℝ → ℂ} (hf : KMSRel f) (β s : ℝ) : Continuous (wF β s f) := by
  have := hf.1
  unfold wF; fun_prop

theorem exp_abs_integrable {β : ℝ} (hβ : 0 < β) (s : ℝ) :
    Integrable (fun ω : ℝ => Real.exp (-s ^ 2 / 8) * Real.exp (-(β * |ω|) / 2)) := by
  have hi : Integrable (fun ω : ℝ => Real.exp (-(β*|ω|)/2)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
    constructor
    · apply (integrableOn_exp_mul_Iic (show 0 < β/2 by positivity) 0).congr_fun _ measurableSet_Iic
      intro x hx
      dsimp only
      rw [abs_of_nonpos (Set.mem_Iic.mp hx)]
      congr 1
      ring
    · apply (integrableOn_exp_mul_Ioi (show -(β/2) < 0 by linarith) 0).congr_fun _ measurableSet_Ioi
      intro x hx
      dsimp only
      rw [abs_of_pos (Set.mem_Ioi.mp hx)]
      congr 1
      ring
  exact hi.const_mul _

theorem wF_integrable (f : ℝ → ℂ) (hf : IsKMSFilter f) {β : ℝ} (hβ : 0 < β) (s : ℝ) :
    Integrable (wF β s f) := by
  refine (exp_abs_integrable hβ s).mono' (wF_continuous hf.1 β s).aestronglyMeasurable ?_
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (wF_nonneg β s f ω)]
  exact wF_le hf.1 hf.2.1 β s ω

/-- Translating the OFT variable recovers the weight `w_f`. -/
theorem shifted_kernel (f : ℝ → ℂ) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (u v : ℝ) :
    oftKernel β s f u v = ∫ ω : ℝ, wF β s f ω * Real.exp (-(β*(u+v))/4) *
       gHat β s (ω-u) * gHat β s (ω-v) := by
  let c := -(s^2/(2*β))
  let G := fun ω => ‖f (β*ω+s^2/2)‖^2 * gHat β s (ω-u) * gHat β s (ω-v)
  change (∫ ω : ℝ, G ω) = _
  rw [← integral_add_right_eq_self G c]
  apply integral_congr_ae
  filter_upwards [] with ω
  have arg : β*(ω+c)+s^2/2 = β*ω := by dsimp [c]; field_simp; ring
  simp only [G,arg,wF,gHat]
  let p := fun t : ℝ => -(β^2*t^2)/(4*s^2)
  have exponent : p (ω+c-u) + p (ω+c-v) = -s^2/8 + β*ω/2 + -(β*(u+v))/4 + p (ω-u) + p (ω-v) := by
    dsimp [c,p]; field_simp; ring
  have prod := congrArg Real.exp exponent
  simp only [Real.exp_add] at prod
  dsimp only [p] at prod
  linear_combination (‖f (β*ω)‖^2 * (Real.sqrt (β/(s*Real.sqrt (2*Real.pi))))^2) * prod

/-! ### Integrability and the phase-average formula for `κ(u, v)` -/

theorem kOm_norm_square (β s ω x : ℝ) (pm : Bool) :
    ‖kOm β s ω pm x‖ ^ 2 = (gHat β s (ω - x / β) ^ 2 + gHat β s (ω + x / β) ^ 2) / 2 := by
  have calc_norm (a b : ℝ) :
      ‖((Real.sqrt 2)⁻¹ : ℝ) * (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) * (a : ℂ) +
        Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ))) * (b : ℂ))‖ ^ 2 = (a ^ 2 + b ^ 2) / 2 := by
    rw [mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, zero_mul, add_zero, mul_zero,
      sub_zero, zero_add]
    field_simp
    ring
  cases pm
  · simpa only [kOm, pmPhase, Bool.false_eq_true, ↓reduceIte, neg_neg, add_comm] using
      calc_norm (gHat β s (ω + x / β)) (gHat β s (ω - x / β))
  · exact calc_norm _ _

theorem hOm_norm_square (β s ω x : ℝ) (pm : Bool) :
    ‖hOm β s ω pm x‖ ^ 2 = Real.exp (-x / 2) *
      ((gHat β s (ω - x / β) ^ 2 + gHat β s (ω + x / β) ^ 2) / 2) := by
  rw [hOm, norm_mul, mul_pow, kOm_norm_square, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), pow_two, ← Real.exp_add]
  have h : -x / 4 + -x / 4 = -x / 2 := by ring
  rw [h]

theorem gaussian_bound (β s z : ℝ) :
    |gHat β s z| ≤ Real.sqrt (β / (s * Real.sqrt (2 * Real.pi))) := by
  rw [gHat, abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (Real.sqrt_nonneg _)
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (by positivity)

theorem filter_bound (β s ω x : ℝ) (p : Bool) :
    ‖hOm β s ω p x‖ ≤ Real.exp (-x/4) * Real.sqrt (β / (s * Real.sqrt (2 * Real.pi))) := by
  have A := gaussian_bound β s (ω-x/β)
  have B := gaussian_bound β s (ω+x/β)
  have A' := abs_le.mp A
  have B' := abs_le.mp B
  have a := sq_le_sq' A'.1 A'.2
  have b := sq_le_sq' B'.1 B'.2
  have h : ‖hOm β s ω p x‖^2 ≤ (Real.exp (-x/4) * Real.sqrt (β / (s * Real.sqrt (2 * Real.pi))))^2 := by
    rw [hOm_norm_square, mul_pow, ← Real.exp_nat_mul]
    have e : (2:ℝ)*(-x/4) = -x/2 := by ring
    norm_num only [Nat.cast_ofNat] at *
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith
  exact (abs_le_of_sq_le_sq' h (by positivity)).2

noncomputable def wPair (β s : ℝ) (f : ℝ → ℂ) (u v ω : ℝ) (p : Bool) : ℂ :=
  (wF β s f ω : ℂ) * (conj (hOm β s ω p (β*u)) * hOm β s ω p (β*v))

theorem wPair_integrable (f : ℝ → ℂ) (hf : IsKMSFilter f) {β : ℝ} (hβ : 0 < β) (s u v : ℝ)
    (p : Bool) : Integrable fun ω => wPair β s f u v ω p := by
  let B := fun x => Real.exp (-x/4) * Real.sqrt (β / (s * Real.sqrt (2 * Real.pi)))
  have hc := wF_continuous hf.1 β s
  apply ((wF_integrable f hf hβ s).mul_const (B (β*u) * B (β*v))).mono' (by
    unfold wPair hOm kOm gHat
    exact Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards [] with ω
  have hw := wF_nonneg β s f ω
  simp only [wPair, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw,
    Complex.norm_conj]
  apply mul_le_mul_of_nonneg_left _ hw
  exact mul_le_mul (filter_bound ..) (filter_bound ..) (norm_nonneg _) (by dsimp [B]; positivity)

theorem kernel_as_phase_average (f : ℝ → ℂ) (hf : IsKMSFilter f) {β s : ℝ} (hβ : 0 < β)
    (hs : 0 < s) (u v : ℝ) :
    (oftKernel β s f u v : ℂ) = (1/2:ℂ) *
      ∫ ω : ℝ, wPair β s f u v ω true + wPair β s f u v ω false := by
  let E := Real.exp (-(β*(u+v))/4)
  let G := fun ω => wF β s f ω * E * gHat β s (ω-u) * gHat β s (ω-v)
  have hc := wF_continuous hf.1 β s
  have hG : Integrable G := by
    let M := Real.sqrt (β / (s * Real.sqrt (2 * Real.pi)))
    apply ((wF_integrable f hf hβ s).mul_const (E*M*M)).mono' (by
      dsimp [G, E]
      unfold gHat
      exact Continuous.aestronglyMeasurable (by fun_prop))
    filter_upwards [] with ω
    have hw := wF_nonneg β s f ω
    simp only [G, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_of_nonneg (Real.exp_pos _).le, E]
    calc
      _ ≤ wF β s f ω * Real.exp (-(β*(u+v))/4) * M * M := by
        gcongr <;> exact gaussian_bound ..
      _ = _ := by ring
  have hfp (ω : ℝ) :
      wPair β s f u v ω true + wPair β s f u v ω false = ((G ω + G (-ω) : ℝ) : ℂ) := by
    simp only [wPair, ← mul_add, transfer_polarized, ← Complex.ofReal_mul]
    rw [show β*u/β=u by field_simp, show β*v/β=v by field_simp]
    congr 1
    dsimp [G,E]
    have ev (z : ℝ) : gHat β s (-ω-z) = gHat β s (ω+z) := by
      simp only [gHat, show -ω-z = -(ω+z) by ring, neg_sq]
    rw [wF_even hf.1, ev, ev]
    ring
  simp_rw [hfp]
  rw [integral_complex_ofReal, integral_add hG hG.comp_neg, integral_neg_eq_self,
    shifted_kernel f hβ hs]
  change ((∫ ω, G ω : ℝ) : ℂ) = _
  push_cast
  ring

theorem coherent_gain_spectral {H : Op n} (hH : H.IsHermitian) (β : ℝ) (h : ℝ → ℂ) (A : Op n) :
    sandwich (filtJump hH β h A) = ∑ u ∈ bohrFreqs hH, ∑ v ∈ bohrFreqs hH,
      (conj (h (β*u))*h (β*v)) • conjMap (bohrComp hH A u)ᴴ (bohrComp hH A v) := by
  classical
  ext1 X
  simp only [filtJump, sandwich, bohrFilter, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, conjMap,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  simp only [Complex.star_def, mul_comm (h _) (conj (h _))]

/-- A linear functional of the OFT generator of one jump is the `w_f`-weighted integral of the two
coherent generators. -/
theorem generator_integral (f : ℝ → ℂ) (hf : IsKMSFilter f) {H : Op n} (hH : H.IsHermitian)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (A : Op n) (Q : Module.End ℂ (Op n) →ₗ[ℂ] ℂ) :
    (Integrable fun ω => (wF β s f ω : ℂ) *
      (Q (LCK hH β (hOm β s ω true) A) + Q (LCK hH β (hOm β s ω false) A))) ∧
    Q (LFK hH β s f A) = (1/2:ℂ) * ∫ ω : ℝ, (wF β s f ω : ℂ) *
      (Q (LCK hH β (hOm β s ω true) A) + Q (LCK hH β (hOm β s ω false) A)) := by
  let P := Q.comp (genTMap hH β)
  let W := bohrFreqs hH
  let D := fun u v => P (conjMap (bohrComp hH A u)ᴴ (bohrComp hH A v))
  let K := fun u v ω => wPair β s f u v ω true + wPair β s f u v ω false
  have iK (u v : ℝ) : Integrable (fun ω => K u v ω * D u v) :=
    ((wPair_integrable f hf hβ s u v true).add (wPair_integrable f hf hβ s u v false)).mul_const _
  have calcQ (h : ℝ → ℂ) : Q (LCK hH β h A) = ∑ u ∈ W, ∑ v ∈ W, (conj (h (β*u))*h (β*v))*D u v := by
    change P (sandwich _) = _
    simp only [coherent_gain_spectral, map_sum, map_smul, smul_eq_mul, W, D]
  have integrand (ω : ℝ) : (wF β s f ω : ℂ) *
      (Q (LCK hH β (hOm β s ω true) A) + Q (LCK hH β (hOm β s ω false) A)) =
      ∑ u ∈ W, ∑ v ∈ W, K u v ω * D u v := by
    simp only [calcQ, ← Finset.sum_add_distrib, Finset.mul_sum, K, wPair, add_mul, mul_add,
      mul_assoc]
  simp_rw [integrand]
  constructor
  · exact integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => iK u v
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ fun v _ => iK u v)]
  simp_rw [integral_finsetSum _ (fun v _ => iK _ v), integral_mul_const]
  change P (transFK hH β s f A) = _
  simp only [transFK, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [kernel_as_phase_average f hf hβ hs, mul_assoc]

/-! ### The OFT Dirichlet form as a weighted integral of coherent Dirichlet forms -/

/-- The ℂ-linear functional `L ↦ ⟨X, −L[X]⟩_ρ`. -/
noncomputable def kmsQ (β : ℝ) (X : Op n) : Module.End ℂ (Op n) →ₗ[ℂ] ℂ where
  toFun L := kmsInner β X (-(L X))
  map_add' L M := by
    simp only [kmsInner, LinearMap.add_apply, neg_add, Matrix.mul_add, trace_add]
  map_smul' c L := by
    simp only [kmsInner, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, ← smul_neg,
      Matrix.mul_smul, trace_smul]

theorem kmsQ_re (β : ℝ) (X : Op n) (L : Module.End ℂ (Op n)) :
    (kmsQ β X L).re = dirichlet β L X := rfl

theorem family_integral (f : ℝ → ℂ) (hf : IsKMSFilter f) {H : Op n} (hH : H.IsHermitian)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) {A : Type} [Fintype A] (K : A → Op n)
    (Q : Module.End ℂ (Op n) →ₗ[ℂ] ℂ) :
    (Integrable fun ω => (wF β s f ω : ℂ) *
      (Q (LCh hH β (hOm β s ω true) K) + Q (LCh hH β (hOm β s ω false) K))) ∧
    Q (LFfam hH β s f K) = (1/2:ℂ) * ∫ ω : ℝ, (wF β s f ω : ℂ) *
      (Q (LCh hH β (hOm β s ω true) K) + Q (LCh hH β (hOm β s ω false) K)) := by
  have hint := fun a => (generator_integral f hf hH hβ hs (K a) Q).1
  have hsum (ω : ℝ) : (wF β s f ω : ℂ) *
      (Q (LCh hH β (hOm β s ω true) K) + Q (LCh hH β (hOm β s ω false) K)) =
      ∑ a, (wF β s f ω : ℂ) *
        (Q (LCK hH β (hOm β s ω true) (K a)) + Q (LCK hH β (hOm β s ω false) (K a))) := by
    simp only [LCh, map_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp_rw [hsum]
  refine ⟨integrable_finsetSum _ fun a _ => hint a, ?_⟩
  rw [integral_finsetSum _ fun a _ => hint a, Finset.mul_sum]
  simp only [LFfam, map_sum]
  exact Finset.sum_congr rfl fun a _ => (generator_integral f hf hH hβ hs (K a) Q).2

/-- `E_{F,σ}^f(X) = ½ ∫ w_f(ω) (E_C^{h_{ω,+}}(X) + E_C^{h_{ω,−}}(X)) dω`, with an integrable
integrand. -/
theorem dirichlet_LF_integral (f : ℝ → ℂ) (hf : IsKMSFilter f) {β s : ℝ} (hβ : 0 < β)
    (hs : 0 < s) (hn : 2 ≤ n) (X : Op n) :
    (Integrable fun ω => wF β s f ω * (dirichlet β (LC β (hOm β s ω true) n) X +
      dirichlet β (LC β (hOm β s ω false) n) X)) ∧
    dirichlet β (LF β s f n) X = (1/2) * ∫ ω : ℝ, wF β s f ω *
      (dirichlet β (LC β (hOm β s ω true) n) X + dirichlet β (LC β (hOm β s ω false) n) X) := by
  have hLC (ω : ℝ) (pm : Bool) :
      LCh (Hn_isHermitian n) β (hOm β s ω pm) (paulis n) = LC β (hOm β s ω pm) n :=
    LCh_eq β _ (lemma_20_corollary_5 _ (hOm_KMS β s ω pm) s hs β hβ.le n hn).1
  have hLF : LFfam (Hn_isHermitian n) β s f (paulis n) = LF β s f n :=
    LFfam_eq β s f (lemma_20_corollary_5 _ hf.1 s hs β hβ.le n hn).2.2.1
  obtain ⟨hi, he⟩ := family_integral f hf (Hn_isHermitian n) hβ hs (paulis n) (kmsQ β X)
  simp only [hLC, hLF] at hi he
  have hre (ω : ℝ) : RCLike.re ((wF β s f ω : ℂ) *
      (kmsQ β X (LC β (hOm β s ω true) n) + kmsQ β X (LC β (hOm β s ω false) n))) =
      wF β s f ω * (dirichlet β (LC β (hOm β s ω true) n) X +
        dirichlet β (LC β (hOm β s ω false) n) X) := by
    simp [kmsQ_re]
  refine ⟨?_, ?_⟩
  · simpa only [hre] using hi.re
  · rw [← kmsQ_re, he]
    have hhalf : ∀ z : ℂ, ((1/2 : ℂ) * z).re = 1/2 * z.re := fun z => by simp [Complex.mul_re]
    rw [hhalf]
    congr 1
    change RCLike.re (∫ ω : ℝ, (wF β s f ω : ℂ) *
      (kmsQ β X (LC β (hOm β s ω true) n) + kmsQ β X (LC β (hOm β s ω false) n))) = _
    rw [← integral_re hi]
    simp only [hre]

theorem coherent_nonneg (h : ℝ → ℂ) (hh : KMSRel h) {β : ℝ} (hβ : 0 < β) (hn : 2 ≤ n)
    (X : Op n) : 0 ≤ dirichlet β (LC β h n) X := by
  rw [(lemma_1 h hh n hn).1 β hβ X]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun α _ => ?_
  refine integral_nonneg fun t => mul_nonneg (kmsNormSq_nonneg β _) ?_
  have : 0 < Real.cosh (2 * Real.pi * t / β) := Real.cosh_pos _
  positivity

end OFTCompAux

open MFHeisGibbs OFTCompAux

theorem solution (f : ℝ → ℂ) (hf : IsKMSFilter f) (β : ℝ) (hβ : 0 < β) (s : ℝ)
    (hs : 0 < s) (n : ℕ) (hn : 2 ≤ n) (X : Op n) :
    0 ≤ dirichlet β (LF β s fM n) X ∧
      cStar f * dirichlet β (LF β s fM n) X ≤ dirichlet β (LF β s f n) X := by
  have hM : IsKMSFilter fM := by
    refine ⟨fM_KMS, fun ν => ?_, ?_⟩
    · unfold fM; split_ifs
      · simp
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by linarith)
    · have : ((fun ν => ‖fM ν‖ ^ 2) '' Set.Iic 0) = {1} := by
        ext y; simp only [Set.mem_image, Set.mem_Iic, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩; simp [fM, hx]
        · rintro rfl; exact ⟨0, le_rfl, by simp [fM]⟩
      rw [cStar, this, csInf_singleton]; norm_num
  obtain ⟨hiM, heM⟩ := dirichlet_LF_integral fM hM hβ hs hn X
  obtain ⟨hif, hef⟩ := dirichlet_LF_integral f hf hβ hs hn X
  have hE (ω : ℝ) : 0 ≤ dirichlet β (LC β (hOm β s ω true) n) X +
      dirichlet β (LC β (hOm β s ω false) n) X :=
    add_nonneg (coherent_nonneg _ (hOm_KMS β s ω true) hβ hn X)
      (coherent_nonneg _ (hOm_KMS β s ω false) hβ hn X)
  refine ⟨?_, ?_⟩
  · rw [heM]
    exact mul_nonneg (by norm_num) (integral_nonneg fun ω => mul_nonneg (wF_nonneg _ _ _ _) (hE ω))
  · rw [heM, hef, ← mul_assoc, mul_comm (cStar f), mul_assoc, ← integral_const_mul]
    refine mul_le_mul_of_nonneg_left (integral_mono (hiM.const_mul _) hif fun ω => ?_)
      (by norm_num)
    dsimp only
    rw [← mul_assoc, wF_fM]
    exact mul_le_mul_of_nonneg_right (cStar_wM_le f hf hβ.le s ω) (hE ω)
