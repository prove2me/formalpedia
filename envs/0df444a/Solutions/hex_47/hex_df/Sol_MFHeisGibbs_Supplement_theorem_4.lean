-- Prove2me | solution 1 for MFHeisGibbs.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:49:00.367595+00:00
-- url     : https://prove2.me/submissions/778800fe-096f-48c7-b2e4-424eda9429bd

/- Physical spectral-gap proof of arXiv:2607.21798 (Formal Papers, PaperLib and Tau Ceti, Apache 2.0). The mission model supplies the physical definitions. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_bc.hex_f1.Def_MFHeisGibbs_Supplement_GibbsH
import Definitions.hex_40.hex_c1.Def_MFHeisGibbs_Supplement_Transfer

noncomputable section
set_option maxHeartbeats 3200000

/-! phase.TransferFilters -/
section
open MFHeisGibbs MFHeisGibbs.Supplement
open scoped ComplexConjugate
namespace PhaseDiagram

private theorem phase_conj (pm : Bool) : conj (pmPhase pm) = -pmPhase pm := by
  cases pm <;> simp [pmPhase] <;> rw [map_ofNat]

private theorem kOm_reflect (β s ω x : ℝ) (pm : Bool) : conj (kOm β s ω pm (-x)) = kOm β s ω pm x := by
  simp only [kOm, map_mul, map_add, Complex.conj_ofReal, ← Complex.exp_conj, phase_conj, map_neg,
    neg_neg, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem transfer_filter_KMS (β s ω : ℝ) (pm : Bool) : KMSRel (hOm β s ω pm) := by
  refine ⟨?_,?_⟩
  · unfold hOm kOm gHat
    fun_prop
  · intro x
    simp only [hOm, map_mul, Complex.conj_ofReal, neg_neg, kOm_reflect, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add]
    rw [show -x / 2 + x / 4 = -x / 4 by ring]

theorem metropolis_weight {β : ℝ} (hβ : 0 ≤ β) (s ω : ℝ) :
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

theorem metropolis_weight_even {β : ℝ} (hβ : 0 ≤ β) (s ω : ℝ) : wM β s (-ω) = wM β s ω := by
  simp only [metropolis_weight hβ, abs_neg]


/-- The two phases remove the mixed term in the squared Gaussian filter. -/
theorem kOm_norm_square (β s ω x : ℝ) (pm : Bool) :
    ‖kOm β s ω pm x‖ ^ 2 = (gHat β s (ω - x / β) ^ 2 + gHat β s (ω + x / β) ^ 2) / 2 := by
  let a := gHat β s (ω - x / β)
  let b := gHat β s (ω + x / β)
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
  · simpa only [kOm, pmPhase, Bool.false_eq_true, ↓reduceIte, neg_neg, add_comm, a, b] using calc_norm b a
  · exact calc_norm a b

theorem hOm_norm_square (β s ω x : ℝ) (pm : Bool) :
    ‖hOm β s ω pm x‖ ^ 2 = Real.exp (-x / 2) *
      ((gHat β s (ω - x / β) ^ 2 + gHat β s (ω + x / β) ^ 2) / 2) := by
  rw [hOm, norm_mul, mul_pow, kOm_norm_square, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), pow_two, ← Real.exp_add]
  have h : -x / 4 + -x / 4 = -x / 2 := by ring
  rw [h]

end PhaseDiagram
end

/-! phase.TransferDecomposition -/
section
open MeasureTheory MFHeisGibbs MFHeisGibbs.Supplement
open scoped ComplexConjugate
namespace PhaseDiagram

private theorem positive_phase_kernel (β s ω x : ℝ) :
    kOm β s ω true x =
      (((gHat β s (ω-x/β)+gHat β s (ω+x/β))/2 : ℝ) : ℂ) +
       (((gHat β s (ω-x/β)-gHat β s (ω+x/β))/2 : ℝ) : ℂ) * Complex.I := by
  unfold kOm
  simp only [pmPhase, ↓reduceIte, mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  field_simp
  ring

private theorem negative_phase_kernel (β s ω x : ℝ) : kOm β s ω false x = conj (kOm β s ω true x) := by
  simp only [kOm, pmPhase, Bool.false_eq_true, ↓reduceIte, neg_neg, map_mul, map_add, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.conj_I, map_neg, neg_mul, neg_neg]

/-- Averaging the two complex phases cancels both cross terms, at each fixed pair of Bohr frequencies. -/
theorem transfer_polarized (β s ω x y : ℝ) :
    (conj (hOm β s ω true x) * hOm β s ω true y + conj (hOm β s ω false x) * hOm β s ω false y) =
    (((Real.exp (-(x+y)/4) * (gHat β s (ω-x/β) * gHat β s (ω-y/β) +
      gHat β s (ω+x/β) * gHat β s (ω+y/β))) : ℝ) : ℂ) := by
  have e : Real.exp (-(x+y)/4) = Real.exp (-x/4) * Real.exp (-y/4) := by rw [← Real.exp_add]; congr 1; ring
  simp only [hOm, negative_phase_kernel, positive_phase_kernel, e, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
  simp only [map_mul, map_add, map_div₀, map_sub, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_neg, neg_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Translating the original OFT variable recovers the weight of the symmetrized transfer filters. -/
theorem transfer_shifted_kernel {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (u v : ℝ) :
    oftKernel β s fM u v = ∫ ω : ℝ, wM β s ω * Real.exp (-(β*(u+v))/4) *
       gHat β s (ω-u) * gHat β s (ω-v) := by
  let c := -(s^2/(2*β))
  let G := fun ω => ‖fM (β*ω+s^2/2)‖^2 * gHat β s (ω-u) * gHat β s (ω-v)
  change (∫ ω : ℝ, G ω) = _
  rw [← integral_add_right_eq_self G c]
  apply integral_congr_ae
  filter_upwards [] with ω
  have arg : β*(ω+c)+s^2/2 = β*ω := by dsimp [c]; field_simp; ring
  simp only [G,arg,wM,gHat]
  let p := fun t : ℝ => -(β^2*t^2)/(4*s^2)
  have exponent : p (ω+c-u) + p (ω+c-v) = -s^2/8 + β*ω/2 + -(β*(u+v))/4 + p (ω-u) + p (ω-v) := by
    dsimp [c,p]; field_simp; ring
  have prod := congrArg Real.exp exponent
  simp only [Real.exp_add] at prod
  dsimp only [p] at prod
  linear_combination (‖fM (β*ω)‖^2 * (Real.sqrt (β/(s*Real.sqrt (2*Real.pi))))^2) * prod

end PhaseDiagram
end

/-! phase.TransferIntegral -/
section
open MFHeisGibbs MFHeisGibbs.Supplement MeasureTheory Real Set
open scoped ComplexConjugate
namespace PhaseDiagram

theorem weight_integrable {β : ℝ} (hβ : 0 < β) (s : ℝ) : Integrable (wM β s) := by
  have hi : Integrable (fun ω : ℝ => exp (-(β*|ω|)/2)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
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
  exact (hi.const_mul (exp (-s^2/8))).congr (ae_of_all _ fun ω => (metropolis_weight hβ.le s ω).symm)

private theorem gaussian_bound (β s z : ℝ) : |gHat β s z| ≤ √(β/(s*√(2*π))) := by
  rw [gHat, abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (sqrt_nonneg _)
  rw [exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)

private theorem filter_bound (β s ω x : ℝ) (p : Bool) :
    ‖hOm β s ω p x‖ ≤ exp (-x/4)*√(β/(s*√(2*π))) := by
  have A := gaussian_bound β s (ω-x/β)
  have B := gaussian_bound β s (ω+x/β)
  have A' := abs_le.mp A
  have B' := abs_le.mp B
  have a := sq_le_sq' A'.1 A'.2
  have b := sq_le_sq' B'.1 B'.2
  have h : ‖hOm β s ω p x‖^2 ≤ (exp (-x/4)*√(β/(s*√(2*π))))^2 := by
    rw [hOm_norm_square, mul_pow, ← Real.exp_nat_mul]
    have e : (2:ℝ)*(-x/4) = -x/2 := by ring
    norm_num only [Nat.cast_ofNat] at *
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith
  exact (abs_le_of_sq_le_sq' h (by positivity)).2

noncomputable def weightedFilterPair (β s u v ω : ℝ) (p : Bool) : ℂ :=
  (wM β s ω : ℂ) * (conj (hOm β s ω p (β*u)) * hOm β s ω p (β*v))

theorem weighted_pair_integrable {β : ℝ} (hβ : 0 < β) (s u v : ℝ) (p : Bool) :
    Integrable fun ω => weightedFilterPair β s u v ω p := by
  let B := fun x => exp (-x/4)*√(β/(s*√(2*π)))
  apply ((weight_integrable hβ s).mul_const (B (β*u)*B (β*v))).mono' (by
    unfold weightedFilterPair
    simp_rw [metropolis_weight hβ.le]
    unfold hOm kOm gHat
    fun_prop)
  filter_upwards [] with ω
  have hw : 0 ≤ wM β s ω := by rw [metropolis_weight hβ.le]; positivity
  simp only [weightedFilterPair, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, Complex.norm_conj]
  apply mul_le_mul_of_nonneg_left _ hw
  exact mul_le_mul (filter_bound ..) (filter_bound ..) (norm_nonneg _) (by dsimp [B]; positivity)

/-- The complete integrated scalar kernel, including off-diagonal pairs of frequencies. -/
theorem oft_kernel_as_phase_average {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (u v : ℝ) :
    (oftKernel β s fM u v : ℂ) = (1/2:ℂ) *
      ∫ ω : ℝ, weightedFilterPair β s u v ω true + weightedFilterPair β s u v ω false := by
  let E := exp (-(β*(u+v))/4)
  let G := fun ω => wM β s ω * E * gHat β s (ω-u) * gHat β s (ω-v)
  have hG : Integrable G := by
    let M := √(β/(s*√(2*π)))
    apply ((weight_integrable hβ s).mul_const (E*M*M)).mono' (by
      dsimp [G,E]
      simp_rw [metropolis_weight hβ.le]
      unfold gHat
      fun_prop)
    filter_upwards [] with ω
    have hw : 0 ≤ wM β s ω := by rw [metropolis_weight hβ.le]; positivity
    simp only [G, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_of_nonneg (exp_pos _).le, E]
    calc
      _ ≤ wM β s ω * exp (-(β*(u+v))/4) * M * M := by
        gcongr <;> exact gaussian_bound ..
      _ = _ := by ring
  have hf (ω : ℝ) :
      weightedFilterPair β s u v ω true + weightedFilterPair β s u v ω false = ((G ω + G (-ω) : ℝ) : ℂ) := by
    simp only [weightedFilterPair, ← mul_add, transfer_polarized, ← Complex.ofReal_mul]
    rw [show β*u/β=u by field_simp, show β*v/β=v by field_simp]
    congr 1
    dsimp [G,E]
    have ev (z : ℝ) : gHat β s (-ω-z) = gHat β s (ω+z) := by simp only [gHat, show -ω-z = -(ω+z) by ring, neg_sq]
    rw [metropolis_weight_even hβ.le, ev, ev]
    ring
  simp_rw [hf]
  rw [integral_complex_ofReal, integral_add hG hG.comp_neg, integral_neg_eq_self,
    transfer_shifted_kernel hβ hs]
  change ((∫ ω, G ω : ℝ) : ℂ) = _
  push_cast
  ring

end PhaseDiagram
end

/-! phase.TransferGenerator -/
section
open Matrix MFHeisGibbs MFHeisGibbs.Supplement MeasureTheory
open scoped ComplexConjugate
namespace PhaseDiagram

variable {n : ℕ} {H : Op n}

private noncomputable def bohrPart (hH : H.IsHermitian) (ξ : ℝ) : Op n →ₗ[ℂ] Op n where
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

private noncomputable def correctionMap (hH : H.IsHermitian) (β : ℝ) : Op n →ₗ[ℂ] Op n :=
  ∑ ξ ∈ bohrFreqs hH, ((Complex.I / 2) * (Real.tanh (β * ξ / 4) : ℂ)) • bohrPart hH ξ

private theorem correction_eval (hH : H.IsHermitian) (β : ℝ) (A : Op n) :
    correctionMap hH β A = cohCorr hH β A := by
  simp [correctionMap, cohCorr, bohrPart, LinearMap.sum_apply]

private theorem correction_add (hH : H.IsHermitian) (β : ℝ) (A B : Op n) :
    cohCorr hH β (A+B) = cohCorr hH β A + cohCorr hH β B := by
  simp only [← correction_eval hH β, map_add]

private theorem correction_smul (hH : H.IsHermitian) (β : ℝ) (r : ℂ) (A : Op n) :
    cohCorr hH β (r • A) = r • cohCorr hH β A := by
  simp only [← correction_eval hH β, map_smul]

/-- The correction term is linear in the gain map, for arbitrary Hermitian Hamiltonians. -/
noncomputable def correctedGeneratorMap (hH : H.IsHermitian) (β : ℝ) :
    Module.End ℂ (Op n) →ₗ[ℂ] Module.End ℂ (Op n) where
  toFun := genT hH β
  map_add' T U := by
    ext1 X
    simp only [genT, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, correction_add, add_mul, mul_add, smul_add]
    module
  map_smul' c T := by
    ext1 X
    simp only [genT, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, correction_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_comm c, RingHom.id_apply]

private theorem coherent_gain_spectral (hH : H.IsHermitian) (β : ℝ) (h : ℝ → ℂ) (A : Op n) :
    sandwich (filtJump hH β h A) = ∑ u ∈ bohrFreqs hH, ∑ v ∈ bohrFreqs hH,
      (conj (h (β*u))*h (β*v)) • conjMap (bohrComp hH A u)ᴴ (bohrComp hH A v) := by
  classical
  ext1 X
  simp only [filtJump, sandwich, bohrFilter, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, conjMap,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  simp only [Complex.star_def, mul_comm (h _) (conj (h _))]

/-- A linear measurement of the full corrected generator is the weighted integral of
the two coherent generators. Evaluating the KMS Dirichlet functional gives the comparison. -/
theorem corrected_generator_integrable_eq (hH : H.IsHermitian) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (A : Op n) (Q : Module.End ℂ (Op n) →ₗ[ℂ] ℂ) :
    (Integrable fun ω => (wM β s ω : ℂ) *
      (Q (LCK hH β (hOm β s ω true) A) + Q (LCK hH β (hOm β s ω false) A))) ∧
    Q (LFK hH β s fM A) = (1/2:ℂ) * ∫ ω : ℝ, (wM β s ω : ℂ) *
      (Q (LCK hH β (hOm β s ω true) A) + Q (LCK hH β (hOm β s ω false) A)) := by
  let P := Q.comp (correctedGeneratorMap hH β)
  let W := bohrFreqs hH
  let D := fun u v => P (conjMap (bohrComp hH A u)ᴴ (bohrComp hH A v))
  let K := fun u v ω => weightedFilterPair β s u v ω true + weightedFilterPair β s u v ω false
  have iK (u v : ℝ) : Integrable (fun ω => K u v ω * D u v) := by
    exact ((weighted_pair_integrable hβ s u v true).add (weighted_pair_integrable hβ s u v false)).mul_const _
  have calcQ (h : ℝ → ℂ) : Q (LCK hH β h A) = ∑ u ∈ W, ∑ v ∈ W, (conj (h (β*u))*h (β*v))*D u v := by
    change P (sandwich _) = _
    simp only [coherent_gain_spectral, map_sum, map_smul, smul_eq_mul, W, D]
  have integrand (ω : ℝ) : (wM β s ω : ℂ) * (Q (LCK hH β (hOm β s ω true) A) + Q (LCK hH β (hOm β s ω false) A)) =
      ∑ u ∈ W, ∑ v ∈ W, K u v ω * D u v := by
    simp only [calcQ, ← Finset.sum_add_distrib, Finset.mul_sum, K, weightedFilterPair, add_mul, mul_add,
      mul_assoc]
  simp_rw [integrand]
  constructor
  · exact integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => iK u v
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ fun v _ => iK u v)]
  simp_rw [integral_finsetSum _ (fun v _ => iK _ v), integral_mul_const]
  change P (transFK hH β s fM A) = _
  simp only [transFK, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [oft_kernel_as_phase_average hβ hs, mul_assoc]

theorem corrected_generator_integral (hH : H.IsHermitian) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (A : Op n) (Q : Module.End ℂ (Op n) →ₗ[ℂ] ℂ) :
    Q (LFK hH β s fM A) = (1/2:ℂ) * ∫ ω : ℝ, (wM β s ω : ℂ) *
      (Q (LCK hH β (hOm β s ω true) A) + Q (LCK hH β (hOm β s ω false) A)) :=
  (corrected_generator_integrable_eq hH hβ hs A Q).2

end PhaseDiagram
end

/-! GeneratorCoordinates -/
section
/-! Coordinate changes between the mission's eigendecomposition and the
spectral-calculus, energy-subtype formula used by the Formal Papers proof. -/

namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]

theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl

theorem bohrFrequencies_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    MFHeisGibbs.bohrFreqs hH =
      Finset.univ.image (fun p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH =>
        (p.1 : ℝ) - (p.2 : ℝ)) := by
  classical
  ext w
  simp only [MFHeisGibbs.bohrFreqs, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

theorem bohrComponent_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : Matrix d d ℂ) (w : ℝ) :
    MFHeisGibbs.bohrComp hH A w =
      ∑ p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH,
        if (p.1 : ℝ) - (p.2 : ℝ) = w then
          cfc (Set.indicator {(p.1 : ℝ)} (1 : ℝ → ℝ)) H * A *
            cfc (Set.indicator {(p.2 : ℝ)} (1 : ℝ → ℝ)) H else 0 := by
  classical
  let levels := MFHeisGibbs.specFinset hH
  let f (x y : ℝ) : Matrix d d ℂ :=
    if x - y = w then cfc (Set.indicator {x} (1 : ℝ → ℝ)) H * A *
      cfc (Set.indicator {y} (1 : ℝ → ℝ)) H else 0
  simp only [MFHeisGibbs.bohrComp, specProj_cfc, Fintype.sum_prod_type]
  change (∑ x ∈ levels, ∑ y ∈ levels, f x y) = ∑ x : levels, ∑ y : levels, f x y
  rw [Finset.sum_coe_sort levels (fun x : ℝ => ∑ y : levels, f x y)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort levels (f x)).symm

theorem daviesGen_action {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : k → Matrix d d ℂ)
    (β : ℝ) (X : Matrix d d ℂ) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A X =
      ∑ w ∈ MFHeisGibbs.bohrFreqs hH, (min 1 (Real.exp (-β * w)) : ℝ) •
        ∑ j, let B := MFHeisGibbs.bohrComp hH (A j) w
             Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B)) := by
  classical
  simp [DaviesMFHeis.daviesGen, DaviesMFHeis.metropolis, DaviesMFHeis.dissipator,
    LinearMap.sum_apply, mul_assoc, neg_mul, Complex.coe_smul]

end HeisenbergPort
end

/-! Papers.arxiv_2607_21798.EnergyNormalization -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Energy conventions in the mean-field Heisenberg model

The energies in Appendix A.3.3 refer to the Hamiltonian in Eq. (1.1). Section 2
uses a shifted and rescaled energy. The following identities compare their Gibbs
weights and the Metropolis factors in Definition 2.5 on common spin sectors.
-/

namespace Papers.arxiv_2607_21798

section

/-- Energy in a spin-`s` sector from the last display of Appendix A.3.3. -/
noncomputable def pairEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  3 / 8 - s * (s + 1) / (2 * (n : ℕ))

/-- Shifted and rescaled energy in Proposition 2.3 and Remark 2.4. -/
noncomputable def workingEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  -(s * (s + 1)) / (n : ℕ)

/-- Formula for the working sector energy. -/
theorem workingEnergy_def (n : ℕ+) (s : ℝ) :
    workingEnergy n s = -(s * (s + 1)) / (n : ℕ) := rfl

/-- Working energy gap between adjacent spin sectors. -/
theorem workingEnergy_sub_succ (n : ℕ+) (s : ℝ) :
    workingEnergy n s - workingEnergy n (s + 1) = 2 * (s + 1) / (n : ℕ) := by
  simp only [workingEnergy]
  ring

/-- Exact relation between the sector energy conventions. -/
theorem pairEnergy_eq (n : ℕ+) (s : ℝ) :
    pairEnergy n s = 3 / 8 + workingEnergy n s / 2 := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  unfold pairEnergy workingEnergy
  field_simp
  ring

/-- The additive shift disappears from a Bohr frequency. -/
theorem pairEnergy_sub (n : ℕ+) (s t : ℝ) :
    pairEnergy n s - pairEnergy n t = (workingEnergy n s - workingEnergy n t) / 2 := by
  rw [pairEnergy_eq, pairEnergy_eq]
  ring

/-- The unnormalized Gibbs weights differ by a sector-independent factor at matched temperatures. -/
theorem pairEnergy_boltzmann (n : ℕ+) (β s : ℝ) :
    Real.exp (-β * pairEnergy n s) =
      Real.exp (-β * (3 / 8)) * Real.exp (-(β / 2) * workingEnergy n s) := by
  rw [← Real.exp_add, pairEnergy_eq]
  congr 1
  ring

/-- Equality of each Metropolis coefficient after matching the inverse temperatures. -/
theorem pairEnergy_metropolis (n : ℕ+) (β s t : ℝ) :
    min 1 (Real.exp (-β * (pairEnergy n s - pairEnergy n t))) =
      min 1 (Real.exp (-(β / 2) * (workingEnergy n s - workingEnergy n t))) := by
  rw [pairEnergy_sub]
  ring_nf

/-- For two qubits the spin-zero to spin-one level spacing distinguishes the conventions. -/
theorem two_qubit_level_spacings :
    pairEnergy 2 0 - pairEnergy 2 1 = 1 / 2 ∧ workingEnergy 2 0 - workingEnergy 2 1 = 1 := by
  norm_num [pairEnergy, workingEnergy]

end

end Papers.arxiv_2607_21798
end

/-! Papers.arxiv_2607_21798.SpinBohr -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Bohr components under the two Hamiltonian conventions

The calculations use the same spin-space projectors on both sides, as in Proposition 2.3
and Appendix A.3.3. They apply to any family of matrices assigned to those sectors. In
particular, the regrouping of degenerate Bohr frequencies does not require a simple spectrum.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]

/-- Distinct differences of sector energies. An ordered pair indexes target then source. -/
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)

/-- The component of a jump at a given Bohr frequency in a spin-sector decomposition. -/
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0

/-- Definition 2.5 evaluated using sector energies and projectors, including the loss term. -/
noncomputable def sectorDavies (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ ω ∈ sectorFrequencies energy, (min 1 (Real.exp (-β * ω)) : ℝ) •
    ∑ k, let B := sectorComponent energy P (J k) ω
         Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B))

/-- Passing to Eq. (1.1) halves the set of distinct working frequencies bijectively. -/
theorem sectorFrequencies_pair (n : ℕ+) (s : ι → ℝ) :
    sectorFrequencies (pairEnergy n ∘ s) =
      (sectorFrequencies (workingEnergy n ∘ s)).image (· / 2) := by
  unfold sectorFrequencies
  rw [Finset.image_image]
  apply Finset.image_congr
  intro p _
  exact pairEnergy_sub n _ _

/-- The jumps have identical components at corresponding frequencies. -/
theorem sectorComponent_pair (n : ℕ+) (s : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) :
    sectorComponent (pairEnergy n ∘ s) P J (ω / 2) =
      sectorComponent (workingEnergy n ∘ s) P J ω := by
  have half_eq (x y : ℝ) : x / 2 = y / 2 ↔ x = y := by constructor <;> intro h <;> linarith
  simp only [sectorComponent, Function.comp_apply, pairEnergy_sub, half_eq]

/-- With the common spectral projectors, Eq. (1.1) at `β` and the working Hamiltonian at
`β/2` give exactly the same Heisenberg-picture Davies map on each observable. -/
theorem sectorDavies_pair (n : ℕ+) (s : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    sectorDavies (pairEnergy n ∘ s) P J β X =
      sectorDavies (workingEnergy n ∘ s) P J (β / 2) X := by
  unfold sectorDavies
  rw [sectorFrequencies_pair, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro ω _
    simp only [sectorComponent_pair, show -β * (ω / 2) = -(β / 2) * ω by ring]
  · intro x _ y _ h
    linarith [show x / 2 = y / 2 from h]

/-- Frequency filtering is complex-linear in the jump operator. -/
theorem sectorComponent_sum_smul (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (z : a → ℂ) (J : a → Matrix d d ℂ) (ω : ℝ) :
    sectorComponent energy P (∑ k, z k • J k) ω =
      ∑ k, z k • sectorComponent energy P (J k) ω := by
  classical
  simp only [sectorComponent, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : energy p.1 - energy p.2 = ω
  · simp [hp, Finset.mul_sum, Finset.sum_mul]
  · simp [hp]

private theorem sandwich_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (J : a → Matrix d d ℂ) (X : Matrix d d ℂ) :
    ∑ k, (∑ b, U k b • J b)ᴴ * X * (∑ b, U k b • J b) = ∑ b, (J b)ᴴ * X * J b := by
  classical
  have hU (b c : a) : ∑ k, U k b * (starRingEnd ℂ) (U k c) = if c = b then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose, mul_comm] using
      congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) c) b
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
    Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  calc
    _ = ∑ c, (if c = b then (1 : ℂ) else 0) • ((J c)ᴴ * X * J b) := by
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (fun z : ℂ ↦ z • ((J c)ᴴ * X * J b)) (hU b c)
    _ = _ := by simp [ite_smul]

/-- Lemma E.1. A unitary rotation of the jump labels preserves the full Davies generator. -/
theorem sectorDavies_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (energy : ι → ℝ) (P : ι → Matrix d d ℂ) (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    sectorDavies energy P (fun k ↦ ∑ b, U k b • J b) β X = sectorDavies energy P J β X := by
  classical
  unfold sectorDavies
  apply Finset.sum_congr rfl
  intro ω _
  apply congrArg (fun M : Matrix d d ℂ ↦ (min 1 (Real.exp (-β * ω)) : ℝ) • M)
  simp only [sectorComponent_sum_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  let T := fun b ↦ sectorComponent energy P (J b) ω
  have h := sandwich_unitary U T (1 : Matrix d d ℂ)
  simp only [mul_one] at h
  have hx := sandwich_unitary U T X
  exact congrArg₂ (· - ·) hx
    (congrArg (fun M : Matrix d d ℂ ↦ (1 / 2 : ℂ) • (M * X + X * M)) h)

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesSymmetry -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Covariance of the frequency-resolved Davies generator

Appendix B, Proposition B.2, expands the gain term through the unfiltered jump twirl.
This argument keeps all ordered pairs at a given frequency, including resonances.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]

private abbrev Papers_arxiv_2607_21798_DaviesSymmetry_Mat (d : Type*) := Matrix d d ℂ

private theorem gain_expansion (E : ι → ℝ) (P : ι → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (J : a → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d)
    (ω : ℝ) (X : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) :
    let D := (Finset.univ : Finset (ι × ι)).filter (fun p ↦ E p.1 - E p.2 = ω)
    ∑ k, (sectorComponent E P (J k) ω)ᴴ * X * sectorComponent E P (J k) ω =
      ∑ q ∈ D, ∑ p ∈ D, (P p.2)ᴴ * (∑ k, (J k)ᴴ * ((P p.1)ᴴ * X * P q.1) * J k) * P q.2 := by
  classical
  intro D
  have hc (k : a) : sectorComponent E P (J k) ω = ∑ p ∈ D, P p.1 * J k * P p.2 := by
    simp only [D, Finset.sum_filter, sectorComponent]
  simp only [hc, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]

private theorem gain_covariant (φ : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d ≃⋆ₐ[ℂ] Papers_arxiv_2607_21798_DaviesSymmetry_Mat d)
    (E : ι → ℝ) (P : ι → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (J : a → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (hP : ∀ i, φ (P i) = P i)
    (hT : ∀ Y : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d, φ (∑ k, (J k)ᴴ * Y * J k) = ∑ k, (J k)ᴴ * φ Y * J k)
    (ω : ℝ) (X : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) :
    φ (∑ k, (sectorComponent E P (J k) ω)ᴴ * X * sectorComponent E P (J k) ω) =
      ∑ k, (sectorComponent E P (J k) ω)ᴴ * φ X * sectorComponent E P (J k) ω := by
  have hpstar (i : ι) : φ (P i)ᴴ = (P i)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star, hP]
  rw [gain_expansion, gain_expansion, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_mul, hP, hpstar, hT]

/-- Proposition B.2 in a common spectral resolution. If conjugation fixes each sector projector
and commutes with the jump twirl, it commutes with every term of the Davies generator. -/
theorem sectorDavies_covariant (φ : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix d d ℂ)
    (E : ι → ℝ) (P : ι → Matrix d d ℂ) (J : a → Matrix d d ℂ)
    (hP : ∀ i, φ (P i) = P i)
    (hT : ∀ Y : Matrix d d ℂ, φ (∑ k, (J k)ᴴ * Y * J k) = ∑ k, (J k)ᴴ * φ Y * J k)
    (β : ℝ) (X : Matrix d d ℂ) :
    φ (sectorDavies E P J β X) = sectorDavies E P J β (φ X) := by
  classical
  unfold sectorDavies
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have hgain := gain_covariant φ E P J hP hT ω X
  have hloss := gain_covariant φ E P J hP hT ω 1
  simp only [map_one, mul_one] at hloss
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [← algebraMap_smul ℂ (min 1 (Real.exp (-β * ω))), map_smul]
  simp only [map_sub, map_smul, map_add, map_mul, hgain, hloss, algebraMap_smul]

end Papers.arxiv_2607_21798
end
end

/-! variational.SpectralCalculus -/
section
/-
Includes results of the Tau Ceti contributors, Copyright (c) 2026, and PaperLib.
Released under the Apache 2.0 license.
-/
/-! # Spectral projector facts needed by the finite Davies generator

The trace and functional-calculus multiplication formulas are from TauCeti's
`Analysis.Matrix.FunctionalCalculus`. Projector absorption and resolution of
the identity are from PaperLib's `Analysis.Matrix.MatrixPinching.Pinching`.
-/

section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

theorem IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]

/-- Multiplying the functional calculus by its Hermitian matrix on the right multiplies the
scalar function by the identity. -/
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]

theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl

end Matrix

namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- Spectral projector $P_A(\mu) = \mathbf{1}_{\{\mu\}}(A)$ of a square matrix $A$ onto its
$\mu$-eigenspace, defined via the real continuous functional calculus. When $A$ is not Hermitian or
$\mu \notin \mathrm{spec}_{\mathbb{R}}(A)$, this evaluates to $0$. -/
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A

/-- Definitional unfolding of `PaperLib.Matrix.eigenspaceProj` via `cfc`. -/
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl

/-- Spectral projections are Hermitian. -/
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian

/-- Conjugate-transpose invariance $(P_A(\mu))^* = P_A(\mu)$ of the spectral projector. -/
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq

/-- If $X$ commutes with $A$, then $X$ commutes with every spectral projector $P_A(\mu)$. -/
theorem commute_eigenspaceProj_of_commute {A X : Matrix d d 𝕜} (hX : Commute A X) (μ : ℝ) :
    Commute (eigenspaceProj A μ) X :=
  hX.cfc_real _

/-- Left eigenvalue absorption $A P_A(\mu) = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.mul_cfc, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Right eigenvalue absorption $P_A(\mu) A = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Every Hermitian matrix $A$ commutes with its spectral projectors $P_A(\mu)$. -/
theorem IsHermitian.commute_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    Commute A (eigenspaceProj A μ) := by
  rw [commute_iff_eq, IsHermitian.mul_eigenspaceProj hA, IsHermitian.eigenspaceProj_mul hA]

/-- Resolution of the identity over any finite superset $s \supseteq \mathrm{spec}_{\mathbb{R}}(A)$
for a Hermitian matrix $A$. -/
theorem IsHermitian.sum_eigenspaceProj_of_subset_spectrum {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {s : Finset ℝ} (hs : spectrum ℝ A ⊆ ↑s) :
    ∑ μ ∈ s, eigenspaceProj A μ = 1 := by
  simp only [eigenspaceProj_def]
  rw [← cfc_sum (fun μ ↦ Set.indicator {μ} (1 : ℝ → ℝ)) A s
      (fun μ _ ↦ A.finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro μ _ hμx
    exact Set.indicator_of_notMem (by simp [hμx.symm]) 1
  · intro hx'
    exact False.elim (hx' (hs hx))

end PaperLib.Matrix
end
end

/-! Papers.arxiv_2607_21798.DaviesGenerator -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The Davies generator of a Hermitian matrix

The finite set of distinct energies and the canonical spectral projections implement
Definition 2.5 without any choice of basis within a degenerate eigenspace.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]

/-- The set of distinct energies of a Hamiltonian. -/
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues

/-- The energy labels used in the frequency sum are precisely the real spectrum. -/
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]

/-- The spectral projections in Definition 2.5 resolve the identity. -/
theorem sum_energyLevel_projectors (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    ∑ μ ∈ energyLevels H hH, PaperLib.Matrix.eigenspaceProj H μ = 1 :=
  PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH
    (energyLevels_eq_spectrum H hH).ge

/-- The Heisenberg-picture Davies generator with the Metropolis rates specified in Section 2. -/
noncomputable def hamiltonianDavies (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorDavies (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H (μ : ℝ)) J β X

/-- The Davies generator as a complex-linear operator on observables. -/
noncomputable def daviesLinearMap (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun := hamiltonianDavies H hH J β
  map_add' X Y := by
    unfold hamiltonianDavies sectorDavies
    simp only [mul_add, add_mul, smul_add, add_add_add_comm, add_sub_add_comm,
      Finset.sum_add_distrib]
  map_smul' c X := by
    unfold hamiltonianDavies sectorDavies
    simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm _ c,
      ← smul_sub, Finset.smul_sum]

/-- Evaluation of the linear operator reproduces the frequency sum in Definition 2.5. -/
theorem daviesLinearMap_apply (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    daviesLinearMap H hH J β X = hamiltonianDavies H hH J β X := by
  unfold daviesLinearMap
  rfl

/-- The identity observable is fixed under the time evolution generated by Definition 2.5. -/
theorem hamiltonianDavies_one (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : hamiltonianDavies H hH J β 1 = 0 := by
  have h (B : Matrix d d ℂ) :
      Bᴴ * 1 * B - (1 / 2 : ℂ) • (Bᴴ * B * 1 + 1 * (Bᴴ * B)) = 0 := by
    rw [mul_one, mul_one, one_mul, ← two_smul ℂ, smul_smul]
    norm_num
  simp only [hamiltonianDavies, sectorDavies, h, Finset.sum_const_zero, smul_zero]

/-- At a zero Hamiltonian all jumps have the single frequency zero. -/
theorem hamiltonianDavies_zero_hamiltonian [Nonempty d] (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    hamiltonianDavies 0 Matrix.isHermitian_zero J β X =
      ∑ k, ((J k)ᴴ * X * J k - (1 / 2 : ℂ) • ((J k)ᴴ * J k * X + X * ((J k)ᴴ * J k))) := by
  classical
  have hE : energyLevels (0 : Matrix d d ℂ) Matrix.isHermitian_zero = {0} := by
    rw [energyLevels, (Matrix.isHermitian_zero (n := d) (α := ℂ)).eigenvalues_eq_zero_iff.mpr rfl]
    exact Finset.image_const Finset.univ_nonempty 0
  have hP : PaperLib.Matrix.eigenspaceProj (0 : Matrix d d ℂ) 0 = 1 := by
    simpa [hE] using sum_energyLevel_projectors (0 : Matrix d d ℂ) Matrix.isHermitian_zero
  unfold hamiltonianDavies sectorDavies
  rw [hE]
  have hz (x : ({0} : Finset ℝ)) : (x : ℝ) = 0 := Finset.mem_singleton.mp x.property
  let _ : Unique ({0} : Finset ℝ) :=
    { default := ⟨0, Finset.mem_singleton_self 0⟩, uniq := fun x ↦ Subtype.ext (hz x) }
  have hf : sectorFrequencies (fun x : ({0} : Finset ℝ) ↦ (x : ℝ)) = {0} := by
    simp only [sectorFrequencies, hz, sub_self, Finset.image_const Finset.univ_nonempty]
  have hc (B : Matrix d d ℂ) : sectorComponent (fun x : ({0} : Finset ℝ) ↦ (x : ℝ))
      (fun x ↦ PaperLib.Matrix.eigenspaceProj (0 : Matrix d d ℂ) x.val) B 0 = B := by
    simp [sectorComponent, hz, hP]
  rw [hf, Finset.sum_singleton]
  simp only [hc, mul_zero, Real.exp_zero, min_self, one_smul]

/-- Lemma E.1 for the actual spectral resolution of an arbitrary Hermitian Hamiltonian. -/
theorem hamiltonianDavies_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    hamiltonianDavies H hH (fun k ↦ ∑ b, U k b • J b) β X = hamiltonianDavies H hH J β X :=
  sectorDavies_unitary U _ _ _ _ _

/-- Proposition B.2. Each unitary symmetry of the Hamiltonian and the jump twirl intertwines
its Davies map. Applying the statement to each representative gives the group version. -/
theorem hamiltonianDavies_covariant (U : Matrix.unitaryGroup d ℂ) (H : Matrix d d ℂ)
    (hH : H.IsHermitian) (J : a → Matrix d d ℂ) (β : ℝ) (hU : Commute H U.val)
    (hT : ∀ Y : Matrix d d ℂ,
      U.val * (∑ k, (J k)ᴴ * Y * J k) * U.valᴴ = ∑ k, (J k)ᴴ * (U.val * Y * U.valᴴ) * J k)
    (X : Matrix d d ℂ) :
    U.val * hamiltonianDavies H hH J β X * U.valᴴ =
      hamiltonianDavies H hH J β (U.val * X * U.valᴴ) := by
  unfold hamiltonianDavies
  apply sectorDavies_covariant (Unitary.conjStarAlgAut ℂ _ U) _ _ _ _ hT
  intro μ
  change U.val * PaperLib.Matrix.eigenspaceProj H (μ : ℝ) * U.valᴴ = _
  rw [← (PaperLib.Matrix.commute_eigenspaceProj_of_commute hU (μ : ℝ)).eq, mul_assoc]
  have hu : U.val * U.valᴴ = 1 := U.property.2
  rw [hu, mul_one]

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.ThermalBohr -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Gibbs weights and Bohr components

The positive exponential of the Hamiltonian weights the KMS pairing. Frequency filtering
preserves the modular commutation law even if several pairs of energies have the same gap.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

/-- The unnormalized positive Gibbs weight obtained by real functional calculus. -/
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H

/-- The trace partition function, counting energy multiplicities. -/
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re

/-- The normalized Gibbs density at inverse temperature β. -/
noncomputable def thermalDensity (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  (thermalPartition H β)⁻¹ • thermalWeight H β

/-- The KMS pairing with the Gibbs state. The two half weights together supply one
partition function in the denominator. -/
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β

/-- A positive-size Hilbert space has strictly positive partition function. -/
theorem thermalPartition_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < thermalPartition H β := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change 0 < (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Hermiticity of the Gibbs weight. -/
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)

/-- Thermal weights add their inverse temperatures under multiplication. -/
theorem thermalWeight_mul (H : Matrix d d ℂ) (β γ : ℝ) :
    thermalWeight H β * thermalWeight H γ = thermalWeight H (β + γ) := by
  unfold thermalWeight
  rw [← cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

private theorem thermalWeight_mul_projector (H : Matrix d d ℂ) (β μ : ℝ) :
    thermalWeight H β * PaperLib.Matrix.eigenspaceProj H μ =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  rw [thermalWeight, PaperLib.Matrix.eigenspaceProj_def, ← cfc_mul _ _ H
    (H.finite_real_spectrum.continuousOn _) (H.finite_real_spectrum.continuousOn _),
    ← cfc_const_mul _ _ H (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  by_cases hx : x = μ <;> simp [hx]

private theorem projector_mul_thermalWeight (H : Matrix d d ℂ) (β μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj H μ * thermalWeight H β =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  have h := congrArg Matrix.conjTranspose (thermalWeight_mul_projector H β μ)
  simpa only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H β).eq,
    PaperLib.Matrix.eigenspaceProj_conjTranspose, Matrix.conjTranspose_smul,
    star_trivial] using h

/-- In a Bohr component the left and right energy differ by exactly ω. -/
theorem thermalWeight_mul_component (H : Matrix d d ℂ) (hH : H.IsHermitian) (β ω : ℝ)
    (J : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    thermalWeight H β * sectorComponent E P J ω =
      Real.exp (-β * ω) • (sectorComponent E P J ω * thermalWeight H β) := by
  intro E P
  unfold sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · change (p.1 : ℝ) - (p.2 : ℝ) = ω at h
    simp only [P, ← mul_assoc, thermalWeight_mul_projector, Matrix.smul_mul]
    rw [mul_assoc _ _ (thermalWeight H β), projector_mul_thermalWeight, Matrix.mul_smul, smul_smul]
    rw [← Real.exp_add, ← h]
    congr 2
    ring
  · simp

/-- Negation preserves the finite set of Bohr frequencies. -/
theorem neg_mem_sectorFrequencies (E : ι → ℝ) (ω : ℝ) :
    -ω ∈ sectorFrequencies E ↔ ω ∈ sectorFrequencies E := by
  classical
  simp only [sectorFrequencies, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨⟨x, y⟩, h⟩ <;> refine ⟨(y, x), ?_⟩ <;> dsimp at * <;> linarith

omit [DecidableEq d] in
/-- Taking an adjoint reverses the energy difference in a filtered jump. -/
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.BohrOrthogonality -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Orthogonal frequency decomposition

Frequency components add back to the original observable and are mutually orthogonal in
the thermal KMS pairing. These facts refer to the whole component at each distinct frequency.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Frequency projection for an arbitrary observable, using the full Hamiltonian eigenspaces. -/
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω

/-- All distinct differences between energy levels of a Hermitian Hamiltonian. -/
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))

/-- The sum of all Bohr components is the original operator. -/
theorem sum_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (X : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, bohrComponent H hH ω X = X := by
  classical
  let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
  let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
  have hmem (p : energyLevels H hH × energyLevels H hH) :
      E p.1 - E p.2 ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have hsum : ∑ μ, P μ = 1 := by
    rw [Finset.sum_coe_sort]
    exact sum_energyLevel_projectors H hH
  change ∑ ω ∈ sectorFrequencies E, ∑ p : energyLevels H hH × energyLevels H hH,
    (if E p.1 - E p.2 = ω then P p.1 * X * P p.2 else 0) = X
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, hmem, ite_true, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]

/-- Filtering an observable at frequency ω produces an eigenoperator of the commutator
with H, with eigenvalue ω. -/
theorem hamiltonian_commutator_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (ω : ℝ) (X : Matrix d d ℂ) :
    H * bohrComponent H hH ω X - bohrComponent H hH ω X * H = ω • bohrComponent H hH ω X := by
  unfold bohrComponent sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · rw [← mul_assoc, ← mul_assoc, PaperLib.Matrix.IsHermitian.mul_eigenspaceProj hH,
      mul_assoc _ _ H, PaperLib.Matrix.IsHermitian.eigenspaceProj_mul hH]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    exact congrArg (· • _) (by exact_mod_cast h : ((p.1 : ℝ) : ℂ) - ((p.2 : ℝ) : ℂ) = (ω : ℂ))
  · simp

private theorem kms_commutator_symm (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    gibbsKMS H β (H * X - X * H) Y = gibbsKMS H β X (H * Y - Y * H) := by
  let R := thermalWeight H (β / 2)
  have hc : Commute R H := by
    unfold R thermalWeight
    exact (Commute.refl H).cfc_real _
  unfold gibbsKMS
  congr 1
  change (R * (H * X - X * H)ᴴ * R * Y).trace = (R * Xᴴ * R * (H * Y - Y * H)).trace
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq, mul_sub, sub_mul,
    Matrix.trace_sub, mul_assoc]
  congr 1
  · rw [← mul_assoc H R, ← hc.eq, mul_assoc]
  · calc
      _ = (H * (R * (Xᴴ * (R * Y)))).trace := by
        rw [← mul_assoc R H, hc.eq, mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm H]; simp only [mul_assoc]

/-- Eigenspaces of the Hamiltonian commutator at distinct frequencies are KMS orthogonal. -/
theorem gibbsKMS_orthogonal_of_commutator (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    {ω ν : ℝ} (hne : ω ≠ ν) (X Y : Matrix d d ℂ)
    (hX : H * X - X * H = ω • X) (hY : H * Y - Y * H = ν • Y) :
    gibbsKMS H β X Y = 0 := by
  have h := kms_commutator_symm H hH β X Y
  rw [hX, hY] at h
  let g := gibbsKMS H β X Y
  have hh : (ω : ℂ) * g = (ν : ℂ) * g := by
    simpa only [g, gibbsKMS, Matrix.conjTranspose_smul, star_trivial, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_div_assoc] using h
  exact (mul_eq_zero.mp (show ((ω : ℂ) - ν) * g = 0 by rw [sub_mul, hh, sub_self])).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

/-- Different Bohr frequencies are perpendicular in the physical KMS inner product. -/
theorem gibbsKMS_bohrComponent_orthogonal (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    {ω ν : ℝ} (hne : ω ≠ ν) (X Y : Matrix d d ℂ) :
    gibbsKMS H β (bohrComponent H hH ω X) (bohrComponent H hH ν Y) = 0 :=
  gibbsKMS_orthogonal_of_commutator H hH β hne _ _
    (hamiltonian_commutator_bohrComponent ..) (hamiltonian_commutator_bohrComponent ..)

/-- The weighted sum of square norms with unit weights is the original KMS square norm. -/
theorem gibbsKMS_bohrComponent_sum (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, gibbsKMS H β (bohrComponent H hH ω X) (bohrComponent H hH ω Y) =
      gibbsKMS H β X Y := by
  classical
  conv_rhs => rw [← sum_bohrComponent H hH X, ← sum_bohrComponent H hH Y]
  simp only [gibbsKMS, Matrix.conjTranspose_sum, Finset.mul_sum, Finset.sum_mul,
    Matrix.trace_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω hω
  symm
  apply Finset.sum_eq_single ω
  · intro ν _ hne
    exact gibbsKMS_bohrComponent_orthogonal H hH β hne.symm X Y
  · exact fun h ↦ (h hω).elim

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesDivergence -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The adjoint-pairing condition in Lemma 2.6

Left and right multiplication have different KMS adjoints on a frequency component.
Relabeling the second contribution pairs the jump with its adjoint at the opposite
frequency. This is the step that requires symmetry of the jump data.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d : Type*} [Fintype d]

private abbrev Papers_arxiv_2607_21798_DaviesDivergence_Mat (d : Type*) := Matrix d d ℂ

private def sandwichTrace (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (R * Xᴴ * R * Y).trace

private theorem sandwichTrace_sub_left (R X Y Z : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    sandwichTrace R (X - Y) Z = sandwichTrace R X Z - sandwichTrace R Y Z := by
  simp only [sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]

private theorem sandwichTrace_left (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    sandwichTrace R (B * X) Y = (r : ℂ) * sandwichTrace R X (Bᴴ * Y) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]

private theorem sandwichTrace_right (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (t : ℝ)
    (h : R * Bᴴ = t • (Bᴴ * R)) :
    sandwichTrace R (X * B) Y = (t : ℂ) * sandwichTrace R X (Y * Bᴴ) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul, ← mul_assoc R Bᴴ, h]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ]
  simp only [mul_assoc]

private noncomputable def rate (β ω : ℝ) : ℝ := min 1 (Real.exp (-β * ω))
private noncomputable def evenRate (β ω : ℝ) : ℝ := Real.exp (-β * |ω| / 2)

private theorem rate_factor {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (-β * ω / 2) = rate β ω := by
  unfold evenRate rate
  rcases le_total 0 ω with hω | hω
  · rw [abs_of_nonneg hω, ← Real.exp_add,
      min_eq_right (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hω))]
    congr 1
    ring
  · rw [abs_of_nonpos hω, ← Real.exp_add,
      min_eq_left (Real.one_le_exp_iff.mpr
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hβ) hω))]
    convert Real.exp_zero using 2; ring

private theorem rate_factor_reverse {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (β * ω / 2) = rate β (-ω) := by
  simpa [evenRate] using rate_factor hβ (-ω)

private def forwardTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := Bᴴ * (B * Y - Y * B)
private def reverseTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (Y * B - B * Y) * Bᴴ

private theorem trace_adjoint_pair (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β ω : ℝ} (hβ : 0 ≤ β)
    (hl : Bᴴ * R = Real.exp (-β * ω / 2) • (R * Bᴴ))
    (hr : R * Bᴴ = Real.exp (β * ω / 2) • (Bᴴ * R)) :
    (evenRate β ω : ℂ) * sandwichTrace R (B * X - X * B) (B * Y - Y * B) =
      (rate β ω : ℂ) * sandwichTrace R X (forwardTerm B Y) +
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm B Y) := by
  rw [sandwichTrace_sub_left, sandwichTrace_left _ _ _ _ _ hl,
    sandwichTrace_right _ _ _ _ _ hr, mul_sub, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, rate_factor hβ, rate_factor_reverse hβ]
  unfold forwardTerm reverseTerm sandwichTrace
  rw [show Y * B - B * Y = -(B * Y - Y * B) by abel, neg_mul, mul_neg, Matrix.trace_neg, mul_neg]
  rfl

private theorem trace_forward_add_reverse (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    sandwichTrace R X (forwardTerm B Y) + sandwichTrace R X (reverseTerm Bᴴ Y) =
      -2 * sandwichTrace R X
        (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
  have h : forwardTerm B Y + reverseTerm Bᴴ Y =
      (-2 : ℂ) • (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
    simp only [forwardTerm, reverseTerm, Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      mul_assoc, smul_sub, smul_smul]
    module
  unfold sandwichTrace
  rw [← Matrix.trace_add, ← mul_add, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

variable {ι a : Type*} [Fintype ι] [Fintype a]

private theorem sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (β : ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β ω : ℂ) * sandwichTrace R X (reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]

private theorem weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β : ℝ} (hβ : 0 ≤ β)
    (hl : ∀ ω k, (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ))
    (hr : ∀ ω k, R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R)) :
    ∑ ω ∈ sectorFrequencies E, ∑ k, (evenRate β ω : ℂ) *
      sandwichTrace R (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) =
      -2 * sandwichTrace R X (∑ ω ∈ sectorFrequencies E, rate β ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k -
          (1 / 2 : ℂ) • ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k)))) := by
  simp_rw [trace_adjoint_pair R _ X Y hβ (hl _ _) (hr _ _)]
  simp only [Finset.sum_add_distrib]
  rw [sum_reversed_terms E B q hq R X Y β, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← mul_add, trace_forward_add_reverse]
  simp only [sandwichTrace, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro k _
  ring

variable [DecidableEq d]

/-- Lemma 2.6 with adjoint pairing of the jump labels. The bilinear identity specializes
to the Dirichlet form by taking the same observable twice. -/
theorem gibbsKMS_davies_divergence (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    let B := fun ω k ↦ sectorComponent E P (J k) ω
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
        (Real.exp (-β * |ω| / 2) : ℂ) *
          gibbsKMS H β (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) := by
  intro E P B
  let R := thermalWeight H (β / 2)
  have hq (ω : ℝ) (k : a) : B (-ω) (q k) = (B ω k)ᴴ := by
    change sectorComponent E P (J (q k)) (-ω) = _
    rw [hJ]
    exact (sectorComponent_adjoint E P
      (fun μ ↦ PaperLib.Matrix.isHermitian_eigenspaceProj H μ.val) (J k) ω).symm
  have hl (ω : ℝ) (k : a) :
      (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ) := by
    have he := congrArg Matrix.conjTranspose (thermalWeight_mul_component H hH (β / 2) ω (J k))
    rw [show -(β / 2) * ω = -β * ω / 2 by ring] at he
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
      (thermalWeight_isHermitian H _).eq] using he
  have hr (ω : ℝ) (k : a) :
      R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R) := by
    rw [hl, smul_smul, ← Real.exp_add]
    rw [show β * ω / 2 + -β * ω / 2 = 0 by ring, Real.exp_zero, one_smul]
  have h := weighted_commutator_sum E B q hq R X Y hβ hl hr
  change (∑ ω ∈ sectorFrequencies E, ∑ k, _ * _) =
    -2 * sandwichTrace R X (hamiltonianDavies H hH J β Y) at h
  unfold gibbsKMS
  change _ / _ = (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
    (evenRate β ω : ℂ) * (sandwichTrace R _ _ / _)
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [h, mul_neg, Matrix.trace_neg]
  unfold sandwichTrace
  ring

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.GibbsGeometry -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The geometry of the physical KMS inner product

The half-density trace formula, faithfulness and invariance under Hamiltonian symmetries
are used throughout the paper. All matrix exponentials here are finite-dimensional.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The real functional calculus gives a positive Gibbs weight at every inverse temperature. -/
theorem thermalWeight_nonneg (H : Matrix d d ℂ) (β : ℝ) : 0 ≤ thermalWeight H β :=
  cfc_nonneg fun _ _ ↦ Real.exp_nonneg _

/-- The Hermitian Gibbs weight has a real trace equal to the partition function. -/
theorem trace_thermalWeight {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalWeight H β).trace = (thermalPartition H β : ℂ) := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)) =
    (((∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re : ℝ) : ℂ)
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Normalization of the Gibbs state on a nonempty Hilbert space. -/
theorem trace_thermalDensity [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalDensity H β).trace = 1 := by
  rw [thermalDensity, Matrix.trace_smul, Complex.real_smul, trace_thermalWeight hH,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (thermalPartition_pos hH β).ne', Complex.ofReal_one]

/-- The positive square root of the Gibbs density includes the square root of the partition
function in the denominator. -/
theorem sqrt_thermalDensity [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    CFC.sqrt (thermalDensity H β) =
      (Real.sqrt (thermalPartition H β))⁻¹ • thermalWeight H (β / 2) := by
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, thermalWeight_mul, add_halves,
      ← mul_inv, Real.mul_self_sqrt (thermalPartition_pos hH β).le]
    rfl
  · exact smul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (thermalWeight_nonneg _ _)

/-- The KMS pairing is exactly the original trace formula with two positive square roots. -/
theorem gibbsKMS_eq_trace_sqrt [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X Y : Matrix d d ℂ) :
    gibbsKMS H β X Y =
      (CFC.sqrt (thermalDensity H β) * Xᴴ * CFC.sqrt (thermalDensity H β) * Y).trace := by
  simp only [sqrt_thermalDensity hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (thermalPartition_pos hH β).le]
  simp only [gibbsKMS, Complex.ofReal_inv, div_eq_inv_mul]

/-- The KMS matrix weight is invertible for every finite inverse temperature. -/
theorem thermalWeight_mul_neg {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalWeight H β * thermalWeight H (-β) = 1 := by
  rw [thermalWeight_mul, add_neg_cancel, thermalWeight]
  simpa only [neg_zero, zero_mul, Real.exp_zero] using cfc_const_one ℝ H hH.isSelfAdjoint

/-- The square norm for the KMS form is the squared Hilbert–Schmidt norm after
sandwiching by quarter weights, divided by the partition function. -/
theorem gibbsKMS_self_eq_hilbertSchmidt (H : Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    let Q := thermalWeight H (β / 4)
    gibbsKMS H β X X = ((Q * X * Q)ᴴ * (Q * X * Q)).trace / thermalPartition H β := by
  intro Q
  have hQQ : Q * Q = thermalWeight H (β / 2) := by
    rw [thermalWeight_mul, show β / 4 + β / 4 = β / 2 by ring]
  have hQ : Qᴴ = Q := (thermalWeight_isHermitian H _).eq
  rw [gibbsKMS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, ← hQQ]
  congr 1
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [mul_assoc]

/-- Nonnegativity of the square KMS norm. -/
theorem gibbsKMS_self_nonneg [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : 0 ≤ (gibbsKMS H β X X).re := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re]
  apply div_nonneg _ (thermalPartition_pos hH β).le
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1

/-- Faithfulness of the KMS inner product at finite temperature. -/
theorem gibbsKMS_self_eq_zero_iff [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : gibbsKMS H β X X = 0 ↔ X = 0 := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, div_eq_zero_iff, or_iff_left
    (Complex.ofReal_ne_zero.mpr (thermalPartition_pos hH β).ne'),
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro h
    let Q := thermalWeight H (β / 4)
    let V := thermalWeight H (-(β / 4))
    have h₁ : Q * V = 1 := thermalWeight_mul_neg hH _
    have h₂ : V * Q = 1 := by simpa only [neg_neg] using thermalWeight_mul_neg hH (-(β / 4))
    have hh := congrArg (fun A : Matrix d d ℂ ↦ V * A * V) h
    change V * (Q * X * Q) * V = V * 0 * V at hh
    simpa only [← mul_assoc, h₂, one_mul, mul_zero, zero_mul, mul_assoc X Q V, h₁,
      mul_one] using hh
  · rintro rfl
    simp

/-- Observation A.5. A unitary commuting with the density preserves its KMS pairing. -/
theorem kmsTrace_unitary_of_commute (ρ : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ)
    (h : Commute ρ U.val) (X Y : Matrix d d ℂ) :
    let R := CFC.sqrt ρ
    (R * (U.val * X * U.valᴴ)ᴴ * R * (U.val * Y * U.valᴴ)).trace =
      (R * Xᴴ * R * Y).trace := by
  intro R
  have hR : Commute R U.val := by
    unfold R CFC.sqrt
    exact h.cfcₙ_nnreal _
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have hconj : U.valᴴ * (R * U.val) = R := by rw [hR.eq, ← mul_assoc, hU, one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [← mul_assoc R U.val, hR.eq, mul_assoc, Matrix.trace_mul_comm U.val]
  have hh (A : Matrix d d ℂ) : U.valᴴ * (R * (U.val * A)) = R * A := by
    rw [← mul_assoc R U.val, ← mul_assoc, hconj]
  simp only [mul_assoc, hU, mul_one, hh]

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesEnergy -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Energy estimates for a thermal Davies map

Adjoint pairing proves detailed balance and nonnegativity of the Dirichlet form.
For an observable conserved by the Hamiltonian, dropping the bounded Metropolis factor
and using orthogonality removes the frequency sum.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix ComplexConjugate

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]

/-- Swapping the two arguments of the Gibbs KMS inner product conjugates its value. -/
theorem gibbsKMS_conj (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) :
    conj (gibbsKMS H β X Y) = gibbsKMS H β Y X := by
  simp only [gibbsKMS, map_div₀, Complex.conj_ofReal]
  congr 1
  change star _ = _
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H _).eq,
    Matrix.conjTranspose_conjTranspose, mul_assoc]
  let R := thermalWeight H (β / 2)
  change (Yᴴ * (R * (X * R))).trace = (R * (Yᴴ * (R * X))).trace
  rw [← mul_assoc R X R, Matrix.trace_mul_cycle']

/-- The real Dirichlet energy is a sum of nonnegative, frequency-resolved KMS norms. -/
theorem daviesEnergy_eq (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re =
      (1 / 2 : ℝ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k,
        let B := bohrComponent H hH ω (J k)
        Real.exp (-β * |ω| / 2) * (gibbsKMS H β (B * X - X * B) (B * X - X * B)).re := by
  have h := congrArg Complex.re (gibbsKMS_davies_divergence H hH J q hJ hβ X X)
  change _ = ((1 / 2 : ℂ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k, _).re at h
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, bohrComponent] using h

/-- Nonnegativity of the Dirichlet energy for an adjoint-paired family. -/
theorem daviesEnergy_nonneg [Nonempty d] (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    0 ≤ (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re := by
  rw [daviesEnergy_eq H hH J q hJ hβ]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.exp_nonneg _) (gibbsKMS_self_nonneg hH _ _))

/-- Corrected Lemma 2.6 implies KMS detailed balance for the same finite jump family. -/
theorem daviesKMS_symmetric (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      gibbsKMS H β (-hamiltonianDavies H hH J β X) Y := by
  rw [← gibbsKMS_conj H β Y, gibbsKMS_davies_divergence H hH J q hJ hβ,
    gibbsKMS_davies_divergence H hH J q hJ hβ]
  simp only [map_mul, map_div₀, map_one, map_ofNat, map_sum, Complex.conj_ofReal, gibbsKMS_conj]

/-- If an observable commutes with the Hamiltonian, its commutator commutes with filtering. -/
theorem bohrComponent_commutator (H : Matrix d d ℂ) (hH : H.IsHermitian) {X : Matrix d d ℂ}
    (hX : Commute H X) (J : Matrix d d ℂ) (ω : ℝ) :
    bohrComponent H hH ω J * X - X * bohrComponent H hH ω J =
      bohrComponent H hH ω (J * X - X * J) := by
  have hc := PaperLib.Matrix.commute_eigenspaceProj_of_commute hX
  unfold bohrComponent sectorComponent
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · simp only [mul_sub, sub_mul, mul_assoc]
    rw [(hc (p.2 : ℝ)).eq, ← mul_assoc X, ← (hc (p.1 : ℝ)).eq, mul_assoc]
  · simp

/-- An upper bound for the Dirichlet energy of a conserved observable. This removes the
frequency sum without assuming any absence of resonances. -/
theorem daviesEnergy_le_of_commute [Nonempty d] (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) {X : Matrix d d ℂ} (hX : Commute H X) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re ≤
      (1 / 2 : ℝ) * ∑ k, (gibbsKMS H β (J k * X - X * J k) (J k * X - X * J k)).re := by
  rw [daviesEnergy_eq H hH J q hJ hβ, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro k _
  let A := J k * X - X * J k
  have hp := congrArg Complex.re (gibbsKMS_bohrComponent_sum H hH β A A)
  rw [Complex.re_sum] at hp
  refine le_trans (Finset.sum_le_sum fun ω _ ↦ ?_) hp.le
  dsimp only
  rw [bohrComponent_commutator H hH hX]
  apply mul_le_of_le_one_left (gibbsKMS_self_nonneg hH _ _)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (abs_nonneg _)) (by norm_num)

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesKernel -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Fixed observables and local jumps

Every filtered contribution to zero Dirichlet energy vanishes separately. Summing
the filters then recovers commutation with the original jumps.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]

/-- A zero squared KMS norm forces the original matrix to vanish. -/
theorem gibbsKMS_self_re_eq_zero_iff {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : (gibbsKMS H β X X).re = 0 ↔ X = 0 := by
  rw [← gibbsKMS_self_eq_zero_iff hH β X, ← Complex.ofReal_eq_zero,
    Complex.conj_eq_iff_re.mp (gibbsKMS_conj H β X X)]

/-- In an adjoint-paired Davies dynamics, zero energy forces commutation with every
frequency component, including degenerate and zero frequencies. -/
theorem commute_bohrComponent_of_zero_energy (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0)
    {ω : ℝ} (hω : ω ∈ bohrFrequencies H hH) (k : a) : Commute (bohrComponent H hH ω (J k)) X := by
  let C (ν : ℝ) (u : a) := bohrComponent H hH ν (J u) * X - X * bohrComponent H hH ν (J u)
  let w (ν : ℝ) (u : a) := Real.exp (-β * |ν| / 2) * (gibbsKMS H β (C ν u) (C ν u)).re
  have hw (ν : ℝ) (u : a) : 0 ≤ w ν u :=
    mul_nonneg (Real.exp_nonneg _) (gibbsKMS_self_nonneg hH _ _)
  rw [daviesEnergy_eq H hH J q hJ hβ] at hX
  change 1 / 2 * ∑ ν ∈ bohrFrequencies H hH, ∑ u, w ν u = 0 at hX
  have hsum := (mul_eq_zero.mp hX).resolve_left (by norm_num)
  have hν := (Finset.sum_eq_zero_iff_of_nonneg
    (fun ν _ ↦ Finset.sum_nonneg (fun u _ ↦ hw ν u))).mp hsum ω hω
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ hw ω u)).mp hν k (Finset.mem_univ _)
  have hC := (mul_eq_zero.mp hk).resolve_left (Real.exp_pos _).ne'
  exact sub_eq_zero.mp ((gibbsKMS_self_re_eq_zero_iff hH β (C ω k)).mp hC)

/-- Every observable fixed by an adjoint-paired thermal generator commutes with the
unfiltered jump operators. -/
theorem commute_jump_of_davies_eq_zero (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : hamiltonianDavies H hH J β X = 0) (k : a) : Commute (J k) X := by
  have hz : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0 := by
    simp [hX, gibbsKMS]
  rw [← sum_bohrComponent H hH (J k)]
  exact Commute.sum_left _ _ _ (fun ω hω ↦ commute_bohrComponent_of_zero_energy
    H hH J q hJ hβ X hz hω k)

end Papers.arxiv_2607_21798
end
end

/-! phase.GeneralModularBalance -/
section
open Matrix MFHeisGibbs MFHeisGibbs.Supplement Papers.arxiv_2607_21798
open scoped ComplexConjugate
namespace PhaseDiagram

variable {n : ℕ} {H : Op n}

private theorem general_component (hH : H.IsHermitian) (A : Op n) (u : ℝ) :
    bohrComp hH A u = bohrComponent H hH u A := by
  have levels : energyLevels H hH = specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  rw [HeisenbergPort.bohrComponent_subtype, bohrComponent, sectorComponent, levels]
  rfl

private theorem general_freq (hH : H.IsHermitian) : bohrFreqs hH = bohrFrequencies H hH := by
  have levels : energyLevels H hH = specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  rw [HeisenbergPort.bohrFrequencies_subtype, bohrFrequencies, levels]
  rfl

private theorem general_reflect (hH : H.IsHermitian) (A : Op n) (hA : A.IsHermitian) (u : ℝ) :
    bohrComp hH A (-u) = (bohrComp hH A u)ᴴ := by
  simp only [general_component, bohrComponent]
  have h := sectorComponent_adjoint (fun μ : energyLevels H hH => (μ:ℝ)) (fun μ => PaperLib.Matrix.eigenspaceProj H μ.val)
    (fun μ => PaperLib.Matrix.isHermitian_eigenspaceProj H μ.val) A u
  rw [hA.eq] at h
  exact h.symm

private theorem general_reflect_mem (hH : H.IsHermitian) (u : ℝ) : -u ∈ bohrFreqs hH ↔ u ∈ bohrFreqs hH := by
  rw [HeisenbergPort.bohrFrequencies_subtype]
  exact neg_mem_sectorFrequencies _ _

theorem general_filter_adj (hH : H.IsHermitian) (A : Op n) (hA : A.IsHermitian) (g : ℝ → ℂ) :
    (bohrFilter hH g A)ᴴ = bohrFilter hH (fun u => conj (g (-u))) A := by
  simp only [bohrFilter, conjTranspose_sum, conjTranspose_smul, Complex.star_def]
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun u => (general_reflect_mem hH u).symm)
  intro u _
  simp [general_reflect hH A hA]

private theorem filter_weight (hH : H.IsHermitian) (A : Op n) (β : ℝ) (g : ℝ → ℂ) :
    thermalWeight H (β/2) * bohrFilter hH g A =
      bohrFilter hH (fun u => g u * (Real.exp (-β*u/2):ℂ)) A * thermalWeight H (β/2) := by
  have move (u : ℝ) : thermalWeight H (β/2) * bohrComp hH A u =
      (Real.exp (-β*u/2) : ℂ) • (bohrComp hH A u * thermalWeight H (β/2)) := by
    rw [general_component, bohrComponent, Complex.coe_smul, show -β*u/2 = -(β/2)*u by ring]
    exact thermalWeight_mul_component H hH (β/2) u A
  simp only [bohrFilter, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, move, smul_smul]

theorem filtered_jump_modular (hH : H.IsHermitian) (A : Op n) (hA : A.IsHermitian)
    (β : ℝ) {h : ℝ → ℂ} (hh : KMSRel h) :
    thermalWeight H (β/2) * (filtJump hH β h A)ᴴ = filtJump hH β h A * thermalWeight H (β/2) := by
  rw [filtJump, general_filter_adj hH A hA, filter_weight]
  congr 2
  funext u
  rw [hh.2 (β*u)]
  simp [mul_neg, neg_mul, mul_comm]

private theorem filter_one (hH : H.IsHermitian) (A : Op n) : bohrFilter hH (fun _ => 1) A = A := by
  simp only [bohrFilter, one_smul, general_freq, general_component, sum_bohrComponent]

private theorem drift_eq_filter (hH : H.IsHermitian) (β : ℝ) (D : Op n) :
    -(1/2:ℂ) • D + Complex.I • cohCorr hH β D =
      bohrFilter hH (fun u => -((1+(Real.tanh (β*u/4):ℂ))/2)) D := by
  conv_lhs => lhs; rw [← filter_one hH D]
  simp only [cohCorr, bohrFilter, Finset.smul_sum, smul_smul, one_smul, ← Finset.sum_add_distrib, ← add_smul]
  apply Finset.sum_congr rfl; intro u _
  congr 1
  linear_combination (norm := ring) ((Real.tanh (β*u/4):ℂ)/2) * Complex.I_sq

private theorem balance_tanh (x : ℝ) : (1+Real.tanh x)*Real.exp (-2*x) = 1-Real.tanh x := by
  rw [Real.tanh_eq]
  have ht : Real.exp (-2*x) = Real.exp (-x) / Real.exp x := by rw [← Real.exp_sub]; congr 1; ring
  rw [ht]
  field_simp
  ring

theorem corrected_drift_modular (hH : H.IsHermitian) (β : ℝ) (D : Op n) (hD : D.IsHermitian) :
    let P := -(1/2:ℂ) • D + Complex.I • cohCorr hH β D
    thermalWeight H (β/2) * P = Pᴴ * thermalWeight H (β/2) := by
  dsimp only
  rw [drift_eq_filter, filter_weight, general_filter_adj hH D hD]
  congr 2
  funext u
  rw [mul_neg, neg_div, Real.tanh_neg]
  simp only [map_neg, map_div₀, map_add, map_one, map_ofNat, Complex.conj_ofReal, Complex.ofReal_neg]
  have h := congrArg Complex.ofReal (balance_tanh (β*u/4))
  rw [show -2*(β*u/4) = -β*u/2 by ring] at h
  push_cast only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub] at h
  linear_combination -(1/2:ℂ) * h

end PhaseDiagram
end

/-! PaperLib.LinearAlgebra.QuantumInformation.Defs -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
section NormalizedStates
open scoped InnerProductSpace
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H]
variable [InnerProductSpace ℂ H]
/-- The real quantum expectation value
$\langle A \rangle_\psi = \mathrm{Re}\langle \psi, A\psi \rangle_{\mathbb{C}} \in \mathbb{R}$
of a $\mathbb{C}$-linear operator $A : H \to_{\mathbb{C}} H$ in a state $\psi \in H$. -/
def expectationValue (A : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  (⟪ψ, A ψ⟫_ℂ).re
end QuantumInformation
end NormalizedStates
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
/-- Let $R$ be a ring and $V$ an $R$-module. The commutator $[A, B] = A \circ B - B \circ A$ of
two $R$-linear endomorphisms $A, B : V \to_R V$. -/
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A
/-- Definitional expansion of `commutatorOp` in terms of linear map composition:
$[A, B] = A \circ B - B \circ A$. -/
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl
/-- Evaluating `commutatorOp A B` on a vector $v \in V$ gives $A(B(v)) - B(A(v))$. -/
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl
/-- Let $R$ be a semiring and $V$ an $R$-module. The anticommutator
$\{A, B\} = A \circ B + B \circ A$ of two $R$-linear endomorphisms $A, B : V \to_R V$. -/
def anticommutatorOp [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B + B ∘ₗ A
end QuantumInformation
end OperatorCommutators
section QuantumCovarianceDefs
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- The symmetrized quantum observable covariance
$\mathrm{Cov}_\psi(A, B) = \frac{1}{2}\langle \{A, B\} \rangle_\psi -
\langle A \rangle_\psi \langle B \rangle_\psi$ of two linear operators $A, B : H \to_{\mathbb{C}} H$
in a state $\psi \in H$. -/
noncomputable def covariance (A B : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  (1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
    expectationValue A ψ * expectationValue B ψ
end QuantumInformation
end QuantumCovarianceDefs
section PauliOperators
open scoped InnerProductSpace
namespace QuantumInformation
/-- The single-qubit Pauli-$Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
/-- The single-qubit Pauli-$X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
/-- The single-qubit Pauli-$Y$ matrix $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ in
$\mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0
/-- The $(0, 0)$ entry of the single-qubit Pauli-$Z$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl
/-- The $(0, 1)$ entry of the single-qubit Pauli-$Z$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl
/-- The $(1, 0)$ entry of the single-qubit Pauli-$Z$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl
/-- The $(1, 1)$ entry of the single-qubit Pauli-$Z$ matrix equals $-1$. -/
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl
/-- The $(0, 0)$ entry of the single-qubit Pauli-$X$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl
/-- The $(0, 1)$ entry of the single-qubit Pauli-$X$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl
/-- The $(1, 0)$ entry of the single-qubit Pauli-$X$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl
/-- The $(1, 1)$ entry of the single-qubit Pauli-$X$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl
/-- The $(0, 0)$ entry of the single-qubit Pauli-$Y$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl
/-- The $(0, 1)$ entry of the single-qubit Pauli-$Y$ matrix equals $-i$. -/
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl
/-- The $(1, 0)$ entry of the single-qubit Pauli-$Y$ matrix equals $i$. -/
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl
/-- The $(1, 1)$ entry of the single-qubit Pauli-$Y$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl
/-- The $n$-qubit Hilbert space $\ell^2(\mathrm{Fin}\,n \to \mathrm{Bool}, \mathbb{C})$. -/
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)
/-- The spin eigenvalue $\pm 1 \in \mathbb{R}$ associated with a Boolean bit $b \in \mathrm{Bool}$,
sending $\mathrm{false} \mapsto 1$ and $\mathrm{true} \mapsto -1$. -/
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1
/-- The spin eigenvalue of `false` equals $+1$. -/
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl
/-- The spin eigenvalue of `true` equals $-1$. -/
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl
/-- The diagonal computational-basis linear operator on $\mathrm{QubitSpace}(n)$ associated with a
real function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$, acting on $\psi$ by
pointwise multiplication $(\mathrm{diagBasisOp}(f)\psi)(x) = f(x)\psi(x)$. -/
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
/-- Coordinate evaluation of `diagBasisOp f`. -/
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl
/-- The multi-qubit Pauli-$Z_i$ linear operator on $\mathrm{QubitSpace}(n)$ acting diagonally in
the computational basis by $(\mathrm{pauliZOp}(i)\psi)(x) = \mathrm{bitSpin}(x_i)\psi(x)$. -/
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))
/-- Coordinate evaluation of `pauliZOp i`. -/
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl
/-- Coordinate bit-flip map $\tau_i(x)$ flipping the $i$-th Boolean coordinate of an $n$-bit
string. -/
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)
/-- Evaluating `bitFlip i x` unfolds to `Function.update x i (!x i)`. -/
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl
/-- Flipping bit $i$ negates the $i$-th coordinate. -/
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]
/-- Flipping bit $i$ leaves coordinate $j \ne i$ unchanged. -/
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]
/-- Applying `bitFlip i` twice returns the original bitstring. -/
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]
/-- The coordinate bit-flip map `bitFlip i` is an involution on `Fin n → Bool`. -/
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i
/-- The coordinate bit-flip involution `bitFlip i` bundled as a permutation
`Equiv.Perm (Fin n → Bool)`. -/
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm
/-- Evaluating `bitFlipEquiv i` on $x$ yields `bitFlip i x`. -/
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]
/-- The multi-qubit Pauli-$X_i$ linear operator on $\mathrm{QubitSpace}(n)$ flipping the $i$-th bit
of the computational basis coordinate. -/
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Coordinate evaluation of `pauliXOp i`. -/
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl
/-- The multi-qubit Pauli-$Y_i$ linear operator on $\mathrm{QubitSpace}(n)$, acting in the
computational basis by $(Y_i\psi)(x) = -i\,\mathrm{bitSpin}(x_i)\,\psi(\tau_i(x))$. -/
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
/-- Coordinate evaluation of `pauliYOp i`. -/
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl
end QuantumInformation
end PauliOperators
end
end

/-! PaperLib.LinearAlgebra.QuantumInformation.Basic -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
/-- Every linear operator commutes with itself: $[A, A] = 0$. -/
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]
end QuantumInformation
end CommutatorRingAlgebra
end
end

/-! PaperLib.LinearAlgebra.QuantumInformation.PauliGroup -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
/-- The single-qubit Pauli-$Y$ matrix is Hermitian ($Y^{\dagger} = Y$). -/
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Every spin eigenvalue is an involution: $\mathrm{bitSpin}(b) \cdot \mathrm{bitSpin}(b) = 1$. -/
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp
/-- Logical negation of a Boolean bit negates its spin eigenvalue. -/
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp
/-- Every diagonal Ising operator `diagBasisOp f` with real potential $f$ is symmetric. -/
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Composition of diagonal operators corresponds to pointwise multiplication of potentials. -/
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]
/-- Any two diagonal computational-basis operators commute: $[H_f, H_g] = 0$. -/
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]
/-- Every multi-qubit Pauli-$Z_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))
/-- Every multi-qubit Pauli-$Z_i$ operator is an involution: $Z_i \circ Z_i = \mathrm{id}$. -/
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
/-- All multi-qubit Pauli-$Z$ operators pairwise commute: $[Z_i, Z_j] = 0$. -/
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _
/-- Coordinate bit-flips commute across all sites: $\tau_j(\tau_i(x)) = \tau_i(\tau_j(x))$. -/
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]
/-- Flipping the $i$-th bit of $x$ produces a bitstring distinct from $x$: $\tau_i(x) \ne x$. -/
lemma bitFlip_ne_self (i : Fin n) (x : Fin n → Bool) : bitFlip i x ≠ x := by
  intro h; have hi := congrFun h i; rw [bitFlip_same] at hi; cases x i <;> simp at hi
/-- Every multi-qubit Pauli-$X_i$ operator is an involution: $X_i \circ X_i = \mathrm{id}$. -/
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]
/-- Every multi-qubit Pauli-$X_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp
/-- All multi-qubit Pauli-$X$ operators pairwise commute: $[X_i, X_j] = 0$. -/
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]
/-- Every multi-qubit Pauli-$Y_i$ operator is an involution: $Y_i \circ Y_i = \mathrm{id}$. -/
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]
/-- Every multi-qubit Pauli-$Y_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring
/-- All multi-qubit Pauli-$Y$ operators pairwise commute: $[Y_i, Y_j] = 0$. -/
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring
end QuantumInformation
end
end

/-! PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
open scoped Matrix Pointwise Kronecker MatrixGroups
namespace QuantumInformation
section SingleQubitPauliGroup
private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : ZMod 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
/-- Phase factor $i^{k.\mathrm{val}} \in \{\pm 1, \pm i\}$ indexed by $k \in \mathrm{ZMod}\,4$. -/
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val
/-- Definitional equation for `pauliPhase`. -/
lemma pauliPhase_def (k : ZMod 4) : pauliPhase k = Complex.I ^ k.val :=
  rfl
@[simp, grind =]
lemma pauliPhase_zero : pauliPhase 0 = 1 := by
  simp [pauliPhase_def]
@[simp, grind =]
lemma pauliPhase_one : pauliPhase 1 = Complex.I := by
  rw [pauliPhase_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
@[simp, grind =]
lemma pauliPhase_two : pauliPhase 2 = -1 := by
  rw [pauliPhase_def, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
@[simp, grind =]
lemma pauliPhase_three : pauliPhase 3 = -Complex.I := by
  rw [pauliPhase_def, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, Complex.I_sq, neg_one_mul]
private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
/-- Additivity of `pauliPhase`: $i^{k+m} = i^k i^m$ for $k, m \in \mathrm{ZMod}\,4$. -/
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl
/-- Product of `pauliPhase` over a finite index set equals `pauliPhase` of the sum in `ZMod 4`. -/
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]
/-- Conjugating `pauliPhase k` negates the exponent in `ZMod 4`. -/
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp
/-- The complexified single-qubit Pauli-$Z$ matrix `diag(1, -1)`. -/
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal
/-- Entry evaluation of `pauliZMatC`. -/
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl
/-- The complexified single-qubit Pauli-$X$ matrix `[[0, 1], [1, 0]]`. -/
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal
/-- Entry evaluation of `pauliXMatC`. -/
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl
private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- The four unphased Pauli matrices indexed by $(x, z) \in \mathrm{Bool} \times \mathrm{Bool}$:
$(0,0) \mapsto I$, $(1,0) \mapsto X$, $(0,1) \mapsto Z$, $(1,1) \mapsto Y$. -/
noncomputable def pauliBitMat (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliXMatC
  | false, true => pauliZMatC
  | true, true => pauliYMat
@[simp] lemma pauliBitMat_false_false : pauliBitMat false false = 1 := rfl
@[simp] lemma pauliBitMat_true_false : pauliBitMat true false = pauliXMatC := rfl
@[simp] lemma pauliBitMat_false_true : pauliBitMat false true = pauliZMatC := rfl
@[simp] lemma pauliBitMat_true_true : pauliBitMat true true = pauliYMat := rfl
/-- Every unphased Pauli matrix `pauliBitMat x z` is Hermitian. -/
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian
/-- Phase cocycle `pauliMulPhase x₁ z₁ x₂ z₂ : ZMod 4` governing multiplication of two unphased
single-qubit Pauli matrices: $P_{x_1, z_1} P_{x_2, z_2} = i^{\mathrm{pauliMulPhase}}
P_{x_1 \oplus x_2, z_1 \oplus z_2}$. -/
def pauliMulPhase (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | false, false, _, _ => 0
  | _, _, false, false => 0
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | true, false, true, false => 0
  | false, true, false, true => 0
  | true, true, true, true => 0
@[simp]
lemma pauliMulPhase_self (x z : Bool) : pauliMulPhase x z x z = 0 := by
  cases x <;> cases z <;> rfl
/-- Product formula for unphased single-qubit Pauli matrices. -/
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]
end SingleQubitPauliGroup
end QuantumInformation
end
end

/-! PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section MultiQubitPauliGroup
/-- Tensor-product $n$-qubit Pauli matrix $i^k \bigotimes_{i=0}^{n-1} P_{x_i, z_i}$ indexed by
computational-basis bitstrings `Fin n → Bool`. -/
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))
/-- Definitional entry formula for `pauliNMat`. -/
lemma pauliNMat_def {n : ℕ} (k : ZMod 4) (x z a b : Fin n → Bool) :
    pauliNMat k x z a b = pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) :=
  rfl
@[simp]
lemma pauliNMat_zero_false_false {n : ℕ} :
    pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext a b
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    simp [Matrix.one_apply_ne hne]
/-- Product law for $n$-qubit Pauli matrices. -/
lemma pauliNMat_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      pauliNMat (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := by
  classical
  ext a c
  rw [Matrix.mul_apply, pauliNMat_def]
  have hsum :
      (∑ b : Fin n → Bool, pauliNMat k₁ x₁ z₁ a b * pauliNMat k₂ x₂ z₂ b c) =
        (pauliPhase k₁ * pauliPhase k₂) *
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
              pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pauliNMat_def, pauliNMat_def, Finset.prod_mul_distrib]
    ring
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  have hfactor : ∀ i : Fin n,
      (∑ b' : Bool,
        pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))) =
        pauliPhase (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) *
          pauliBitMat (xor (x₁ i) (x₂ i)) (xor (z₁ i) (z₂ i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (c i)) := by
    intro i
    rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i)))
        (fun b'' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) b'' *
          pauliBitMat (x₂ i) (z₂ i) b'' (finTwoEquiv.symm (c i)))
        (fun _ ↦ rfl),
      ← Matrix.mul_apply, pauliBitMat_mul]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, prod_pauliPhase, pauliPhase_add, pauliPhase_add]
  ring
@[simp]
lemma pauliNMat_conjTranspose {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z)ᴴ = pauliNMat (-k) x z := by
  ext b a
  rw [Matrix.conjTranspose_apply, pauliNMat_def, pauliNMat_def, star_mul, star_pauliPhase,
    mul_comm _ (pauliPhase (-k))]
  congr 1
  change (starRingEnd ℂ)
      (∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) =
    ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (a i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hH := congrFun (congrFun (pauliBitMat_isHermitian (x i) (z i)).eq
    (finTwoEquiv.symm (b i))) (finTwoEquiv.symm (a i))
  simpa [Matrix.conjTranspose_apply] using hH
/-- Every `pauliNMat k x z` lies in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]
/-- $n$-qubit Pauli matrix packaged in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩
@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl
/-- Site-$i$ Pauli-$X$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)
lemma pauliSiteX_def {n : ℕ} (i : Fin n) :
    pauliSiteX i = pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) :=
  rfl
/-- Site-$i$ Pauli-$Y$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)
lemma pauliSiteY_def {n : ℕ} (i : Fin n) :
    pauliSiteY i =
      pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true) :=
  rfl
/-- Site-$i$ Pauli-$Z$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliSiteZ {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true)
lemma pauliSiteZ_def {n : ℕ} (i : Fin n) :
    pauliSiteZ i = pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true) :=
  rfl
private lemma pauliBitMat_mul_eq_apply {n : ℕ} (i : Fin n) (x z : Fin n → Bool)
    (hother : ∀ j ≠ i, x j = false ∧ z j = false) (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat (n := n) 0 x z) ψ).ofLp a =
      (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (a i)) * ψ.ofLp a) +
        (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (!(a i))) *
          ψ.ofLp (bitFlip i a)) := by
  classical
  change (pauliNMat (n := n) 0 x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec]
  simp only [dotProduct, pauliNMat_def, pauliPhase_zero, one_mul]
  have hprod_vanish : ∀ b : Fin n → Bool, (∃ j ≠ i, b j ≠ a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        0 := by
    intro b ⟨j, hji, hba⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    obtain ⟨hxj, hzj⟩ := hother j hji
    rw [hxj, hzj, pauliBitMat_false_false,
      Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hba.symm)]
  have hrest_one : ∀ b : Fin n → Bool, (∀ j ≠ i, b j = a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
    intro b hb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : (∏ j ∈ Finset.univ.erase i,
        pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji := (Finset.mem_erase.mp hj).1
      obtain ⟨hxj, hzj⟩ := hother j hji
      rw [hxj, hzj, hb j hji, pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [h1, mul_one]
  have hsub : ∀ b : Fin n → Bool, b ≠ a → b ≠ bitFlip i a →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b = 0 := by
    intro b hba hbfa
    suffices h : ∃ j ≠ i, b j ≠ a j by rw [hprod_vanish b h, zero_mul]
    by_contra hnone
    push Not at hnone
    by_cases hbi : b i = a i
    · exact hba (funext fun j ↦ if hj : j = i then hj ▸ hbi else hnone j hj)
    · have hbni : b i = !(a i) := by cases hb' : b i <;> cases ha' : a i <;> simp_all
      exact hbfa (funext fun j ↦ if hj : j = i then by simp [hj, hbni]
        else by simp [bitFlip_ne a hj, hnone j hj])
  have hmem : bitFlip i a ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨bitFlip_ne_self i a, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hmem]
  have hzero : (∑ b ∈ (Finset.univ.erase a).erase (bitFlip i a),
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ hsub b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      (Finset.mem_erase.mp hb).1
  rw [hzero, add_zero, hrest_one a (fun _ _ ↦ rfl),
    hrest_one (bitFlip i a) (fun j hji ↦ bitFlip_ne a hji), bitFlip_same]
/-- Bridge identifying `pauliSiteZ i` via `Matrix.toEuclideanLin` with `pauliZOp i`. -/
theorem toEuclideanLin_pauliSiteZ {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteZ i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZOp i := by
  ext ψ a
  rw [pauliSiteZ_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliZOp_apply]
  cases a i <;> simp [finTwoEquiv]
/-- Bridge identifying `pauliSiteX i` via `Matrix.toEuclideanLin` with `pauliXOp i`. -/
theorem toEuclideanLin_pauliSiteX {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteX i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliXOp i := by
  ext ψ a
  rw [pauliSiteX_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliXOp_apply]
  cases a i <;> simp [finTwoEquiv]
/-- Bridge identifying `pauliSiteY i` via `Matrix.toEuclideanLin` with `pauliYOp i`. -/
theorem toEuclideanLin_pauliSiteY {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteY i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliYOp i := by
  ext ψ a
  rw [pauliSiteY_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliYOp_apply]
  cases a i <;> simp [finTwoEquiv]
end MultiQubitPauliGroup
end QuantumInformation
end
end

/-! Papers.arxiv_2607_21798.TensorHamiltonian -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The complete-graph spin Hamiltonian

The site matrices act on the computational basis of all bit strings. Cartesian axes are
numbered X, Y, Z, in that order. We distinguish the pair Hamiltonian of (1.1) from the
rescaled operator of (2.8).
-/

section

namespace Papers.arxiv_2607_21798

open QuantumInformation Matrix

/-- The usual Pauli matrix at site `i`, with eigenvalues ±1. -/
noncomputable def sitePauli {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ![(pauliSiteX i).val, (pauliSiteY i).val, (pauliSiteZ i).val] axis

/-- The axis indexed by 0 is the Pauli X matrix. -/
@[simp] theorem sitePauli_x {n : ℕ} (i : Fin n) :
    sitePauli 0 i = (pauliSiteX i).val := rfl

/-- The axis indexed by 1 is the Pauli Y matrix. -/
@[simp] theorem sitePauli_y {n : ℕ} (i : Fin n) :
    sitePauli 1 i = (pauliSiteY i).val := rfl

/-- The axis indexed by 2 is the Pauli Z matrix. -/
@[simp] theorem sitePauli_z {n : ℕ} (i : Fin n) :
    sitePauli 2 i = (pauliSiteZ i).val := rfl

/-- Spin one half along a Cartesian axis at one site. -/
noncomputable def siteSpin {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • sitePauli axis i

/-- The sum of local spins along a single axis. -/
noncomputable def collectiveSpin (n : ℕ) (axis : Fin 3) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i, siteSpin axis i

/-- The sum of the three squared collective Cartesian spin operators. -/
noncomputable def totalSpinSquared (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis, (collectiveSpin n axis) ^ 2

/-- Isotropic spin coupling summed over the unordered pairs of distinct sites. -/
noncomputable def pairInteraction (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
    if i < j then siteSpin axis i * siteSpin axis j else 0

/-- The unordered pair interaction in computational coordinates. -/
theorem pairInteraction_def (n : ℕ) :
    pairInteraction n = ∑ a : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
      if i < j then siteSpin a i * siteSpin a j else 0 := by simp [pairInteraction]

/-- The ferromagnetic pair Hamiltonian in (1.1). -/
noncomputable def pairHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • pairInteraction n

/-- The shifted and doubled Casimir normalization used in (2.8). -/
noncomputable def workingHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n

/-- The working Hamiltonian acts as minus the total-spin Casimir divided by the number of sites. -/
theorem workingHamiltonian_def (n : ℕ+) :
    workingHamiltonian n = (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n := by
  simp [workingHamiltonian]

private theorem sitePauli_mul_self {n : ℕ} (a : Fin 3) (i : Fin n) :
    sitePauli a i * sitePauli a i = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using pauliXOp_comp_self i
  · rw [sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using pauliYOp_comp_self i
  · rw [sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using pauliZOp_comp_self i

private theorem sitePauli_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (sitePauli a i) (sitePauli a j) := by
  change sitePauli a i * sitePauli a j = sitePauli a j * sitePauli a i
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using sub_eq_zero.mp (commutatorOp_pauliXOp i j)
  · rw [sitePauli_y, sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using sub_eq_zero.mp (commutatorOp_pauliYOp i j)
  · rw [sitePauli_z, sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using sub_eq_zero.mp (commutatorOp_pauliZOp i j)

/-- The three Pauli jumps, with the spin normalization, are Hermitian. -/
theorem siteSpin_isHermitian {n : ℕ} (a : Fin 3) (i : Fin n) : (siteSpin a i).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (by norm_num [IsSelfAdjoint] : IsSelfAdjoint (1 / 2 : ℂ))
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, toEuclideanLin_pauliSiteX]
    exact isSymmetric_pauliXOp i
  · rw [sitePauli_y, toEuclideanLin_pauliSiteY]
    exact isSymmetric_pauliYOp i
  · rw [sitePauli_z, toEuclideanLin_pauliSiteZ]
    exact isSymmetric_pauliZOp i

/-- The collective spin along a fixed Cartesian axis is an observable. -/
theorem collectiveSpin_isHermitian (n : ℕ) (a : Fin 3) : (collectiveSpin n a).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun i _ ↦ siteSpin_isHermitian a i

/-- The squared total spin is Hermitian. -/
theorem totalSpinSquared_isHermitian (n : ℕ) : (totalSpinSquared n).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun a _ ↦ (collectiveSpin_isHermitian n a).pow 2

/-- The local spin components along a fixed axis commute. -/
theorem siteSpin_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (siteSpin a i) (siteSpin a j) := by
  change siteSpin a i * siteSpin a j = siteSpin a j * siteSpin a i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, (sitePauli_commute a i j).eq]

/-- Each local Cartesian spin squares to one quarter times the identity. -/
theorem siteSpin_sq {n : ℕ} (a : Fin 3) (i : Fin n) :
    (siteSpin a i)^2 = (1 / 4 : ℂ) • 1 := by
  rw [siteSpin, pow_two, Matrix.smul_mul, Matrix.mul_smul, sitePauli_mul_self, smul_smul]
  norm_num

/-- The one-site Casimir in Appendix A.3.1, embedded in an arbitrary number of sites. -/
theorem site_casimir {n : ℕ} (i : Fin n) :
    (∑ a, (siteSpin a i)^2) = (3 / 4 : ℂ) • 1 := by
  simp only [siteSpin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

private theorem sum_sq_expand {n : ℕ} {R : Type*} [Ring R]
    (f : Fin n → R) (hc : ∀ i j, Commute (f i) (f j)) :
    (∑ i, f i)^2 = (∑ i, f i ^ 2) +
      ((∑ i, ∑ j, if i < j then f i * f j else 0) +
       (∑ i, ∑ j, if i < j then f i * f j else 0)) := by
  classical
  let g (i j : Fin n) := if i < j then f i * f j else 0
  have h (i j : Fin n) :
      f i * f j = (if i = j then f i ^ 2 else 0) + (g i j + g j i) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [g, hij, ne_of_lt hij, not_lt_of_gt hij]
    · simp [g, pow_two]
    · simp [g, hji, ne_of_gt hji, not_lt_of_gt hji, (hc i j).eq]
  rw [pow_two, Fintype.sum_mul_sum]
  have hsum :
      (∑ i, ∑ j, f i * f j) =
        ∑ i, ∑ j, ((if i = j then f i ^ 2 else 0) + (g i j + g j i)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ g j i)]
  simp [g]

/-- Expansion of total spin into the on-site Casimirs and unordered pair interactions. -/
theorem totalSpinSquared_eq (n : ℕ) :
    totalSpinSquared n = (3 * n / 4 : ℂ) • 1 + (2 : ℂ) • pairInteraction n := by
  unfold totalSpinSquared collectiveSpin pairInteraction
  have hex (a : Fin 3) := sum_sq_expand (siteSpin (n := n) a) (siteSpin_commute a)
  simp_rw [hex, siteSpin_sq, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module

/-- The two-site total spin consists of the two on-site Casimirs and twice the spin coupling. -/
theorem two_site_casimir :
    totalSpinSquared 2 = (3 / 2 : ℂ) • 1 +
      (2 : ℂ) • (∑ a : Fin 3, siteSpin a (0 : Fin 2) * siteSpin a (1 : Fin 2)) := by
  rw [totalSpinSquared_eq]
  norm_num [pairInteraction, Fin.sum_univ_two]

/-- Appendix A.3.3 as an equality of the matrices in the computational basis. -/
theorem pairHamiltonian_eq_casimir (n : ℕ+) :
    pairHamiltonian n =
      (3 / 8 : ℂ) • 1 - (1 / (2 * (n : ℕ)) : ℂ) • totalSpinSquared n := by
  rw [pairHamiltonian, totalSpinSquared_eq]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  match_scalars <;> field_simp
  ring

/-- Exact affine relation between the two Hamiltonians at the operator level. -/
theorem pairHamiltonian_eq_working (n : ℕ+) :
    pairHamiltonian n = (3 / 8 : ℂ) • 1 + (1 / 2 : ℂ) • workingHamiltonian n := by
  rw [pairHamiltonian_eq_casimir, workingHamiltonian]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  match_scalars <;> field_simp

/-- Both normalizations in (1.1) and (2.8) define Hermitian Hamiltonians. -/
theorem hamiltonians_isHermitian (n : ℕ+) :
    (pairHamiltonian n).IsHermitian ∧ (workingHamiltonian n).IsHermitian := by
  rw [pairHamiltonian_eq_casimir, workingHamiltonian]
  have h := totalSpinSquared_isHermitian (n : ℕ)
  exact ⟨(Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      (h.smul (by simp [IsSelfAdjoint])), h.smul (by simp [IsSelfAdjoint])⟩

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.Main -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The spectral-gap statements

The proof target is `WorkingGapStatement`, with Hamiltonian `−S_tot²/n` and inverse temperature
β in the Gibbs weight `exp(−β H)`. The pair Hamiltonian of Eq. (1.1) uses inverse temperature
`2 * β` for the same dynamics, as proved in `HamiltonianRescaling`.
The minimal positive eigenvalue is characterized by attainment and minimality. The inverse
system size is only evaluated at positive system sizes, and every asymptotic bound is taken
at fixed inverse temperature along the full positive-integer sequence.
-/

section

namespace Papers.arxiv_2607_21798

open Filter Asymptotics

/-- The Heisenberg-picture generator of Eq. (1.1) with all `3n` local spin jumps. -/
noncomputable def pairDavies (n : ℕ+) (β : ℝ) :=
  daviesLinearMap (pairHamiltonian n) (hamiltonians_isHermitian n).1
    (fun j : Fin 3 × Fin (n : ℕ) ↦ siteSpin j.1 j.2) β

/-- The generator for the rescaled Hamiltonian in Section 2, with identical local jumps. -/
noncomputable def workingDavies (n : ℕ+) (β : ℝ) :=
  daviesLinearMap (workingHamiltonian n) (hamiltonians_isHermitian n).2
    (fun j : Fin 3 × Fin (n : ℕ) ↦ siteSpin j.1 j.2) β

/-- The spectral gap is the least strictly positive eigenvalue of the dissipative operator `−L`. -/
def IsDaviesGap {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) : Prop :=
  IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g

/-- Characterization of the spectral gap as the least positive eigenvalue of the dissipation. -/
theorem isDaviesGap_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) :
    IsDaviesGap L g ↔ IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g := Iff.rfl

/-- A gap satisfying the definition is positive and is an actual eigenvalue. -/
theorem IsDaviesGap.eigenvalue {M : Type*} [AddCommGroup M] [Module ℂ M]
    {L : M →ₗ[ℂ] M} {g : ℝ} (h : IsDaviesGap L g) :
    0 < g ∧ Module.End.HasEigenvalue (-L) (g : ℂ) := h.1

/-- The minimum characterization determines at most one gap. -/
theorem IsDaviesGap.unique {M : Type*} [AddCommGroup M] [Module ℂ M]
    {L : M →ₗ[ℂ] M} {g h : ℝ} (hg : IsDaviesGap L g) (hh : IsDaviesGap L h) : g = h :=
  IsLeast.unique hg hh

/-- The three size-asymptotic clauses of Theorem 1.1 for the specified sequence of gaps. -/
def GapRegimes (β : ℝ) (gap : ℕ+ → ℝ) : Prop :=
  (β < 2 → gap =Θ[atTop] (fun _ ↦ (1 : ℝ))) ∧
  (2 < β → gap =Θ[atTop] (fun n ↦ (((n : ℕ) : ℝ))⁻¹)) ∧
  (β = 2 → (fun n : ℕ+ ↦ (((n : ℕ) : ℝ))⁻¹) =O[atTop] gap ∧
    gap =O[atTop] (fun n ↦ (Real.sqrt (n : ℕ))⁻¹))

/-- Literal reading of Theorem 1.1 in Eq. (1.1) units, recorded for the source audit. -/
def PrintedGapStatement : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∃ gap : ℕ+ → ℝ, (∀ n, IsDaviesGap (pairDavies n β) (gap n)) ∧
    GapRegimes β gap

/-- The main proof target. Here β is measured in the units of the Hamiltonian `−S_tot²/n`. -/
def WorkingGapStatement : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∃ gap : ℕ+ → ℝ, (∀ n, IsDaviesGap (workingDavies n β) (gap n)) ∧
    GapRegimes β gap

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.KMSVariational -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The finite-dimensional KMS Rayleigh principle

The least nonzero eigenvalue is attained on the orthogonal complement of the kernel.
We equip matrices with their physical KMS inner product only locally in the proof,
so their usual operator norm remains available to other results.
-/

section

namespace Papers.arxiv_2607_21798

open Matrix ComplexConjugate
open scoped InnerProductSpace

private theorem rayleigh_of_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} {r : ℝ} {x : E} (hx : x ≠ 0) (he : T x = (r : ℂ) • x) :
    (inner ℂ (T x) x).re / ‖x‖ ^ 2 = r := by
  rw [he, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, show (inner ℂ x x).re = ‖x‖ ^ 2
    from inner_self_eq_norm_sq (𝕜 := ℂ) x]
  simp [hx]

private theorem rayleigh_on_complement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hp : ∀ x, 0 ≤ (inner ℂ (T x) x).re) {x : E} (hx : x ≠ 0)
    (hxK : x ∈ (LinearMap.ker T)ᗮ) :
    ∃ g : ℝ, IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue T (r : ℂ)} g ∧
      IsLeast {r : ℝ | ∃ y : E, y ≠ 0 ∧ y ∈ (LinearMap.ker T)ᗮ ∧
        r = (inner ℂ (T y) y).re / ‖y‖ ^ 2} g := by
  let K := (LinearMap.ker T)ᗮ
  have hinv : ∀ ⦃y : E⦄, y ∈ K → T y ∈ K := by
    intro y _ v hv
    rw [← hT, LinearMap.mem_ker.mp hv, inner_zero_left]
  let S := T.restrict hinv
  have hs : S.IsSymmetric := hT.restrict_invariant hinv
  let : Nontrivial K := ⟨⟨⟨x, hxK⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let q := fun y : {y : K // y ≠ 0} ↦ (inner ℂ (S y) y).re / ‖(y : K)‖ ^ 2
  have : Nonempty {y : K // y ≠ 0} := ⟨⟨⟨x, hxK⟩, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let g := ⨅ y, q y
  have hq : ∀ y, 0 ≤ q y := fun y ↦ div_nonneg (hp (y : K)) (sq_nonneg _)
  have hle (y : K) (hy : y ≠ 0) : g ≤ (inner ℂ (S y) y).re / ‖y‖ ^ 2 :=
    ciInf_le (f := q) ⟨(0 : ℝ), by rintro _ ⟨z, rfl⟩; exact hq z⟩ ⟨y, hy⟩
  have hEig : Module.End.HasEigenvalue S (g : ℂ) := hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv, hv₀⟩ := hEig.exists_hasEigenvector
  have hev : S v = (g : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
  have hev' : T v = (g : ℂ) • (v : E) := congrArg Subtype.val hev
  have hvne : (v : E) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
  have hg₀ : g ≠ 0 := by
    intro heq
    have hvK : (v : E) ∈ LinearMap.ker T := by simpa [heq, LinearMap.mem_ker] using hev'
    exact hvne (inner_self_eq_zero.mp (v.property v hvK))
  have hpos : 0 < g := lt_of_le_of_ne (le_ciInf hq) hg₀.symm
  have hval : Module.End.HasEigenvalue T (g : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hev', hvne⟩
  refine ⟨g, ⟨⟨hpos, hval⟩, ?_⟩, ⟨⟨v, hvne, v.property,
    (rayleigh_of_eigen hvne hev').symm⟩, ?_⟩⟩
  · rintro r ⟨hr, he⟩
    obtain ⟨y, hy, hy₀⟩ := he.exists_hasEigenvector
    have hyK : y ∈ K := by
      intro z hz
      apply hT.orthogonalFamily_eigenspaces (show (0 : ℂ) ≠ r from
        Ne.symm (Complex.ofReal_ne_zero.mpr hr.ne')) ⟨z, ?_⟩ ⟨y, hy⟩
      simpa only [Module.End.eigenspace_zero] using hz
    calc g ≤ (inner ℂ (T y) y).re / ‖y‖ ^ 2 :=
            hle ⟨y, hyK⟩ (fun h ↦ hy₀ (congrArg Subtype.val h))
         _ = r := rayleigh_of_eigen hy₀ (Module.End.mem_eigenspace_iff.mp hy)
  · rintro _ ⟨y, hy, hyK, rfl⟩
    exact hle ⟨y, hyK⟩ (fun h ↦ hy (congrArg Subtype.val h))

/-- The inner product on the full space of physical observables for a faithful Gibbs state. -/
@[expose, instance_reducible] noncomputable def kmsCore {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    InnerProductSpace.Core ℂ (Matrix d d ℂ) where
  inner := gibbsKMS H β
  conj_inner_symm x y := gibbsKMS_conj H β y x
  re_inner_nonneg := gibbsKMS_self_nonneg hH β
  add_left x y z := by
    simp [gibbsKMS, Matrix.mul_add, Matrix.add_mul, add_div]
  smul_left x y r := by
    simp [gibbsKMS, mul_div_assoc]
  definite x h := (gibbsKMS_self_eq_zero_iff hH β x).mp h

/-- Fact 2.1. For a KMS-symmetric dissipative generator the smallest positive
eigenvalue exists and is the attained minimum over nonzero kernel-orthogonal observables,
provided that at least one such observable exists. -/
theorem exists_isDaviesGap_kms_rayleigh {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ)
    (L : Module.End ℂ (Matrix d d ℂ))
    (hs : ∀ X Y, gibbsKMS H β ((-L) X) Y = gibbsKMS H β X ((-L) Y))
    (hp : ∀ X, 0 ≤ (gibbsKMS H β X ((-L) X)).re)
    {X : Matrix d d ℂ} (hx : X ≠ 0)
    (horth : ∀ Y, L Y = 0 → gibbsKMS H β Y X = 0) :
    ∃ g, IsDaviesGap L g ∧ IsLeast {r : ℝ | ∃ Y : Matrix d d ℂ, Y ≠ 0 ∧
      (∀ A, L A = 0 → gibbsKMS H β A Y = 0) ∧
      r = (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re} g := by
  let C : InnerProductSpace.Core ℂ (Matrix d d ℂ) := kmsCore hH β
  let : NormedAddCommGroup (Matrix d d ℂ) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Matrix d d ℂ) := InnerProductSpace.ofCore (inferInstance :
    PreInnerProductSpace.Core ℂ (Matrix d d ℂ))
  have hs' : (-L).IsSymmetric := hs
  have hp' : ∀ Y, 0 ≤ (inner ℂ ((-L) Y) Y).re :=
    fun Y ↦ by change 0 ≤ (gibbsKMS H β ((-L) Y) Y).re; rw [hs]; exact hp _
  have hmem (Y : Matrix d d ℂ) : Y ∈ (LinearMap.ker (-L))ᗮ ↔
      ∀ A, L A = 0 → gibbsKMS H β A Y = 0 := by
    simp only [Submodule.mem_orthogonal, LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
    rfl
  obtain ⟨g, hg, hmin⟩ := rayleigh_on_complement hs' hp' hx ((hmem X).mpr horth)
  refine ⟨g, (isDaviesGap_iff L g).mpr hg, ?_⟩
  have hquot (Y : Matrix d d ℂ) : (inner ℂ ((-L) Y) Y).re / ‖Y‖ ^ 2 =
      (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (gibbsKMS H β ((-L) Y) Y).re / _ = _
    rw [hs]
    rfl
  simpa only [hmem, hquot] using hmin

/-- A nonzero KMS-orthogonal test observable bounds the actual positive spectral gap. -/
theorem exists_isDaviesGap_le_rayleigh {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) (L : Module.End ℂ (Matrix d d ℂ))
    (hs : ∀ X Y, gibbsKMS H β ((-L) X) Y = gibbsKMS H β X ((-L) Y))
    (hp : ∀ X, 0 ≤ (gibbsKMS H β X ((-L) X)).re) {X : Matrix d d ℂ} (hx : X ≠ 0)
    (horth : ∀ Y, L Y = 0 → gibbsKMS H β Y X = 0) :
    ∃ g, IsDaviesGap L g ∧ g ≤ (gibbsKMS H β X ((-L) X)).re / (gibbsKMS H β X X).re := by
  obtain ⟨g, hg, hmin⟩ := exists_isDaviesGap_kms_rayleigh hH β L hs hp hx horth
  exact ⟨g, hg, hmin.2 ⟨X, hx, horth, rfl⟩⟩

end Papers.arxiv_2607_21798
end
end

/-! phase.LindbladDissipativity -/
section
open Matrix Papers.arxiv_2607_21798
open scoped InnerProductSpace ComplexConjugate ComplexOrder
namespace PhaseDiagram

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

/-- A faithful stationary trace controls the real parts of eigenvalues through the
Lindblad carré du champ. The drift may include a Hamiltonian correction. -/
theorem lindblad_eigenvalue_nonpos {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ)
    (F A : Matrix d d ℂ) (L : Module.End ℂ (Matrix d d ℂ))
    (hL : ∀ X, L X = Fᴴ*X*F + A*X + X*Aᴴ) (h1 : L 1 = 0)
    (hs : ∀ X Y, gibbsKMS H β (L X) Y = gibbsKMS H β X (L Y))
    {r : ℝ} {X : Matrix d d ℂ} (hne : X ≠ 0) (he : L X = (r:ℂ) • X) : r ≤ 0 := by
  let R := thermalWeight H (β/2)
  let stat := fun Y : Matrix d d ℂ => (R*R*Y).trace
  have hR : Rᴴ=R := (thermalWeight_isHermitian H _).eq
  have hz (Y : Matrix d d ℂ) : stat (L Y) = 0 := by
    have h := hs 1 Y
    rw [h1] at h
    simp only [gibbsKMS, conjTranspose_zero, mul_zero, zero_mul, trace_zero, zero_div,
      conjTranspose_one, mul_one] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right (Complex.ofReal_ne_zero.mpr (thermalPartition_pos hH β).ne')
  have hpos (Y : Matrix d d ℂ) : 0 ≤ (stat (Yᴴ*Y)).re := by
    have eq : stat (Yᴴ*Y) = ((Y*R)ᴴ*(Y*R)).trace := by
      dsimp [stat]
      rw [conjTranspose_mul,hR]
      conv_lhs => rw [mul_assoc,Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    rw [eq]
    exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  have hstrict : 0 < (stat (Xᴴ*X)).re := by
    have h : X*R ≠ 0 := by
      intro hh
      have z := congrArg (· * thermalWeight H (-(β/2))) hh
      apply hne
      simpa only [R, mul_assoc, thermalWeight_mul_neg hH, mul_one, zero_mul] using z
    have eq : stat (Xᴴ*X) = ((X*R)ᴴ*(X*R)).trace := by
      dsimp [stat]; rw [conjTranspose_mul,hR]; conv_lhs => rw [mul_assoc, Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    rw [eq]
    have hx := (Matrix.posSemidef_conjTranspose_mul_self (X*R)).trace_nonneg
    exact (Complex.pos_iff.mp (lt_of_le_of_ne hx (Ne.symm (mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)))).1
  have loss : Fᴴ*F + A + Aᴴ = 0 := by simpa [hL] using h1
  have carr : L (Xᴴ*X) - (L X)ᴴ*X - Xᴴ*(L X) = (F*X-X*F)ᴴ*(F*X-X*F) := by
    simp only [hL, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub]
    have z := congrArg (fun M => Xᴴ*M*X) loss
    simp only [mul_zero, zero_mul] at z
    linear_combination (norm := noncomm_ring) -z
  have tr := congrArg stat carr
  simp only [stat, mul_sub, trace_sub] at tr
  change stat (L (Xᴴ*X)) - stat ((L X)ᴴ*X) - stat (Xᴴ*L X) = _ at tr
  rw [hz, he] at tr
  simp only [stat, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, smul_eq_mul] at tr
  have res := congrArg Complex.re tr
  simp only [Complex.sub_re, Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at res
  by_contra hn
  have hr : 0 < r := lt_of_not_ge hn
  have hresult := hpos (F*X-X*F)
  simp only [stat, mul_sub, trace_sub, Complex.sub_re] at hresult
  dsimp only [stat] at hstrict
  linarith only [hresult, res, mul_pos hr hstrict]

/-- In a Hermitian eigenbasis, nonpositive eigenvalues make the negative generator form nonnegative. -/
theorem negative_form_of_eigenvalues {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (L : Module.End ℂ E) (hs : L.IsSymmetric)
    (hr : ∀ (r : ℝ) (X : E), X ≠ 0 → L X = (r:ℂ) • X → r ≤ 0) (X : E) :
    0 ≤ (inner ℂ X (-L X)).re := by
  let B := hs.eigenvectorBasis rfl
  rw [← B.repr.inner_map_map, map_neg, inner_neg_right, PiLp.inner_apply, Complex.neg_re, Complex.re_sum]
  apply neg_nonneg.mpr
  apply Finset.sum_nonpos
  intro i _
  have hi := hs.hasEigenvector_eigenvectorBasis rfl i
  have hsign := hr (hs.eigenvalues rfl i) (B i) hi.2 hi.apply_eq_smul
  simp only [B, hs.eigenvectorBasis_apply_self_apply, RCLike.inner_apply]
  rw [mul_assoc, Complex.mul_conj]
  change (((hs.eigenvalues rfl i : ℂ) * (Complex.normSq (B.repr X i) : ℂ))).re ≤ 0
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonpos_of_nonpos_of_nonneg hsign (Complex.normSq_nonneg _)

end PhaseDiagram
end

/-! TauCeti.Analysis.Matrix.Frobenius -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace Matrix
variable {𝕜 E m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
section Def
variable [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
/-- The Frobenius inner product `⟪A, B⟫_𝕜 = ∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜` on matrices with entries
in an inner product space, compatible with the Frobenius norm of
`Matrix.frobeniusSeminormedAddCommGroup`. Not declared as a global instance because there are
several natural choices of norm on matrices; it is available through
`open scoped Matrix.Norms.Frobenius`. -/
@[instance_reducible]
def frobeniusInnerProductSpace :
    letI : SeminormedAddCommGroup (Matrix m n E) := frobeniusSeminormedAddCommGroup
    InnerProductSpace 𝕜 (Matrix m n E) :=
  letI : SeminormedAddCommGroup (Matrix m n E) := frobeniusSeminormedAddCommGroup
  { __ := (frobeniusNormedSpace : NormedSpace 𝕜 (Matrix m n E))
    inner A B := ∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜
    norm_sq_eq_re_inner A := by
      rw [frobenius_norm_def, ← Real.rpow_natCast,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp [map_sum]
    conj_inner_symm A B := by simp
    add_left A B C := by simp [inner_add_left, Finset.sum_add_distrib]
    smul_left A B r := by simp [inner_smul_left, Finset.mul_sum] }
namespace Norms.Frobenius
attribute [scoped instance] Matrix.frobeniusInnerProductSpace
end Norms.Frobenius

open scoped Matrix.Norms.Frobenius
/-- The Frobenius inner product is the sum of the entrywise inner products. -/
@[simp]
theorem frobenius_inner_def (A B : Matrix m n E) :
    ⟪A, B⟫_𝕜 = ∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜 :=
  (rfl)
end Def
open scoped Matrix Matrix.Norms.Frobenius
/-- The Frobenius inner product of matrices over `𝕜` is `∑ i, ∑ j, conj (A i j) * B i j`. -/
theorem frobenius_inner_eq_sum_conj_mul (A B : Matrix m n 𝕜) :
    ⟪A, B⟫_𝕜 = ∑ i, ∑ j, conj (A i j) * B i j := by
  simp only [frobenius_inner_def, RCLike.inner_apply']
/-- The Frobenius inner product of matrices over `𝕜` is the trace of `Aᴴ * B`. -/
theorem frobenius_inner_eq_trace_conjTranspose_mul (A B : Matrix m n 𝕜) :
    ⟪A, B⟫_𝕜 = (Aᴴ * B).trace := by
  simp only [frobenius_inner_eq_sum_conj_mul, trace, diag_apply, Matrix.mul_apply,
    conjTranspose_apply,
    RCLike.star_def]
  exact Finset.sum_comm
end Matrix
end
end
end

/-! PaperLib.LinearAlgebra.Matrix.FrobeniusRayleigh.FrobeniusAPI -/
section
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
section
noncomputable section
open scoped ComplexConjugate InnerProductSpace Matrix
namespace Matrix
variable {𝕜 m n l : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
/-- The explicit Frobenius inner product `⟨A, B⟩_F = tr(Aᴴ B)` of matrices `A, B : Matrix m n 𝕜`,
callable without opening a scoped `Norm` instance. -/
def frobInnerProd (A B : Matrix m n 𝕜) : 𝕜 :=
  (Aᴴ * B).trace
/-- Definitional unfolding of `Matrix.frobInnerProd`. -/
theorem frobInnerProd_def (A B : Matrix m n 𝕜) :
    frobInnerProd A B = (Aᴴ * B).trace := by
  rfl
/-- The explicit squared Frobenius norm `‖A‖_F² = ∑ i, ∑ j, ‖A i j‖²` of a matrix
`A : Matrix m n 𝕜`, callable without opening a scoped `Norm` instance. -/
def frobNormSqOf (A : Matrix m n 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2
/-- Definitional unfolding of `Matrix.frobNormSqOf`. -/
theorem frobNormSqOf_def (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rfl
/-- The explicit Frobenius norm `‖A‖_F = √(∑ i, ∑ j, ‖A i j‖²)` of a matrix
`A : Matrix m n 𝕜`, callable without opening a scoped `Norm` instance. -/
def frobNormOf (A : Matrix m n 𝕜) : ℝ :=
  Real.sqrt (frobNormSqOf A)
/-- Definitional unfolding of `Matrix.frobNormOf`. -/
theorem frobNormOf_def (A : Matrix m n 𝕜) :
    frobNormOf A = Real.sqrt (frobNormSqOf A) := by
  rfl
open scoped Matrix.Norms.Frobenius in
/-- `Matrix.frobInnerProd` coincides with the scoped TauCeti Frobenius inner product. -/
theorem frobInnerProd_eq_frobenius_inner (A B : Matrix m n 𝕜) :
    frobInnerProd A B = ⟪A, B⟫_𝕜 :=
  (frobenius_inner_eq_trace_conjTranspose_mul A B).symm
open scoped Matrix.Norms.Frobenius in
/-- `Matrix.frobNormOf` coincides with the scoped Mathlib Frobenius norm. -/
theorem frobNormOf_eq_frobenius_norm (A : Matrix m n 𝕜) :
    frobNormOf A = ‖A‖ := by
  rw [frobNormOf_def, frobNormSqOf_def, frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
/-- Entrywise expansion of `Matrix.frobInnerProd`: `⟨A, B⟩_F = ∑ i, ∑ j, conj (A i j) * B i j`. -/
theorem frobInnerProd_eq_sum_conj_mul (A B : Matrix m n 𝕜) :
    frobInnerProd A B = ∑ i, ∑ j, conj (A i j) * B i j := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobInnerProd_eq_frobenius_inner, frobenius_inner_eq_sum_conj_mul]
/-- Self-pairing equals the squared Frobenius norm cast into `𝕜`. -/
@[simp]
theorem frobInnerProd_self (A : Matrix m n 𝕜) :
    frobInnerProd A A = (frobNormSqOf A : 𝕜) := by
  rw [frobInnerProd_eq_sum_conj_mul, frobNormSqOf_def, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.conj_mul, RCLike.ofReal_pow]
/-- Trace formula `Re tr(Aᴴ A) = ‖A‖_F²` over any `[RCLike 𝕜]`. -/
theorem re_trace_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    RCLike.re (Aᴴ * A).trace = frobNormSqOf A := by
  rw [← frobInnerProd_def, frobInnerProd_self, RCLike.ofReal_re]
/-- Nonnegativity of `Matrix.frobNormSqOf`. -/
theorem frobNormSqOf_nonneg (A : Matrix m n 𝕜) : 0 ≤ frobNormSqOf A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Nonnegativity of `Matrix.frobNormOf`. -/
theorem frobNormOf_nonneg (A : Matrix m n 𝕜) : 0 ≤ frobNormOf A :=
  Real.sqrt_nonneg _
@[simp]
theorem frobNormOf_sq (A : Matrix m n 𝕜) : frobNormOf A ^ 2 = frobNormSqOf A :=
  Real.sq_sqrt (frobNormSqOf_nonneg A)
@[simp]
theorem frobNormSqOf_smul (c : 𝕜) (A : Matrix m n 𝕜) :
    frobNormSqOf (c • A) = ‖c‖ ^ 2 * frobNormSqOf A := by
  simp [frobNormSqOf_def, mul_pow, Finset.mul_sum]
@[simp]
theorem frobNormOf_smul (c : 𝕜) (A : Matrix m n 𝕜) :
    frobNormOf (c • A) = ‖c‖ * frobNormOf A := by
  rw [frobNormOf_def, frobNormSqOf_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), frobNormOf_def]
@[simp]
theorem frobNormSqOf_conjTranspose (A : Matrix m n 𝕜) : frobNormSqOf Aᴴ = frobNormSqOf A := by
  rw [frobNormSqOf_def, frobNormSqOf_def, Finset.sum_comm]
  simp [conjTranspose_apply]
@[simp]
theorem frobNormOf_conjTranspose (A : Matrix m n 𝕜) : frobNormOf Aᴴ = frobNormOf A := by
  simp [frobNormOf_def]
/-- **Triangle inequality** for the explicit Frobenius norm. -/
theorem frobNormOf_add_le (A B : Matrix m n 𝕜) :
    frobNormOf (A + B) ≤ frobNormOf A + frobNormOf B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNormOf_eq_frobenius_norm] using norm_add_le A B
/-- Column-norm decomposition of `Matrix.frobNormSqOf`. -/
private theorem frobNormSqOf_eq_sum_col_sq (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 := by
  rw [frobNormSqOf_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
open scoped Matrix.Norms.L2Operator in
/-- **Strong left operator-Frobenius bound**: `‖A B‖_F ≤ ‖A‖_op ‖B‖_F` for any rectangular
matrices `A : Matrix m n 𝕜` and `B : Matrix n l 𝕜`. -/
theorem frobNormOf_mul_le_l2OpNorm_mul [DecidableEq n] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ ‖A‖ * frobNormOf B := by
  rw [frobNormOf_def, frobNormOf_def, ← Real.sqrt_sq (norm_nonneg A),
    ← Real.sqrt_mul (sq_nonneg ‖A‖)]
  refine Real.sqrt_le_sqrt ?_
  rw [frobNormSqOf_eq_sum_col_sq (A * B), frobNormSqOf_eq_sum_col_sq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcol :
      WithLp.toLp 2 (fun i : m ↦ (A * B) i k) =
        (EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k))) := by
    ext i
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol]
  have hbound := A.l2_opNorm_mulVec (WithLp.toLp 2 (fun j : n ↦ B j k))
  calc
    ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k)))‖ ^ 2
        ≤ (‖A‖ * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = ‖A‖ ^ 2 * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖ ^ 2 := mul_pow ..
open scoped Matrix.Norms.L2Operator in
/-- **Strong right operator-Frobenius bound**: `‖A B‖_F ≤ ‖A‖_F ‖B‖_op` for any rectangular
matrices `A : Matrix m n 𝕜` and `B : Matrix n l 𝕜`. -/
theorem frobNormOf_mul_le_mul_l2OpNorm [DecidableEq l] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ frobNormOf A * ‖B‖ := by
  classical
  calc
    frobNormOf (A * B) = frobNormOf (A * B)ᴴ := (frobNormOf_conjTranspose _).symm
    _ = frobNormOf (Bᴴ * Aᴴ) := by rw [conjTranspose_mul]
    _ ≤ ‖Bᴴ‖ * frobNormOf Aᴴ := frobNormOf_mul_le_l2OpNorm_mul Bᴴ Aᴴ
    _ = frobNormOf A * ‖B‖ := by rw [l2_opNorm_conjTranspose, frobNormOf_conjTranspose, mul_comm]
end Matrix
end
end
end

/-! Papers.arxiv_2607_21798.ProductCommutator -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# KMS estimate for a product commutator

Appendix E compares local and two-site jumps. Conjugation by the thermal quarter weight
converts the KMS norm into a Hilbert–Schmidt norm, for which multiplication on either side
is bounded by the corresponding operator norm.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The exponential definition of the unnormalized Gibbs weight. -/
theorem thermalWeight_eq_exp {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) :
    thermalWeight H t = NormedSpace.exp ((-t) • H) := by
  rw [thermalWeight, cfc_comp_const_mul (-t) Real.exp H
    (Real.continuous_exp.continuousOn) hH.isSelfAdjoint]
  exact CFC.real_exp_eq_normedSpace_exp ((isSelfAdjoint_iff.mpr (star_trivial (-t))).smul
    hH.isSelfAdjoint)

/-- Hilbert–Schmidt representation of the squared KMS norm, with the Gibbs normalization. -/
theorem gibbsKMS_re_eq_frobenius (H : Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    let Q := thermalWeight H (β / 4)
    (gibbsKMS H β X X).re = Matrix.frobNormOf (Q * X * Q) ^ 2 / thermalPartition H β := by
  intro Q
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re, Matrix.frobNormOf_sq]
  congr 1
  exact Matrix.re_trace_conjTranspose_mul_self (Q * X * Q)

/-- Lemma E.2. The two modular norm estimates needed by the product rule give the stated
bound for arbitrary complex observables. Taking the two signs of β for both jumps as in the
manuscript supplies these estimates. -/
theorem product_commutator_kms_bound [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β c : ℝ) (A B X : Matrix d d ℂ)
    (hA : ‖NormedSpace.exp ((-(β / 4)) • H) * A * NormedSpace.exp ((β / 4) • H)‖ ≤ c)
    (hB : ‖NormedSpace.exp ((β / 4) • H) * B * NormedSpace.exp ((-(β / 4)) • H)‖ ≤ c) :
    let D := fun J : Matrix d d ℂ ↦ J * X - X * J
    (gibbsKMS H β (D (A * B)) (D (A * B))).re ≤
      2 * c ^ 2 * ((gibbsKMS H β (D A) (D A)).re + (gibbsKMS H β (D B) (D B)).re) := by
  intro D
  let Q := thermalWeight H (β / 4)
  let V := thermalWeight H (-(β / 4))
  have hqv : Q * V = 1 := thermalWeight_mul_neg hH _
  have hvq : V * Q = 1 := by simpa only [neg_neg] using thermalWeight_mul_neg hH (-(β / 4))
  have ha : ‖Q * A * V‖ ≤ c := by simpa only [Q, V, thermalWeight_eq_exp hH, neg_neg] using hA
  have hb : ‖V * B * Q‖ ≤ c := by simpa only [Q, V, thermalWeight_eq_exp hH, neg_neg] using hB
  have hprod : Q * D (A * B) * Q =
      (Q * A * V) * (Q * D B * Q) + (Q * D A * Q) * (V * B * Q) := by
    have h₁ : (Q * A * V) * (Q * D B * Q) = (Q * A) * (D B * Q) := by
      simp only [mul_assoc, ← mul_assoc V Q, hvq, one_mul]
    have h₂ : (Q * D A * Q) * (V * B * Q) = (Q * D A) * (B * Q) := by
      simp only [mul_assoc, ← mul_assoc Q V, hqv, one_mul]
    rw [h₁, h₂]
    dsimp [D]
    noncomm_ring
  let f := fun J : Matrix d d ℂ ↦ Matrix.frobNormOf (Q * D J * Q)
  have hf (J : Matrix d d ℂ) : 0 ≤ f J := Matrix.frobNormOf_nonneg _
  have hh : f (A * B) ≤ c * (f A + f B) := calc
    _ ≤ Matrix.frobNormOf ((Q * A * V) * (Q * D B * Q)) +
        Matrix.frobNormOf ((Q * D A * Q) * (V * B * Q)) := by
      unfold f
      rw [hprod]
      exact Matrix.frobNormOf_add_le _ _
    _ ≤ ‖Q * A * V‖ * f B + f A * ‖V * B * Q‖ :=
      add_le_add (Matrix.frobNormOf_mul_le_l2OpNorm_mul _ _)
        (Matrix.frobNormOf_mul_le_mul_l2OpNorm _ _)
    _ ≤ c * f B + f A * c :=
      add_le_add (mul_le_mul_of_nonneg_right ha (hf B)) (mul_le_mul_of_nonneg_left hb (hf A))
    _ = _ := by ring
  have hsq := pow_le_pow_left₀ (hf (A * B)) hh 2
  have hsum : (f A + f B) ^ 2 ≤ 2 * ((f A) ^ 2 + (f B) ^ 2) := by
    nlinarith [sq_nonneg (f A - f B)]
  have H₂ := mul_le_mul_of_nonneg_left hsum (sq_nonneg c)
  rw [mul_pow] at hsq
  simp only [gibbsKMS_re_eq_frobenius, ← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (thermalPartition_pos hH β).le
  change (f (A * B)) ^ 2 ≤ 2 * c ^ 2 * ((f A) ^ 2 + (f B) ^ 2)
  linarith only [hsq, H₂, show c ^ 2 * (2 * ((f A) ^ 2 + (f B) ^ 2)) =
    2 * c ^ 2 * ((f A) ^ 2 + (f B) ^ 2) by ring]

end Papers.arxiv_2607_21798
end
end

/-! phase.CorrectedCoherentEnergy -/
section
open Matrix MFHeisGibbs MFHeisGibbs.Supplement Papers.arxiv_2607_21798
open scoped ComplexConjugate InnerProductSpace
namespace PhaseDiagram

variable {n : ℕ} {H : Op n}

open scoped Matrix.Norms.L2Operator in
theorem general_KMS_eq (hH : H.IsHermitian) (β : ℝ) (X Y : Op n) :
    SysBathGibbs.kmsInner β H X Y = gibbsKMS H β X Y := by
  have he (t : ℝ) : NormedSpace.exp ((-(t:ℂ)) • H) = thermalWeight H t := by
    rw [thermalWeight_eq_exp hH, ← Complex.ofReal_neg, Complex.coe_smul]
  have pos := thermalPartition_pos hH β
  simp only [SysBathGibbs.kmsInner, SysBathGibbs.gibbsPow, he, one_div_mul_eq_div,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, ← Complex.ofReal_mul,
    ← Real.rpow_add (show 0 < (thermalWeight H β).trace.re from pos)]
  rw [show -(1/2:ℝ) + -(1/2) = -1 by norm_num, Real.rpow_neg_one, Complex.ofReal_inv, gibbsKMS]
  simp only [div_eq_inv_mul, thermalPartition]

private theorem correction_adjoint (hH : H.IsHermitian) (β : ℝ) (D : Op n) (hD : D.IsHermitian) :
    (cohCorr hH β D)ᴴ = cohCorr hH β D := by
  change (bohrFilter hH (fun u => (Complex.I / 2) * (Real.tanh (β*u/4):ℂ)) D)ᴴ = _
  rw [general_filter_adj hH D hD]
  change bohrFilter _ _ _ = bohrFilter _ _ _
  congr 1
  funext u
  simp only [mul_neg, neg_div, Real.tanh_neg, map_mul, map_div₀, map_ofNat, Complex.conj_I,
    ← Complex.ofReal_neg, Complex.conj_ofReal]
  push_cast
  ring

private theorem kms_trace_generator (R F A X Y : Op n) (hF : R*Fᴴ=F*R) (hA : R*A=Aᴴ*R) :
    trace (R*(Fᴴ*X*F + A*X + X*Aᴴ)ᴴ*R*Y) =
      trace (R*Xᴴ*R*(Fᴴ*Y*F + A*Y + Y*Aᴴ)) := by
  have gain : trace (R*(Fᴴ*X*F)ᴴ*R*Y) = trace (R*Xᴴ*R*(Fᴴ*Y*F)) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    calc
      _ = trace (F * (R*Xᴴ*F*R*Y)) := by
        apply congrArg Matrix.trace
        linear_combination (norm := noncomm_ring) hF * Xᴴ * F * R * Y
      _ = trace ((R*Xᴴ*F*R*Y)*F) := trace_mul_comm _ _
      _ = _ := by
        apply congrArg Matrix.trace
        linear_combination (norm := noncomm_ring) -(R*Xᴴ*hF*Y*F)
  have left : trace (R*(A*X)ᴴ*R*Y) = trace (R*Xᴴ*R*(A*Y)) := by
    simp only [conjTranspose_mul, mul_assoc]
    rw [← mul_assoc Aᴴ R, ← hA, mul_assoc]
  have right : trace (R*(X*Aᴴ)ᴴ*R*Y) = trace (R*Xᴴ*R*(Y*Aᴴ)) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    calc
      _ = trace (Aᴴ*(R*Xᴴ*R*Y)) := by
        apply congrArg Matrix.trace
        linear_combination (norm := noncomm_ring) hA*Xᴴ*R*Y
      _ = _ := by rw [trace_mul_comm Aᴴ]; simp only [mul_assoc]
  simpa only [conjTranspose_add, mul_add, add_mul, trace_add] using
    congrArg₂ (· + ·) (congrArg₂ (· + ·) gain left) right

/-- General coherent corrections preserve KMS symmetry and give a positive Dirichlet form. -/
theorem coherent_general_positive (hH : H.IsHermitian) (β : ℝ) {h : ℝ → ℂ} (hh : KMSRel h)
    (K : Op n) (hK : K.IsHermitian) (X : Op n) :
    0 ≤ dirichletH H β (LCK hH β h K) X := by
  let F := filtJump hH β h K
  let D := Fᴴ*F
  let A := -(1/2:ℂ) • D + Complex.I • cohCorr hH β D
  let L := LCK hH β h K
  have hD : D.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
  have hC := correction_adjoint hH β D hD
  have hA : Aᴴ = -(1/2:ℂ) • D - Complex.I • cohCorr hH β D := by
    simp [A,hC,hD.eq, sub_eq_add_neg, Complex.star_def]
  have hL (Y : Op n) : L Y = Fᴴ*Y*F + A*Y + Y*Aᴴ := by
    rw [hA]
    simp only [L, LCK, genT, sandwich, conjMap, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.coe_mk, AddHom.coe_mk,
      mul_one, A,D,F, add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub]
    module
  have h1 : L 1 = 0 := by
    rw [hL,hA]
    simp [A,D,← two_smul ℂ, smul_smul]
    module
  have hs (Y Z : Op n) : gibbsKMS H β (L Y) Z = gibbsKMS H β Y (L Z) := by
    rw [hL,hL]
    exact congrArg (fun z : ℂ => z / (thermalPartition H β:ℂ))
      (kms_trace_generator (thermalWeight H (β/2)) F A Y Z (filtered_jump_modular hH K hK β hh)
        (corrected_drift_modular hH β D hD))
  let C := kmsCore hH β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  rw [dirichletH, general_KMS_eq hH]
  exact negative_form_of_eigenvalues L hs (fun r Y hne he => lindblad_eigenvalue_nonpos hH β F A L hL h1 hs hne he) X

end PhaseDiagram
end

/-! phase.TransferWeight -/
section
open MFHeisGibbs MFHeisGibbs.Supplement Real Set MeasureTheory
open scoped ENNReal
namespace PhaseDiagram

private theorem square_gaussian {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (t : ℝ) :
    gHat β s t ^ 2 = β / (s * √(2 * π)) * exp (-(β*t)^2 / (2*s^2)) := by
  rw [gHat, mul_pow, sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem transfer_weight_lower {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (ω y : ℝ) :
    β / (2*s*√(2*π)) * exp (-(β*|ω|-y+s^2/2)^2 / (2*s^2)) ≤
      wM β s ω * ‖hOm β s ω true (-y)‖^2 := by
  rw [metropolis_weight hβ.le, hOm_norm_square, neg_neg]
  have e : exp (-(β*|ω|-y+s^2/2)^2 / (2*s^2)) =
      exp (-s^2/8) * exp (-(β*|ω|)/2) * exp (y/2) * exp (-(β*|ω|-y)^2/(2*s^2)) := by
    simp only [← Real.exp_add]
    congr 1
    field_simp
    ring
  have pair : β / (s*√(2*π)) * exp (-(β*|ω|-y)^2/(2*s^2)) ≤
      gHat β s (ω - -y/β)^2 + gHat β s (ω + -y/β)^2 := by
    by_cases hw : 0 ≤ ω
    · apply le_trans (le_of_eq ?_) (le_add_of_nonneg_left (sq_nonneg _))
      rw [square_gaussian hβ hs, abs_of_nonneg hw]
      congr 3
      field_simp
      ring
    · apply le_trans (le_of_eq ?_) (le_add_of_nonneg_right (sq_nonneg _))
      rw [square_gaussian hβ hs, abs_of_nonpos (le_of_lt (lt_of_not_ge hw))]
      congr 2
      field_simp
      ring
  rw [e]
  have ineq := mul_le_mul_of_nonneg_left pair (show 0 ≤ exp (-s^2/8) * exp (-(β*|ω|)/2) * exp (y/2) / 2 by positivity)
  simp only [div_eq_mul_inv, mul_inv] at ineq ⊢
  ring_nf at ineq ⊢
  exact ineq

theorem transfer_min_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (f : ℝ → ℂ) : 0 ≤ minSqOn Λ f := by
  exact le_csInf ((nonempty_Icc.mpr (by linarith)).image _) (by rintro _ ⟨x,_,rfl⟩; positivity)

private theorem min_le_at_zero {Λ : ℝ} (hΛ : 0 ≤ Λ) (f : ℝ → ℂ) : minSqOn Λ f ≤ ‖f 0‖^2 := by
  unfold minSqOn
  apply csInf_le (s := (fun x => ‖f x‖^2) '' Icc (-Λ) 0)
  · exact ⟨0,by rintro _ ⟨x,_,rfl⟩; positivity⟩
  · exact ⟨0,⟨by linarith, le_rfl⟩,rfl⟩

private theorem min_measurable {Λ : ℝ} (_hΛ : 0 ≤ Λ) (β s : ℝ) :
    Measurable fun ω => minSqOn Λ (hOm β s ω true) := by
  let S := Set.Icc (-Λ) 0
  have h (ω : ℝ) : minSqOn Λ (hOm β s ω true) = ⨅ x : S, ‖hOm β s ω true x‖^2 := by
    unfold minSqOn iInf
    congr 1
    exact Set.image_eq_range _ _
  simp_rw [h]
  apply UpperSemicontinuous.measurable
  apply upperSemicontinuous_ciInf
  · intro ω
    exact ⟨0,by rintro _ ⟨x,rfl⟩; positivity⟩
  · intro x
    apply Continuous.upperSemicontinuous
    unfold hOm kOm gHat
    fun_prop



theorem transfer_integrable {β s Λ : ℝ} (hβ : 0 < β) (hs : 0 < s) (hΛ : 0 ≤ Λ) :
    Integrable fun ω => wM β s ω * minSqOn Λ (hOm β s ω true) := by
  have hw (ω : ℝ) : 0 ≤ wM β s ω := by rw [metropolis_weight hβ.le]; positivity
  have hw1 (ω : ℝ) : wM β s ω ≤ 1 := by
    rw [metropolis_weight hβ.le, ← Real.exp_add, Real.exp_le_one_iff]
    linarith [sq_nonneg s, mul_nonneg hβ.le (abs_nonneg ω)]
  have hi := (integrable_exp_neg_mul_sq (show 0 < β^2/(2*s^2) by positivity)).const_mul (β/(s*√(2*π)))
  apply hi.mono' ((show Measurable (fun ω => wM β s ω) by simp_rw [metropolis_weight hβ.le]; fun_prop).mul
    (min_measurable hΛ β s)).aestronglyMeasurable
  filter_upwards [] with ω
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw _) (transfer_min_nonneg hΛ _))]
  calc
    _ ≤ ‖hOm β s ω true 0‖^2 := (mul_le_of_le_one_left (transfer_min_nonneg hΛ _) (hw1 ω)).trans (min_le_at_zero hΛ _)
    _ = _ := by
      simp only [hOm_norm_square, neg_zero, zero_div, Real.exp_zero, one_mul, sub_zero, add_zero,
        square_gaussian hβ hs]
      have e : -(β*ω)^2 / (2*s^2) = -(β^2/(2*s^2))*ω^2 := by ring
      rw [e]
      ring

theorem ceff_finite_lower {β s Λ t : ℝ} (hβ : 0 < β) (hs : 0 < s) (hΛ : 0 ≤ Λ) (ht : 0 < t) :
    t*β/(s*√(2*π))*exp (-(max Λ (β*t)+s^2/2)^2 / (2*s^2)) ≤ ceff β s Λ (ENNReal.ofReal t) := by
  let K := β/(2*s*√(2*π))*exp (-(max Λ (β*t)+s^2/2)^2 / (2*s^2))
  have h1 (ω : ℝ) (hω : |ω| ≤ t) : K ≤ wM β s ω * minSqOn Λ (hOm β s ω true) := by
    have hw : 0 < wM β s ω := by rw [metropolis_weight hβ.le]; positivity
    apply (div_le_iff₀' hw).mp
    apply le_csInf ((nonempty_Icc.mpr (by linarith)).image _)
    rintro _ ⟨x,hx,rfl⟩
    apply (div_le_iff₀' hw).mpr
    apply le_trans _ (by simpa only [neg_neg] using transfer_weight_lower hβ hs ω (-x))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply neg_le_neg
    apply sq_le_sq'
    · have hL := le_max_left Λ (β*t)
      linarith [hx.1, mul_nonneg hβ.le (abs_nonneg ω), sq_nonneg s]
    · have hT := le_max_right Λ (β*t)
      linarith [hx.2, mul_le_mul_of_nonneg_left hω hβ.le]
  have S : {ω : ℝ | ENNReal.ofReal |ω| ≤ ENNReal.ofReal t} = Icc (-t) t := by
    ext ω
    simp only [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff ht.le, abs_le, mem_Icc]
  rw [ceff,S]
  have bound := setIntegral_mono_on (f := fun _ : ℝ => K) (g := fun ω => wM β s ω * minSqOn Λ (hOm β s ω true))
    (integrableOn_const (by simp)) (transfer_integrable hβ hs hΛ).integrableOn measurableSet_Icc
    (fun ω h => h1 ω (abs_le.mpr h))
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -t ≤ t), smul_eq_mul] at bound
  dsimp only [K] at bound
  simp only [div_eq_mul_inv, mul_inv] at bound ⊢
  ring_nf at bound ⊢
  exact bound

end PhaseDiagram
end

/-! phase.TransferTail -/
section
open MFHeisGibbs MFHeisGibbs.Supplement Real Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace PhaseDiagram

private theorem normal_upper_tail (a : ℝ) : 1 - normalCdf a = ∫ x in Ioi a, gaussianPDFReal 0 1 x := by
  rw [normalCdf, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic, measureReal_def,
    gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      fun x _ => gaussianPDFReal_nonneg 0 1 x)]

private theorem affine_normal_tail {b : ℝ} (hb : 0 < b) (c t : ℝ) :
    (∫ x in Ioi t, b * gaussianPDFReal 0 1 (b*x+c)) = 1-normalCdf (b*t+c) := by
  rw [normal_upper_tail]
  convert integral_comp_mul_deriv_Ioi (f := fun x => b*x+c) (f' := fun _ => b)
    (g := gaussianPDFReal 0 1) (a := t) (by fun_prop)
    ((tendsto_id.const_mul_atTop hb).atTop_add (tendsto_const_nhds (x := c)))
    (fun x _ => by simpa using ((hasDerivAt_const_mul b).add_const c).hasDerivWithinAt)
    (by unfold gaussianPDFReal; fun_prop) (integrable_gaussianPDFReal _ _).integrableOn
    ((((integrable_gaussianPDFReal 0 1).comp_add_right c).comp_mul_left' hb.ne').mul_const b).integrableOn using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp [mul_comm]

theorem ceff_infinite_lower {β s Λ : ℝ} (hβ : 0 < β) (hs : 0 < s) (hΛ : 0 ≤ Λ) :
    1 - normalCdf (max (s/2) (Λ/(2*s))) ≤ ceff β s Λ ⊤ := by
  let t := max 0 ((Λ-s^2)/(2*β))
  let b := β/s
  let c := s/2
  let density := fun x => b * gaussianPDFReal 0 1 (b*x+c)
  let oneTail := (Ioi t).indicator (fun x => density x/2)
  have hb : 0 < b := div_pos hβ hs
  have ht : 0 ≤ t := le_max_left ..
  have hi : Integrable oneTail :=
    (((((integrable_gaussianPDFReal 0 1).comp_add_right c).comp_mul_left' hb.ne').const_mul b).div_const 2).indicator measurableSet_Ioi
  have hi' : Integrable (fun x => oneTail (-x)) := hi.comp_neg
  have hxTail (ω : ℝ) (hω : t < |ω|) :
      density |ω|/2 ≤ wM β s ω * minSqOn Λ (hOm β s ω true) := by
    have hw : 0 < wM β s ω := by rw [metropolis_weight hβ.le]; positivity
    apply (div_le_iff₀' hw).mp
    apply le_csInf ((nonempty_Icc.mpr (by linarith)).image _)
    rintro _ ⟨x,hx,rfl⟩
    apply (div_le_iff₀' hw).mpr
    apply le_trans _ (by simpa only [neg_neg] using transfer_weight_lower hβ hs ω (-x))
    have hCut := (div_le_iff₀ (show 0 < 2*β by positivity)).mp ((le_max_right ..).trans hω.le)
    have one : (β*|ω| + x + s^2/2)^2 ≤ (β*|ω|+s^2/2)^2 := by
      apply sq_le_sq' <;> linarith [hx.1, hx.2]
    have e : - (b*|ω|+c)^2 / 2 = -(β*|ω|+s^2/2)^2/(2*s^2) := by
      dsimp [b,c]
      field_simp <;> ring
    simp only [density, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [e]
    rw [show β*|ω| - -x = β*|ω|+x by ring]
    calc
      _ = β/(2*s*√(2*π)) * exp (-(β*|ω|+s^2/2)^2/(2*s^2)) := by dsimp [b]; ring
      _ ≤ _ := by gcongr
  have point (ω : ℝ) : oneTail ω + oneTail (-ω) ≤ wM β s ω * minSqOn Λ (hOm β s ω true) := by
    by_cases hp : t < ω
    · have hn : ¬ t < -ω := by linarith
      simpa [oneTail, Set.indicator, hp, hn, abs_of_pos (lt_of_le_of_lt ht hp)] using
        hxTail ω (by rwa [abs_of_pos (lt_of_le_of_lt ht hp)])
    by_cases hn : t < -ω
    · have hw : ω < 0 := by linarith
      simpa [oneTail, Set.indicator, hp, hn, abs_of_neg hw] using hxTail ω (by rwa [abs_of_neg hw])
    · simp only [oneTail, Set.indicator, Set.mem_Ioi, hp, hn, ↓reduceIte, zero_add]
      apply mul_nonneg _ (transfer_min_nonneg hΛ _)
      rw [metropolis_weight hβ.le]
      positivity
  have I := integral_mono (hi.add hi') (transfer_integrable hβ hs hΛ) point
  simp only [Pi.add_apply] at I
  rw [integral_add hi hi', integral_neg_eq_self] at I
  have I1 : (∫ x, oneTail x) = (1-normalCdf (b*t+c))/2 := by
    rw [show (∫ x, oneTail x) = ∫ x in Ioi t, density x / 2 from integral_indicator measurableSet_Ioi]
    rw [integral_div, ← affine_normal_tail hb c t]
  rw [I1] at I
  have T : b*t+c = max (s/2) (Λ/(2*s)) := by
    dsimp [t,b,c]
    rw [mul_max_of_nonneg _ _ hb.le, mul_zero, ← max_add_add_right, zero_add]
    congr 1
    dsimp [b]
    field_simp <;> ring
  rw [T] at I
  simpa [ceff] using (by linarith only [I] : 1-normalCdf (max (s/2) (Λ/(2*s))) ≤ _)

end PhaseDiagram
end

/-! phase.TransferRayleigh -/
section
open MFHeisGibbs MFHeisGibbs.Supplement MeasureTheory Set
open scoped ENNReal
namespace PhaseDiagram

private theorem min_both (β s ω Λ : ℝ) :
    minSqOn Λ (hOm β s ω true) = minSqOn Λ (hOm β s ω false) := by
  simp only [minSqOn, hOm_norm_square]

/-- Finite and infinite truncations transfer any pointwise family comparison
once the full energy is expressed as an integral of nonnegative coherent forms. -/
theorem comparison_from_energy {n : ℕ} {H : Op n} (hH : H.IsHermitian)
    {β s Λ : ℝ} (hβ : 0 < β) (hs : 0 < s) (hΛ : 0 ≤ Λ) {A : Type} [Fintype A] (K : A → Op n)
    (V : Submodule ℂ (Op n)) (ωt : ℝ≥0∞) (κ : ℝ)
    (hex : ∃ X ∈ V, 0 < gibbsVarH H β X)
    (hbound : ∀ X ∈ V, ∀ ω : ℝ, ENNReal.ofReal |ω| ≤ ωt → ∀ pm : Bool,
        κ * minSqOn Λ (hOm β s ω pm) * gibbsVarH H β X ≤
          dirichletH H β (LCh hH β (hOm β s ω pm) K) X)
    (henergy : ∀ X : Op n, let F := fun ω => wM β s ω * ((dirichletH H β (LCh hH β (hOm β s ω true) K) X +
        dirichletH H β (LCh hH β (hOm β s ω false) K) X)/2)
      Integrable F ∧ dirichletH H β (LFfam hH β s fM K) X = ∫ ω, F ω)
    (hpos : ∀ X : Op n, ∀ ω p, 0 ≤ dirichletH H β (LCh hH β (hOm β s ω p) K) X) :
    κ * ceff β s Λ ωt ≤ sectorGapH H β (LFfam hH β s fM K) (V : Set (Op n)) := by
  apply le_csInf
  · obtain ⟨X,hx,hv⟩ := hex
    exact ⟨_, X,hx,hv,rfl⟩
  rintro r ⟨X,hx,hv,rfl⟩
  apply (le_div_iff₀ hv).mpr
  let S := {ω : ℝ | ENNReal.ofReal |ω| ≤ ωt}
  have hS : MeasurableSet S := by
    apply measurableSet_le _ measurable_const
    fun_prop
  let q := fun ω p => dirichletH H β (LCh hH β (hOm β s ω p) K) X
  let F := fun ω => wM β s ω * ((q ω true + q ω false)/2)
  have hF : Integrable F := (henergy X).1
  have hw (ω : ℝ) : 0 ≤ wM β s ω := by rw [metropolis_weight hβ.le]; positivity
  have hpoint (ω : ℝ) (hw' : ω ∈ S) :
      (κ*gibbsVarH H β X)*(wM β s ω*minSqOn Λ (hOm β s ω true)) ≤ F ω := by
    have ht := hbound X hx ω hw' true
    have hf := hbound X hx ω hw' false
    rw [← min_both] at hf
    have h : κ*minSqOn Λ (hOm β s ω true)*gibbsVarH H β X ≤ (q ω true+q ω false)/2 := by
      dsimp [q]; linarith only [ht,hf]
    calc
      _ = wM β s ω*(κ*minSqOn Λ (hOm β s ω true)*gibbsVarH H β X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (hw _)
  calc
    _ = ∫ ω in S, (κ*gibbsVarH H β X)*(wM β s ω*minSqOn Λ (hOm β s ω true)) := by
      rw [integral_const_mul]; unfold ceff; ring
    _ ≤ ∫ ω in S, F ω := setIntegral_mono_on (((transfer_integrable hβ hs hΛ).const_mul _).integrableOn)
      hF.integrableOn hS hpoint
    _ ≤ ∫ ω, F ω := setIntegral_le_integral hF (ae_of_all _ fun ω => mul_nonneg (hw _)
      (div_nonneg (add_nonneg (hpos X ω true) (hpos X ω false)) (by norm_num)))
    _ = _ := (henergy X).2.symm

end PhaseDiagram
end

/-! phase.GeneralEnergyTransfer -/
section
open scoped ENNReal
open MFHeisGibbs MFHeisGibbs.Supplement Matrix MeasureTheory
namespace PhaseDiagram

variable {n : ℕ} {H : Op n}

private noncomputable def energyTest (β : ℝ) (H X : Op n) : Module.End ℂ (Op n) →ₗ[ℂ] ℂ where
  toFun L := SysBathGibbs.kmsInner β H X (-(L X))
  map_add' A B := by simp [SysBathGibbs.kmsInner, mul_add, add_comm]
  map_smul' r A := by simp [SysBathGibbs.kmsInner, Matrix.mul_smul, smul_neg]

private theorem family_energy_transfer (hH : H.IsHermitian) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {A : Type} [Fintype A] (K : A → Op n) (X : Op n) :
    let F := fun ω => wM β s ω * ((dirichletH H β (LCh hH β (hOm β s ω true) K) X +
        dirichletH H β (LCh hH β (hOm β s ω false) K) X)/2)
    Integrable F ∧ dirichletH H β (LFfam hH β s fM K) X = ∫ ω, F ω := by
  let Q := energyTest β H X
  let G := fun a ω => (wM β s ω : ℂ) * (Q (LCK hH β (hOm β s ω true) (K a)) + Q (LCK hH β (hOm β s ω false) (K a)))
  have hi (a : A) : Integrable (G a) := (corrected_generator_integrable_eq hH hβ hs (K a) Q).1
  have hull (a : A) : Q (LFK hH β s fM (K a)) = (1/2:ℂ) * ∫ ω, G a ω := (corrected_generator_integrable_eq hH hβ hs (K a) Q).2
  let U := fun ω => ∑ a, G a ω
  have iU : Integrable U := integrable_finsetSum _ (fun a _ => hi a)
  have eqU : Q (LFfam hH β s fM K) = (1/2:ℂ) * ∫ ω, U ω := by
    simp only [U, LFfam, map_sum, hull, integral_finsetSum _ (fun a _ => hi a), Finset.mul_sum]
  have rhs (ω : ℝ) : wM β s ω * ((dirichletH H β (LCh hH β (hOm β s ω true) K) X +
        dirichletH H β (LCh hH β (hOm β s ω false) K) X)/2) = (U ω).re/2 := by
    change wM β s ω * (((Q _).re+(Q _).re)/2) = _
    simp only [Q, LCh, map_sum, Complex.re_sum, U, G, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  dsimp only
  simp_rw [rhs]
  refine ⟨iU.re.div_const _,?_⟩
  change (Q _).re = _
  have hreal : (∫ ω, (U ω).re) = (∫ ω, U ω).re := integral_re iU
  rw [eqU, integral_div,hreal]
  simp [Complex.mul_re]
  ring

/-- The operator comparison in Theorem 4 for every finite family of Hermitian jumps. -/
theorem general_operator_comparison (hH : H.IsHermitian) {β s Λ : ℝ} (hβ : 0 < β) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    {A : Type} [Fintype A] (K : A → Op n) (hK : ∀ a, (K a).IsHermitian)
    (V : Submodule ℂ (Op n)) (ωt : ℝ≥0∞) (κ : ℝ)
    (hex : ∃ X ∈ V, 0 < gibbsVarH H β X)
    (hbound : ∀ X ∈ V, ∀ ω : ℝ, ENNReal.ofReal |ω| ≤ ωt → ∀ pm : Bool,
        κ * minSqOn Λ (hOm β s ω pm) * gibbsVarH H β X ≤ dirichletH H β (LCh hH β (hOm β s ω pm) K) X) :
    κ * ceff β s Λ ωt ≤ sectorGapH H β (LFfam hH β s fM K) (V : Set (Op n)) := by
  apply comparison_from_energy hH hβ hs hΛ K V ωt κ hex hbound (family_energy_transfer hH hβ hs K)
  intro X ω p
  let Q := energyTest β H X
  change 0 ≤ (Q _).re
  simp only [LCh, map_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun a _ => coherent_general_positive hH β (transfer_filter_KMS β s ω p) (K a) (hK a) X

end PhaseDiagram
end

/-! phase.TransferTheorem -/
section
open Matrix MFHeisGibbs MFHeisGibbs.Supplement
open scoped ENNReal
namespace PhaseDiagram

theorem transfer_theorem {n : ℕ} (H : Op n) (hH : H.IsHermitian) (β : ℝ) (hβ : 0 < β) (s : ℝ) (hs : 0 < s)
    {A : Type} [Fintype A] (K : A → Op n) (hK : ∀ a, (K a).IsHermitian) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hband : ∀ a, ∀ ν : ℝ, Λ / β < ν → bohrComp hH (K a) ν = 0) :
    (∀ (ω : ℝ) (pm : Bool), KMSRel (hOm β s ω pm)) ∧
    (∀ ω : ℝ, wM β s (-ω) = wM β s ω) ∧
    (∀ ω : ℝ, wM β s ω = Real.exp (-s ^ 2 / 8) * Real.exp (-(β * |ω|) / 2)) ∧
    (∀ (V : Submodule ℂ (Op n)) (ωt : ℝ≥0∞) (κ : ℝ),
      (∀ X ∈ V, LFfam hH β s fM K X ∈ V) →
      ((1 : Op n) ∈ V ∨ ∀ X ∈ V, SysBathGibbs.kmsInner β H 1 X = 0) →
      (∃ O ∈ V, 0 < gibbsVarH H β O) →
      0 < ωt → 0 < κ →
      (∀ O ∈ V, ∀ ω : ℝ, ENNReal.ofReal |ω| ≤ ωt → ∀ pm : Bool,
        κ * minSqOn Λ (hOm β s ω pm) * gibbsVarH H β O ≤
          dirichletH H β (LCh hH β (hOm β s ω pm) K) O) →
      κ * ceff β s Λ ωt ≤ sectorGapH H β (LFfam hH β s fM K) (V : Set (Op n))) ∧
    1 - normalCdf (max (s / 2) (Λ / (2 * s))) ≤ ceff β s Λ ⊤ ∧
    (∀ ωt : ℝ, 0 < ωt →
      ωt * β / (s * Real.sqrt (2 * Real.pi)) *
          Real.exp (-(max Λ (β * ωt) + s ^ 2 / 2) ^ 2 / (2 * s ^ 2)) ≤
        ceff β s Λ (ENNReal.ofReal ωt)) := by
  refine ⟨fun ω pm => transfer_filter_KMS β s ω pm, metropolis_weight_even hβ.le s,
    metropolis_weight hβ.le s, ?_, ceff_infinite_lower hβ hs hΛ, fun _ ht => ceff_finite_lower hβ hs hΛ ht⟩
  intro V ωt κ _ _ hex _ _ hbound
  exact general_operator_comparison hH hβ hs hΛ K hK V ωt κ hex hbound

end PhaseDiagram
end

open Matrix MFHeisGibbs MFHeisGibbs.Supplement
open scoped ENNReal

theorem solution {n : ℕ} (H : Op n) (hH : H.IsHermitian) (β : ℝ) (hβ : 0 < β) (s : ℝ) (hs : 0 < s)
    {A : Type} [Fintype A] (K : A → Op n) (hK : ∀ a, (K a).IsHermitian) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hband : ∀ a, ∀ ν : ℝ, Λ / β < ν → bohrComp hH (K a) ν = 0) :
    (∀ (ω : ℝ) (pm : Bool), KMSRel (hOm β s ω pm)) ∧
    (∀ ω : ℝ, wM β s (-ω) = wM β s ω) ∧
    (∀ ω : ℝ, wM β s ω = Real.exp (-s ^ 2 / 8) * Real.exp (-(β * |ω|) / 2)) ∧
    (∀ (V : Submodule ℂ (Op n)) (ωt : ℝ≥0∞) (κ : ℝ),
      (∀ X ∈ V, LFfam hH β s fM K X ∈ V) →
      ((1 : Op n) ∈ V ∨ ∀ X ∈ V, SysBathGibbs.kmsInner β H 1 X = 0) →
      (∃ O ∈ V, 0 < gibbsVarH H β O) →
      0 < ωt → 0 < κ →
      (∀ O ∈ V, ∀ ω : ℝ, ENNReal.ofReal |ω| ≤ ωt → ∀ pm : Bool,
        κ * minSqOn Λ (hOm β s ω pm) * gibbsVarH H β O ≤
          dirichletH H β (LCh hH β (hOm β s ω pm) K) O) →
      κ * ceff β s Λ ωt ≤ sectorGapH H β (LFfam hH β s fM K) (V : Set (Op n))) ∧
    1 - normalCdf (max (s / 2) (Λ / (2 * s))) ≤ ceff β s Λ ⊤ ∧
    (∀ ωt : ℝ, 0 < ωt →
      ωt * β / (s * Real.sqrt (2 * Real.pi)) *
          Real.exp (-(max Λ (β * ωt) + s ^ 2 / 2) ^ 2 / (2 * s ^ 2)) ≤
        ceff β s Λ (ENNReal.ofReal ωt)) :=
  PhaseDiagram.transfer_theorem H hH β hβ s hs K hK Λ hΛ hband

