-- Prove2me | solution 1 for GlobalTheory.RootEx.QuotStep.integral_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:06:23.177732+00:00
-- url     : https://prove2.me/submissions/cfb54a9f-ef20-4f95-90e8-1c9ae015d50e

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_ac.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingTriangular
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilFormulaRootExchangeParabolicIntersection
import Theorems.hex_b0.hex_c9.Thm_GlobalTheory_RootEx_QuotStep_integral_comp_mp
import Theorems.hex_61.hex_d9.Thm_GlobalTheory_RootEx_QuotStep_continuous_chart
import Theorems.hex_ca.hex_d2.Thm_GlobalTheory_RootEx_QuotStep_chartB_mem
import Theorems.hex_4e.hex_c1.Thm_GlobalTheory_RootEx_QuotStep_colE_neg
import Theorems.hex_c7.hex_16.Thm_GlobalTheory_RootEx_QuotStep_conj_colE
import Theorems.hex_1a.hex_5f.Thm_GlobalTheory_RootEx_QuotStep_col_apply
import Theorems.hex_67.hex_3f.Thm_GlobalTheory_RootEx_QuotStep_continuous_colE
import Theorems.hex_1f.hex_7f.Thm_GlobalTheory_RootEx_QuotStep_integral_volN
import Theorems.hex_e9.hex_1f.Thm_GlobalTheory_RootEx_QuotStep_isSplit_col
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_af.hex_15.Thm_GlobalTheory_RootEx_Model_conj_mem
import Theorems.hex_5d.hex_af.Thm_GlobalTheory_RootEx_Radical_Uni_mul
import Theorems.hex_f6.hex_c4.Thm_GlobalTheory_RootEx_Radical_conj_mem
import Theorems.hex_cf.hex_39.Thm_GlobalTheory_RootEx_VolN_volN_haar_and_modulus
import Theorems.hex_9b.hex_13.Thm_GlobalTheory_SplitWeil_Model_isCompact_int
import Theorems.hex_88.hex_5c.Thm_GlobalTheory_SplitWeil_Model_isOpen_int
import Theorems.hex_66.hex_39.Thm_GlobalTheory_SplitWeil_integral_comp_mulVec_eq_smul
import Theorems.hex_72.hex_24.Thm_GlobalTheory_SplitWeil_isCompact_int
import Theorems.hex_bb.hex_ba.Thm_GlobalTheory_SplitWeil_isOpen_int
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.QuotStep
variable {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k] (ν : Measure k) [ν.IsAddHaarMeasure]
namespace GlobalTheory.RootEx.QuotStep
theorem _root_.solution {p : ℕ} (hp1 : 1 ≤ p) (hp : p < c) (x : GL n k) (ψ : GL (n ⊕ Fin c) k → ℂ)
    (hψ : Continuous ψ) :
    ∫ e, ψ (embX c x * chartB p e * (embX c x)⁻¹) ∂(Measure.pi fun _ => ν) =
      ((nabs k (Matrix.GeneralLinearGroup.det x) ^ (-((c : ℝ) - 2 * p)) : ℝ) : ℂ) *
        ∫ e, ψ (chartB p e) ∂(Measure.pi fun _ => ν) := by
  haveI := secondCountable k
  haveI := t2Space k
  obtain ⟨T, hT, hT'⟩ := isSplit_col (n := n) ν hp
  set K : Set (n → k) := Set.pi Set.univ fun _ => (𝒪[k] : Set k) with hK
  have hKo : IsOpen K := isOpen_set_pi Set.finite_univ fun _ _ => Model.isOpen_int
  have hKc : IsCompact K := isCompact_univ_pi fun _ => Model.isCompact_int
  let ρ : (n → k) → ℂ := K.indicator fun _ => 1
  have hρ : Continuous ρ := IsClopen.continuous_indicator ⟨hKc.isClosed, hKo⟩ continuous_const
  have hρ0 : ∫ β, ρ β ∂(Measure.pi fun _ => ν) ≠ 0 := by
    have h0 : (Measure.pi fun _ : n => ν) K ≠ 0 := (hKo.measure_pos _ ⟨0, fun _ _ => zero_mem _⟩).ne'
    have ht : (Measure.pi fun _ : n => ν) K ≠ ⊤ := hKc.measure_lt_top.ne
    simp only [ρ, integral_indicator_const _ hKo.measurableSet]
    simp [Measure.real, ENNReal.toReal_eq_zero_iff, h0, ht]
  let B : GL (n ⊕ Fin c) k → n → k := fun g y => g.val (Sum.inl y) (Sum.inr ⟨p, hp⟩)
  have hB : Continuous B := continuous_pi fun y => Units.continuous_val.matrix_elem _ _
  let φ : GL (n ⊕ Fin c) k → ℂ := fun g => ρ (B g) * ψ (g * colE c (p + 1) (-B g))
  have hφ : Continuous φ := (hρ.comp hB).mul (hψ.comp (continuous_id.mul ((continuous_colE _).comp hB.neg)))
  have hφ' : ∀ g ∈ N k n c p ⊓ N k n c (p + 1), ∀ β, φ (g * colE c (p + 1) β) = ρ β * ψ g := fun g hg β => by
    have : B (g * colE c (p + 1) β) = β := funext (col_apply hp hg β)
    simp only [φ, this, mul_assoc, colE_neg, mul_one]
  have key := (VolN.volN_haar_and_modulus k n c p hp1 hp.le ν).2.2.2.2 x φ
  rw [integral_volN ν p fun u => φ (embX c x * u * (embX c x)⁻¹), integral_volN ν p φ,
    ← integral_comp_mp hT (f := fun e => φ (embX c x * chartN p e * (embX c x)⁻¹))
      (hφ.comp ((continuous_const.mul (continuous_chart _)).mul continuous_const)).aestronglyMeasurable,
    ← integral_comp_mp hT (f := fun e => φ (chartN p e)) (hφ.comp (continuous_chart _)).aestronglyMeasurable] at key
  have e1 : ∀ y : (n → k) × ({rs // Both n c p rs} → k),
      φ (embX c x * (chartB p y.2 * colE c (p + 1) y.1) * (embX c x)⁻¹) =
        ρ (x.val.mulVec y.1) * ψ (embX c x * chartB p y.2 * (embX c x)⁻¹) := fun y => by
    rw [← hφ' _ ⟨Radical.conj_mem x (chartB_mem p _).1, Radical.conj_mem x (chartB_mem p _).2⟩, ← conj_colE]
    congr 1
    group
  simp only [hT', e1, hφ' _ (chartB_mem p _)] at key
  rw [integral_prod_mul (fun β => ρ (x.val.mulVec β)) fun e => ψ (embX c x * chartB p e * (embX c x)⁻¹),
    integral_prod_mul ρ fun e => ψ (chartB p e), integral_comp_mulVec_eq_smul] at key
  have hpos := nabs_pos' (Matrix.GeneralLinearGroup.det x)
  set A := nabs k (Matrix.GeneralLinearGroup.det x)
  have e2 : A ^ (-((c : ℝ) - 2 * p)) = A * A ^ (-((c : ℝ) + 1 - 2 * p)) := by
    rw [show -((c : ℝ) - 2 * p) = 1 + -((c : ℝ) + 1 - 2 * p) by ring, Real.rpow_add hpos, Real.rpow_one]
  have hA : (A : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_inv] at key
  rw [e2, Complex.ofReal_mul]
  refine mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hA) hρ0) ?_
  rw [key]
  field_simp
end GlobalTheory.RootEx.QuotStep
