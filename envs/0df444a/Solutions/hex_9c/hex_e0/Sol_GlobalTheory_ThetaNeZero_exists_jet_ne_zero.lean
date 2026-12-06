-- Prove2me | solution 1 for GlobalTheory.ThetaNeZero.exists_jet_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:50:48.094801+00:00
-- url     : https://prove2.me/submissions/71c58563-3c79-464d-b67c-22158771a240

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockHxDifferentiable
import Definitions.hex_8f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaValueStandardLatticeEqClassicalThetaStatement
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Definitions.hex_3b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIntegralHarmonicNeZeroAndIsHomogeneous
import Definitions.hex_a9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleExistsAndEval
import Definitions.hex_1a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticDataUnitFrameFramedPointStatement
import Definitions.hex_09.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaFunctionIsogenyRestrictionStatement
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_c9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemPerGrpOfIntegral
import Theorems.hex_18.hex_62.Thm_GlobalTheory_Dict_fock_laws
import Theorems.hex_b2.hex_0d.Thm_GlobalTheory_Dict_hx_eq_hermForm
import Theorems.hex_dc.hex_7e.Thm_GlobalTheory_Dict_hx_laws
import Theorems.hex_c4.hex_15.Thm_GlobalTheory_Dict_span_image_pv
import Theorems.hex_27.hex_94.Thm_GlobalTheory_SW_TensLat_span_of_selfD
import Theorems.hex_2c.hex_03.Thm_GlobalTheory_T_theta_function_isogeny_restriction
import Theorems.hex_97.hex_e6.Thm_GlobalTheory_ThFr_Hm_isHermitian
import Theorems.hex_41.hex_4b.Thm_GlobalTheory_ThFr_hermForm_Hm_pos
import Theorems.hex_4a.hex_03.Thm_GlobalTheory_ThFr_im_hermForm_Hm
import Theorems.hex_e1.hex_23.Thm_GlobalTheory_ThetaNeZero_discrete_of_integral
import Theorems.hex_d2.hex_ec.Thm_GlobalTheory_ThetaNeZero_hf_add_left
import Theorems.hex_90.hex_e7.Thm_GlobalTheory_ThetaNeZero_hf_smul_left
import Theorems.hex_17.hex_35.Thm_GlobalTheory_ThetaNeZero_hf_transpose
import Theorems.hex_08.hex_3d.Thm_GlobalTheory_ThetaNeZero_mem_perGrp
import Theorems.hex_71.hex_53.Thm_GlobalTheory_ThetaNeZero_mem_perGrp_of_integral
import Theorems.hex_09.hex_8e.Thm_GlobalTheory_ThetaNeZero_mem_smul_iff
import Theorems.hex_91.hex_b6.Thm_GlobalTheory_ThetaNeZero_polyDeriv_const_mul
import Theorems.hex_c2.hex_71.Thm_GlobalTheory_ThetaNeZero_pv_nsmul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
namespace GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
end
end GlobalTheory.ThFr
end
section
section Analytic
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.ThetaNeZero
section Lattice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r) (x : Frame X.Ψ r)
end Lattice
end GlobalTheory.ThetaNeZero
end Analytic
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.ThetaNeZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r) (x : Frame X.Ψ r)
variable {x}
open scoped ComplexOrder
theorem solution (hs : IsSympl X bas) (hd : x ∈ X.dom) {L : Lt E r} (hL : SelfD X L) {M : ℕ}
    (hM : M ≠ 0) {P Q : Ideal (𝓞 E)} (cj : 𝓞 E → 𝓞 E) (hcj : ∀ a, ((cj a : 𝓞 E) : E) = cc (a : E))
    (hPQ : Q * P = Ideal.span {(M : 𝓞 E)}) (h1 : ∀ a ∈ P, cj a ∈ Q) (h2 : ∀ b ∈ Q, cj b ∈ P) {w : E}
    {θ : (Fin g → ℂ) → ℂ} (hθ : IsTheta1 X bas idx w x L θ) (hθ0 : θ ≠ 0) {n : ℕ}
    (R : MvPolynomial (Fin n × Fin g) ℂ) (hR : R ≠ 0) (hdeg : R.totalDegree + 2 ≤ M) :
    ∃ u : Fin n → Fin r → E, (∀ b, u b ∈ P • L) ∧ ∀ Y : Fin n → Fin r → E, (∀ b, Y b - (M : E)⁻¹ • u b ∈ L) →
      I2.polyDeriv R (fun q => (Pi.single q.1 (Pi.single q.2 (1 : ℂ) : Fin g → ℂ) : Fin n → Fin g → ℂ))
        (fun z : Fin n → Fin g → ℂ => ∏ b, fock X bas idx x 1 (pv X idx x (Y b)) θ (z b)) 0 ≠ 0 := by
  have hME : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hMP : (M : 𝓞 E) ∈ P := (hPQ.ge.trans Ideal.mul_le_right) (Ideal.mem_span_singleton_self _)
  have hpos : ∀ z, z ≠ 0 → 0 < (hermForm (ThFr.Hm X bas idx x) z z).re := fun z hz => hermForm_Hm_pos idx hs hd hz
  have him : ∀ u v, (hermForm (ThFr.Hm X bas idx x) (pv X idx x u) (pv X idx x v)).im = (EF X u v : ℝ) :=
    fun u v => im_hermForm_Hm idx hs hd u v
  obtain ⟨hconj, -, -, -, -, hinj, -⟩ := hx_laws E r X g bas idx 0 hs Even.zero x hd
  have hint : ∀ a ∈ perGrp idx x L, ∀ v ∈ perGrp idx x L, ∃ k : ℤ,
      (hermForm (ThFr.Hm X bas idx x) a v).im = k := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨k, hk⟩ := (hL.2 u).1 hu v hv
    exact ⟨k, (him u v).trans (by rw [hk, Rat.cast_intCast])⟩
  have hPD : (ThFr.Hm X bas idx x)ᵀ.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (Hm_isHermitian idx hs hd).transpose fun z hz => ?_
    rw [hf_transpose, Complex.pos_iff]
    refine ⟨hpos z hz, ?_⟩
    have := hconj z z
    rw [hx_eq_hermForm] at this
    exact (Complex.conj_eq_iff_im.1 this.symm).symm
  obtain ⟨y, hy, hne⟩ := GlobalTheory.T.theta_function_isogeny_restriction g _ hPD (perGrp idx x L)
    (discrete_of_integral _ hpos _ (span_image_pv idx hs hd L (TensLat.span_of_selfD X hL)) hint)
    (fun v => by
      simp only [hf_transpose]
      exact ⟨fun h => mem_perGrp_of_integral idx hs hd hL fun u hu => h _ ⟨u, hu, rfl⟩,
        fun h a ha => hint a ha v h⟩)
    (fun a => (eps1 X w (Function.invFun (pv X idx x) a))⁻¹) θ hθ.1 hθ0
    (fun a _ => by
      rw [norm_inv, eps1, show ∀ q : ℚ, (Real.pi : ℂ) * I * (q : ℂ) = ((Real.pi * q : ℝ) : ℂ) * I from
        fun q => by push_cast; ring, norm_exp_ofReal_mul_I, inv_one])
    (by
      rintro _ ⟨u, hu, rfl⟩ z
      change θ (z + pv X idx x u) = (eps1 X w (Function.invFun (pv X idx x) (pv X idx x u)))⁻¹ *
        cexp (Real.pi * (star (pv X idx x u) ⬝ᵥ _ *ᵥ z) +
          Real.pi / 2 * (star (pv X idx x u) ⬝ᵥ _ *ᵥ pv X idx x u)) * θ z
      have h := congrFun (hθ.2 u hu) z
      simp only [Pi.smul_apply, smul_eq_mul, fock, hx_eq_hermForm, hf_add_left, hf_smul_left] at h
      have he : eps1 X w u ≠ 0 := exp_ne_zero _
      rw [Function.leftInverse_invFun hinj, hf_transpose, hf_transpose, ← h, Complex.exp_neg]
      have hA : ∀ A B : ℂ, (Real.pi : ℂ) * A + Real.pi / 2 * B = ((1 : ℕ) : ℂ) * Real.pi * (A + 1 / 2 * B) :=
        fun A B => by push_cast; ring
      rw [hA]
      field_simp)
    M (perGrp idx x (P • L)) (AddSubgroup.map_mono (fun _ h => Submodule.smul_le_right h))
    (fun v => by
      simp only [hf_transpose]
      constructor
      · intro h
        obtain ⟨t, ht, rfl⟩ : v ∈ perGrp idx x L := by
          refine mem_perGrp_of_integral idx hs hd hL fun u hu => ?_
          obtain ⟨k, hk⟩ := h _ ⟨_, Submodule.smul_mem_smul hMP hu, rfl⟩
          change (hermForm _ (pv X idx x ((M : 𝓞 E) • u)) v).im = _ at hk
          rw [Nat.cast_smul_eq_nsmul, pv_nsmul, hf_smul_left, ← ofReal_natCast, im_ofReal_mul] at hk
          exact ⟨k, mul_left_cancel₀ hMR hk⟩
        refine ⟨t, (mem_smul_iff hL hM cj hcj hPQ h1 h2 ht).1 fun u hu => ?_, rfl⟩
        obtain ⟨k, hk⟩ := h _ ⟨u, hu, rfl⟩
        exact ⟨k, by exact_mod_cast (him u t).symm.trans hk⟩
      · rintro ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩
        obtain ⟨k, hk⟩ := (mem_smul_iff hL hM cj hcj hPQ h1 h2 (Submodule.smul_le_right ht)).2 ht u hu
        exact ⟨k, (him u t).trans (by exact_mod_cast hk)⟩)
    n R hR hdeg
  choose u hu huy using fun b => (mem_perGrp idx x).1 (hy b)
  refine ⟨u, hu, fun Y hY => ?_⟩
  have hyb : ∀ b, pv X idx x ((M : E)⁻¹ • u b) = y b := fun b => by
    refine smul_right_injective _ hMC ?_
    change (M : ℂ) • _ = (M : ℂ) • _
    rw [← pv_nsmul, ← Nat.cast_smul_eq_nsmul E, smul_smul, mul_inv_cancel₀ hME, one_smul, huy]
  obtain ⟨hcomp, -, -, hdiff, -⟩ := fock_laws E r X g bas idx 0 hs Even.zero x hd 1 θ
  have hrow : ∀ b, ∃ c : ℂ, ∀ z, cexp (-(Real.pi * (star (y b) ⬝ᵥ (ThFr.Hm X bas idx x)ᵀ *ᵥ z))) * θ (z + y b) =
      c * fock X bas idx x 1 (pv X idx x (Y b)) θ z := by
    intro b
    have e1 := hθ.2 _ (hY b)
    have e2 := hcomp (y b) (pv X idx x (Y b - (M : E)⁻¹ • u b))
    have e3 : y b + pv X idx x (Y b - (M : E)⁻¹ • u b) = pv X idx x (Y b) := by
      rw [← hyb, ← pv_add', add_sub_cancel]
    rw [e3] at e2
    have e4 : ∀ (e : ℂ) (a : Fin g → ℂ) (φ : (Fin g → ℂ) → ℂ),
        fock X bas idx x 1 a (e • φ) = e • fock X bas idx x 1 a φ := by
      intro e a φ
      funext z
      simp only [fock, Pi.smul_apply, smul_eq_mul]
      ring
    obtain ⟨c, hc⟩ : ∃ c : ℂ, fock X bas idx x 1 (y b) θ = c • fock X bas idx x 1 (pv X idx x (Y b)) θ :=
      ⟨_, by conv_lhs => rw [← e1, e4, e2, smul_smul]⟩
    refine ⟨cexp (Real.pi / 2 * hermForm (ThFr.Hm X bas idx x) (y b) (y b)) * c, fun z => ?_⟩
    have e5 := congrFun hc z
    rw [Pi.smul_apply, smul_eq_mul] at e5
    rw [_root_.mul_assoc, ← e5, fock, ← _root_.mul_assoc, ← Complex.exp_add, hf_transpose, hx_eq_hermForm,
      hf_add_left, hf_smul_left]
    congr 2
    push_cast
    ring
  choose c hc using hrow
  have hent : Differentiable ℂ
      fun z : Fin n → Fin g → ℂ => ∏ b, fock X bas idx x 1 (pv X idx x (Y b)) θ (z b) := by
    have hb : ∀ b, Differentiable ℂ fun z : Fin n → Fin g → ℂ =>
        fock X bas idx x 1 (pv X idx x (Y b)) θ (z b) := fun b =>
      (hdiff hθ.1 (pv X idx x (Y b))).comp (f := fun z : Fin n → Fin g → ℂ => z b) (differentiable_apply b)
    exact fun z => (HasFDerivAt.finset_prod (u := Finset.univ) fun b _ => (hb b z).hasFDerivAt).differentiableAt
  simp only [hc, Finset.prod_mul_distrib] at hne
  rw [polyDeriv_const_mul _ _ _ hent] at hne
  exact right_ne_zero_of_mul hne
