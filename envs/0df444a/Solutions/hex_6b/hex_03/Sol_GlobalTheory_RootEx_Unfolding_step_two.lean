-- Prove2me | solution 1 for GlobalTheory.RootEx.Unfolding.step_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:54:09.394588+00:00
-- url     : https://prove2.me/submissions/d6249f00-4c02-49fc-8e1a-a44d61312f88

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeSupportAndFourierRelation
import Definitions.hex_d4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingAffPtUncurry
import Definitions.hex_3b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SecondCountableLocal
import Definitions.hex_16.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OpEOmTargetUnipotent
import Definitions.hex_e9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharEqOneOfOpENeZero
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_69.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousWittExtendByZero
import Definitions.hex_b4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilFormulaRootExchangeParabolicIntersectionStatement
import Definitions.hex_39.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralLinear
import Definitions.hex_05.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeakIntegralOfIsLocallyConstantOfIsCompact
import Definitions.hex_4f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMemSBEqOneOnCompact
import Definitions.hex_4c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatMatrixExistsOpenAddSubgroupInvariaStatement
import Definitions.hex_0c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OpECutOmEquivariant
import Definitions.hex_37.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColEInvMulAffPt
import Definitions.hex_2e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowSupportUniform
import Definitions.hex_ba.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentSubgroupSuccDecompositionStatement
import Definitions.hex_85.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralWhittakerTwist
import Definitions.hex_d9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrbitLocallyConstant
import Theorems.hex_d8.hex_57.Thm_GlobalTheory_RootEx_Unfolding_cut_eq
import Theorems.hex_2a.hex_8c.Thm_GlobalTheory_RootEx_Unfolding_fc_lc
import Theorems.hex_c7.hex_18.Thm_GlobalTheory_RootEx_Unfolding_fc_equiv
import Theorems.hex_7d.hex_8d.Thm_GlobalTheory_RootEx_Unfolding_fc_supp
import Theorems.hex_10.hex_6a.Thm_GlobalTheory_RootEx_Unfolding_fc_row
import Theorems.hex_c7.hex_07.Thm_GlobalTheory_RootEx_Unfolding_fc_col
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ae.hex_e5.Thm_GlobalTheory_T_weil_formula_rootExchange_parabolic_intersection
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
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.Unfolding
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {c p : ℕ} {ψ : AddChar k Circle} (hψ : Continuous ψ) (ν : Measure k) [ν.IsAddHaarMeasure] (μ : kˣ →* ℂˣ)
  {A P P' : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup P] [Module ℂ P] [AddCommGroup P'] [Module ℂ P']
  (σ : Representation ℂ (GL (n ⊕ Fin c) k) A) {π : Representation ℂ (GL n k) P} {π' : Representation ℂ (GL n' k) P'}
  (θ : P' →ₗ[ℂ] SB (Matrix n n' k) →ₗ[ℂ] P) (b : P →ₗ[ℂ] A →ₗ[ℂ] ℂ) (φ : P') (F : A)
variable {μ σ θ b}
namespace GlobalTheory.RootEx.Unfolding
theorem _root_.solution (hp : 1 ≤ p) (hc : p < c) (hψ1 : ψ ≠ 1) (hμ : IsOpen (μ.ker : Set kˣ)) (hσ : IsSmoothRep σ)
    (μX : Measure (GL n k)) [μX.IsHaarMeasure] (μG : Measure (GL (n ⊕ Fin c) k)) [μG.IsHaarMeasure]
    (hθ : ∀ g h φ Ψ Ψ', Ψ'.1 = om μ g h Ψ.1 → θ (π' g φ) Ψ' = π h (θ φ Ψ)) (hb : IsPos ψ p π σ b)
    {b₁ : P →ₗ[ℂ] A →ₗ[ℂ] ℂ} (hb₁ : ∀ φ v, b₁ φ v = exUp ν p σ (b φ) v)
    (Φ : SB (Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k)) :
    ∃ C : Set (n' → k), IsCompact C ∧ ∀ χ : (n' → k) → ℂ, IsLocallyConstant χ → (∀ u ∈ C, χ u = 1) →
      ∀ Φχ, (∀ l : SB (Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k) →ₗ[ℂ] ℂ, l Φχ =
        ∫ u : n' → k, χ u * l (omR μ (rowE (c + 1) p u, 1) Φ) ∂(Measure.pi fun _ => ν)) →
      ∃ z, IsQuotInt ν μX μG p (fun h => b (θ φ (opL hψ ν p (omR μ (1, h) Φχ))) (σ h F)) z ∧
        IsQuotInt ν μX μG (p + 1) (fun h => b₁ (θ φ (opL hψ ν (p + 1) (omR μ (1, h) Φ))) (σ h F)) z := by
  obtain ⟨Ω, hΩ, H⟩ := fc_supp hψ ν φ F (μ := μ) (θ := θ) hp hc hψ1 hσ hb Φ
  let row : GL (n ⊕ Fin c) k × Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k → n' → k :=
    fun q s => (q.1.val * q.2) (Sum.inr ⟨p - 1, by omega⟩) (Sum.inl s)
  have hrow : Continuous row := by
    refine continuous_pi fun s => ?_
    exact (((Units.continuous_val.comp continuous_fst).matrix_mul continuous_snd).matrix_elem _ _)
  refine ⟨row '' (Ω ×ˢ tsupport Φ.1), (hΩ.prod Φ.2.2).image hrow, fun χ hχ h1 Φχ hΦχ => ?_⟩
  have hw : ∀ w ∈ Ω, fc hψ ν μ σ θ b φ F p χ hχ Φ w =
      fc hψ ν μ σ θ b φ F p (fun _ => 1) (IsLocallyConstant.const 1) Φ w := by
    intro w hw
    unfold fc
    congr 4
    apply Subtype.ext; funext y
    show cut p _ _ * om μ 1 w Φ.1 y = cut p _ _ * om μ 1 w Φ.1 y
    by_cases hy : (w⁻¹).val * y * (1 : GL (n' ⊕ Fin (c + 1)) k).val ∈ tsupport Φ.1
    · rw [cut_eq hp hc, cut_eq hp hc, h1]
      refine ⟨(w, _), ⟨hw, hy⟩, ?_⟩
      funext s
      simp only [row, Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      rfl
    · simp only [om, image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hf : fc hψ ν μ σ θ b φ F p χ hχ Φ =
      fc hψ ν μ σ θ b φ F p (fun _ => 1) (IsLocallyConstant.const 1) Φ := by
    funext h
    by_contra hne
    obtain ⟨x, u, hu, w, hw', rfl⟩ : ∃ x : GL n k, ∃ u ∈ N k n c p ⊓ N k n c (p + 1), ∃ w ∈ Ω,
        h = embX c x * u * w := by
      by_cases h0 : fc hψ ν μ σ θ b φ F p χ hχ Φ h = 0
      · exact H _ _ h fun e => hne (h0.trans e.symm)
      · exact H _ _ h h0
    apply hne
    rw [fc_equiv hψ ν φ F hp hc hθ hb χ hχ Φ x u hu w,
      fc_equiv hψ ν φ F hp hc hθ hb (fun _ => 1) (IsLocallyConstant.const 1) Φ x u hu w, hw w hw']
  obtain ⟨z, hz1, hz2⟩ := GlobalTheory.T.weil_formula_rootExchange_parabolic_intersection k n c p hp hc ν μX μG (fc hψ ν μ σ θ b φ F p χ hχ Φ)
    (fc_lc hψ ν φ F hμ hσ χ hχ Φ) ⟨Ω, hΩ, fun h hh => by
      obtain ⟨x, u, hu, w, hw', rfl⟩ := H _ _ h hh
      exact ⟨_, ⟨Subgroup.mul_mem_sup ⟨x, rfl⟩ hu.1, Subgroup.mul_mem_sup ⟨x, rfl⟩ hu.2⟩, w, hw', rfl⟩⟩
    (fc_equiv hψ ν φ F hp hc hθ hb χ hχ Φ)
  refine ⟨z, ?_, ?_⟩
  · simpa only [fc_col hψ ν φ F hp hc hμ hb χ hχ Φ Φχ hΦχ] using hz1
  · simpa only [hf, fc_row hψ ν φ F hp hc hb₁ Φ] using hz2
end GlobalTheory.RootEx.Unfolding
