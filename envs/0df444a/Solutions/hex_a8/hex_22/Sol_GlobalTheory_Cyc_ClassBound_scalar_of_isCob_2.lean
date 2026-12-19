-- Prove2me | solution 2 for GlobalTheory.Cyc.ClassBound.scalar_of_isCob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T07:07:10.294064+00:00
-- url     : https://prove2.me/submissions/d444d019-96f3-4f7a-898b-b5ecca431685

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHypStatement
import Definitions.hex_a9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotientStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfSubmodule
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Cocycle
import Definitions.hex_c5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCocTmulOne
import Definitions.hex_92.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContractEquivariant
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExpStarZeroNear
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryBcrisOfDualExponentialZeroStatement
import Definitions.hex_3b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemHfDOfRestriction
import Definitions.hex_9a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLayerIff
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_63.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionClassBound
import Theorems.hex_d5.hex_ce.Thm_GlobalTheory_Cyc_ClassBound_scalar_step
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_af.hex_50.Thm_GlobalTheory_PushCob_push_coboundary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ClassBound
open TensorProduct
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.ClassBound
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h4 : ArchimedeanSignatureMatching D) (K : FinExt l) (s : ℕ)
    (hs : Lev l s) (hle : Gj K s ≤ GK K) (e N r : ℕ) (Y : Type) [AddCommGroup Y] [Module ℤ_[l] Y]
    (ρ : ↥(GK K) →* (Y →ₗ[ℤ_[l]] Y)) (f : ↥(GK K) → Y) (hf : ∀ g h, f (g * h) = f g + ρ g (f h))
    (hfl : ∀ (n : ℕ) (g : ↥(GK K)), ∀ᶠ h in nhds g, ∃ y : Y, f h - f g = (l ^ n : ℕ) • y)
    (one : ↥(Mxi (AinfSub l) (xiU (D.locA l)) 0)) (hone : (one : WCb l) = 1)
    (hcob : IsCob (repQ (D.locA l) (Gj K s) (ρ.comp (Subgroup.inclusion hle)) 0 ((e : ℤ) + 1))
      (fun g => (l : ℤ_[l]) ^ N • (f (Subgroup.inclusion hle g) ⊗ₜ[ℤ_[l]]
        (Submodule.Quotient.mk one : Qab (AinfSub l) (xiU (D.locA l)) 0 ((e : ℤ) + 1)))))
    (ψ : Y →ₗ[ℤ_[l]] ℚ_[l]) (hψr : ∀ y, ‖ψ y‖ ≤ (l : ℝ) ^ r)
    (hψe : ∀ (g : ↥(GK K)) (y : Y), ‖ψ (ρ g y) -
      (((D.loc l).χQ g ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * ψ y‖ ≤ 1) :
    ∃ (z : GQ l → ℚ_[l]) (x : (D.loc l).R.B),
      CocOn (Gj K s) (fun σ y => (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * y) Set.univ z ∧
      (∀ σ ∈ Gj K s, algebraMap ℚ_[l] (D.loc l).R.B (z σ) =
        (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) • (D.loc l).actQ σ x - x) ∧
      ∀ g : ↥(GK K), (g : GQ l) ∈ Gj K s →
        ‖z g - (l : ℚ_[l]) ^ (N + (e + 2) * s + padicValNat l e + e / (l - 1) + 1 +
          (s + padicValNat l (e + 1))) * ψ (f g)‖ ≤ 1 := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : GQ l → ℚ_[l], ∀ (σ : GQ l) (h : σ ∈ GK K), c σ = ψ (f ⟨σ, h⟩) :=
    ⟨fun σ => if h : σ ∈ GK K then ψ (f ⟨σ, h⟩) else 0, fun σ h => dif_pos h⟩
  have H1 : ∀ σ ∈ Gj K s, ‖c σ‖ ≤ (l : ℝ) ^ r := fun σ hσ => by
    rw [hc σ (hle hσ)]; exact hψr _
  have H2 : ∀ σ ∈ Gj K s, ∀ τ ∈ Gj K s, ‖c (σ * τ) - c σ -
      (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * c τ‖ ≤ 1 := fun σ hσ τ hτ => by
    have h1 : f ⟨σ * τ, hle (mul_mem hσ hτ)⟩ = _ := hf ⟨σ, hle hσ⟩ ⟨τ, hle hτ⟩
    rw [hc σ (hle hσ), hc τ (hle hτ), hc _ (hle (mul_mem hσ hτ)), h1, ψ.map_add,
      add_sub_cancel_left]
    exact hψe ⟨σ, hle hσ⟩ _
  have H3 : ∀ σ ∈ Gj K s, ∀ᶠ τ in nhdsWithin σ (Gj K s), ‖c τ - c σ‖ ≤ 1 := fun σ hσ => by
    refine Filter.Eventually.filter_mono (nhdsWithin_mono σ (hle : (Gj K s : Set (GQ l)) ⊆ GK K)) ?_
    have h1 := hfl r ⟨σ, hle hσ⟩
    have h3 : nhdsWithin σ (GK K : Set (GQ l)) =
        Filter.map Subtype.val (nhds (⟨σ, hle hσ⟩ : ↥(GK K))) :=
      nhdsWithin_eq_map_subtype_coe (hle hσ)
    rw [h3, Filter.eventually_map]
    filter_upwards [h1] with τ ⟨y, hy⟩
    rw [hc σ (hle hσ), hc τ τ.2, ← ψ.map_sub]
    have h5 : ψ (f ⟨τ, τ.2⟩ - f ⟨σ, hle hσ⟩) = (l ^ r : ℕ) • ψ y := by
      rw [← map_nsmul, ← hy]
    rw [h5, nsmul_eq_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    have hl0 : (0 : ℝ) < (l : ℝ) ^ r := by
      have := (Fact.out : l.Prime).pos
      positivity
    rw [inv_mul_le_iff₀ hl0, mul_one]
    exact hψr _
  have H4 := GlobalTheory.PushCob.push_coboundary D l K s e r N Y (ρ.comp (Subgroup.inclusion hle)) ψ hψr
    (fun σ hσ y => hψe ⟨σ, hle hσ⟩ y) (fun g => f (Subgroup.inclusion hle g)) c
    (fun σ hσ => hc σ (hle hσ)) one hone hcob
  obtain ⟨z, x, hz, hx, hzc⟩ := scalar_step D h2 h4 K s hs e r N c H1 H2 H3 H4
  refine ⟨z, x, hz, hx, fun g hg => ?_⟩
  have := hzc g hg
  rwa [hc g g.2] at this
end GlobalTheory.Cyc.ClassBound
